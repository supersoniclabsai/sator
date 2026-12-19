//! Reusable slots and cancellable work owned by one worker or request.
//!
//! An arena owns its values. Graph edges are non-owning handles, so cycles
//! between slots cannot keep the region alive. Mutations require an exclusive
//! borrow. See proof/Region.lean, proof/Worklist.lean and proof/LazyArena.lean.
//! Scalar nets with a static schedule have their own cheaper wire storage.

use std::fmt;
use std::mem::size_of;
#[cfg(not(target_has_atomic = "64"))]
use std::sync::atomic::AtomicU32 as Counter;
#[cfg(target_has_atomic = "64")]
use std::sync::atomic::AtomicU64 as Counter;
use std::sync::atomic::Ordering::Relaxed;

#[cfg(target_has_atomic = "64")]
type RegionId = u64;
#[cfg(not(target_has_atomic = "64"))]
type RegionId = u32;

// An index can use every value below NONE. The largest possible arena has
// u32::MAX entries. Only the queue's private adjacency links use the sentinel.
const NONE: u32 = u32::MAX;
static NEXT_REGION: Counter = Counter::new(0);

/// Identifies one occupant in one process-local arena. Never serialize this
/// identifier or use it to grant access across an FFI boundary.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
pub struct Handle {
    region: RegionId,
    index: u32,
    generation: u32,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum ArenaError {
    Capacity,
    Allocation,
    IdentityExhausted,
    Full,
    Foreign,
    Stale,
    SameSlot,
}

impl fmt::Display for ArenaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Capacity => "arena exceeds the slot or byte limit",
            Self::Allocation => "unable to reserve arena storage",
            Self::IdentityExhausted => "arena identifiers exhausted",
            Self::Full => "no reusable slots available",
            Self::Foreign => "handle belongs to another arena",
            Self::Stale => "slot has been released or reused",
            Self::SameSlot => "an active pair must contain distinct slots",
        })
    }
}

impl std::error::Error for ArenaError {}

fn region_id(counter: &Counter) -> Result<RegionId, ArenaError> {
    // The counter serializes identity reservations only. No payload is
    // published here, so this operation does not synchronize any other data.
    let mut id = counter.load(Relaxed);
    loop {
        let next = id.checked_add(1).ok_or(ArenaError::IdentityExhausted)?;
        match counter.compare_exchange_weak(id, next, Relaxed, Relaxed) {
            Ok(_) => return Ok(id),
            Err(actual) => id = actual,
        }
    }
}

struct Slot<T> {
    generation: u32,
    item: Option<T>,
}

/// A slab with O(1) access, insertion and removal after reservation.
/// Slots initialize on first insertion. Dropping the region visits only
/// the initialized prefix. Exhausted generations retire permanently.
pub struct Arena<T> {
    id: RegionId,
    limit: u32,
    retired: u32,
    slots: Vec<Slot<T>>,
    // Released slots in this vector are reused before the untouched suffix.
    // The logical capacity can be smaller than either reserved capacity.
    free: Vec<u32>,
}

impl<T> Arena<T> {
    pub fn with_capacity(capacity: usize) -> Result<Self, ArenaError> {
        Self::with_byte_limit(capacity, usize::MAX)
    }

    /// Budget the backing vectors. Payload-owned allocations and allocator
    /// overhead are outside this limit. The initial check precedes reservation.
    pub fn with_byte_limit(capacity: usize, bytes: usize) -> Result<Self, ArenaError> {
        let limit = u32::try_from(capacity).map_err(|_| ArenaError::Capacity)?;
        if capacity > bytes / (size_of::<Slot<T>>() + size_of::<u32>()) {
            return Err(ArenaError::Capacity);
        }
        let mut slots: Vec<Slot<T>> = Vec::new();
        let mut free: Vec<u32> = Vec::new();
        slots
            .try_reserve_exact(capacity)
            .map_err(|_| ArenaError::Allocation)?;
        free.try_reserve_exact(capacity)
            .map_err(|_| ArenaError::Allocation)?;
        let allocated =
            slots.capacity() * size_of::<Slot<T>>() + free.capacity() * size_of::<u32>();
        if allocated > bytes {
            return Err(ArenaError::Capacity);
        }
        Ok(Self {
            id: region_id(&NEXT_REGION)?,
            limit,
            retired: 0,
            slots,
            free,
        })
    }

    pub fn capacity(&self) -> usize {
        self.limit as usize
    }

    pub fn len(&self) -> usize {
        self.slots.len() - self.free.len() - self.retired()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn remaining(&self) -> usize {
        self.free.len() + (self.capacity() - self.slots.len())
    }

    pub fn retired(&self) -> usize {
        self.retired as usize
    }

    pub fn backing_bytes(&self) -> usize {
        self.slots.capacity() * size_of::<Slot<T>>() + self.free.capacity() * size_of::<u32>()
    }

    fn index(&self, h: Handle) -> Result<usize, ArenaError> {
        if self.id != h.region {
            return Err(ArenaError::Foreign);
        }
        let i = h.index as usize;
        let slot = self.slots.get(i).ok_or(ArenaError::Stale)?;
        if slot.generation != h.generation || slot.item.is_none() {
            return Err(ArenaError::Stale);
        }
        Ok(i)
    }

    fn pair(&self, a: Handle, b: Handle) -> Result<[usize; 2], ArenaError> {
        let i = self.index(a)?;
        let j = self.index(b)?;
        if i == j {
            return Err(ArenaError::SameSlot);
        }
        Ok([i, j])
    }

    /// A key is a locator. The borrow of the arena grants read access.
    pub fn get(&self, h: Handle) -> Result<&T, ArenaError> {
        let i = self.index(h)?;
        self.slots[i].item.as_ref().ok_or(ArenaError::Stale)
    }

    pub fn get_mut(&mut self, h: Handle) -> Result<&mut T, ArenaError> {
        let i = self.index(h)?;
        self.slots[i].item.as_mut().ok_or(ArenaError::Stale)
    }

    /// Check both handles before borrowing the payloads in caller order.
    pub fn get_pair_mut(&mut self, a: Handle, b: Handle) -> Result<(&mut T, &mut T), ArenaError> {
        let ids = self.pair(a, b)?;
        let [x, y] = self
            .slots
            .get_disjoint_mut(ids)
            .expect("validated distinct indices");
        Ok((
            x.item.as_mut().expect("live left input"),
            y.item.as_mut().expect("live right input"),
        ))
    }

    #[inline]
    pub fn try_insert(&mut self, value: T) -> Result<Handle, (ArenaError, T)> {
        if self.free.is_empty() && self.slots.len() == self.capacity() {
            return Err((ArenaError::Full, value));
        }
        Ok(self.install(value))
    }

    fn install(&mut self, value: T) -> Handle {
        let (index, generation) = if let Some(index) = self.free.pop() {
            let slot = &mut self.slots[index as usize];
            debug_assert!(slot.item.is_none());
            slot.item = Some(value);
            (index, slot.generation)
        } else {
            let index = self.slots.len();
            assert!(index < self.capacity(), "reserved vacancy");
            self.slots.push(Slot {
                generation: 0,
                item: Some(value),
            });
            (index as u32, 0)
        };
        Handle {
            region: self.id,
            index,
            generation,
        }
    }

    // The generation of a live slot may itself equal MAX. On release at
    // MAX, the index never reappears on the free stack, even after a drain.
    fn release(&mut self, i: usize) -> T {
        let slot = &mut self.slots[i];
        let value = slot.item.take().expect("validated live slot");
        if let Some(next) = slot.generation.checked_add(1) {
            slot.generation = next;
            self.free.push(i as u32);
        } else {
            self.retired += 1;
        }
        value
    }

    pub fn remove(&mut self, h: Handle) -> Result<T, ArenaError> {
        let i = self.index(h)?;
        Ok(self.release(i))
    }

    pub fn remove_pair(&mut self, a: Handle, b: Handle) -> Result<(T, T), ArenaError> {
        let [i, j] = self.pair(a, b)?;
        Ok((self.release(i), self.release(j)))
    }

    /// Contract two distinct live inputs into one result, returning ownership
    /// of both consumed values. On error the original inputs remain live and
    /// the caller gets the unused result back. This handles storage only.
    /// The reducer must also preserve the graph boundary before publishing.
    pub fn replace_pair(
        &mut self,
        a: Handle,
        b: Handle,
        result: T,
    ) -> Result<(Handle, T, T), (ArenaError, T)> {
        let [i, j] = match self.pair(a, b) {
            Ok(ids) => ids,
            Err(e) => return Err((e, result)),
        };
        if a.generation == u32::MAX && b.generation == u32::MAX && self.remaining() == 0 {
            return Err((ArenaError::Full, result));
        }
        let left = self.release(i);
        let right = self.release(j);
        Ok((self.install(result), left, right))
    }
}

/// A ticket identifies one pending job even if its storage has been recycled.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Ticket(Handle);

struct Entry<T> {
    prev: u32,
    next: u32,
    job: T,
}

/// Fixed-capacity FIFO. Dispatch and cancellation unlink an item in O(1)
/// without tombstones, interior scans, or allocation. A pending pair of
/// handles must be revalidated against the node arena before reduction.
pub struct Pending<T> {
    entries: Arena<Entry<T>>,
    head: u32,
    tail: u32,
}

impl<T> Pending<T> {
    pub fn with_capacity(capacity: usize) -> Result<Self, ArenaError> {
        Self::with_byte_limit(capacity, usize::MAX)
    }

    pub fn with_byte_limit(capacity: usize, bytes: usize) -> Result<Self, ArenaError> {
        Ok(Self {
            entries: Arena::with_byte_limit(capacity, bytes)?,
            head: NONE,
            tail: NONE,
        })
    }

    pub fn capacity(&self) -> usize {
        self.entries.capacity()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.head == NONE
    }

    pub fn remaining(&self) -> usize {
        self.entries.remaining()
    }

    pub fn backing_bytes(&self) -> usize {
        self.entries.backing_bytes()
    }

    // Private links only point to occupied entries. Mutation is serialized
    // by &mut self and no external path can edit an entry's links.
    fn link(&mut self, i: u32) -> &mut Entry<T> {
        self.entries.slots[i as usize]
            .item
            .as_mut()
            .expect("live queue neighbor")
    }

    pub fn try_push(&mut self, job: T) -> Result<Ticket, (ArenaError, T)> {
        let e = Entry {
            prev: self.tail,
            next: NONE,
            job,
        };
        let h = self
            .entries
            .try_insert(e)
            .map_err(|(err, e)| (err, e.job))?;
        if self.tail == NONE {
            self.head = h.index;
        } else {
            self.link(self.tail).next = h.index;
        }
        self.tail = h.index;
        Ok(Ticket(h))
    }

    fn unlink(&mut self, i: usize) -> T {
        let Entry { prev, next, job } = self.entries.release(i);
        if prev == NONE {
            self.head = next;
        } else {
            self.link(prev).next = next;
        }
        if next == NONE {
            self.tail = prev;
        } else {
            self.link(next).prev = prev;
        }
        job
    }

    pub fn pop(&mut self) -> Option<T> {
        (self.head != NONE).then(|| self.unlink(self.head as usize))
    }

    pub fn cancel(&mut self, ticket: Ticket) -> Result<T, ArenaError> {
        let i = self.entries.index(ticket.0)?;
        Ok(self.unlink(i))
    }
}

#[cfg(test)]
mod tests;
