//! A private cache of empty vectors. See proof/NetReuse.lean.
use super::runtime::{Result, MAX_ARITY};

const PER_SIZE: usize = 32;
// Zero is unused. Gates have up to MAX_ARITY inputs and one output.
const CLASSES: usize = MAX_ARITY + 2;

pub(super) struct Bins<T>([Vec<Vec<T>>; CLASSES]);

impl<T> Bins<T> {
    pub(super) fn new() -> Self {
        Self(std::array::from_fn(|_| Vec::new()))
    }

    pub(super) fn take(&mut self, count: usize) -> Result<Vec<T>> {
        let bin = self.0.get_mut(count).ok_or("invalid net storage size")?;
        if let Some(empty) = bin.pop() {
            debug_assert!(empty.is_empty() && empty.capacity() == count);
            return Ok(empty);
        }
        let mut v = Vec::new();
        v.try_reserve_exact(count)
            .map_err(|_| "unable to reserve net storage")?;
        Ok(v)
    }

    pub(super) fn give(&mut self, mut v: Vec<T>) {
        let cap = v.capacity();
        if cap == 0 || cap >= CLASSES {
            return;
        }
        let bin = &mut self.0[cap];
        if bin.len() < PER_SIZE && bin.try_reserve(1).is_ok() {
            v.clear();
            bin.push(v);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn only_cleared_vectors_of_the_requested_capacity_are_reused() {
        let payload = Arc::new(7);
        let mut bins = Bins::new();
        let mut v = bins.take(3).unwrap();
        v.push(Arc::clone(&payload));
        let ptr = v.as_ptr();
        let size = v.capacity();
        bins.give(v);
        assert_eq!(Arc::strong_count(&payload), 1);
        let other = bins.take(1).unwrap();
        assert_ne!(other.as_ptr(), ptr);
        let v = bins.take(size).unwrap();
        assert_eq!(v.as_ptr(), ptr);
        assert!(v.is_empty());
        assert!(bins.take(CLASSES).is_err());
    }

    #[test]
    fn idle_payload_is_bounded_even_after_a_large_fanout() {
        let mut bins = Bins::<u32>::new();
        for n in 1..CLASSES {
            for _ in 0..100 {
                bins.give(vec![1; n]);
            }
        }
        bins.give(vec![2; CLASSES]);
        bins.give(Vec::new());
        assert!(bins.0[0].is_empty());
        assert!(bins.0.iter().all(|group| group.len() <= PER_SIZE));
        assert!(bins.0.iter().flatten().map(Vec::capacity).sum::<usize>() <= 4896);
    }
}
