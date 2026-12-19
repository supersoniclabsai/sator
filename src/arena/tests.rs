use super::*;
use std::cell::Cell;
use std::collections::{HashSet, VecDeque};

#[test]
fn capacity_and_backpressure() {
    assert!(matches!(
        Arena::<u64>::with_capacity(usize::MAX),
        Err(ArenaError::Capacity)
    ));
    assert!(matches!(
        Pending::<u8>::with_byte_limit(4, 3),
        Err(ArenaError::Capacity)
    ));
    let mut zero = Arena::with_byte_limit(0, 0).unwrap();
    assert_eq!(zero.try_insert(17), Err((ArenaError::Full, 17)));
    let mut q = Pending::with_capacity(0).unwrap();
    assert!(q.is_empty());
    assert_eq!(q.pop(), None);
    assert_eq!(q.try_push(3), Err((ArenaError::Full, 3)));

    let mut a = Arena::with_byte_limit(1, 256).unwrap();
    let bytes = a.backing_bytes();
    assert!(bytes >= size_of::<Slot<u32>>() + size_of::<u32>());
    assert!(bytes <= 256);
    let k = a.try_insert(8u32).unwrap();
    assert_eq!(a.try_insert(7), Err((ArenaError::Full, 7)));
    assert_eq!(a.get(k), Ok(&8));
    assert_eq!(a.remove(k), Ok(8));
    for i in 1..10000 {
        let h = a.try_insert(i).unwrap();
        assert_ne!(h, k);
        assert_eq!(a.remove(k), Err(ArenaError::Stale));
        assert_eq!(a.remove(h), Ok(i));
    }
    assert_eq!(a.backing_bytes(), bytes);
}

#[test]
fn handles_reject_foreign_and_invalid_slots() {
    let stale = Arena::with_capacity(1).unwrap().try_insert(1).unwrap();
    let mut a = Arena::with_capacity(1).unwrap();
    let h = a.try_insert(1).unwrap();
    assert_eq!(a.get(stale), Err(ArenaError::Foreign));
    assert_eq!(
        a.remove(Handle {
            index: u32::MAX,
            ..h
        }),
        Err(ArenaError::Stale)
    );
    assert_eq!(a.get(h), Ok(&1));
}

#[test]
fn untouched_slots_are_only_logical_vacancies() {
    let mut a = Arena::with_capacity(8192).unwrap();
    let reserved = a.backing_bytes();
    assert_eq!((a.capacity(), a.len(), a.remaining()), (8192, 0, 8192));
    assert!(a.slots.is_empty() && a.free.is_empty());
    let first = a.try_insert(8).unwrap();
    let next = Handle { index: 1, ..first };
    assert_eq!(a.get(next), Err(ArenaError::Stale));
    assert_eq!(a.remove(next), Err(ArenaError::Stale));
    assert_eq!(a.replace_pair(first, next, 0), Err((ArenaError::Stale, 0)));
    assert_eq!(a.slots.len(), 1);
    let second = a.try_insert(9).unwrap();
    assert_eq!((second.index, second.generation), (1, 0));
    assert_eq!(a.remove_pair(first, second), Ok((8, 9)));
    assert_eq!(a.remaining(), 8192);
    let recycled = a.try_insert(10).unwrap();
    assert_eq!((recycled.index, recycled.generation), (1, 1));
    assert_eq!(a.slots.len(), 2);
    assert_eq!(a.try_insert(11).unwrap().index, 0);
    assert_eq!(a.try_insert(12).unwrap().index, 2);
    assert_eq!((a.slots.len(), a.free.len()), (3, 0));
    assert_eq!(a.backing_bytes(), reserved);

    let mut queue = Pending::with_capacity(8192).unwrap();
    assert!(queue.entries.slots.is_empty() && queue.entries.free.is_empty());
    for i in 0..100 {
        queue.try_push(i).unwrap();
        assert_eq!(queue.pop(), Some(i));
    }
    assert_eq!(queue.entries.slots.len(), 1);
    assert_eq!(queue.remaining(), 8192);
}

#[test]
fn allocation_order_matches_an_explicit_vacancy_stack() {
    let mut seed = 0x1379_2febu32;
    for cap in [1, 2, 7, 31] {
        let mut arena = Arena::with_capacity(cap).unwrap();
        let mut free = (0..cap).rev().collect::<Vec<_>>();
        let mut generations = vec![0u32; cap];
        let mut live = Vec::<(Handle, u32)>::new();
        for i in 0..4096 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            if !live.is_empty() && seed & 4 != 0 {
                let (h, expected) = live.swap_remove(seed as usize % live.len());
                assert_eq!(arena.remove(h), Ok(expected));
                assert_eq!(arena.get(h), Err(ArenaError::Stale));
                free.push(h.index as usize);
                generations[h.index as usize] += 1;
            } else if let Some(index) = free.pop() {
                let h = arena.try_insert(i).unwrap();
                assert_eq!(
                    (h.index as usize, h.generation),
                    (index, generations[index])
                );
                live.push((h, i));
            } else {
                assert_eq!(arena.try_insert(i), Err((ArenaError::Full, i)));
            }
            let vacancies = arena
                .free
                .iter()
                .rev()
                .map(|&x| x as usize)
                .chain(arena.slots.len()..cap);
            assert!(vacancies.eq(free.iter().rev().copied()));
            assert_eq!((arena.len(), arena.remaining()), (live.len(), free.len()));
        }
    }
}

#[test]
fn full_pair_ownership_and_exclusivity() {
    let mut a = Arena::with_capacity(2).unwrap();
    let l = a.try_insert(20).unwrap();
    let r = a.try_insert(8).unwrap();
    assert_eq!(a.get_pair_mut(l, l), Err(ArenaError::SameSlot));
    assert_eq!(a.remove_pair(r, r), Err(ArenaError::SameSlot));
    let (right, left) = a.get_pair_mut(r, l).unwrap();
    *right += 1;
    *left += 2;
    let (next, x, y) = a.replace_pair(l, r, 22 - 9).unwrap();
    assert_eq!((x, y), (22, 9));
    assert_eq!(a.get(next), Ok(&13));
    assert_eq!(a.replace_pair(next, l, 17), Err((ArenaError::Stale, 17)));
    assert_eq!(a.remove_pair(next, r), Err(ArenaError::Stale));
    assert_eq!(a.remove(next), Ok(13));
    assert!(a.is_empty());
}

// Simulate the end of a slot's lifetime after the first real insertion.
fn aged(a: &mut Arena<u32>, value: u32, generation: u32) -> Handle {
    let mut key = a.try_insert(value).unwrap();
    a.slots[key.index as usize].generation = generation;
    key.generation = generation;
    key
}

#[test]
fn final_generation_then_permanent_retirement() {
    let mut a = Arena::with_capacity(2).unwrap();
    let old = aged(&mut a, 40, u32::MAX - 1);
    let right = aged(&mut a, 50, u32::MAX);
    let (last, _, _) = a.replace_pair(right, old, 90).unwrap();
    assert_eq!(last.index, old.index);
    assert_eq!(last.generation, u32::MAX);
    assert_eq!(a.retired(), 1);
    assert_eq!(a.remove(last), Ok(90));
    assert_eq!(a.try_insert(1), Err((ArenaError::Full, 1)));
    assert_eq!((a.len(), a.remaining(), a.retired()), (0, 0, 2));
    assert_eq!(a.get(last), Err(ArenaError::Stale));

    let mut b = Arena::with_capacity(2).unwrap();
    let l = aged(&mut b, 1, u32::MAX);
    let r = aged(&mut b, 2, u32::MAX);
    assert_eq!(b.replace_pair(l, r, 3), Err((ArenaError::Full, 3)));
    assert_eq!(b.remove_pair(l, r), Ok((1, 2)));
    assert_eq!(b.retired(), 2);

    let mut c = Arena::with_capacity(3).unwrap();
    let l = aged(&mut c, 1, u32::MAX);
    let r = aged(&mut c, 2, u32::MAX);
    assert!(c.free.is_empty());
    assert_eq!((c.remaining(), c.slots.len()), (1, 2));
    let (new, x, y) = c.replace_pair(l, r, 3).unwrap();
    assert_eq!((new.index, new.generation, x, y), (2, 0, 1, 2));
    assert_eq!((c.len(), c.remaining(), c.retired()), (1, 0, 2));
    assert_eq!(c.get(l), Err(ArenaError::Stale));
    assert_eq!(c.get(r), Err(ArenaError::Stale));
    assert_eq!(c.get(new), Ok(&3));

    let mut d = Arena::with_capacity(4).unwrap();
    let l = aged(&mut d, 4, u32::MAX);
    let r = aged(&mut d, 5, u32::MAX);
    let spare = d.try_insert(6).unwrap();
    assert_eq!(d.remove(spare), Ok(6));
    let (new, _, _) = d.replace_pair(l, r, 7).unwrap();
    assert_eq!((new.index, new.generation), (spare.index, 1));
    assert_eq!(d.slots.len(), 3);
    assert_eq!(d.try_insert(8).unwrap().index, 3);
}

#[test]
fn identity_exhaustion_is_sticky() {
    let count = Counter::new(!0 - 1);
    assert!(region_id(&count).is_ok());
    assert_eq!(region_id(&count), Err(ArenaError::IdentityExhausted));
    assert_eq!(region_id(&count), Err(ArenaError::IdentityExhausted));
}

#[test]
fn parallel_creators_never_reissue_an_identity() {
    let ids: Vec<_> = (0..8)
        .map(|_| {
            std::thread::spawn(|| {
                (0..256)
                    .map(|_| Arena::<u32>::with_capacity(0).unwrap().id)
                    .collect::<Vec<_>>()
            })
        })
        .collect();
    let ids = ids
        .into_iter()
        .flat_map(|j| j.join().unwrap())
        .collect::<HashSet<_>>();
    assert_eq!(ids.len(), 8 * 256);
}

#[test]
fn cyclic_edges_are_non_owning_and_erasure_is_local() {
    #[derive(Debug)]
    struct Node<'a>(Option<Handle>, &'a Cell<usize>);
    impl Drop for Node<'_> {
        fn drop(&mut self) {
            self.1.set(self.1.get() + 1);
        }
    }
    let count = Cell::new(0);
    {
        let mut nodes = Arena::with_capacity(4).unwrap();
        let x = nodes.try_insert(Node(None, &count)).unwrap();
        let y = nodes.try_insert(Node(Some(x), &count)).unwrap();
        nodes.get_mut(x).unwrap().0 = Some(y);
        let leaf = nodes.try_insert(Node(None, &count)).unwrap();
        let moved = nodes.remove(leaf).unwrap();
        assert_eq!(count.get(), 0);
        drop(moved);
        assert_eq!(count.get(), 1);
    }
    assert_eq!(count.get(), 3);
}

#[test]
fn pending_pairs_revalidate_inputs_after_cancellation_and_reuse() {
    let mut a = Arena::with_capacity(3).unwrap();
    let left = a.try_insert(2).unwrap();
    let right = a.try_insert(3).unwrap();
    let mut q = Pending::with_capacity(2).unwrap();
    let t = q.try_push((left, right)).unwrap();
    let other = Pending::with_capacity(1)
        .unwrap()
        .try_push((left, right))
        .unwrap();
    assert_eq!(q.cancel(other), Err(ArenaError::Foreign));
    assert_eq!(q.cancel(t), Ok((left, right)));
    let t2 = q.try_push((left, right)).unwrap();
    assert_eq!(q.cancel(t), Err(ArenaError::Stale));
    assert_eq!(a.remove(right), Ok(3));
    let new = a.try_insert(7).unwrap();
    let (l, r) = q.pop().unwrap();
    assert_eq!(a.replace_pair(l, r, 6), Err((ArenaError::Stale, 6)));
    assert_eq!(a.remove_pair(l, new), Ok((2, 7)));
    assert_eq!(q.cancel(t2), Err(ArenaError::Stale));
}

#[test]
fn queue_tracks_a_reference_after_each_edit() {
    for capacity in [1, 2, 3, 17, 65] {
        let mut q = Pending::with_capacity(capacity).unwrap();
        let bytes = q.backing_bytes();
        let mut model = VecDeque::new();
        let mut seed = 0xe3c2_7899u32;
        for iteration in 0..5000 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            match seed % 5 {
                0 => {
                    let expected = model.pop_front();
                    assert_eq!(q.pop(), expected.map(|(_, v)| v));
                    if let Some((ticket, _)) = expected {
                        assert_eq!(q.cancel(ticket), Err(ArenaError::Stale));
                    }
                }
                1 if !model.is_empty() => {
                    let pos = (seed >> 12) as usize % model.len();
                    let (ticket, v) = model.remove(pos).unwrap();
                    assert_eq!(q.cancel(ticket), Ok(v));
                    assert_eq!(q.cancel(ticket), Err(ArenaError::Stale));
                }
                _ => {
                    let res = q.try_push(iteration);
                    if model.len() == capacity {
                        assert_eq!(res, Err((ArenaError::Full, iteration)));
                    } else {
                        model.push_back((res.unwrap(), iteration));
                    }
                }
            }
            assert_eq!(q.len(), model.len());
            assert_eq!(q.is_empty(), model.is_empty());
            assert_eq!(q.capacity(), q.len() + q.remaining());
            assert_eq!(q.backing_bytes(), bytes);
            let mut cur = q.head;
            let mut prev = NONE;
            for (ticket, v) in &model {
                assert_eq!(cur, ticket.0.index);
                let cell = q.entries.get(ticket.0).unwrap();
                assert_eq!((cell.prev, cell.job), (prev, *v));
                prev = cur;
                cur = cell.next;
            }
            assert_eq!((prev, cur), (q.tail, NONE));
        }
    }
}
