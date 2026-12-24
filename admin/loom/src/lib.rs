//! Checks `low::ReuseCache` and `LazyBox`, compiled from rind's own files, with
//! [loom]: each test runs once for every order its threads' steps can take and
//! every value the C11 memory model lets a load return, and fails on a data race.
//!
//! The proofs take from here what they assume of the cache's six opaque steps
//! (`proofs/Rind/ReuseCache/TypesExternal.lean`) and the box's five
//! (`proofs/Rind/LazyBox.lean`): a value a use finds is one a use published.
//!
//! [loom]: https://docs.rs/loom

#![cfg(test)]

extern crate alloc;

#[path = "../../../rind/src/low/generic/lazy_box.rs"]
mod lazy_box;
#[path = "../../../rind/src/low/generic/reuse_cache.rs"]
mod reuse_cache;
mod sync;

use std::sync::atomic::{AtomicU32, Ordering};

use lazy_box::LazyBox;
use loom::sync::Arc;
use loom::thread;
use reuse_cache::ReuseCache;

/// A cache, and which values its uses have built. Builds are numbered from 1,
/// so that 0 is the placeholder, which no use may see.
#[derive(Clone)]
struct Shared {
    cache: Arc<ReuseCache<u32>>,
    // Not loom's atomic: it watches the run rather than taking part in it.
    built: std::sync::Arc<AtomicU32>,
}

impl Shared {
    fn new() -> Self {
        Self {
            cache: Arc::new(ReuseCache::new()),
            built: std::sync::Arc::default(),
        }
    }

    fn build(&self, id: u32) -> u32 {
        self.built.fetch_or(1 << id, Ordering::Relaxed);
        id
    }

    /// `value`, having checked that a use built it.
    fn check(&self, value: u32) -> u32 {
        assert_ne!(value, 0, "read the placeholder");
        assert_ne!(
            self.built.load(Ordering::Relaxed) & (1 << value),
            0,
            "read {value}, which no use built"
        );
        value
    }

    fn get_or_build(&self, id: u32) -> Option<u32> {
        self.cache
            .get_or_build(|| self.build(id))
            .map(|value| self.check(*value))
    }

    fn get_or_build_now(&self, id: u32) -> u32 {
        self.check(self.cache.get_or_build_now(|| self.build(id)))
    }

    /// What a clone made now keeps, if anything: its second use builds 31.
    fn cloned(&self) -> Option<u32> {
        let clone = self.cache.as_ref().clone();
        clone
            .get_or_build(|| unreachable!("the first use builds nothing"))
            .map(|value| self.check(*value))
    }
}

/// Every value some use found kept must be the same one.
fn one_value(kept: impl IntoIterator<Item = Option<u32>>) {
    let mut kept = kept.into_iter().flatten();
    if let Some(first) = kept.next() {
        assert!(kept.all(|value| value == first), "two values were kept");
    }
}

/// Runs `threads` at once, each on `shared`, and returns what each returned.
fn race<R: 'static>(shared: &Shared, threads: [fn(&Shared) -> R; 2]) -> [R; 2] {
    threads
        .map(|run| {
            let shared = shared.clone();
            thread::spawn(move || run(&shared))
        })
        .map(|thread| thread.join().unwrap())
}

/// Of two first uses at once, one finds nothing and the other builds.
#[test]
fn reuse_races_first_use() {
    loom::model(|| {
        let shared = Shared::new();
        let [a, b] = race(&shared, [|s| s.get_or_build(1), |s| s.get_or_build(2)]);
        assert!(a.is_some() != b.is_some());
        let last = shared.get_or_build(3);
        assert!(last.is_some());
        one_value([a, b, last]);
    });
}

/// Two second uses at once: at least one builds, and only one keeps its value.
#[test]
fn reuse_races_reuse() {
    loom::model(|| {
        let shared = Shared::new();
        assert_eq!(shared.get_or_build(1), None);
        let [a, b] = race(&shared, [|s| s.get_or_build(2), |s| s.get_or_build(3)]);
        assert!(a.is_some() || b.is_some());
        let last = shared.get_or_build(4);
        assert!(last.is_some());
        one_value([a, b, last]);
    });
}

/// Two uses that need the value now each get one, and only one is kept.
#[test]
fn now_races_now() {
    loom::model(|| {
        let shared = Shared::new();
        let [a, b] = race(
            &shared,
            [|s| s.get_or_build_now(1), |s| s.get_or_build_now(2)],
        );
        let last = shared.get_or_build_now(3);
        assert!(last == a || last == b);
        one_value([shared.get_or_build(4), Some(last)]);
    });
}

/// A use that needs the value now, against two that want it on reuse.
#[test]
fn now_races_reuse() {
    loom::model(|| {
        let shared = Shared::new();
        let [_, [first, second]] = race(
            &shared,
            [
                |s| [Some(s.get_or_build_now(1)), None],
                |s| [s.get_or_build(2), s.get_or_build(3)],
            ],
        );
        one_value([first, second, shared.get_or_build(4)]);
    });
}

/// A clone taken while a use builds keeps that value or none.
#[test]
fn clone_races_build() {
    loom::model(|| {
        let shared = Shared::new();
        let [built, cloned] = race(&shared, [|s| Some(s.get_or_build_now(1)), |s| s.cloned()]);
        one_value([built, cloned, shared.get_or_build(2)]);
    });
}

/// Three threads at once, over every schedule that preempts one twice.
#[test]
fn three_threads() {
    let mut model = loom::model::Builder::new();
    model.preemption_bound = Some(2);
    model.check(|| {
        let shared = Shared::new();
        let threads = [1, 2].map(|id| {
            let shared = shared.clone();
            thread::spawn(move || shared.get_or_build(id))
        });
        shared.get_or_build_now(3);
        let [a, b] = threads.map(|thread| thread.join().unwrap());
        one_value([a, b, shared.get_or_build(4)]);
    });
}

/// A value whose reads loom checks against its write, and whose leak it reports.
#[derive(Clone)]
struct Tracked(Arc<loom::cell::UnsafeCell<u32>>);

impl Tracked {
    fn new(id: u32) -> Self {
        let value = Arc::new(loom::cell::UnsafeCell::new(0));
        // SAFETY: nothing else holds `value` yet.
        value.with_mut(|value| unsafe { *value = id });
        Self(value)
    }

    fn id(&self) -> u32 {
        // SAFETY: only `new` writes it, which loom checks.
        self.0.with(|value| unsafe { *value })
    }
}

// SAFETY: `new` writes the value before any other thread has it.
unsafe impl Send for Tracked {}
// SAFETY: as above.
unsafe impl Sync for Tracked {}

/// The use `LazyVgKey::get` makes of a box: borrow the value, or make `id`.
fn get_or_publish(lazy: &LazyBox<Tracked>, id: u32) -> u32 {
    match lazy.get() {
        Some(value) => value.id(),
        None => lazy.publish(Tracked::new(id)).id(),
    }
}

/// Racing uses of a box all borrow one use's whole value, which a clone made
/// meanwhile holds or lacks, and every value made is dropped once.
#[test]
fn lazy_box_races() {
    loom::model(|| {
        let lazy = Arc::new(LazyBox::empty());
        let threads = [1, 2].map(|id| {
            let lazy = lazy.clone();
            thread::spawn(move || get_or_publish(&lazy, id))
        });
        let cloned = lazy.get().cloned().map(LazyBox::full);
        let [a, b] = threads.map(|thread| thread.join().unwrap());
        assert!(a == b && (a == 1 || a == 2));
        assert_eq!(get_or_publish(&lazy, 3), a);
        if let Some(clone) = cloned {
            assert_eq!(get_or_publish(&clone, 4), a);
        }
    });
}

/// A cleared box is empty, and takes a new value.
#[test]
fn lazy_box_clears() {
    loom::model(|| {
        let mut lazy = LazyBox::empty();
        assert_eq!(get_or_publish(&lazy, 1), 1);
        lazy.clear();
        assert!(lazy.get().is_none());
        assert_eq!(get_or_publish(&lazy, 2), 2);
    });
}
