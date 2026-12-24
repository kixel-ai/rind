// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! A public value its owner builds once and keeps.
//!
//! Aeneas translates [`ReuseCache`]'s logic, and the proofs are about that
//! translation. It cannot translate an atomic or an `UnsafeCell`, so only the
//! six steps in the first `impl` block touch them. The proofs assume no more of
//! those than `proofs/Rind/ReuseCache/TypesExternal.lean` states: a value a use
//! finds is one a use published. `admin/loom` checks that of this file under
//! the interleavings of a few threads.

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};
#[cfg(not(rind_loom))]
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicU32, Ordering},
};

#[cfg(rind_loom)]
use super::sync::{AtomicU32, Ordering, UnsafeCell};

// Each use only raises the state. Zero is a fresh cache, so a wiped one is too.
// A word rather than a byte: where the CPU has no byte atomics, such as
// riscv64 and s390x, a byte's read-modify-write reads the bytes around it, which
// memcheck flags when they are uninitialised padding (UPSTREAM.md, "Memcheck
// flags a byte atomic's neighbours on riscv64 and s390x").
const UNUSED: u32 = 0;
const USED_ONCE: u32 = 1;
const BUILDING: u32 = 2;
const READY: u32 = 3;

/// A public value its owner builds once and keeps: on the first use that
/// needs it, or on the second use, so an owner used once never pays for it.
///
/// No use waits: one built on another thread is not there yet. A value every
/// use must borrow is kept in `WaitOnce` instead, which waits.
pub(crate) struct ReuseCache<T> {
    state: AtomicU32,
    value: UnsafeCell<T>,
}

// SAFETY: `value` is written once, by the one thread that moves `state` up
// to `BUILDING`, and read only once `state` is `READY`, which that thread
// stores with release ordering after writing it.
unsafe impl<T: Send + Sync> Sync for ReuseCache<T> {}

// A panicking `build` leaves `state` at `BUILDING`, so `value` is never read.
impl<T: RefUnwindSafe + UnwindSafe> RefUnwindSafe for ReuseCache<T> {}

/// The steps that touch the atomic or the cell, opaque to the proofs.
impl<T> ReuseCache<T> {
    /// A cache keeping nothing yet. No use reads `placeholder`.
    #[inline(always)]
    fn empty(placeholder: T) -> Self {
        Self {
            state: AtomicU32::new(UNUSED),
            value: UnsafeCell::new(placeholder),
        }
    }

    /// A cache keeping `value`.
    #[inline(always)]
    fn full(value: T) -> Self {
        Self {
            state: AtomicU32::new(READY),
            value: UnsafeCell::new(value),
        }
    }

    /// The kept value, if this use finds one.
    #[inline(always)]
    fn get(&self) -> Option<&T> {
        match self.state.load(Ordering::Acquire) {
            // SAFETY: nothing writes `value` once `state` is `READY`.
            READY => unsafe { self.value.get().as_ref() },
            _ => None,
        }
    }

    /// Whether no use came before this one, which it counts.
    #[inline(always)]
    fn first_use(&self) -> bool {
        self.state.load(Ordering::Relaxed) == UNUSED && self.raise(UNUSED, USED_ONCE)
    }

    /// Whether this use is the one to [`publish`](Self::publish), which at
    /// most one use ever is. If it never does, no use keeps a value.
    #[inline(always)]
    fn claim(&self) -> bool {
        let state = self.state.load(Ordering::Relaxed);
        state < BUILDING && self.raise(state, BUILDING)
    }

    /// Whether this use moved the state from `from` up to `to`.
    #[inline(always)]
    fn raise(&self, from: u32, to: u32) -> bool {
        self.state
            .compare_exchange(from, to, Ordering::Relaxed, Ordering::Relaxed)
            .is_ok()
    }

    /// Keeps `value` for later uses.
    ///
    /// # Safety
    ///
    /// [`claim`](Self::claim) returned true to this use, which has not
    /// published yet.
    #[inline(always)]
    unsafe fn publish(&self, value: T) -> Option<&T> {
        // SAFETY: the one use `claim` chose is the only writer, and no reader
        // reads before `READY`.
        drop(unsafe { self.value.get().replace(value) });
        self.state.store(READY, Ordering::Release);
        // SAFETY: nothing writes `value` once `state` is `READY`.
        unsafe { self.value.get().as_ref() }
    }
}

impl<T: Default> ReuseCache<T> {
    pub(crate) fn new() -> Self {
        Self::empty(T::default())
    }

    /// The value, building it with `build` on the second call; `None` on the
    /// first, and while another thread builds it.
    pub(crate) fn get_or_build(&self, build: impl FnOnce() -> T) -> Option<&T> {
        if let Some(value) = self.get() {
            return Some(value);
        }
        if self.first_use() || !self.claim() {
            return None;
        }
        let value = build();
        // SAFETY: `claim` chose this use, which publishes only here.
        unsafe { self.publish(value) }
    }
}

impl<T: Copy + Default> ReuseCache<T> {
    /// The value, built with `build` if no use has kept it yet; one racing
    /// another thread's build builds its own copy.
    pub(crate) fn get_or_build_now(&self, build: impl FnOnce() -> T) -> T {
        if let Some(value) = self.get() {
            return *value;
        }
        let value = build();
        if self.claim() {
            // SAFETY: `claim` chose this use, which publishes only here.
            unsafe { self.publish(value) };
        }
        value
    }
}

impl<T: Copy + Default> Clone for ReuseCache<T> {
    fn clone(&self) -> Self {
        match self.get() {
            Some(value) => Self::full(*value),
            None => Self::new(),
        }
    }
}

impl<T: Copy + Default + fmt::Debug> fmt::Debug for ReuseCache<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("ReuseCache").field(&self.get()).finish()
    }
}

#[cfg(all(test, not(rind_loom)))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn builds_on_second_use() {
        let cache = ReuseCache::<u64>::new();
        assert_eq!(cache.get_or_build(|| unreachable!()), None);
        assert_eq!(cache.clone().get_or_build(|| unreachable!()), None);
        assert_eq!(cache.get_or_build(|| 7), Some(&7));
        assert_eq!(cache.get_or_build(|| unreachable!()), Some(&7));
        assert_eq!(cache.clone().get_or_build(|| unreachable!()), Some(&7));
    }

    #[test]
    fn builds_now_on_first_use() {
        let cache = ReuseCache::<u64>::new();
        assert_eq!(cache.get_or_build_now(|| 7), 7);
        assert_eq!(cache.get_or_build_now(|| unreachable!()), 7);
        assert_eq!(cache.get_or_build(|| unreachable!()), Some(&7));

        let cache = ReuseCache::<u64>::new();
        assert_eq!(cache.get_or_build(|| unreachable!()), None);
        assert_eq!(cache.get_or_build_now(|| 7), 7);
        assert_eq!(cache.clone().get_or_build_now(|| unreachable!()), 7);
        assert_eq!(format!("{cache:?}"), "ReuseCache(Some(7))");
    }

    /// A build that panicked holds `BUILDING`, as one on another thread
    /// would: the value is built and returned, but no use keeps it.
    #[test]
    // Catches the panic, which a `panic = "abort"` target such as wasm cannot.
    #[cfg(panic = "unwind")]
    fn never_keeps_beside_a_build() {
        let cache = ReuseCache::<u64>::new();
        assert_eq!(cache.get_or_build(|| unreachable!()), None);
        let build = core::panic::AssertUnwindSafe(|| cache.get_or_build(|| panic!("build")));
        assert!(std::panic::catch_unwind(build).is_err());
        assert_eq!(cache.get_or_build_now(|| 7), 7);
        assert_eq!(cache.get_or_build(|| unreachable!()), None);
        assert_eq!(format!("{cache:?}"), "ReuseCache(None)");
    }

    /// Threads racing to build and read one cache each see the whole value,
    /// and Miri finds no data race between the build and a read.
    #[test]
    // wasm32-wasip2 cannot spawn threads.
    #[cfg(not(target_family = "wasm"))]
    fn shared_across_threads() {
        let cache = ReuseCache::<[u64; 4]>::new();
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    for _ in 0..3 {
                        if let Some(value) = cache.get_or_build(|| [7; 4]) {
                            assert_eq!(*value, [7; 4]);
                        }
                        assert_eq!(cache.get_or_build_now(|| [7; 4]), [7; 4]);
                    }
                });
            }
        });
        assert_eq!(cache.get_or_build(|| unreachable!()), Some(&[7; 4]));
    }
}
