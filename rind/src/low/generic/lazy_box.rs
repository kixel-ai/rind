// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! A value on the heap that its owner makes once, on the first use that needs
//! it, and every later use borrows.
//!
//! Aeneas translates neither an atomic nor a raw pointer, so [`LazyBox`] holds
//! nothing else, and the proofs take its five methods as opaque. They assume
//! no more of them than `proofs/Rind/LazyBox.lean` states: a value a use
//! borrows is one a use published. `admin/loom` checks that of this file under
//! the interleavings of a few threads.

use alloc::boxed::Box;
use core::marker::PhantomData;
use core::ptr;
#[cfg(not(rind_loom))]
use core::sync::atomic::{AtomicPtr, Ordering};

#[cfg(rind_loom)]
use super::sync::{AtomicPtr, Ordering};

/// A box its owner fills at most once, through a shared reference.
///
/// No use waits: two that race each make a value, and the one that loses drops
/// its own and borrows the winner's. A value holding secrets wipes itself on
/// drop.
///
/// All-zero bytes are the empty box, so a whole-value wipe of its owner leaves
/// one. A wipe that skips the drop must call [`Self::clear`] first, or it
/// leaks the value.
pub(crate) struct LazyBox<T> {
    value: AtomicPtr<T>,
    // Leaves `Send` and `Sync` to the impls below: an `AtomicPtr` has both for
    // any `T`.
    _owns: PhantomData<*mut T>,
}

// SAFETY: this owns its `T` as a `Box` does.
unsafe impl<T: Send> Send for LazyBox<T> {}
// SAFETY: a shared reference lends out `&T`, and takes a `T` that whichever
// thread owns this drops.
unsafe impl<T: Send + Sync> Sync for LazyBox<T> {}

impl<T> LazyBox<T> {
    /// A box holding nothing yet.
    pub(crate) fn empty() -> Self {
        Self {
            value: AtomicPtr::new(ptr::null_mut()),
            _owns: PhantomData,
        }
    }

    /// A box holding `value`.
    pub(crate) fn full(value: T) -> Self {
        Self {
            value: AtomicPtr::new(Box::into_raw(Box::new(value))),
            _owns: PhantomData,
        }
    }

    /// The value, if a use has published one.
    #[inline(always)]
    pub(crate) fn get(&self) -> Option<&T> {
        // SAFETY: a non-null pointer is a leaked `Box` this owns, freed only
        // by `clear`, which takes `&mut self`.
        unsafe { self.value.load(Ordering::Acquire).as_ref() }
    }

    /// Keeps `value` for this and later uses, unless another use published
    /// one first: then drops `value` and returns that one.
    #[inline(always)]
    pub(crate) fn publish(&self, value: T) -> &T {
        let new = Box::into_raw(Box::new(value));
        match self
            .value
            .compare_exchange(ptr::null_mut(), new, Ordering::AcqRel, Ordering::Acquire)
        {
            // SAFETY: `new` is now this box's, as in `get`.
            Ok(_) => unsafe { &*new },
            Err(won) => {
                // SAFETY: `new` came from `Box::into_raw` and was never
                // shared.
                drop(unsafe { Box::from_raw(new) });
                // SAFETY: `won` is not null, so it is this box's, as in `get`.
                unsafe { &*won }
            }
        }
    }

    /// Drops the value, if any, leaving the box empty.
    pub(crate) fn clear(&mut self) {
        // `&mut self` means no other thread is here, so nothing is ordered,
        // and no reference to the value is live.
        let value = self.value.load(Ordering::Relaxed);
        if !value.is_null() {
            self.value.store(ptr::null_mut(), Ordering::Relaxed);
            // SAFETY: a non-null pointer is a leaked `Box` this owns, which
            // it has just forgotten.
            drop(unsafe { Box::from_raw(value) });
        }
    }
}

impl<T> Drop for LazyBox<T> {
    fn drop(&mut self) {
        self.clear();
    }
}

#[cfg(all(test, not(rind_loom)))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn keeps_the_first_value() {
        let mut lazy = LazyBox::empty();
        assert_eq!(lazy.get(), None);
        assert_eq!(*lazy.publish(7), 7);
        assert_eq!(*lazy.publish(8), 7);
        assert_eq!(lazy.get(), Some(&7));
        lazy.clear();
        assert_eq!(lazy.get(), None);
        assert_eq!(LazyBox::full(9).get(), Some(&9));
    }

    /// Threads racing to publish all borrow one value, and Miri finds no data
    /// race, leak, or use after free.
    #[test]
    // wasm32-wasip2 cannot spawn threads.
    #[cfg(not(target_family = "wasm"))]
    fn shared_across_threads() {
        let lazy = LazyBox::<[u64; 4]>::empty();
        std::thread::scope(|s| {
            for id in 0..4 {
                let lazy = &lazy;
                s.spawn(move || {
                    let value = *lazy.publish([id; 4]);
                    assert_eq!(value, [value[0]; 4]);
                    assert_eq!(lazy.get(), Some(&value));
                });
            }
        });
    }
}
