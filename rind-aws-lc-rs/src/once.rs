//! A heap value built at most once through a shared reference, as
//! `std::sync::OnceLock` holds one, for a crate without `std`.

use alloc::boxed::Box;
use core::marker::PhantomData;
use core::ptr;
use core::sync::atomic::{AtomicPtr, Ordering};

#[cfg(test)]
mod test;

/// A cell that starts empty and owns the first value stored in it.
///
/// Threads that race to fill it each build a value and never block. The first
/// to store its own wins, and the rest drop theirs, so a `T` that wipes itself
/// on drop leaves no losing copy behind.
pub(crate) struct OnceBox<T> {
    /// Null while empty, then a pointer from `Box::into_raw` that never
    /// changes again.
    value: AtomicPtr<T>,
    /// Owns the box, so `Send` needs `T: Send`.
    owned: PhantomData<Option<Box<T>>>,
}

// SAFETY: a shared cell hands out `&T` on every thread, which needs `T: Sync`,
// and takes a `T` built on one thread to drop it on another, which needs
// `T: Send`.
unsafe impl<T: Send + Sync> Sync for OnceBox<T> {}

impl<T> OnceBox<T> {
    pub(crate) const fn new() -> Self {
        Self {
            value: AtomicPtr::new(ptr::null_mut()),
            owned: PhantomData,
        }
    }

    /// The value, which `init` builds if the cell is empty. If `init` fails or
    /// panics, the cell stays as it was.
    pub(crate) fn get_or_try_init<E>(&self, init: impl FnOnce() -> Result<T, E>) -> Result<&T, E> {
        // `Acquire` pairs with the winner's `Release`, so its writes to the
        // value are visible here.
        let mut value = self.value.load(Ordering::Acquire);
        if value.is_null() {
            let built = Box::into_raw(Box::new(init()?));
            value = match self.value.compare_exchange(
                ptr::null_mut(),
                built,
                Ordering::Release,
                Ordering::Acquire,
            ) {
                Ok(_) => built,
                Err(winner) => {
                    // SAFETY: `built` came from `Box::into_raw` above, and the
                    // failed exchange shared it with nobody.
                    drop(unsafe { Box::from_raw(built) });
                    winner
                }
            };
        }
        // SAFETY: `value` is not null, so it is the box the cell owns. Nothing
        // replaces or mutably borrows it until the cell drops, which
        // cannot happen while the returned reference borrows it.
        Ok(unsafe { &*value })
    }
}

impl<T> Drop for OnceBox<T> {
    fn drop(&mut self) {
        let value = *self.value.get_mut();
        if !value.is_null() {
            // SAFETY: the cell owns this box, from `Box::into_raw`, and
            // `&mut self` means no borrow of it is left.
            drop(unsafe { Box::from_raw(value) });
        }
    }
}
