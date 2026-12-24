//! What rind's files take from `core`, over loom.

pub(crate) use loom::sync::atomic::{AtomicPtr, AtomicU32, Ordering};

/// `core`'s `UnsafeCell`, whose pointer tells loom of each access.
pub(crate) struct UnsafeCell<T>(loom::cell::UnsafeCell<T>);

impl<T> UnsafeCell<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(loom::cell::UnsafeCell::new(value))
    }

    pub(crate) fn get(&self) -> Pointer<'_, T> {
        Pointer(&self.0)
    }
}

/// The methods of `*mut T` that rind's files call.
pub(crate) struct Pointer<'a, T>(&'a loom::cell::UnsafeCell<T>);

impl<T> Pointer<'_, T> {
    /// # Safety
    ///
    /// As `*mut T`'s, with `'a` as the caller chooses it.
    pub(crate) unsafe fn as_ref<'a>(&self) -> Option<&'a T> {
        // SAFETY: the caller's.
        self.0.with(|value| unsafe { value.as_ref() })
    }

    /// # Safety
    ///
    /// As `*mut T`'s.
    pub(crate) unsafe fn replace(self, value: T) -> T {
        // SAFETY: the caller's.
        self.0.with_mut(|old| unsafe { old.replace(value) })
    }
}
