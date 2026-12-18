// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::marker::PhantomData;

use super::{enter_cpu_state, leave_cpu_state};

// This crate's unit tests call internals with no public function above them,
// so they don't count `Entry`s, but do count secret ones. rind's unit tests
// do too, but Cargo builds one rind-low, with `__test`, for them and the
// integration tests alike, so only rind's `cfg(test)` can exempt them: they
// see this module through rind's `test::low`, whose `Entry` skips the check.
#[cfg(all(debug_assertions, not(test), rind_std))]
std::thread_local! {
    // This thread's live `Entry`s, for `Entry::assert_held`. A target
    // without an OS has no threads to count per.
    static HELD: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

#[cfg(all(any(test, feature = "__test"), debug_assertions))]
std::thread_local! {
    // Count secret entries independently of the integration-test entry check.
    static SECRET_HELD: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// One of these should be made at library entry points: every `pub` function.
///
/// Trivial conversions, accessors (ie, functions which do no actual computation)
/// need not.
///
/// It can't leave the thread that made it:
///
/// ```compile_fail,E0277
/// let entry = rind_low::low::Entry::new_secret();
/// std::thread::spawn(move || drop(entry));
/// ```
pub struct Entry {
    secret: bool,
    cpu_state: u32,
    // Neither `Send` nor `Sync`: the counts and CPU state it restores on drop
    // are its thread's, as for `rind::cpu::Dit`.
    _thread: PhantomData<*const ()>,
    // On x86 the portable backend's arithmetic may compile to any of the
    // multiplies Intel's MXCSR mitigation covers, anywhere, so every call,
    // public or secret, holds it. The x86_64 backend holds it only around
    // the algorithms that run them.
    #[cfg(all(
        rind_backend = "portable",
        any(target_arch = "x86", target_arch = "x86_64")
    ))]
    _mcdt: super::Mcdt,
}

impl Entry {
    /// Must be called at top-level crate entry points for public functions.
    ///
    /// Public functions have no secret data in their arguments or return values.
    #[must_use]
    pub fn new_public() -> Self {
        #[cfg(all(debug_assertions, not(test), rind_std))]
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "one count per live Entry, which the stack bounds far below usize::MAX"
        )]
        HELD.set(HELD.get() + 1);

        Self {
            secret: false,
            cpu_state: 0,
            _thread: PhantomData,
            #[cfg(all(
                rind_backend = "portable",
                any(target_arch = "x86", target_arch = "x86_64")
            ))]
            _mcdt: super::Mcdt::enter(),
        }
    }

    /// Must be called at top-level crate entry points for secret functions.
    ///
    /// Secret functions have secret data in their arguments or return values
    /// (directly, or transitively).
    #[must_use]
    #[inline(always)]
    pub fn new_secret() -> Self {
        let cpu_state = enter_cpu_state();
        // The lint runs only in a build that does not test this crate, such
        // as the one rind's tests link.
        #[cfg(all(any(test, feature = "__test"), debug_assertions))]
        #[cfg_attr(
            not(test),
            expect(
                clippy::arithmetic_side_effects,
                reason = "one count per live secret Entry, which the stack bounds far below usize::MAX"
            )
        )]
        SECRET_HELD.set(SECRET_HELD.get() + 1);
        #[cfg(all(debug_assertions, not(test), rind_std))]
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "one count per live Entry, which the stack bounds far below usize::MAX"
        )]
        HELD.set(HELD.get() + 1);

        Self {
            secret: true,
            cpu_state,
            _thread: PhantomData,
            #[cfg(all(
                rind_backend = "portable",
                any(target_arch = "x86", target_arch = "x86_64")
            ))]
            _mcdt: super::Mcdt::enter(),
        }
    }

    /// Panics in a debug build with an OS unless this thread holds an `Entry`.
    ///
    /// Primitives that make no `Entry` of their own call this, so a test
    /// reaching one through a public function that skipped its `Entry` fails.
    pub fn assert_held() {
        #[cfg(all(debug_assertions, not(test), rind_std))]
        assert!(HELD.get() > 0, "computing outside an `Entry`");
    }

    /// In debug test builds, checks that a secret entry spans the copy.
    #[inline]
    #[track_caller]
    pub fn assert_secret_held() {
        #[cfg(all(any(test, feature = "__test"), debug_assertions))]
        assert!(SECRET_HELD.get() > 0, "copying outside a secret entry");
    }
}

impl Drop for Entry {
    #[inline(always)]
    fn drop(&mut self) {
        #[cfg(all(debug_assertions, not(test), rind_std))]
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "this Entry's constructor counted it, so the count is at least one"
        )]
        HELD.set(HELD.get() - 1);
        if self.secret {
            #[cfg(all(any(test, feature = "__test"), debug_assertions))]
            #[cfg_attr(
                not(test),
                expect(
                    clippy::arithmetic_side_effects,
                    reason = "this secret Entry's constructor counted it, so the count is at least one"
                )
            )]
            SECRET_HELD.set(SECRET_HELD.get() - 1);
            leave_cpu_state(self.cpu_state);
        }
    }
}

// The test catches a panic, which a `panic = "abort"` target such as wasm cannot.
#[cfg(all(test, debug_assertions, panic = "unwind"))]
mod tests {
    use super::Entry;

    #[test]
    fn public_entry_does_not_cover_secret_copies() {
        let _public = Entry::new_public();
        {
            let _outer = Entry::new_secret();
            {
                let _inner = Entry::new_secret();
                Entry::assert_secret_held();
            }
            Entry::assert_secret_held();
        }
        assert!(std::panic::catch_unwind(Entry::assert_secret_held).is_err());
    }
}
