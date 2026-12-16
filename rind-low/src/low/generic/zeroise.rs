// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use alloc::boxed::Box;
use core::mem::{MaybeUninit, size_of, size_of_val};

use crate::low::zero_bytes;

/// Writes zeroes over the whole of the `v` slice.
#[inline]
pub fn zeroise<T: Zeroable>(v: &mut [T]) {
    let () = T::ZERO_VALID;
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

/// Writes zeroes over the whole of the `v` value.
#[inline]
pub fn zeroise_value<T: Zeroable>(v: &mut T) {
    let () = T::ZERO_VALID;
    // SAFETY: as above, for the `size_of::<T>()` bytes of `v`.
    unsafe { zero_bytes((v as *mut T).cast(), size_of::<T>()) };
}

/// Writes zeroes over the whole of `v` as it dies, for a type whose
/// all-bits-zero is valid but not [`Zeroable`]: one that only a CPU feature
/// check builds, or whose zero the assembly cannot take.
///
/// # Safety
///
/// All-bits-zero must be a valid `T` that its fields' drops accept, and
/// nothing may use `v` after but those drops and freeing it.
#[cfg(not(rind_backend = "portable"))]
#[inline]
pub(crate) unsafe fn zeroise_dying<T>(v: &mut T) {
    // SAFETY: `v` is `size_of::<T>()` writable bytes, and the caller makes
    // all-zero bytes a valid `T` that nothing uses but its drop.
    unsafe { zero_bytes((v as *mut T).cast(), size_of::<T>()) };
}

/// A type whose all-bits-zero value is valid and safe to use, so `zeroise`
/// may write it over a live value.
///
/// Safe to use means safe on any CPU: a wipe can turn one enum variant into
/// another, so no zero value may stand for a CPU feature check, and an enum
/// that dispatches on the CPU keeps its feature-free variant at tag zero.
///
/// rind implements it for its own key types, so it is public, and `unsafe`
/// so that no safe code outside this crate can claim it falsely. Implement it
/// with [`zeroable!`](crate::zeroable), which checks the claim structurally.
/// This module implements it by hand only for the leaves: integers, arrays
/// and vectors of them, and the `Option` wrappers below.
///
/// # Safety
///
/// Once [`Self::ZERO_VALID`] has evaluated, all-bits-zero must be a valid
/// value of the type, which every safe use accepts on every CPU the backend
/// runs on. An implementation may leave that to `ZERO_VALID`, failing the
/// build when it does not hold, as [`zeroable!`](crate::zeroable) does, so
/// `T: Zeroable` alone guarantees nothing: unsafe code relying on it must
/// evaluate `T::ZERO_VALID` first, as [`zeroise`] and [`zeroise_value`] do.
pub unsafe trait Zeroable {
    /// The type's check, a build failure unless all-bits-zero is valid;
    /// every wipe of the type evaluates it, as does the check of each type
    /// holding it.
    const ZERO_VALID: () = ();
}

/// Requires `F: Zeroable` and evaluates its check, for a field of the zero
/// value [`zeroable!`](crate::zeroable)'s checks read.
///
/// It takes the field by reference to infer `F`, rather than through a
/// function pointer, which Aeneas cannot translate.
pub const fn zero_valid_field<F: Zeroable>(_field: &F) {
    let () = F::ZERO_VALID;
}

/// All-bits-zero `T`, for [`zeroable!`](crate::zeroable)'s checks, failing
/// the build where `core::mem::zeroed` finds it invalid.
///
/// It is in a `MaybeUninit` so that the check never drops a `T`: a key's drop
/// wipes it, which evaluates the check, and Aeneas rejects that cycle.
///
/// The macro reaches `core` only through `$crate`, as a `::core` path in its
/// expansion resolves in the caller's extern prelude, where a dependency
/// renamed `core` could stand in and skip the check.
///
/// # Safety
///
/// As for `core::mem::zeroed`; the macro calls it only in a constant, so an
/// invalid value fails the build rather than running.
pub const unsafe fn zeroed_for_check<T>() -> MaybeUninit<T> {
    // SAFETY: the caller's, as above.
    MaybeUninit::new(unsafe { core::mem::zeroed() })
}

/// Fails the build unless `tagged`, that is unless all-bits-zero is the
/// variant [`zeroable!`](crate::zeroable) names.
pub const fn check_zero_tag(tagged: bool) {
    assert!(tagged, "tag zero is not the variant named");
}

/// Implements [`Zeroable`] for a type, checked by the compiler.
///
/// A struct names every field, which a pattern without `..` checks and which
/// must each be `Zeroable`, so an enum or union fails to build; a struct
/// whose fields vary by `cfg` takes one call per `cfg`. An enum names its
/// tag-zero variant and every field of that variant, checked the same way,
/// and a constant checks that all-bits-zero is that variant; a fieldless enum
/// names only the variant. Each check runs with those of every type it holds,
/// when the type is first wiped:
///
/// ```ignore
/// zeroable!(TagLength => Full);
/// zeroable!(Private => X25519 { 0 });
/// zeroable!(PrivateKey { 0 });
/// zeroable!(impl[P: Params] KeyPair<P> { seed, public });
/// ```
#[macro_export]
macro_rules! zeroable {
    // `impl` may begin a type, so the generic forms are their own arms
    // rather than an optional prefix, which the matcher finds ambiguous.
    (impl[$($generics:tt)*] $ty:ty => $variant:ident { $($field:tt),+ $(,)? }) => {
        #[allow(
            unsafe_code,
            reason = "this macro's checked claim; rind denies `unsafe_code`, which reaches \
                      the expansion where the `rind_charon` build defines the macro in rind"
        )]
        // SAFETY: `ZERO_VALID` fails the build unless all-bits-zero is
        // `$variant`, whose every field the pattern names, each `Zeroable`.
        unsafe impl<$($generics)*> $crate::low::Zeroable for $ty {
            const ZERO_VALID: () = {
                // Only `$crate` paths and no macros from here, as a caller's
                // crate could shadow those to skip the check.
                // SAFETY: a constant, so an invalid value fails the build
                // rather than running.
                let zero = unsafe { $crate::low::zeroed_for_check::<Self>() };
                // SAFETY: as above.
                let zero = unsafe { zero.assume_init_ref() };
                #[allow(clippy::match_like_matches_macro, reason = "`matches!` is shadowable")]
                let tagged = match zero {
                    Self::$variant { $($field: _),+ } => true,
                    #[allow(unreachable_patterns, reason = "the enum may have one variant")]
                    _ => false,
                };
                $crate::low::check_zero_tag(tagged);
                $(
                    #[allow(irrefutable_let_patterns, reason = "the enum may have one variant")]
                    if let Self::$variant { $field: field, .. } = zero {
                        $crate::low::zero_valid_field(field);
                    }
                )+
            };
        }
    };
    (impl[$($generics:tt)*] $ty:ty => $variant:ident) => {
        #[allow(unsafe_code, reason = "as in the arm above")]
        // SAFETY: only a fieldless enum's variant casts to an integer, and
        // `ZERO_VALID` fails the build unless all-bits-zero is `$variant`.
        unsafe impl<$($generics)*> $crate::low::Zeroable for $ty {
            const ZERO_VALID: () = {
                let _ = Self::$variant as isize;
                // SAFETY: a constant, so an invalid tag fails the build
                // rather than running.
                let zero = unsafe { $crate::low::zeroed_for_check::<Self>() };
                // SAFETY: as above.
                let zero = unsafe { zero.assume_init_ref() };
                #[allow(clippy::match_like_matches_macro, reason = "as in the first arm")]
                let tagged = match zero {
                    Self::$variant => true,
                    #[allow(unreachable_patterns, reason = "as in the first arm")]
                    _ => false,
                };
                $crate::low::check_zero_tag(tagged);
            };
        }
    };
    (impl[$($generics:tt)*] $ty:ty { $($field:tt),* $(,)? }) => {
        #[allow(unsafe_code, reason = "as in the first arm")]
        // SAFETY: the pattern names every field of a struct, and each is
        // `Zeroable`.
        unsafe impl<$($generics)*> $crate::low::Zeroable for $ty {
            const ZERO_VALID: () = {
                // SAFETY: a constant, so an invalid value fails the build
                // rather than running.
                let zero = unsafe { $crate::low::zeroed_for_check::<Self>() };
                // SAFETY: as above.
                let zero = unsafe { zero.assume_init_ref() };
                let Self { $($field: _),* } = zero;
                $($crate::low::zero_valid_field(&zero.$field);)*
            };
        }
    };
    ($ty:ty => $variant:ident { $($field:tt),+ $(,)? }) => {
        $crate::zeroable!(impl[] $ty => $variant { $($field),+ });
    };
    ($ty:ty => $variant:ident) => {
        $crate::zeroable!(impl[] $ty => $variant);
    };
    ($ty:ty { $($field:tt),* $(,)? }) => {
        $crate::zeroable!(impl[] $ty { $($field),* });
    };
}

/// Implements [`Zeroable`] for leaf types, whose every bit pattern is a
/// valid value that needs no CPU feature to use.
macro_rules! zeroable_leaf {
    ($($(#[$attr:meta])* $ty:ty),+ $(,)?) => {
        $(
            $(#[$attr])*
            // SAFETY: every bit pattern, zero included, is a valid value,
            // and holding one claims no CPU feature.
            unsafe impl Zeroable for $ty {}
        )+
    };
}

zeroable_leaf!(
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    i8,
    i16,
    i32,
    i64,
    #[cfg(rind_backend = "x86_64")]
    core::arch::x86_64::__m128i,
    #[cfg(rind_backend = "x86_64")]
    core::arch::x86_64::__m256i,
    #[cfg(rind_backend = "x86_64")]
    core::arch::x86_64::__m512i,
    #[cfg(rind_backend = "aarch64")]
    core::arch::aarch64::uint8x16_t,
    #[cfg(rind_backend = "aarch64")]
    core::arch::aarch64::uint64x2_t,
    // dalek's scalar and point, which rind's portable Ed25519 holds: plain
    // integer arrays in every dalek backend. Here, as rind may not implement
    // a trait of this crate for a type of dalek's.
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    curve25519_dalek::scalar::Scalar,
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    curve25519_dalek::edwards::EdwardsPoint,
);

// SAFETY: all-bits-zero is `false`.
unsafe impl Zeroable for bool {}

// SAFETY: all-bits-zero is `None`, as the null pointer optimization
// guarantees; a wipe of a `Some` leaks its box rather than freeing it.
unsafe impl<T: ?Sized> Zeroable for Option<Box<T>> {}

// SAFETY: an array of zero-valid elements has no niche at zero, so
// all-bits-zero is a tag, which `ZERO_VALID` reads, beside a zero array:
// `None`, or `Some` of a zero-valid array.
unsafe impl<T: Zeroable, const N: usize> Zeroable for Option<[T; N]> {
    const ZERO_VALID: () = {
        let () = T::ZERO_VALID;
        // SAFETY: a constant, so an invalid tag fails the build rather than
        // running.
        let zero = unsafe { zeroed_for_check::<Self>() };
        // SAFETY: as above.
        let _tag = unsafe { zero.assume_init_ref() }.is_some();
    };
}

// SAFETY: an array of zero-valid elements is zero-valid.
unsafe impl<T: Zeroable, const N: usize> Zeroable for [T; N] {
    const ZERO_VALID: () = T::ZERO_VALID;
}

// SAFETY: `ManuallyDrop<T>` has `T`'s layout and validity.
unsafe impl<T: Zeroable> Zeroable for core::mem::ManuallyDrop<T> {
    const ZERO_VALID: () = T::ZERO_VALID;
}

/// A `&'static T` that a wiped value may hold: all-bits-zero is `None`.
///
/// It is `Some` from construction until the drop that wipes it.
pub struct ZeroableRef<T: 'static>(Option<&'static T>);

impl<T> ZeroableRef<T> {
    pub const fn new(value: &'static T) -> Self {
        Self(Some(value))
    }

    pub fn get(&self) -> &'static T {
        self.0.expect("wiped only on drop")
    }
}

impl<T> Clone for ZeroableRef<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for ZeroableRef<T> {}

// SAFETY: `Option<&T>` is `None` at all-bits-zero, as the null pointer
// optimization guarantees, and `get` panics on `None`.
unsafe impl<T: 'static> Zeroable for ZeroableRef<T> {}

/// A `&'a T` that a wiped value may hold, as [`ZeroableRef`] for a borrow:
/// all-bits-zero is `None`.
///
/// It is `Some` from construction until the drop that wipes it.
pub struct ZeroableBorrow<'a, T>(Option<&'a T>);

impl<'a, T> ZeroableBorrow<'a, T> {
    pub fn new(value: &'a T) -> Self {
        Self(Some(value))
    }

    pub fn get(&self) -> &'a T {
        self.0.expect("wiped only on drop")
    }
}

// SAFETY: as for `ZeroableRef`.
unsafe impl<T> Zeroable for ZeroableBorrow<'_, T> {}

/// A `Box<T>` that a wiped value may hold: all-bits-zero is `None`.
///
/// It is `Some` from construction until its holder's drop calls
/// [`Self::free`], which drops `T`, whose own drop wipes it, before the holder
/// wipes itself.
pub struct ZeroableBox<T>(Option<Box<T>>);

impl<T> ZeroableBox<T> {
    pub fn new(value: T) -> Self {
        Self(Some(Box::new(value)))
    }

    pub fn get(&self) -> &T {
        self.0.as_deref().expect("freed only on drop")
    }

    /// Drops and frees the value.
    pub fn free(&mut self) {
        drop(self.0.take());
    }
}

// SAFETY: `Option<Box<T>>` is `None` at all-bits-zero, as the null pointer
// optimization guarantees, and `get` panics on `None`; a wipe of a live one
// leaks its box rather than freeing it.
unsafe impl<T> Zeroable for ZeroableBox<T> {}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn zero_bytes_clears_only_its_range() {
        for n in 0..1024 {
            for offset in 0..4 {
                zero_bytes_equiv(offset, n);
            }
        }
    }

    // Zeroes `len` bytes from `offset` in, so the wide stores start unaligned
    // too, and checks the bytes either side are untouched.
    fn zero_bytes_equiv(offset: usize, len: usize) {
        let mut expect = vec![0xffu8; offset + len + 1];
        expect[offset..offset + len].fill(0);
        let mut bytes = vec![0xffu8; offset + len + 1];
        // SAFETY: `bytes` holds `len` writable bytes from `offset`.
        unsafe { zero_bytes(bytes[offset..].as_mut_ptr(), len) };
        assert_eq!(expect, bytes);
    }
}
