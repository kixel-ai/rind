// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use alloc::boxed::Box;
use core::mem::{size_of, size_of_val};

use crate::low::zero_bytes;

/// Writes zeroes over the whole of the `v` slice.
#[inline]
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    let () = T::ZERO_VALID;
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

/// Writes zeroes over the whole of the `v` value.
#[inline]
pub(crate) fn zeroise_value<T: Zeroable>(v: &mut T) {
    let () = T::ZERO_VALID;
    // SAFETY: as above, for the `size_of::<T>()` bytes of `v`.
    unsafe { zero_bytes((v as *mut T).cast(), size_of::<T>()) };
}

/// A type whose all-bits-zero value is valid, so `zeroise` may write it.
///
/// rind implements it for its own key types, so it is public, and `unsafe`
/// so that no safe code outside this crate can claim it falsely. Implement it
/// with [`zeroable!`](crate::zeroable), which checks the claim when the type
/// is first wiped, never by hand.
///
/// # Safety
///
/// All-bits-zero must be a valid value of the type.
pub unsafe trait Zeroable {
    /// Evaluated by every wipe of the type, so a failed check fails the build.
    const ZERO_VALID: () = ();
}

/// Implements [`Zeroable`] for a type, checked by the compiler.
///
/// The check zero-initialises the type in a constant, which fails the build
/// where the compiler knows all-bits-zero is invalid: a reference, `Box`,
/// `NonNull`, `NonZero*`, or function pointer in any field, or an enum with
/// no variant at tag zero. It does not look inside an enum's variants, so a
/// `repr(u8)` enum names its tag-zero variant and that variant's field types,
/// which are checked the same way, and a struct names each `Zeroable` enum it
/// holds after a colon, whose own checks then run too:
///
/// ```ignore
/// zeroable!(Private => X25519(Keyed<X25519Curve>));
/// zeroable!(PrivateKey: Private);
/// zeroable!(impl[P: Params] KeyPair<P>);
/// ```
#[macro_export]
macro_rules! zeroable {
    ($(impl[$($generics:tt)*])? $ty:ty => $variant:ident($($field:ty),+ $(,)?)) => {
        // SAFETY: `ZERO_VALID` zero-initialises the type at compile time,
        // which fails the build unless tag zero is `$variant`, and then each
        // of its fields the same way.
        unsafe impl<$($($generics)*)?> $crate::low::Zeroable for $ty {
            const ZERO_VALID: () = {
                // SAFETY: a constant, so a zero value the compiler knows is
                // invalid fails the build rather than running.
                $(::core::mem::forget(unsafe { ::core::mem::zeroed::<$field>() });)+
                // SAFETY: as above.
                let zero = unsafe { ::core::mem::zeroed::<Self>() };
                let tagged = matches!(zero, Self::$variant(..));
                ::core::mem::forget(zero);
                assert!(tagged, "tag zero is not the variant named");
            };
        }
    };
    ($(impl[$($generics:tt)*])? $ty:ty $(: $($inner:ty),+)?) => {
        // SAFETY: `ZERO_VALID` zero-initialises the type at compile time,
        // which fails the build where any field cannot be zero, and runs
        // the check of each enum the type holds.
        unsafe impl<$($($generics)*)?> $crate::low::Zeroable for $ty {
            const ZERO_VALID: () = {
                $($(let () = <$inner as $crate::low::Zeroable>::ZERO_VALID;)+)?
                // SAFETY: as above.
                ::core::mem::forget(unsafe { ::core::mem::zeroed::<Self>() });
            };
        }
    };
}

/// A `&'static T` that a wiped value may hold: all-bits-zero is `None`.
///
/// It is `Some` from construction until the drop that wipes it.
pub(crate) struct ZeroableRef<T: 'static>(Option<&'static T>);

impl<T> ZeroableRef<T> {
    pub(crate) const fn new(value: &'static T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'static T {
        self.0.expect("wiped only on drop")
    }
}

impl<T> Clone for ZeroableRef<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for ZeroableRef<T> {}

crate::zeroable!(impl[T: 'static] ZeroableRef<T>);

/// A `&'a T` that a wiped value may hold, as [`ZeroableRef`] for a borrow:
/// all-bits-zero is `None`.
///
/// It is `Some` from construction until the drop that wipes it.
pub(crate) struct ZeroableBorrow<'a, T>(Option<&'a T>);

impl<'a, T> ZeroableBorrow<'a, T> {
    pub(crate) fn new(value: &'a T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'a T {
        self.0.expect("wiped only on drop")
    }
}

// `Option<&T>` is `None` at all-bits-zero, as the null pointer optimization
// guarantees.
crate::zeroable!(impl['a, T] ZeroableBorrow<'a, T>);

/// A `Box<T>` that a wiped value may hold: all-bits-zero is `None`.
///
/// It is `Some` from construction until its holder's drop calls
/// [`Self::free`], which drops `T`, whose own drop wipes it, before the holder
/// wipes itself.
pub(crate) struct ZeroableBox<T>(Option<Box<T>>);

impl<T> ZeroableBox<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(Some(Box::new(value)))
    }

    pub(crate) fn get(&self) -> &T {
        self.0.as_deref().expect("freed only on drop")
    }

    /// Drops and frees the value.
    pub(crate) fn free(&mut self) {
        drop(self.0.take());
    }
}

// `Option<Box<T>>` is `None` at all-bits-zero, as the null pointer
// optimization guarantees.
crate::zeroable!(impl[T] ZeroableBox<T>);

crate::zeroable!(u8);
crate::zeroable!(i16);
crate::zeroable!(u32);
crate::zeroable!(u64);
crate::zeroable!(u128);
crate::zeroable!(usize);

#[cfg(rind_backend = "x86_64")]
crate::zeroable!(core::arch::x86_64::__m128i);
#[cfg(rind_backend = "x86_64")]
crate::zeroable!(core::arch::x86_64::__m256i);
#[cfg(rind_backend = "x86_64")]
crate::zeroable!(core::arch::x86_64::__m512i);

// dalek's scalar and point, which rind's portable Ed25519 holds: plain
// integer arrays in every dalek backend. Here, as rind may not implement a
// trait of this crate for a type of dalek's.
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
crate::zeroable!(curve25519_dalek::scalar::Scalar);
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
crate::zeroable!(curve25519_dalek::edwards::EdwardsPoint);

#[cfg(rind_backend = "aarch64")]
crate::zeroable!(core::arch::aarch64::uint8x16_t);
#[cfg(rind_backend = "aarch64")]
crate::zeroable!(core::arch::aarch64::uint64x2_t);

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
