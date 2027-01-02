// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The symbolic constant-time check: `admin/ct-binsec` stops each test named
//! `ct_binsec` as it enters a [`checked`] region, dumps the process, and has
//! BINSEC explore the region from there. Inside it, what `ct::secret_slice`
//! and `ct::into_secret` mark takes every value at once, and BINSEC fails on
//! a branch or memory address that depends on it; what `ct::public_slice`
//! and `ct::into_public` mark becomes public again, as under valgrind.
//!
//! Both harnesses mark an address. Slice marks borrow the storage mutably so
//! later reads observe the mark. Value marks return the marked value and cover
//! only its inline bytes. Mark heap storage through its mutable slice.

/// Runs `f` as the region BINSEC checks, after a first run that fixes what
/// rind sets up lazily, such as the CPU features it detects.
pub(crate) fn checked<T>(f: impl Fn() -> T) -> T {
    core::hint::black_box(f());
    rind_ct_binsec_start();
    let r = core::hint::black_box(f());
    rind_ct_binsec_stop();
    r
}

/// Marks the `len` bytes at `value` secret: BINSEC replaces the call with a
/// write of fresh secret bytes, which the caller rereads, since it passed
/// them mutably.
#[cfg(not(rind_ctgrind))]
#[inline]
pub(crate) fn classify(value: *mut u8, len: usize) {
    rind_ct_binsec_secret(value, len);
}

/// Marks the `len` bytes at `value` public, by a write of fresh public bytes.
#[cfg(not(rind_ctgrind))]
#[inline]
pub(crate) fn declassify(value: *mut u8, len: usize) {
    rind_ct_binsec_public(value, len);
}

/// A public length: `max` when run, and every length up to `max` at once
/// under BINSEC, which then explores the path each takes.
#[inline]
pub(crate) fn length(max: usize) -> usize {
    rind_ct_binsec_length(max)
}

// The symbols `admin/ct-binsec` finds. Each does nothing when run, but
// differently, so that no two are folded into one.

#[unsafe(no_mangle)]
#[inline(never)]
extern "C" fn rind_ct_binsec_start() {
    core::hint::black_box(1u8);
}

#[unsafe(no_mangle)]
#[inline(never)]
extern "C" fn rind_ct_binsec_stop() {
    core::hint::black_box(2u8);
}

#[unsafe(no_mangle)]
#[inline(never)]
extern "C" fn rind_ct_binsec_secret(value: *mut u8, len: usize) {
    core::hint::black_box((value, len, 3u8));
}

#[unsafe(no_mangle)]
#[inline(never)]
extern "C" fn rind_ct_binsec_public(value: *mut u8, len: usize) {
    core::hint::black_box((value, len, 4u8));
}

#[unsafe(no_mangle)]
#[inline(never)]
extern "C" fn rind_ct_binsec_length(max: usize) -> usize {
    core::hint::black_box(max)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::ct;

    // `admin/ct-binsec` requires BINSEC to find these leaks, so that a
    // harness that checks nothing, or a marker it fails to replace, fails.

    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_planted_branch() {
        checked(|| {
            let secret = ct::into_secret(core::hint::black_box(0u8));
            if secret & 1 == 1 {
                core::hint::black_box(0);
            }
        });
    }

    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_planted_index() {
        let table = core::hint::black_box([0u8; 64]);
        checked(|| {
            let mut secret = [0u8; 8];
            ct::secret_slice(&mut secret);
            core::hint::black_box(&table)[secret[5] as usize % 64]
        });
    }

    // The 48-byte mark in admin/ct-binsec must reach the last byte and
    // produce a fresh secret each time, or these two bytes cancel.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_planted_p384_index() {
        let table = core::hint::black_box([0u8; 256]);
        checked(|| {
            let a = ct::into_secret([0u8; 48]);
            let b = ct::into_secret([0u8; 48]);
            core::hint::black_box(&table)[usize::from(a[47] ^ b[47])]
        });
    }

    // `free` reads and writes beside the block it is given.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_planted_free() {
        unsafe extern "C" {
            fn free(block: *mut u8);
        }
        checked(|| {
            let secret = usize::from(ct::into_secret(core::hint::black_box(0u8)));
            // SAFETY: run, the secret is 0, and `free` ignores a null block.
            unsafe { free(core::ptr::without_provenance_mut(secret * 16)) };
        });
    }

    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_planted_ldmxcsr() {
        // MXCSR's default.
        let words = core::hint::black_box([0x1f80u32; 256]);
        checked(|| {
            let secret = usize::from(ct::into_secret(core::hint::black_box(0u8)));
            // SAFETY: the address is within `words`, each of which is MXCSR's
            // default.
            unsafe {
                core::arch::asm!("ldmxcsr [{}]", in(reg) &words[0] as *const u32 as usize + 4 * secret, options(nostack, readonly));
            }
        });
    }

    // Marks of no bytes write none.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_empty_marks() {
        let table = core::hint::black_box([0u8; 64]);
        checked(|| {
            let mut index = core::hint::black_box([3usize; 1]);
            ct::secret_slice(&mut index[..0]);
            ct::public_slice(&mut index[..0]);
            // Exercise the glibc stub directly. getrandom::fill skips empty slices.
            #[cfg(all(target_os = "linux", target_env = "gnu"))]
            // SAFETY: the buffer is valid and the call writes no bytes.
            unsafe {
                libc::getrandom(index.as_mut_ptr().cast(), 0, 0);
            }
            core::hint::black_box(&table)[index[0] % 64]
        });
    }

    // Run, the length is its maximum. BINSEC takes the others too, and must
    // not pass the paths they cut short.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_planted_panic() {
        checked(|| assert!(length(4) == 4, "a path only BINSEC takes"));
    }

    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_planted_extra_public_panic() {
        checked(|| {
            if length(1) == 0 {
                core::hint::black_box(ct::into_public(0u8));
                panic!("a path with one more public value than the native run");
            }
        });
    }
}
