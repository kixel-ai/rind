// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The constant-time check for what valgrind cannot run: the crypto
//! extension, which it hides from armv7 programs, SHA3, which it hides from
//! aarch64 ones, and the portable backend on loongarch64, which it has no
//! port for. `admin/ct-qemu` runs each test named `ct_qemu` twice under
//! qemu-user, with a different [`seed`] each time, and compares the
//! addresses of every instruction and memory access in the [`traced`]
//! region.

/// The seed `admin/ct-qemu` sets for this run, from which the test derives
/// every secret it passes to the traced code.
pub fn seed() -> u64 {
    let seed = std::env::var("RIND_CT_QEMU_SEED").expect("run by admin/ct-qemu");
    u64::from_str_radix(&seed, 16).expect("admin/ct-qemu sets a hexadecimal seed")
}

/// Whether this run takes the extreme secrets. `admin/ct-qemu`'s two seeds
/// differ in their low bit, and a trace comparison misses a branch both
/// runs steer the same way, so a test picks by this secrets that steer each
/// branch-prone idiom one way in one run and the other way in the other:
/// a carry or borrow set against clear, a zero limb against a nonzero one,
/// equal inputs against unequal.
#[cfg(any(rind_backend = "aarch64", rind_backend = "portable"))]
pub fn extreme() -> bool {
    seed() & 1 == 1
}

/// `N` secret bytes: all ones in the [`extreme`] run, which sets every carry
/// and leaves no byte or limb zero, else alternate 8-byte words of zeros and
/// of the seed's bytes, none of which is zero, so that bytes and limbs of
/// every width up to 64 bits are zero in one run and not in the other.
#[cfg(rind_backend = "portable")]
pub fn bytes<const N: usize>() -> [u8; N] {
    let mut bytes = [0xff; N];
    if !extreme() {
        let seed = seed().to_le_bytes();
        let zero = [true, false].into_iter().cycle();
        for (word, zero) in bytes.chunks_mut(seed.len()).zip(zero) {
            for (byte, s) in word.iter_mut().zip(seed) {
                *byte = if zero { 0 } else { s };
            }
        }
    }
    bytes
}

/// Runs `f` between the marks that start and stop the plugin's trace.
///
/// The portable backend's tests compile on every portable target, so that
/// `just portable` lints them, but trace only on loongarch64, the one
/// `admin/ct-qemu` runs them on: ARM before ARMv6K has no `hint`.
pub fn traced<T>(f: impl FnOnce() -> T) -> T {
    cfg_if::cfg_if! {
        if #[cfg(any(rind_backend = "arm", rind_backend = "aarch64"))] {
            // SAFETY: an unallocated hint, which executes as a no-op in ARM
            // and A64.
            unsafe { core::arch::asm!("hint #82", options(nostack, preserves_flags)) };
            let r = core::hint::black_box(f());
            // SAFETY: as above.
            unsafe { core::arch::asm!("hint #83", options(nostack, preserves_flags)) };
            r
        } else if #[cfg(target_arch = "loongarch64")] {
            // SAFETY: an AND into the zero register, which discards it: an
            // architectural no-op, as LoongArch's `nop` is with 0.
            unsafe { core::arch::asm!("andi $zero, $zero, 82", options(nostack, preserves_flags)) };
            let r = core::hint::black_box(f());
            // SAFETY: as above.
            unsafe { core::arch::asm!("andi $zero, $zero, 83", options(nostack, preserves_flags)) };
            r
        } else {
            let _ = f;
            unreachable!("admin/ct-qemu has no mark for this target")
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    // `admin/ct-qemu` requires these to differ between seeds, so that a
    // harness that traces nothing, or strips the addresses it compares,
    // fails.

    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_planted_branch() {
        let secret = core::hint::black_box(seed());
        traced(|| {
            if secret & 1 == 1 {
                core::hint::black_box(0);
            }
        });
    }

    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_planted_index() {
        let secret = core::hint::black_box(seed());
        let table = core::hint::black_box([0u8; 64]);
        traced(|| core::hint::black_box(&table)[secret as usize % 64]);
    }
}
