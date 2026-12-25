// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The constant-time check for what valgrind cannot run: the crypto
//! extension, which it hides from armv7 programs, SHA3, which it hides from
//! aarch64 ones, and the portable backend on loongarch64, which it has no
//! port for, and on riscv64, s390x, and i686, where valgrind takes hours.
//! `admin/ct-qemu` runs each test named `ct_qemu` twice under qemu-user, with
//! a different [`seed`] each time, and compares the addresses of every
//! instruction and memory access in the [`traced`] region.

/// The seed `admin/ct-qemu` sets for this run, from which the test derives
/// every secret it passes to the traced code.
pub(crate) fn seed() -> u64 {
    let seed = std::env::var("RIND_CT_QEMU_SEED").expect("run by admin/ct-qemu");
    u64::from_str_radix(&seed, 16).unwrap()
}

/// Whether this run takes the extreme secrets. `admin/ct-qemu`'s two seeds
/// differ in their low bit, and a trace comparison misses a branch both
/// runs steer the same way, so a test picks by this secrets that steer each
/// branch-prone idiom one way in one run and the other way in the other:
/// a carry or borrow set against clear, a zero limb against a nonzero one,
/// equal inputs against unequal.
#[cfg(any(rind_backend = "aarch64", rind_backend = "portable"))]
pub(crate) fn extreme() -> bool {
    seed() & 1 == 1
}

/// `N` secret bytes: all ones in the [`extreme`] run, which sets every carry
/// and leaves no byte or limb zero, else alternate 8-byte words of zeros and
/// of the seed's bytes, none of which is zero, so that bytes and limbs of
/// every width up to 64 bits are zero in one run and not in the other.
#[cfg(rind_backend = "portable")]
pub(crate) fn bytes<const N: usize>() -> [u8; N] {
    let seed = seed().to_le_bytes();
    core::array::from_fn(|i| match (extreme(), i / seed.len() % 2) {
        (true, _) => 0xff,
        (false, 0) => 0,
        (false, _) => seed[i % seed.len()],
    })
}

/// Runs `f` between the marks that start and stop the plugin's trace: each an
/// architectural no-op that no compiler emits, which
/// `admin/ct-qemu-plugin.c` knows by its encoding.
///
/// The portable backend's tests compile on every portable target, so that
/// `just portable` lints them, but trace only on those `admin/ct-qemu` runs
/// them on: ARM before ARMv6K has no `hint`.
pub(crate) fn traced<T>(f: impl FnOnce() -> T) -> T {
    macro_rules! between {
        ($start:literal, $stop:literal) => {{
            // SAFETY: a no-op, as each target's comment says.
            unsafe { core::arch::asm!($start, options(nostack, preserves_flags)) };
            let r = core::hint::black_box(f());
            // SAFETY: as above.
            unsafe { core::arch::asm!($stop, options(nostack, preserves_flags)) };
            r
        }};
    }
    cfg_if::cfg_if! {
        if #[cfg(any(rind_backend = "arm", rind_backend = "aarch64"))] {
            // An unallocated hint, in ARM and A64.
            between!("hint #82", "hint #83")
        } else if #[cfg(target_arch = "loongarch64")] {
            // An AND into the zero register, which discards it, as
            // LoongArch's `nop` is with 0.
            between!("andi $zero, $zero, 82", "andi $zero, $zero, 83")
        } else if #[cfg(target_arch = "riscv64")] {
            // A HINT, which writes only the zero register, of those the ISA
            // leaves to custom use.
            between!("slti x0, x0, 82", "slti x0, x0, 83")
        } else if #[cfg(target_arch = "s390x")] {
            // A branch on no condition, as `nop` is with 0.
            between!("bc 0, 82", "bc 0, 83")
        } else if #[cfg(target_arch = "x86")] {
            // The multi-byte NOP, which reads neither its register nor the
            // memory its operand names.
            between!("nop dword ptr [eax + 82]", "nop dword ptr [eax + 83]")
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

    // A copy whose source depends on the secret, which the compiler inlines
    // as whatever block move the target has: s390x's makes accesses qemu
    // reports to no plugin.
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_planted_copy() {
        let secret = core::hint::black_box(seed());
        let table = core::hint::black_box([[0u8; 32]; 16]);
        traced(|| {
            let mut out = [0u8; 32];
            out.copy_from_slice(&core::hint::black_box(&table)[secret as usize % 16]);
            core::hint::black_box(out);
        });
    }

    // The same, of a length the compiler cannot see, which it leaves to
    // `memcpy`: s390x's runs a block move through EXRL.
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_planted_copy_len() {
        let secret = core::hint::black_box(seed());
        let table = core::hint::black_box([[0u8; 64]; 16]);
        let len = core::hint::black_box(40);
        traced(|| {
            let mut out = [0u8; 64];
            out[..len].copy_from_slice(&core::hint::black_box(&table)[secret as usize % 16][..len]);
            core::hint::black_box(out);
        });
    }
}
