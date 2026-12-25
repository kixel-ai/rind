// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Architectural x86_64 CPUID and XGETBV register reading and decoding.
//!
//! Shared between `rind::low::x86_64::cpu` and the `rind-cpuid` tool so
//! `rind-cpuid` cannot drift from `rind`'s runtime feature and family
//! detection. Microarchitectural stepping/model gates stay outside this module
//! in callers so they can be pruned independently.

use core::arch::x86_64::{__cpuid, __cpuid_count, _xgetbv};

pub(crate) const AES: u32 = 1 << 0;
pub(crate) const VAES: u32 = 1 << 1;
pub(crate) const PCLMULQDQ: u32 = 1 << 2;
pub(crate) const VPCLMULQDQ: u32 = 1 << 3;
pub(crate) const BMI2: u32 = 1 << 4;
pub(crate) const ADX: u32 = 1 << 5;
pub(crate) const POPCNT: u32 = 1 << 6;
pub(crate) const SSSE3: u32 = 1 << 7;
pub(crate) const AVX: u32 = 1 << 8;
pub(crate) const AVX2: u32 = 1 << 9;
pub(crate) const AVX512F: u32 = 1 << 10;
pub(crate) const AVX512BW: u32 = 1 << 11;
pub(crate) const AVX512VL: u32 = 1 << 12;
pub(crate) const AVX512VBMI: u32 = 1 << 13;
pub(crate) const AVX512VBMI2: u32 = 1 << 14;
pub(crate) const SHA: u32 = 1 << 15;
pub(crate) const SSE41: u32 = 1 << 16;
pub(crate) const MOVBE: u32 = 1 << 17;
pub(crate) const AVX512DQ: u32 = 1 << 18;
pub(crate) const AVX512IFMA: u32 = 1 << 19;
pub(crate) const BMI1: u32 = 1 << 20;
/// AMD's family 19h (Zen 3 and 4), by CPUID leaf 1's family and vendor.
pub(crate) const FAMILY_19H: u32 = 1 << 21;
pub(crate) const AVX512FP16: u32 = 1 << 22;
/// AMD's family 1Ah (Zen 5), likewise.
pub(crate) const FAMILY_1AH: u32 = 1 << 23;
pub(crate) const AVX_IFMA: u32 = 1 << 24;
pub(crate) const INTEL: u32 = 1 << 30;

/// What `HaveAesHardware` proves.
pub(crate) const AES_HARDWARE: u32 = AES | PCLMULQDQ | SSSE3 | SSE41;
/// What the AES-GCM kernels for wider vectors build on: the AVX2 ISA, AES-NI
/// and PCLMULQDQ for their key schedule and tail, and SSE4.1 and MOVBE for
/// Vale's AES-GCM, which short messages run without AVX-512. Every VAES CPU
/// has them all.
pub(crate) const AES_GCM_BASE: u32 = AES_HARDWARE | AVX | AVX2 | MOVBE;
/// What the AVX-512 AES-GCM kernels run: the base, AVX-512 F, BW, and VL,
/// VPCLMULQDQ, VAES, and BMI2 for the structured update kernels' `bzhiq`.
pub(crate) const AVX512_AES_GCM: u32 =
    AES_GCM_BASE | AVX512F | AVX512BW | AVX512VL | VPCLMULQDQ | VAES | BMI2;

/// AMD's family 1Ah model 44h, Zen 5's Granite Ridge die, which Ryzen 9000
/// desktops, Fire Range laptops, and EPYC 4005 share.
pub(crate) fn desktop_zen5(r: Registers) -> bool {
    r.amd && r.eax1 & 0x0fff_0ff0 == 0x00b4_0f40
}

/// Invokes `$mac!` with every architectural feature bit and `std`'s name for
/// it (which `RIND_CPU_DISABLE_<name>` takes without its dots).
#[allow(
    unused_macros,
    reason = "invoked by rind's cpu module as well as this module"
)]
macro_rules! for_each_named_feature {
    ($mac:ident) => {
        $mac! {
            AES: "aes",
            VAES: "vaes",
            PCLMULQDQ: "pclmulqdq",
            VPCLMULQDQ: "vpclmulqdq",
            BMI1: "bmi1",
            BMI2: "bmi2",
            ADX: "adx",
            POPCNT: "popcnt",
            SSSE3: "ssse3",
            SSE41: "sse4.1",
            AVX: "avx",
            AVX2: "avx2",
            AVX512F: "avx512f",
            AVX512DQ: "avx512dq",
            AVX512IFMA: "avx512ifma",
            AVX_IFMA: "avxifma",
            AVX512BW: "avx512bw",
            AVX512VL: "avx512vl",
            AVX512VBMI: "avx512vbmi",
            AVX512VBMI2: "avx512vbmi2",
            AVX512FP16: "avx512fp16",
            SHA: "sha",
            MOVBE: "movbe",
        }
    };
}

#[allow(unused_imports, reason = "used by rind's cpu module, not rind-cpuid")]
pub(crate) use for_each_named_feature;

macro_rules! define_named {
    ($($bit:ident: $name:tt),+ $(,)?) => {
        /// The architectural features rind tests for, with `std`'s name for each.
        pub(crate) const NAMED: &[(u32, &str)] = &[$(($bit, $name)),+];
    };
}

for_each_named_feature!(define_named);

/// The `cpuid` and `xgetbv` registers that name the features rind tests for.
#[derive(Clone, Copy, Default)]
pub(crate) struct Registers {
    pub(crate) intel: bool,
    pub(crate) amd: bool,
    /// Leaf 1's EAX, which holds the CPU's family, or zero where the CPU has
    /// no leaf 1.
    pub(crate) eax1: u32,
    /// Leaf 1's ECX, or zero where the CPU has no leaf 1.
    pub(crate) ecx1: u32,
    /// Leaf 7's EBX, ECX, and EDX, and subleaf 1's EAX, or zero where the
    /// CPU has no leaf 7, or for subleaf 1, no subleaf 1.
    pub(crate) ebx7: u32,
    pub(crate) ecx7: u32,
    pub(crate) edx7: u32,
    pub(crate) eax7_1: u32,
    /// XCR0, or `None` where the OS has not enabled `xgetbv`.
    pub(crate) xcr0: Option<u64>,
}

/// Reads the registers `decode` reads.
#[allow(
    unused_unsafe,
    reason = "`__cpuid` is safe from Rust 1.94 but `unsafe` on the 1.90 MSRV"
)]
pub(crate) fn registers() -> Registers {
    let mut found = Registers::default();
    // An SGX enclave cannot trust `cpuid`, so `std` reports nothing there.
    if cfg!(target_env = "sgx") {
        return found;
    }
    // SAFETY: every x86_64 CPU has `cpuid`, and no leaf past the highest it
    // reports is read.
    let leaf0 = unsafe { __cpuid(0) };
    // "GenuineIntel", spread over ebx, edx, and ecx.
    found.intel = (leaf0.ebx, leaf0.edx, leaf0.ecx) == (0x756e_6547, 0x4965_6e69, 0x6c65_746e);
    // "AuthenticAMD".
    found.amd = (leaf0.ebx, leaf0.edx, leaf0.ecx) == (0x6874_7541, 0x6974_6e65, 0x444d_4163);
    if leaf0.eax >= 1 {
        // SAFETY: as above.
        let leaf1 = unsafe { __cpuid(1) };
        (found.eax1, found.ecx1) = (leaf1.eax, leaf1.ecx);
    }
    if leaf0.eax >= 7 {
        // SAFETY: as above.
        let leaf7 = unsafe { __cpuid_count(7, 0) };
        (found.ebx7, found.ecx7, found.edx7) = (leaf7.ebx, leaf7.ecx, leaf7.edx);
        // Subleaf 0's EAX is the last subleaf the CPU defines.
        if leaf7.eax >= 1 {
            // SAFETY: as above.
            found.eax7_1 = unsafe { __cpuid_count(7, 1) }.eax;
        }
    }
    // XSAVE, and OSXSAVE: the OS has enabled `xgetbv`.
    if found.ecx1 & (1 << 26 | 1 << 27) == 1 << 26 | 1 << 27 {
        // SAFETY: the CPU has XSAVE, and the OS has enabled it.
        found.xcr0 = Some(unsafe { _xgetbv(0) });
    }
    found
}

/// What the registers say the CPU has and the OS saves the state of, read
/// as `std`'s `is_x86_feature_detected!` reads them (its
/// `std_detect/src/detect/os/x86.rs`), so a hosted build picks the paths it
/// did with `std`, and a build without an OS can ask too: `cpuid` and
/// `xgetbv` need none. A kernel that never enabled the AVX or AVX-512 state
/// in XCR0 gets no AVX tier, rather than a fault on its first `vmovdqu`.
pub(crate) fn decode(r: Registers) -> u32 {
    let bit = |register: u32, at: u32| register >> at & 1 != 0;
    let mut features = 0;
    let mut set = |on: bool, feature: u32| {
        if on {
            features |= feature;
        }
    };
    set(r.intel, INTEL);
    // The family is leaf 1's EAX bits 11:8, plus bits 27:20 where those are 0xf.
    // A 4-bit and an 8-bit field sum below 2^9, so `wrapping_add` cannot wrap.
    let base_family = r.eax1 >> 8 & 0xf;
    let family = base_family.wrapping_add(if base_family == 0xf {
        r.eax1 >> 20 & 0xff
    } else {
        0
    });
    set(r.amd && family == 0x19, FAMILY_19H);
    set(r.amd && family == 0x1a, FAMILY_1AH);
    set(bit(r.ecx1, 1), PCLMULQDQ);
    set(bit(r.ecx1, 9), SSSE3);
    set(bit(r.ecx1, 19), SSE41);
    set(bit(r.ecx1, 22), MOVBE);
    set(bit(r.ecx1, 23), POPCNT);
    set(bit(r.ecx1, 25), AES);
    set(bit(r.ebx7, 3), BMI1);
    set(bit(r.ebx7, 8), BMI2);
    set(bit(r.ebx7, 19), ADX);
    set(bit(r.ebx7, 29), SHA);

    let xcr0 = r.xcr0.unwrap_or(0);
    // The OS saves the SSE and AVX state.
    if xcr0 & 0b110 == 0b110 {
        set(bit(r.ecx1, 28), AVX);
        set(bit(r.ebx7, 5), AVX2);
        set(bit(r.ecx7, 9), VAES);
        set(bit(r.ecx7, 10), VPCLMULQDQ);
        set(bit(r.eax7_1, 23), AVX_IFMA);
        // And the AVX-512 state. Rust's `avx512f` implies FMA and F16C,
        // which Intel does not promise with it, so `std` requires them.
        let (fma, f16c) = (bit(r.ecx1, 12), bit(r.ecx1, 29));
        if xcr0 & 0b1110_0000 == 0b1110_0000 && fma && f16c {
            set(bit(r.ebx7, 16), AVX512F);
            set(bit(r.ebx7, 17), AVX512DQ);
            set(bit(r.ebx7, 21), AVX512IFMA);
            set(bit(r.ebx7, 30), AVX512BW);
            set(bit(r.ebx7, 31), AVX512VL);
            set(bit(r.ecx7, 1), AVX512VBMI);
            set(bit(r.ecx7, 6), AVX512VBMI2);
            set(bit(r.edx7, 23), AVX512FP16);
        }
    }

    // Some Skylakes report BMI1 and BMI2 without them (Intel's erratum
    // SKL052); all of those lack AVX, so `std` drops both on Intel's CPUs
    // without it.
    if r.intel && features & AVX == 0 {
        features &= !(BMI1 | BMI2);
    }
    features
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vaes_and_vpclmulqdq_require_xcr0_avx() {
        let regs = Registers {
            ecx7: (1 << 9) | (1 << 10),
            xcr0: Some(0b010),
            ..Registers::default()
        };
        assert_eq!(decode(regs) & (VAES | VPCLMULQDQ), 0);
        let regs = Registers {
            xcr0: Some(0b110),
            ..regs
        };
        assert_eq!(decode(regs) & (VAES | VPCLMULQDQ), VAES | VPCLMULQDQ);
    }
}
