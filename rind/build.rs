// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Picks the one backend `rind::low` compiles, as `rind_backend`.
//!
//! The assembly backends assume a little-endian target, so a big-endian
//! aarch64 or 32-bit ARM target gets the portable backend, as does every
//! other architecture. A backend requires only what its target enables at
//! compile time, so no CPU that runs the binary lacks a feature it needs:
//! the aarch64 backend needs NEON, which only the `no_std`
//! `*-none-softfloat` targets disable, and the x86_64 backend SSE2, so a
//! build without it, such as one for the kernel and firmware targets
//! `x86_64-unknown-none` and `x86_64-unknown-uefi`, gets the portable backend.
//! The 32-bit ARM assembly is cut for little-endian A/R-profile ARMv7+ ELF
//! targets, so an earlier core such as ARMv6's `arm-unknown-linux-gnueabihf`
//! or ARMv5TE's `arm-linux-androideabi`, an M-profile microcontroller such as
//! `thumbv7m-none-eabi`, `thumbv7em-none-eabihf`, or `thumbv8m.base-none-eabi`,
//! or a non-ELF target such as `thumbv7a-pc-windows-msvc` gets the portable
//! backend instead.
//! `--cfg rind_portable` forces it anywhere, so CI tests it on x86_64 without
//! emulation; it is for testing, not for shipping.
//!
//! Cargo.toml's portable dependencies repeat this choice, since a manifest
//! cannot read a build script's cfgs.
//!
//! It also picks `rind_limb`, the width in bits of the limbs the portable
//! backend's public-key arithmetic runs on: 64 where a 64-bit product is
//! one or two instructions, on 64-bit targets and on wasm32 with the
//! `wide-arithmetic` feature, and 32 elsewhere, where it would be a library
//! call. `--cfg rind_limb="32"` forces 32-bit limbs on a 64-bit target, so
//! CI checks both widths on x86_64; like `rind_portable`, it is for testing.
//!
//! It sets `rind_asm` where the compiler takes inline assembly, so
//! `low::ct::opaque` and `low::generic::hide` hide a value in its register
//! rather than through memory. PowerPC has it in stable Rust from 1.95, and
//! Xtensa in the esp toolchain, the only one that targets it.
//!
//! It sets `rind_poly1305_32` where the portable backend's Poly1305 runs
//! 26-bit limbs in `u32`s (`low::generic::poly1305_32`): on each 32-bit core
//! a board has timed it faster than HACL*'s there, the ESP32-S3 so far, and
//! on a 64-bit target given `--cfg rind_limb="32"`, so ctgrind's 32-bit limb
//! run checks it on x86_64. `--cfg rind_poly1305_32` forces it on another
//! portable target, so `admin/ct-vartime` can scan a core that has not been
//! timed; it is for testing, and refused on another backend. A core joins
//! the timed list only once a scan covers its own target, as
//! `admin/esp32s3-poly1305` does the ESP32-S3's and `admin/ct-vartime`
//! `thumbv6m`'s.
//!
//! `rind_poly1305_split` selects Xtensa's split sums and aligned loads.
//! Charon cannot target Xtensa, so `admin/prove` forces the same selection
//! on its little-endian 32-bit portable build.
//!
//! Where that Poly1305's 32x32->64-bit multiply ends early, is missing, or is
//! a library call, it sets `rind_mul16`, so each limb product is built from
//! 16-bit halves (`low::generic::mul16`): on `thumbv6m`, `thumbv7m`, and
//! `thumbv8m.base`, which either have no `umull` or end it early, each half
//! is one 32-bit `mul`, which their cores do in fixed time.
//! ARMv4T and ARMv5TE end that `mul` early too, so `rind_mul16_top` also sets
//! bit 31 of each half and the early-out takes its long path; so does a
//! 32-bit ARM target whose triple names no version this script knows, such
//! as a custom specification's, since the core behind it is unknown. rind
//! refuses 32-bit RISC-V without the M extension (`lib.rs`), which has no
//! multiply instruction at all.
//!
//! And it sets `rind_std` where the target has an operating system and
//! `std`, the only places rind may use `std`: every target but those for
//! bare metal (`target_os = "none"`), UEFI, and Linux without a libc, such
//! as `x86_64-unknown-linux-none`, all of which run `no_std` code.
//!
//! And it sets `rind_lazy_der` where an RSA public key encodes its PKCS#1
//! DER on first use, in a `low::WaitOnce`: Unix and Windows targets with
//! `std` and compare-and-swap, but not ESP-IDF or another real-time OS.
//! Everywhere else the key encodes it at load.

use std::env;

pub fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!(
        r#"cargo::rustc-check-cfg=cfg(rind_backend, values("x86_64", "aarch64", "arm", "portable"))"#
    );

    println!(r#"cargo::rustc-check-cfg=cfg(rind_limb, values("32", "64"))"#);
    println!("cargo::rustc-check-cfg=cfg(rind_std)");
    println!("cargo::rustc-check-cfg=cfg(rind_asm)");
    println!("cargo::rustc-check-cfg=cfg(rind_lazy_der)");
    println!("cargo::rustc-check-cfg=cfg(rind_poly1305_32)");
    println!("cargo::rustc-check-cfg=cfg(rind_poly1305_split)");
    println!("cargo::rustc-check-cfg=cfg(rind_mul16)");
    println!("cargo::rustc-check-cfg=cfg(rind_mul16_top)");

    let os = env::var("CARGO_CFG_TARGET_OS").expect("cargo sets the target os");
    let libc = env::var("CARGO_CFG_TARGET_ENV").is_ok_and(|e| !e.is_empty());
    let has_std = !(os == "none" || os == "uefi" || (os == "linux" && !libc));
    if has_std {
        println!("cargo::rustc-cfg=rind_std");
    }

    // A use that finds another building the RSA public key's encoding waits
    // for it, which is safe only where the builder always runs again: a
    // general-purpose OS's threads. Bare metal, whose interrupt handler
    // would wait on the code it interrupted, ESP-IDF, QNX and the other real-time
    // OSes, whose higher-priority task would wait on a lower one forever,
    // encode at load instead.
    let family = env::var("CARGO_CFG_TARGET_FAMILY").unwrap_or_default();
    let general_os = family.split(',').any(|f| f == "unix" || f == "windows")
        && !matches!(
            os.as_str(),
            "espidf" | "nuttx" | "nto" | "vxworks" | "rtems" | "horizon" | "vita"
        );
    if has_std && general_os && target_has_cas() {
        println!("cargo::rustc-cfg=rind_lazy_der");
    }

    let arch = env::var("CARGO_CFG_TARGET_ARCH").expect("cargo sets the target arch");
    let asm = match arch.as_str() {
        "x86" | "x86_64" | "arm" | "aarch64" | "riscv32" | "riscv64" | "loongarch64" | "s390x"
        | "xtensa" => true,
        "powerpc" | "powerpc64" => rustc_minor() >= 95,
        _ => false,
    };
    if asm {
        println!("cargo::rustc-cfg=rind_asm");
    }

    let little = env::var("CARGO_CFG_TARGET_ENDIAN").is_ok_and(|e| e == "little");
    let forced = env::var_os("CARGO_CFG_RIND_PORTABLE").is_some();
    let enabled = |feature: &str| {
        env::var("CARGO_CFG_TARGET_FEATURE").is_ok_and(|f| f.split(',').any(|f| f == feature))
    };
    let target = env::var("TARGET").expect("cargo sets the target");
    let backend = select_backend(&arch, &target, &os, little, forced, &enabled);
    println!(r#"cargo::rustc-cfg=rind_backend="{backend}""#);

    let wide = env::var("CARGO_CFG_TARGET_POINTER_WIDTH").is_ok_and(|w| w == "64")
        || (arch == "wasm32"
            && env::var("CARGO_CFG_TARGET_FEATURE")
                .is_ok_and(|f| f.split(',').any(|f| f == "wide-arithmetic")));
    if env::var_os("CARGO_CFG_RIND_LIMB").is_none() {
        let limb = if wide { 64 } else { 32 };
        println!(r#"cargo::rustc-cfg=rind_limb="{limb}""#);
    }

    let forced_poly1305_32 = env::var_os("CARGO_CFG_RIND_POLY1305_32").is_some();
    assert!(
        !forced_poly1305_32 || backend == "portable",
        "--cfg rind_poly1305_32 is for the portable backend, not {backend}"
    );
    let width = env::var("CARGO_CFG_TARGET_POINTER_WIDTH").unwrap_or_default();
    let limb32_forced = width == "64" && env::var("CARGO_CFG_RIND_LIMB").is_ok_and(|l| l == "32");
    let timed = target.starts_with("xtensa-esp32s3-");
    if backend == "portable" && !forced_poly1305_32 && (timed || limb32_forced) {
        println!("cargo::rustc-cfg=rind_poly1305_32");
    }

    if arch == "xtensa" {
        println!("cargo::rustc-cfg=rind_poly1305_split");
    }

    let half = poly1305_half(&arch, &target, &os);
    if half.is_some() {
        println!("cargo::rustc-cfg=rind_mul16");
    }
    if half == Some(Half::Top) {
        println!("cargo::rustc-cfg=rind_mul16_top");
    }
}

/// How the 26-bit Poly1305 multiplies a 16-bit half, where it must not use a
/// 32x32->64-bit product.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Half {
    /// One 32-bit `mul`, which takes the same time for every operand.
    Plain,
    /// That `mul` with bit 31 set on both operands, so ARMv4T's and XScale's
    /// early-out takes its long path.
    Top,
}

/// ARM architecture profile parsed from a target triple.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArmProfile {
    /// A/R-profile, or a version without an explicit profile suffix.
    Standard,
    /// M-profile core whose 32x32->64-bit multiply is missing (`v6m`,
    /// `v8m.base`) or terminates early (`v7m`).
    MBase,
    /// M-profile core with single-cycle DSP `umull` (`v7em`, `v8m.main`,
    /// `v8.1m.main`).
    MMain,
}

/// Capability facts parsed from a 32-bit ARM or Thumb target triple and OS.
///
/// Stable Rust hides the `v7` target feature from build scripts, so the triple
/// is all there is. See UPSTREAM.md, "Build scripts cannot see ARM's `v7`
/// target feature".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ArmTarget {
    version: Option<u32>,
    unversioned_linux: bool,
    profile: ArmProfile,
    big_endian: bool,
    elf: bool,
}

fn is_elf_os(os: &str) -> bool {
    !matches!(
        os,
        "windows" | "uefi" | "macos" | "ios" | "tvos" | "watchos" | "visionos"
    )
}

fn parse_arm_target(target: &str, os: &str) -> ArmTarget {
    let elf = is_elf_os(os);
    let name = target.split('-').next().unwrap_or_default();
    let Some(rest) = name
        .strip_prefix("arm")
        .or_else(|| name.strip_prefix("thumb"))
    else {
        return ArmTarget {
            version: None,
            unversioned_linux: false,
            profile: ArmProfile::Standard,
            big_endian: false,
            elf,
        };
    };
    let (rest, big_endian) = match rest.strip_prefix("eb") {
        Some(after) => (after, true),
        None => (rest, false),
    };
    let Some(after_v) = rest.strip_prefix('v') else {
        return ArmTarget {
            version: None,
            unversioned_linux: rest.is_empty() && os == "linux",
            profile: ArmProfile::Standard,
            big_endian,
            elf,
        };
    };
    let digits = after_v.bytes().take_while(u8::is_ascii_digit).count();
    let version = after_v[..digits].parse::<u32>().ok();
    let mut suffix = &after_v[digits..];
    if let Some(after_dot) = suffix.strip_prefix('.') {
        let minor_digits = after_dot.bytes().take_while(u8::is_ascii_digit).count();
        if minor_digits > 0 {
            suffix = &after_dot[minor_digits..];
        }
    }
    let profile = if suffix.starts_with("em") || suffix.starts_with("m.main") {
        ArmProfile::MMain
    } else if suffix.starts_with('m') {
        ArmProfile::MBase
    } else {
        ArmProfile::Standard
    };
    ArmTarget {
        version,
        unversioned_linux: false,
        profile,
        big_endian,
        elf,
    }
}

impl ArmTarget {
    /// Whether this target can run rind's A32 ELF assembly backend.
    fn uses_arm_backend(self, little: bool, forced: bool) -> bool {
        little
            && !forced
            && !self.big_endian
            && self.elf
            && self.profile == ArmProfile::Standard
            && self.version.is_some_and(|v| v >= 7)
    }

    /// Which 16-bit half the 26-bit Poly1305 needs on this ARM target.
    fn poly1305_half(self) -> Option<Half> {
        match (self.version, self.profile) {
            // Cortex-M0/M0+/M1 (`v6m`) and Cortex-M23 (`v8m.base`) have no
            // `umull`, and Cortex-M3 (`v7m`) ends `umull` early. Plain 32-bit
            // `mul` is fixed-time on these cores.
            (Some(6..=9), ArmProfile::MBase) => Some(Half::Plain),
            // Cortex-M4/M7 (`v7em`) and Cortex-M33/M55/M85 (`v8m.main`,
            // `v8.1m.main`) have single-cycle `umull`.
            (Some(7..=9), ArmProfile::MMain) => None,
            // ARMv4T and ARMv5TE end `mul` and `umull` early.
            (Some(4 | 5), _) => Some(Half::Top),
            // `arm-linux-androideabi` is ARMv5TE, and Rust's other
            // unversioned 32-bit ARM triples are Linux's, for ARMv6.
            (None, _) if self.unversioned_linux => None,
            // ARMv6+ A/R-profile cores (including ARMv6's ARM1176,
            // docs/platforms.md) take the same time for every operand.
            (Some(6..=9), ArmProfile::Standard) => None,
            // Anything else, such as a custom specification's file name,
            // could be an ARMv4T or ARMv5TE core.
            _ => Some(Half::Top),
        }
    }
}

fn select_backend(
    arch: &str,
    target: &str,
    os: &str,
    little: bool,
    forced: bool,
    enabled: &dyn Fn(&str) -> bool,
) -> &'static str {
    match arch {
        "x86_64" if little && !forced && enabled("sse2") => "x86_64",
        "aarch64" if little && !forced && enabled("neon") => "aarch64",
        "arm" if parse_arm_target(target, os).uses_arm_backend(little, forced) => "arm",
        _ => "portable",
    }
}

/// Which half the target needs, or none where a 32x32->64-bit product is one
/// instruction that takes the same time for every operand.
fn poly1305_half(arch: &str, target: &str, os: &str) -> Option<Half> {
    match arch {
        "arm" => parse_arm_target(target, os).poly1305_half(),
        _ => None,
    }
}

/// The compiler's minor version, as 95 for `rustc 1.95.0`.
fn rustc_minor() -> u32 {
    let rustc = env::var_os("RUSTC").expect("cargo sets the compiler");
    let out = std::process::Command::new(rustc)
        .arg("--version")
        .output()
        .expect("the compiler runs");
    let version = String::from_utf8(out.stdout).expect("the version is UTF-8");
    version
        .split(['.', ' '])
        .nth(2)
        .and_then(|minor| minor.parse().ok())
        .unwrap_or_else(|| panic!("unrecognised compiler version {version:?}"))
}

/// Whether the target has compare-and-swap on a 32-bit word, which `WaitOnce`
/// needs.
fn target_has_cas() -> bool {
    env::var("CARGO_CFG_TARGET_HAS_ATOMIC").is_ok_and(|widths| widths.split(',').any(|w| w == "32"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arm_target_table() {
        let cases = [
            // A/R-profile ARMv7+ ELF -> arm backend, no mul16
            ("armv7-unknown-linux-gnueabihf", "linux", true, "arm", None),
            ("armv7-linux-androideabi", "android", true, "arm", None),
            (
                "thumbv7neon-unknown-linux-gnueabihf",
                "linux",
                true,
                "arm",
                None,
            ),
            ("armv7a-none-eabi", "none", true, "arm", None),
            ("armv7r-none-eabi", "none", true, "arm", None),
            // M-profile -> portable backend; v6m/v7m/v8m.base use Plain mul16
            (
                "thumbv6m-none-eabi",
                "none",
                true,
                "portable",
                Some(Half::Plain),
            ),
            (
                "thumbv7m-none-eabi",
                "none",
                true,
                "portable",
                Some(Half::Plain),
            ),
            ("thumbv7em-none-eabi", "none", true, "portable", None),
            ("thumbv7em-none-eabihf", "none", true, "portable", None),
            (
                "thumbv8m.base-none-eabi",
                "none",
                true,
                "portable",
                Some(Half::Plain),
            ),
            ("thumbv8m.main-none-eabi", "none", true, "portable", None),
            ("thumbv8m.main-none-eabihf", "none", true, "portable", None),
            ("thumbv8.1m.main-none-eabi", "none", true, "portable", None),
            // Non-ELF ARMv7+ -> portable backend
            (
                "thumbv7a-pc-windows-msvc",
                "windows",
                true,
                "portable",
                None,
            ),
            ("armv7s-apple-ios", "ios", true, "portable", None),
            ("armv7k-apple-watchos", "watchos", true, "portable", None),
            // Pre-ARMv7 and unversioned ARM -> portable backend
            (
                "arm-unknown-linux-gnueabihf",
                "linux",
                true,
                "portable",
                None,
            ),
            (
                "arm-linux-androideabi",
                "android",
                true,
                "portable",
                Some(Half::Top),
            ),
            (
                "armv4t-none-eabi",
                "none",
                true,
                "portable",
                Some(Half::Top),
            ),
            (
                "armv5te-none-eabi",
                "none",
                true,
                "portable",
                Some(Half::Top),
            ),
            (
                "armel-unknown-linux-gnueabi",
                "linux",
                true,
                "portable",
                Some(Half::Top),
            ),
            // Big-endian -> portable backend
            (
                "armeb-unknown-linux-gnueabi",
                "linux",
                false,
                "portable",
                None,
            ),
            ("armebv7r-none-eabi", "none", false, "portable", None),
        ];

        for (target, os, little, want_backend, want_half) in cases {
            let got_backend = select_backend("arm", target, os, little, false, &|_| false);
            let got_half = poly1305_half("arm", target, os);
            assert_eq!(
                (got_backend, got_half),
                (want_backend, want_half),
                "target={target} os={os} little={little}"
            );
            // --cfg rind_portable always forces portable without changing half.
            let forced_backend = select_backend("arm", target, os, little, true, &|_| false);
            assert_eq!(forced_backend, "portable", "forced target={target}");
        }
    }
}
