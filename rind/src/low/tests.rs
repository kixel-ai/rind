// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ld64 splits a Mach-O object into atoms at each CFI frame, and can
// dead-strip one that is reached only by branches with no relocation, such as
// a routine joined into another's naked function.
#[test]
fn apple_routines_open_one_cfi_frame() {
    fn visit(dir: &std::path::Path, files: &mut usize) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                visit(&path, files);
            } else if path.to_str().unwrap().ends_with(".apple.s") {
                let text = std::fs::read_to_string(&path).unwrap();
                let frames = text
                    .lines()
                    .filter(|line| line.trim() == ".cfi_startproc")
                    .count();
                assert!(frames <= 1, "{}: {frames} CFI frames", path.display());
                *files += 1;
            }
        }
    }

    let mut files = 0;
    visit(
        concat!(env!("CARGO_MANIFEST_DIR"), "/src/low").as_ref(),
        &mut files,
    );
    assert_ne!(files, 0);
}

// A source with `unsafe` checks its preconditions in every build, so a
// release binary's soundness never rests on its callers.
#[test]
fn no_debug_assert_beside_unsafe() {
    fn visit(dir: &std::path::Path, found: &mut Vec<String>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                visit(&path, found);
            } else if path.extension().is_some_and(|e| e == "rs") {
                let text = std::fs::read_to_string(&path).unwrap();
                // Spelled apart, so this file does not match itself.
                let debug = ["debug", "_assert"].concat();
                let asserts = ["!", "_eq!", "_ne!"]
                    .iter()
                    .any(|bang| text.contains(&format!("{debug}{bang}")));
                let unsafe_ = [
                    "unsafe {",
                    "unsafe fn",
                    "unsafe extern",
                    "unsafe(",
                    "unsafe impl",
                ]
                .iter()
                .any(|word| {
                    // `Zeroable` claims a layout, with no caller to check.
                    text.lines()
                        .any(|line| line.contains(word) && !line.contains("Zeroable for "))
                });
                if asserts && unsafe_ {
                    found.push(path.display().to_string());
                }
            }
        }
    }

    let mut found = Vec::new();
    visit(
        concat!(env!("CARGO_MANIFEST_DIR"), "/src/low").as_ref(),
        &mut found,
    );
    assert!(
        found.is_empty(),
        "debug assertions beside `unsafe`: {found:?}"
    );
}

// In rustfmt output only the top-level module's closing brace is flush
// left. Keep scanning after it, since production items can follow tests.
fn uses_black_box(text: &str) -> bool {
    let mut lines = text.lines().peekable();
    while let Some(line) = lines.next() {
        if line == "#[cfg(test)]"
            && matches!(
                lines.peek().copied(),
                Some("mod test {" | "mod tests {" | "pub(super) mod tests {")
            )
        {
            assert!(lines.any(|line| line == "}"), "unterminated test module");
        } else if line.contains("black_box") {
            return true;
        }
    }
    false
}

#[test]
fn black_box_scanner_keeps_code_after_test_modules() {
    let pkcs1 = include_str!("../high/pkcs1.rs");
    let ed25519 = include_str!("../mid/ed25519.rs");
    assert!(pkcs1.contains("#[cfg(test)]\nmod tests {"));
    assert!(ed25519.contains("#[cfg(test)]\nmod test {"));
    assert!(!uses_black_box(pkcs1));
    assert!(!uses_black_box(ed25519));

    for header in ["mod test", "mod tests", "pub(super) mod tests"] {
        let module = format!("{header} {{\n    fn check() {{\n        black_box(0);\n    }}\n}}");
        assert!(uses_black_box(&module));
        let tests = format!("#[cfg(test)]\n{module}");
        assert!(!uses_black_box(&tests));
        assert!(uses_black_box(&format!(
            "{tests}\nfn shipped() {{\n    black_box(1);\n}}"
        )));
    }
}

// `ct::opaque` hides a value in its register. The standard library's hint is
// best-effort and works through memory, so no shipped code may rely on it.
#[test]
fn no_black_box_outside_the_barrier() {
    fn visit(dir: &std::path::Path, files: &mut usize, found: &mut Vec<String>) {
        // The barriers' own fallbacks, and the harnesses of the constant-time
        // checks, which only test builds compile.
        const ALLOWED: [&str; 6] = [
            "low/ct.rs",
            "low/ct_binsec.rs",
            "low/ct_qemu.rs",
            "low/generic/hide.rs",
            "low/vartime_planted.rs",
            "low/x86_64/ct_sde.rs",
        ];
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_str().unwrap();
            if path.is_dir() {
                if name != "test" {
                    visit(&path, files, found);
                }
            } else if name.ends_with(".rs")
                && !matches!(name, "test.rs" | "tests.rs" | "poly1305_test.rs")
                && !ALLOWED.iter().any(|allowed| path.ends_with(allowed))
            {
                let text = std::fs::read_to_string(&path).unwrap();
                *files += 1;
                if uses_black_box(&text) {
                    found.push(path.display().to_string());
                }
            }
        }
    }

    let (mut files, mut found) = (0, Vec::new());
    visit(
        concat!(env!("CARGO_MANIFEST_DIR"), "/src").as_ref(),
        &mut files,
        &mut found,
    );
    assert_ne!(files, 0);
    assert!(
        found.is_empty(),
        "`black_box` in shipped code, for `low::ct::opaque`: {found:?}"
    );
}

/// Each wrapper that takes slices refuses mismatched ones, by panicking
/// before its assembly runs. CI runs this in release builds too, where a
/// debug assertion would not fire.
#[test]
fn wrappers_refuse_mismatched_slices() {
    let mut cases: Vec<(&str, fn())> = vec![
        ("mont_mul", || {
            super::mont_mul(&mut [0; 4], &[0; 4], &[0; 3], &[1; 4], 1)
        }),
        ("mont_sqr", || {
            super::mont_sqr(&mut [0; 3], &[0; 4], &[1; 4], 1)
        }),
        ("mont_mul, 1 word", || {
            super::mont_mul(&mut [0; 1], &[0; 1], &[], &[1; 1], 1)
        }),
        ("sha1", || {
            super::sha1_compress_blocks(&mut [0; 5], &[0; 63])
        }),
        ("sha256", || {
            super::sha256_compress_blocks(&mut [0; 8], &[0; 65])
        }),
        ("sha512", || {
            super::sha512_compress_blocks(&mut [0; 8], &[0; 127])
        }),
    ];

    #[cfg(rind_backend = "x86_64")]
    {
        use super::x86_64::*;
        cases.extend::<[(&str, fn()); _]>([
            ("mux", || {
                bignum_mux::bignum_mux(1, &mut [0; 4], &[0; 4], &[0; 3])
            }),
            ("copy_row", || {
                bignum_copy_row_from_table::bignum_copy_row_from_table(
                    &mut [0; 4],
                    &[0; 15],
                    4,
                    4,
                    0,
                )
            }),
            ("modadd", || {
                bignum_modadd::bignum_modadd(&mut [0; 4], &[0; 4], &[0; 4], &[1; 3])
            }),
            ("modsub", || {
                bignum_modsub::bignum_modsub(&mut [0; 4], &[0; 3], &[0; 4], &[1; 4])
            }),
            ("modinv", || {
                bignum_modinv::bignum_modinv(&mut [0; 4], &[0; 4], &[1; 4], &mut [0; 11])
            }),
            ("montmul", || {
                bignum_montmul::bignum_montmul(&mut [0; 4], &[0; 4], &[0; 3], &[1; 4])
            }),
            ("demont", || {
                bignum_demont::bignum_demont(&mut [0; 4], &[0; 3], &[1; 4])
            }),
            ("montifier", || {
                bignum_montifier::bignum_montifier(&mut [0; 4], &[1; 4], &mut [0; 3])
            }),
            ("montredc", || {
                bignum_montredc::bignum_montredc(&mut [0; 4], &[0; 8], &[1; 3], 1)
            }),
            ("mul", || {
                bignum_mul::bignum_mul(&mut [0; 7], &[0; 4], &[0; 4])
            }),
            ("emontredc_8n", || {
                bignum_emontredc_8n::bignum_emontredc_8n(&mut [0; 8], &[1; 4], 1);
            }),
            ("optsub", || {
                bignum_optsub::bignum_optsub(&mut [0; 4], &[0; 4], &[0; 3], 1)
            }),
            ("negmodinv", || {
                bignum_negmodinv::bignum_negmodinv(&mut [0; 4], &[1; 3])
            }),
            ("coprime", || {
                bignum_coprime::bignum_coprime(&[1; 4], &[1; 4], &mut [0; 7]);
            }),
            ("kmul_16_32", || {
                bignum_kmul_16_32::bignum_kmul_16_32(&mut [0; 32], &[0; 16], &[0; 15], &mut [0; 32])
            }),
            ("kmul_32_64", || {
                bignum_kmul_32_64::bignum_kmul_32_64(&mut [0; 63], &[0; 32], &[0; 32], &mut [0; 96])
            }),
            ("ksqr_16_32", || {
                bignum_ksqr_16_32::bignum_ksqr_16_32(&mut [0; 32], &[0; 15], &mut [0; 24])
            }),
            ("ksqr_32_64", || {
                bignum_ksqr_32_64::bignum_ksqr_32_64(&mut [0; 64], &[0; 31], &mut [0; 72])
            }),
            ("mont_exp", || {
                mont_exp::mont_exp(&mut [0; 4], &[0; 4], &[0; 3], &[1], &[1; 4], 1)
            }),
            ("rej_uniform", || {
                mlkem_rej_uniform_vartime::mlkem_rej_uniform_vartime(
                    &mut crate::low::MlkemPoly([0; 256]),
                    &[0; 13],
                    &[0; 4096],
                );
            }),
        ]);
        if let Some(v) = sha3_keccak8_f1600::Interleaved::new(&[[0; 25]; 8], 8) {
            for (j, len) in [(8, 8), (0, 208), (0, 12)] {
                let refused = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
                    v.store(j, &mut [0; 208][..len]);
                }));
                assert!(refused.is_err(), "stored {len} bytes of state {j}");
            }
            for len in [0, 136, 200] {
                v.store(7, &mut [0; 208][..len]);
            }
        }
    }

    #[cfg(rind_backend = "aarch64")]
    {
        use super::aarch64::*;
        cases.extend::<[(&str, fn()); _]>([
            ("mux", || {
                bignum_mux::bignum_mux(1, &mut [0; 4], &[0; 4], &[0; 3])
            }),
            ("copy_row", || {
                bignum_copy_row_from_table::bignum_copy_row_from_table(
                    &mut [0; 4],
                    &[0; 15],
                    4,
                    4,
                    0,
                )
            }),
            ("copy_row_8n", || {
                bignum_copy_row_from_table_8n::bignum_copy_row_from_table_8n(
                    &mut [0; 8],
                    &[0; 31],
                    4,
                    8,
                    0,
                )
            }),
            ("copy_row_16", || {
                bignum_copy_row_from_table_16::bignum_copy_row_from_table_16(
                    &mut [0; 16],
                    &[0; 63],
                    4,
                    0,
                )
            }),
            ("copy_row_32", || {
                bignum_copy_row_from_table_32::bignum_copy_row_from_table_32(
                    &mut [0; 32],
                    &[0; 127],
                    4,
                    0,
                )
            }),
            ("modadd", || {
                bignum_modadd::bignum_modadd(&mut [0; 4], &[0; 4], &[0; 4], &[1; 3])
            }),
            ("modsub", || {
                bignum_modsub::bignum_modsub(&mut [0; 4], &[0; 3], &[0; 4], &[1; 4])
            }),
            ("modinv", || {
                bignum_modinv::bignum_modinv(&mut [0; 4], &[0; 4], &[1; 4], &mut [0; 11])
            }),
            ("montmul", || {
                bignum_montmul::bignum_montmul(&mut [0; 4], &[0; 4], &[0; 3], &[1; 4])
            }),
            ("montsqr", || {
                bignum_montsqr::bignum_montsqr(&mut [0; 4], &[0; 3], &[1; 4])
            }),
            ("demont", || {
                bignum_demont::bignum_demont(&mut [0; 4], &[0; 3], &[1; 4])
            }),
            ("montifier", || {
                bignum_montifier::bignum_montifier(&mut [0; 4], &[1; 4], &mut [0; 3])
            }),
            ("montredc", || {
                bignum_montredc::bignum_montredc(&mut [0; 4], &[0; 8], &[1; 3], 1)
            }),
            ("mul", || {
                bignum_mul::bignum_mul(&mut [0; 7], &[0; 4], &[0; 4])
            }),
            ("optsub", || {
                bignum_optsub::bignum_optsub(&mut [0; 4], &[0; 4], &[0; 3], 1)
            }),
            ("negmodinv", || {
                bignum_negmodinv::bignum_negmodinv(&mut [0; 4], &[1; 3])
            }),
            ("coprime", || {
                bignum_coprime::bignum_coprime(&[1; 4], &[1; 4], &mut [0; 7]);
            }),
            ("mlkem_rej_uniform", || {
                mlkem_rej_uniform_vartime::mlkem_rej_uniform_vartime(
                    &mut crate::low::MlkemPoly([0; 256]),
                    &[0; 36],
                    &[0; 4096],
                );
            }),
        ]);
        #[cfg(feature = "ml-dsa")]
        cases.push(("rej_uniform", || {
            mldsa_rej_uniform_vartime::mldsa_rej_uniform_vartime(
                &mut [0; 256],
                &[0; 23],
                &[0; 256],
            );
        }));
    }

    let accepted: Vec<_> = cases
        .iter()
        .filter(|(_, call)| std::panic::catch_unwind(call).is_ok())
        .map(|(name, _)| *name)
        .collect();
    assert!(
        accepted.is_empty(),
        "ran with mismatched arguments: {accepted:?}"
    );
}
