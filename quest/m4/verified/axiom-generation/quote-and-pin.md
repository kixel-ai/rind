# [M] Vale's, SAW's, and NSym's axioms quote the statements they restate

## Goal

Each axiom restating a theorem from one of these sources quotes, in its docstring, the precondition and postcondition it restates, as hand models quote the Rust they model:

- a Vale procedure (`X86_64/ValeAesGcm`, 5);
- aws-lc-verification's SAW proof of the x86_64 AVX SHA-512 routine (`X86_64/AwsLc`'s `compress_avx_spec`);
- aws-lc-verification's NSym proof of aarch64 SHA-512 (`Aarch64/AwsLc`, 1).

`admin/prove` fails when a quote no longer matches the source at its pinned revision, or when the cited procedure or theorem isn't the routine the wrapper calls. Whether the Lean says no more than the quote stays with review. Generating these was rejected (2026-12-04, /quest-plan), since it would take an F*, a SAW, and an NSym parser for 7 axioms.

## Plan

- rind vendors none of these statements today: `admin/import-hacl` copies only Vale's printed `.S` files, and nothing imports aws-lc-verification. Vendor the cited `.vaf` and spec files byte for byte at their pins, statements only, the way `admin/import-dalek` vendors BAIF's specs, so the check runs offline.
- Reuse `admin/prove`'s quote check for hand models (`check_quote`), pointed at the vendored files.
- Add these axioms' files to `admin/ledger`'s groups as a quoted group.
- A negative test shows the check fails on a quote edited away from the source, and on a citation of another procedure in the same file.
