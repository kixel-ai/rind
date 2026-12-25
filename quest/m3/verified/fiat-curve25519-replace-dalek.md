# [XL] Replace curve25519-dalek on portable/armv7 with Lean-proven fiat-crypto

## Goal

Replace `curve25519-dalek` on `portable` and `armv7` with `rind`'s own X25519 and Ed25519 implementation built on `admin/import-fiat`'s audited `fiat-crypto 0.3.0` (`curve25519_{32,64}` and `curve25519_scalar_{32,64}`), sharing `rind/src/mid/ed25519.rs` (including `half_size` verification) across all 4 backends, proving portable/armv7 X25519 and Ed25519 in Lean via Aeneas (upgrading portable X25519, Ed25519, and portable X-Wing's X25519 leg from `?` to `✓`), migrating `proofs/Rind/X25519Ladder.lean` and `proofs/Rind/VgCurve25519.lean` off BAIF's libraries, and then deleting `curve25519-dalek`, its 11 `cargo-vet` exemptions, dev-profile overrides, `x86_64-unknown-none` `RUSTFLAGS` workaround, and the vendored BAIF proof trees (`proofs/curve25519-dalek/` and `proofs/elliptic-curve/`).

Non-goals: removing BoringSSL's `x25519_NEON` assembly on NEON-capable `armv7` (kept for shared-secret speed), breaking or weakening any existing `x86_64`/`aarch64`/`armv7`/`portable`/`Mcu` proof, or regressing any published portable/armv7 Curve25519/Ed25519 row past `1.20×` of `rind`'s current `curve25519-dalek` baseline.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit; refined in review): ✅ replace `curve25519-dalek` with `fiat-crypto` + Lean proofs in `m3/verified/`, gated on a spike keeping every published row ≤ `1.20×` of current `curve25519-dalek` and translating cleanly (it did: "Spike result" below), and re-ground `X25519Ladder.lean` / `VgCurve25519.lean` off BAIF's Lean libraries before deleting `proofs/curve25519-dalek/` and `proofs/elliptic-curve/` (rejected: shipping unproven code first; deleting BAIF's Lean libraries while x86_64 proofs still import them; keeping `curve25519-dalek` and BAIF's `?` proofs permanently).

### Spike result (2026-12-25): go

A prototype of the 9 hooks over the pinned `curve25519_{32,64}` and `curve25519_scalar_{32,64}`, with `portable` and `armv7` on `mid/ed25519.rs` and `mid/half_size`, kept every published row under the 1.20× bar. It is [`spike/fiat25519-prototype`](https://github.com/steelhead99x/rind/tree/spike/fiat25519-prototype) on a fork, not for merge: `rind/src/low/generic/curve25519_fiat.rs`, with its tables written by `rind-spike/tables.py`.

Time over today's `curve25519-dalek` (below 1 is faster), medians of interleaved runs on one core, by a small timer over rind's public API rather than `rind-bench`:

| Operation | Zen 5, portable, 64-bit limbs | Zen 5, portable, 32-bit limbs | Cortex-A76, portable, 64-bit limbs | Cortex-A76, `armv7` |
|---|---|---|---|---|
| `x25519-keygen` | 0.85 | 1.05 | 0.97 | 0.91 |
| `x25519-ecdh` | 0.83 | 0.98 | 0.91 | 0.96 |
| `x25519-ecdh-stored` | 0.83 | 0.97 | 0.90 | 1.00 (NEON ladder in both) |
| `ed25519-keygen` | 0.85 | 1.04 | 0.96 | 0.92 |
| `ed25519-sign` | 0.86 | 1.06 | 0.97 | 0.96 |
| `ed25519-verify` | 1.02 | 0.93 | 0.73 | 0.82 |
| loading an Ed25519 public key (no published row) | 0.89 | 1.43 | 1.03 | 1.04 |

For context, over `aws-lc-rs`, which runs its assembly on the 64-bit hosts, the prototype takes 1.15× (verify) to 2.0× on Zen 5 and 1.15× (verify) to 3.3× on Cortex-A76 with 64-bit limbs, and 0.44× to 0.74× on `armv7`.

- **Tables:** the comb is dalek's shape, 32 × 8 affine entries, 30,720 bytes at either limb width. Verification's two 64-entry tables, of `B` and `[2^128]B`, take 15,360 bytes against dalek's 7,680.
- **Code size:** the timer's `.text` grows by 112 KB on x86_64 with 64-bit limbs, 25 KB with 32-bit limbs, and 20 KB on `armv7`, mostly the field operations inlined into every point formula: `edwards25519_msm` alone is 60 KB and the comb multiplication 43 KB on x86_64. Bound that before landing.
- **Translation:** Charon and Aeneas translate all 9 hooks and `half_size::split` at both widths. As for `armv7`'s P-256, P-384 and P-521, fiat's own routines stay opaque behind contracts, 9 field and 2 scalar ones here, since Aeneas cannot translate the nested `&mut` of fiat's `IndexConst` helper. Everything else external already has a model in `Rind.Core` or is `low::ct`'s opaque barrier, so no new hand-model is needed.
- **Lean:** the translated Lean builds with Lean 4.36.0: the 64-bit `Funs` in 87 s, the 32-bit one in 340 s. The 32-bit one first needs `maxHeartbeats 0`, since its comb table, one array of 7,680 `u32` literals, exceeds the 1,000,000 heartbeats Aeneas writes. Split that table into several statics before landing, to keep both the limit and the build time.
- **Two shapes to keep:** a `while` loop with a short-circuit `&&` over the digit arrays does not translate inside `edwards25519_msm`, so keep `top` a function of its own as `low/generic/edwards25519_msm.rs` does. The signed radix-16 recoding of a secret scalar must use `wrapping_*`, or a debug build's overflow checks branch on its digits. `admin/ctgrind unit 25519` passes at both widths on x86_64.
- **Tests:** the Ed25519 and X25519 tests of `rind`, `rind-tests`, `rind-ring` and `rind-aws-lc-rs` pass at both widths, with Wycheproof, ACVP, and the CCTV edge cases whose verdicts must match aws-lc's. `rind`'s own also pass on `armv7` under qemu.

### Implementation

1. **Import `fiat-crypto` modules and unify onto `mid/ed25519.rs`**:
   - Add `curve25519` and `curve25519_scalar` to `admin/import-fiat` (`MODULES` and `PROVEN_SOURCES` hashes at pinned `REV = 67316f05...`), regenerating `rind/src/low/generic/fiat/curve25519_{32,64}.rs` and `curve25519_scalar_{32,64}.rs` with CT `opaque` barriers and `wrapping_*`.
   - Implement the 9 `low::` hooks (`curve25519_x25519`, `curve25519_x25519base`, `edwards25519_decode`, `edwards25519_scalarmulbase` with the fixed-base Edwards comb validated in the spike, `edwards25519_msm`, `bignum_mul_p25519`, `bignum_neg_p25519`, `bignum_mod_n25519`, `bignum_madd_n25519`) in `rind/src/low/portable/`, retaining `low/arm/curve25519.rs`'s `x25519_NEON` dispatch on NEON `armv7`.
   - Switch `portable` and `armv7` onto `rind/src/mid/ed25519.rs` (sharing `mid/half_size` verification), deleting `rind/src/mid/portable/ed25519.rs` and `rind/src/mid/portable/edwards25519.rs`.
2. **Prove portable and armv7 X25519 / Ed25519 in Lean via Aeneas**:
   - Prove the Montgomery ladder, Edwards decoding/addition/comb/MSM, and scalar reduction over audited `fiat-crypto` field/scalar axioms (following the portable P-256/P-384/P-521 pattern), reusing `Rind/Ed25519.lean`, `Rind/Ed25519Group.lean`, and `Rind/X86_64/X25519Agreement.lean`.
   - Update `benchmarks/verified.toml` (upgrading portable X25519, Ed25519, and X-Wing's X25519 leg from `?` to `✓` once grounded solely on audited foundations) and update `quest/m3/README.md` and `quest/m3/verified/README.md` to retire the BAIF `?` note.
3. **Decouple existing x86_64/Mcu proofs from BAIF's Lean libraries**:
   - Re-ground `proofs/Rind/X25519Ladder.lean` (currently importing `Proofs.Curve25519.X25519`, `Proofs.Curve25519.Basic`, and `EllipticCurve.Montgomery.Ladder.Lemmas`) and `proofs/Rind/VgCurve25519.lean` (currently importing `Proofs.Curve25519.X25519` and `X25519Ladder`) onto `Rind`'s own Montgomery ladder / RFC 7748 theorems proved in step 2 (without weakening any theorem or adding `HUMAN_REVIEWED_FOUNDATIONS`), keeping downstream `VgEd25519`, `X86_64/VgCurve25519`, `X86_64/S2nCurve25519`, `X86_64/Poly1305Scalar`, `X86_64/AesCbcVaesFfi`, and `Mcu/HChaCha20` green.
4. **Delete `curve25519-dalek` and BAIF proof infrastructure**:
   - Remove `curve25519-dalek` from `rind/Cargo.toml` (dep + dev-dep; move the Ed25519 torsion unit test and `fuzz/` small-order check onto `rind`'s own constants/helpers or `aws-lc-rs`/`ed25519-dalek` dev-dep where needed) and `fuzz/Cargo.toml`.
   - Delete the 11 `cargo-vet` exemptions in `supply-chain/config.toml` (`curve25519-dalek`, `curve25519-dalek-derive`, `digest`, `block-buffer`, `crypto-common`, `const-oid`, `cmov`, `ctutils`, `hybrid-array`, `typenum`, `zeroize_derive` — keeping only those still pulled by `[policy.rind]`, verified by `cargo vet`).
   - Delete `[profile.dev.package.curve25519-dalek]` and `[profile.dev.package.subtle]` from root `Cargo.toml:79-85`, and remove the `x86_64-unknown-none` `curve25519_dalek_backend="serial"` workaround from `UPSTREAM.md` and CI.
   - Only after step 3 verifies zero remaining imports into `Proofs.Curve25519.*`, `Curve25519Dalek.*`, or `EllipticCurve.*`, delete `proofs/curve25519-dalek/`, `proofs/elliptic-curve/`, `proofs/docs/curve25519-dalek.md`, `proofs/Rind/Dalek.lean`, `proofs/Rind/Armv7/Dalek.lean`, `proofs/Rind/DalekEdwards.lean`, `admin/import-dalek`, `admin/dalek-closure`, and the `dalek` / `elliptic-curve` entries from `proofs/lakefile.toml` and `admin/prove`.
5. **Verify**:
   - Run `admin/import-fiat --check-proofs`, `just prove lean --changed` (plus full `admin/prove lean` to verify x86_64/Mcu/portable/armv7 all replay cleanly), `just ci`, `just portable`, `just armv7`, `just wasm`, `just powerset`, and constant-time checks (`admin/ctgrind`, `admin/ct-qemu`, `admin/ct-vartime`).

## Related

- [Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) - removes `rind`'s other portable/armv7 dependencies
- [kixel-ai/rind#2851](https://github.com/kixel-ai/rind/pull/2851) - draft PR isolating `curve25519-dalek` out of armv7's NIST agreement statements
