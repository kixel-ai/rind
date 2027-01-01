# [M] Discharge open theorem assumptions on ML-DSA and X-Wing rows

## Goal

Every pinned Lean theorem behind the 13 post-quantum entries currently held at `?` (`status = "assumed"`) across `benchmarks/verified/mldsa.toml` (6 entries: ML-DSA-44/65/87 verify and sign on `x86_64`, `aarch64`, and `portable`) and `benchmarks/verified/mlkem.toml` (7 entries: X-Wing keygen, encaps, and decaps across `x86_64`, `aarch64`, and `portable`) leaves zero `open_assumptions` under `admin/lean_dependencies.py`, upgrading all 13 entries from `?` to `✓` without loosening the checker.

Non-goals: loosening `open_assumptions` in `admin/lean_dependencies.py`, grounding `Rind.MlDsaSpec` against an upstream FIPS 204 spec (tracked in [ml-dsa](/quest/m2/tcb/spec-grounding/ml-dsa.md), which controls footnote `⁴` rather than `open_assumptions`), retiring `ReuseCache` atomics from Aeneas (tracked in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)), or discharging HPKE / x86_64 RSA-4096 open assumptions (split into [discharge-hpke-and-rsa4096-assumptions](/quest/m1/foundations/discharge-hpke-and-rsa4096-assumptions.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ plan dedicated open-assumption discharge quests for the 19 non-TLS-1.3 mainline entries (ML-DSA, X-Wing, HPKE, x86_64 RSA-4096) that [PR #3279](https://github.com/kixel-ai/rind/pull/3279) leaves behind when retiring [discharge-tls13-assumptions](/quest/m1/foundations/discharge-tls13-assumptions/README.md), splitting PQ (ML-DSA + X-Wing) from HPKE + RSA-4096 so both run in parallel (rejected: leaving 19 mainline PQ/HPKE/RSA-4096 rows orphaned at `?` with no quest).

Measured open assumptions in `benchmarks/lean-proofs/` on `main`:

1. **ML-DSA verify & sign (6 entries: `mldsa-{verify,sign}-{x86-64,aarch64,portable}`):**
   - `mldsa-verify-*`: open `_private.Rind.ReuseCache.TypesExternal.0.rind.reuseCache.Contract.Owns` hypothesis on `PublicKey` expansion cache. `MlDsaApi.new_{44,65,87}` are already pinned beside `verify_*` in `benchmarks/verified/mldsa.toml:6, 74, 165` and state the matching `Owned` fact, yet `admin/lean_dependencies.py`'s recorded evidence still lists `Contract.Owns` as proven by no theorem. Bridge `Owned` from `new_*` to `Contract.Owns` in `verify_*` (either by composing/unifying the predicate in Lean or teaching the checker's evidence to link `Owned` -> `Contract.Owns` without weakening `ReuseCache/TypesExternal.lean` or `open_assumptions`).
   - `mldsa-sign-*`: open `rind.<arch>.MlDsaSignApi.Signs` hypothesis. Pin the constructor theorem establishing `Signs` (`MlDsaKeyPair.{generate,from_seed}_*` or a dedicated bridging theorem over `KeyPair`) alongside `MlDsaSignApi.sign_*` in `benchmarks/verified/mldsa.toml`, mirroring how `MlDsaKeyPair` already achieves `✓` on `mldsa-keygen-*`.
2. **X-Wing keygen, encaps, and decaps (7 entries in `benchmarks/verified/mlkem.toml`):**
   - `xwing-keygen-x86-64` & `xwing-decaps-x86-64`: discharge `rind.x86_64.MlKemLayout.KeyPairProbe` (linking to the CPU-feature check already classified in `ENVIRONMENT` or pinning its witness theorem) and `rind.<arch>.XWing.KeyAs` (established by `XWingApi.{from_seed,keygen}`).
   - `xwing-encaps-{x86-64,aarch64,portable}`: discharge `rind.x86_64.MlKemLayout.EncapsProbe`, `rind.<arch>.XWing.EncapsAs`, and the open `FixedArray.filled` (25-item) claim over `rind.<arch>.mlkem.Array.Insts.RindMidMlkemFixedArray.filled` by proving the helper lemma or restructuring the X-Wing wrapper lemma so Aeneas's translation discharges it cleanly.
3. **Verify:**
   - Remove `status = "assumed"` from the discharged entries in `benchmarks/verified/mldsa.toml` and `benchmarks/verified/mlkem.toml`.
   - Run `just prove lean --changed`, `admin/bench-report check`, `admin/audit fix` (refreshing `ALGORITHMS.md`), and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [#2512](https://github.com/kixel-ai/rind/issues/2512) - original open-assumption tracking issue narrowed to TLS 1.3
- [Discharge open theorem assumptions on TLS 1.3 primitive rows](/quest/m1/foundations/discharge-tls13-assumptions/README.md) - sibling TLS 1.3 assumption-discharge quest (retiring in PR `#3279`)
- [Discharge open theorem assumptions on HPKE and x86_64 RSA-4096 rows](/quest/m1/foundations/discharge-hpke-and-rsa4096-assumptions.md) - parallel quest covering the remaining 6 non-TLS open-assumption entries
- [ML-DSA's FIPS 204 spec is grounded in a publicly maintained upstream spec](/quest/m2/tcb/spec-grounding/ml-dsa.md) - tracks retiring footnote `⁴` once an audited upstream FIPS 204 spec exists
