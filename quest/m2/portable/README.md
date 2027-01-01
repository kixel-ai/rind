# Prove the single pure-Rust portable backend (64-bit limbs) end to end

## Goal

Every mainline algorithm `rind` exports earns `✓` on the 64-bit-limb `portable` backend (`low::portable` + `low::generic`, matching `ALGORITHMS.md`'s `portable` column—covering 64-bit portable targets and `wasm32` built with `wide-arithmetic`, `docs/platforms.md:133-136`, plus 32-bit `portable` X25519 parity alongside already-proven 32-bit Ed25519/ChaCha20-Poly1305/SHA-2), closing all remaining blank `portable` cells in `ALGORITHMS.md` (`VISION.md` North Star #1).

Non-goals: reviving bespoke cold-tier assembly (`m3` was retired on 2026-12-27), writing custom ISA models for `armv7`/`wasm32`/`riscv`, proving 32-bit-limb (`limb32`) NIST curves or 32-bit-limb RSA (per the 2026-12-30 `fuzz-portable-limb32` decision keeping `limb32` covered by fuzz replay rather than Lean proofs for now), blocking hot-tier [correctness-announcement](/quest/m2/correctness-announcement.md) or [m4/c-abi](/quest/m4/c-abi/README.md) (this is a sibling epic in `m2/` outside `m2/verified/`), or proving `RsaGenerate` while blocked on upstream Aeneas ([aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ restore explicit proof ownership for the single `portable` backend in `m2/portable/` (as a sibling epic beside `m2/verified/` so it does not widen the hot-tier-only gate on [correctness-announcement](/quest/m2/correctness-announcement.md) or [m4/c-abi](/quest/m4/c-abi/README.md)), splitting into three parallel `[M]` quests by family.

The three children (`symmetric-kdf-and-hpke`, `nist-curves-and-x25519-32bit`, and `rsa`) are independent and can land in parallel once [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md) freezes the pre-1.0 API.
