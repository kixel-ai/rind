# [M] An edit to one algorithm rebuilds only its own armv7 proofs

## Goal

armv7's Aeneas translation, `proofs/Rind/Armv7/{Types,Funs}.lean`, is still one per target, so a one-line comment in `rind/src/mid/p256.rs` re-elaborates all 64 armv7 modules above it (412 CPU-s on a 24-core host, [kixel-ai/rind#1825](https://github.com/kixel-ai/rind/pull/1825)), while x86_64 and aarch64 rebuild only their NIST and cross-curve families. Split armv7's translation into the same `extract_family` families x86_64 and aarch64 use where armv7 translates that Rust (its curves through curve25519-dalek and P-256, its AEADs, and its hashes stay in the target), so such an edit rebuilds only the family it touches and the proofs importing it.

Non-goals: changing any proof statement or axiom, or splitting the portable and MCU translations, whose proofs are few.

## Plan

- Follow [kixel-ai/rind#1825](https://github.com/kixel-ai/rind/pull/1825)'s pattern: `extract_family armv7 Armv7 <Family>`, `family_lean` (passing sibling families a family sits above), the family's `{Types,Funs}External.lean`, and `admin/lean-translations` cases.
- The armv7 copies `admin/prove` writes from x86_64 proofs currently strip the family imports and opens (`s/Rind\.Armv7\.\(Curve25519\|Nist\|Curves\)\.Funs$/.../`); drop those rewrites for each family armv7 gains.
- Measure the same one-line `p256.rs` comment before and after, reporting re-elaborated armv7 modules and their CPU seconds.

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - the epic this speeds up
