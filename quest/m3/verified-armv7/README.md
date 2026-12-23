# armv7 is proven (`?` until an audited AArch32 ISA exists)

## Goal

Every operation rind exports has Aeneas/assembly proof coverage on 32-bit Arm (with and without NEON and the crypto extension), registered in `benchmarks/verified.toml` as `?` (`status = "assumed"`) until an audited AArch32 ISA foundation (such as Arm ASL via `asl_to_sail` in [hol-light-to-lean-armv7](/quest/m3/verified/hol-light-to-lean-armv7.md)) replaces Rind's unaudited AArch32 HOL Light model in `thirdparty/s2n-bignum/aarch32/`.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ stop expanding Rind's unaudited `thirdparty/s2n-bignum/aarch32/` HOL Light model with new assembly proofs or new instruction semantics, keep existing armv7 rows at `?` (never `✓`, per `AGENTS.md`), and park further armv7 assembly verification on an audited AArch32 ISA foundation (`asl_to_sail`) in [hol-light-to-lean-armv7](/quest/m3/verified/hol-light-to-lean-armv7.md) (rejected: continuing to expand Rind's unaudited AArch32 HOL Light model or claiming `✓` over it; dropping armv7 quests outright).

- Remaining armv7 work here focuses on Aeneas Rust composition (such as connecting shared portable lane proofs in `aes-modes-cells.md`) without adding new instructions or new assembly proofs to `thirdparty/s2n-bignum/aarch32/` and without hand-restating subroutine contracts as raw Lean axioms.
- Add an armv7 `benchmarks/verified.toml` cell as `status = "assumed"` (`?`) citing the unaudited AArch32 HOL Light model (and any ungrounded specs) once the proof covers every CPU tier the cell represents.
- Upstream: offering this work to awslabs/s2n-bignum belongs to [upstream-reports](/quest/m5/upstream-reports.md); this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).
