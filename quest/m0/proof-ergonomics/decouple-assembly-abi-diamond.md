# [L] Break the cross-arch RindIsa.Proven to Abi assembly diamond

## Goal

Eliminate the five-layer cross-architecture Lean rebuild cascade (`RindIsa.Proven` -> `Rind.AssemblyAxiom` -> `Generated.{AssemblyLinked,VgLinked}` -> `Rind.<Arch>.Abi`, where editing one AArch64 assembly program invalidates `X86_64.Abi` and 837 modules across both architectures) and eliminate merge contention on central assembly-binding registries by:
1. Removing `import RindIsa.Proven` from `proofs/Rind/AssemblyAxiom.lean` so bindings pass their own program module's `Proven` witness directly, sharding `proofs/verified-garbage/RindIsa/Proven.lean` per architecture/family, and enforcing a completeness + uniqueness check guaranteeing every program referenced by any assembly axiom appears in the aggregate `rind-asm` list byte-compared against the release binary, exactly once per Rust path.
2. Splitting monolithic `proofs/Rind/<Arch>/Generated/AssemblyLinked.lean`, `Generated/VgLinked.lean`, and `Rind/<Arch>/Abi.lean` into per-family generated and ABI modules (`Generated/<Family>Linked.lean`, `Abi/<Family>.lean`) so importing one family's call axioms (such as `CtEqual` or `Sha2`) never drags in `MlDsa`, `SlhDsa`, `Rsa`, `AesOps`, or `ChaCha20`.
3. Splitting the flat central registries in `admin/vg-bridges` (21 commits in 14 days) and `admin/assembly-wrapper-bindings` (37 commits in 14 days) into per-family descriptors auto-discovered by the generators.

Non-goals: altering `CallDesc` / `SysV` / `Aapcs64` calling-convention rules ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)), weakening `#assembly_axiom` / `registered_program%` / `admin/prove bytes` symbol-byte verification, or changing any assembly routine's behavior.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` inner-loop & DAG audit): ✅ break all upstream Lean DAG hubs now before `m1` foundation signing (`HUMAN_REVIEWED_FOUNDATIONS` is currently empty, so restructuring ABI/program modules costs zero re-signing churn) (rejected: leaving upstream hubs bundled or splitting only a subset).

Evidence (reproducible from `git log --first-parent` and Lean import graph): `proofs/verified-garbage/RindIsa/Proven.lean` imports all 74 `RindIsa.AArch64.*` and `RindIsa.X86_64.*` program modules into one registry and was edited 65 times in 30 days (48 times in 14 days). Because `proofs/Rind/AssemblyAxiom.lean:4` does `public import RindIsa.Proven` solely for `registered_program%` lookup, every assembly edit cascades through `AssemblyAxiom` -> `Generated.{AssemblyLinked,VgLinked}` -> both `X86_64/Abi.lean` and `Aarch64/Abi.lean` (837 projected downstream modules). In addition, `admin/lean-translations:181` notes that any x86_64 translation importing `Abi` drags in every family's generated bindings, and `admin/vg-bridges` / `admin/assembly-wrapper-bindings` churned 21 and 37 times respectively in the last 14 days.

Implementation guidance:
1. **Decouple `RindIsa.Proven` from `Rind.AssemblyAxiom` while preserving axiom-to-bytes soundness**:
   - Shard `proofs/verified-garbage/RindIsa/Proven.lean` into per-architecture / per-family program registries (`RindIsa/Proven/<Arch>/<Family>.lean`), keeping a leaf aggregator `RindIsa/Proven.lean` (imported by `RindIsa/Main.lean` / `rind-asm`, never by `Rind.AssemblyAxiom`) that concatenates all shards and asserts uniqueness of every Rust path across shards.
   - Update `registered_program%` / `registered_sail_program%` in `proofs/Rind/AssemblyAxiom.lean` so they read the program witness from the caller's already-imported family shard (checking uniqueness within that shard) instead of `public import RindIsa.Proven`, removing `RindIsa.Proven` from `AssemblyAxiom.lean`'s imports entirely.
   - Add an explicit completeness and uniqueness check (run in `admin/prove bytes`, `admin/prove-bytes-test`, and `admin/ledger check`) verifying that **every** program referenced by any generated or hand-written assembly binding / `#assembly_axiom` is present in the aggregate `proven` list that `rind-asm` prints for release-binary byte comparison, **exactly once per Rust path**—so forgetting to wire a new shard into the aggregator or registering a duplicate path fails loudly before any proof can pass.
2. **Shard `Generated.{AssemblyLinked,VgLinked}` and `Rind/<Arch>/Abi.lean` per family**:
   - Update `admin/assembly-wrapper-bindings` and `admin/vg-bridges` to read declarative per-family specs (e.g., `admin/abi.d/<arch>/<family>.toml` or per-family Python data modules) and emit per-family modules `proofs/Rind/<Arch>/Generated/<Family>Linked.lean` and `Generated/Vg<Family>Linked.lean`.
   - Split `proofs/Rind/X86_64/Abi.lean` and `proofs/Rind/Aarch64/Abi.lean` into per-family `proofs/Rind/<Arch>/Abi/<Family>.lean` modules (retaining a small shared base module only for calling-convention definitions), updating each family's `FunsExternal.lean` and proof imports to import only its own `Abi/<Family>` module.
   - Update `admin/lean-translations` (removing the monolithic `Abi` fan-out workaround at line 181), `admin/vg-bridges --imports`, `admin/test-assembly-axioms*.lean`, and `admin/prove-bytes-test`.
3. **Verify**:
   - Confirm via static import-graph check that editing one AArch64 `RindIsa.AArch64.*` program module reaches zero `Rind.X86_64.*` modules and zero unrelated AArch64 families.
   - Add negative tests confirming that (a) a binding referencing a program shard omitted from the `rind-asm` aggregator fails the completeness check, and (b) two shards registering the same Rust path fail the uniqueness check.
   - Run `just prove lean --changed`, `admin/prove-bytes-test`, `admin/test-vg-binding`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean elaboration, `prove bytes`, and kernel replay run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Split monolithic AssemblyBoundary.lean into per-family boundary checks](/quest/m0/proof-ergonomics/split-assembly-boundary.md) - complementary sink-side split on the same assembly families
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - migrates bespoke `*Binding.lean` files onto `CallDesc` inside the sharded per-family ABI layout
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - shares closed family call rules over the sharded ABI modules
- [Split upstream Lean DAG hubs and enforce leaf-proof visibility hygiene](/quest/m0/proof-ergonomics/split-lean-upstream-hubs-and-visibility.md) - complementary upstream `FunsExternal`/`TypesExternal`/`Spec`/`Core` splits
