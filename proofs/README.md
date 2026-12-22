# Proofs of rind's Rust

Lean proofs that rind's own Rust computes its specified result, composed with
the published proofs of the routines it imports, so that an operation's whole
computation is proven. [Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust to Lean, and
the theorems are about that translation.

`sh/subshell.sh prove -- admin/prove`, which needs x86_64 Linux with
AVX2 (aarch64 macOS and native x86_64 Windows run `admin/prove lean`, as
[TESTING.md](../TESTING.md) describes), translates the Rust and checks
every proof against the translation, after the HOL Light proofs below and
`admin/prove bytes`, which checks that each imported routine those proofs
build on, from s2n-bignum, Vale, and aws-lc, is in rind's build the object
code its own proof is about. For x86_64's `bignum_mul_p521`, `admin/prove lean`
checks the HOL Light object and the built inline block against the two
programs of [the equivalence proof](Rind/X86_64/MulP521.lean).
The `prove` workflow checks the proofs on Sundays at 18:00 UTC. A push to main that changes
their inputs checks the HOL Light proofs, and the Lean proofs only when it
lands a release PR. Pushes reuse matching passes. On a miss, the
self-hosted Lean job runs strict `admin/prove lean`, including fresh kernel
replay and the compiled axiom audit. A failure alerts and blocks publication
of the affected release. While editing a proof, `admin/prove lean
Rind.X86_64.AesGcm` (any Lean modules) builds only those modules and what they
import. It runs the translation and copy checks for the selected architectures.
The special target `RindIsa.Rust` runs [all RindIsa ELF checks](#release-rust).
Use bare `admin/prove lean` for the full suite, including Rust quotation checks,
fresh kernel replay, and a transitive audit of compiled axiom dependencies.
The weekly `admin/prove external-kernels` checks Rind roots with nanoda,
excluding the VG registration audits and their importers. Vendored modules
and ArmPilot are never roots. Exports include dependencies of the selected roots.
The same job checks each export whose axioms are a subset of `propext`,
`Classical.choice` and `Quot.sound` with [con-leche](https://github.com/leanprover/con-leche)
in verified mode. This includes axiom-free exports. Each must pass both kernels.
The audit and nanoda still check every export containing a reviewed pin or
a `bv_decide` certificate. Eligibility is per batch, including extra roots
and batches split after a resource limit. Proof marks are unchanged.
See the [external kernel evaluation](../admin/kernel-bench/README.md) for the
fixture and root-group results for con-leche and lean4lean.

`lakefile.toml` turns on Lake's artifact cache, which lives in the Lean
toolchain's directory under `~/.elan` and every checkout of a user shares, so
a new worktree hard-links, or across filesystems copies, the Mathlib and
Aeneas builds and the unchanged modules another checkout already fetched or
built rather than unpacking or building its own, `spec-server`'s compiled
objects and binary included. Lake finds that directory through elan, as in
the `prove` dev shell: a toolchain's `lake` run without elan on `PATH` keeps
a second cache in `~/.cache/lake` instead, unless `LAKE_CACHE_DIR` names the
first. The cache outlives the worktrees: uninstalling the old toolchain
after a bump with `elan toolchain uninstall` drops it, and `lake cache clean`
in `proofs/` empties it at any time, since each checkout keeps its own links
and its next build puts them back.

## TCB & Axiom Ledger

A Lean theorem here is as good as everything it trusts. Beyond Lean's kernel
and the lemmas Mathlib and Aeneas prove:

| Trusted | For | What checks it |
|---|---|---|
| Elaborators and tactics, Lean's, Mathlib's, Aeneas's, and `proofs/`'s own, which run arbitrary code | each declaration they add passed the kernel, since `#print axioms` and `Axioms.lean` read the environment they built | `admin/prove lean` replays the declarations of `Rind` and of the vendored dalek and VG modules it imports through a fresh kernel (`admin/kernel-replay.lean`), after checking the replay rejects `KernelReplayFixture.lean`'s theorem that skipped the kernel. It follows compiled types and bodies into imported modules and always rejects `sorryAx`. Beyond Lean's own axioms and the [reviewed allowlist](allowed-axioms.jsonl), the audit and [`#bv_axioms`](Rind/BvAxioms.lean) require both a name containing `._native.bv_decide.ax_` exactly once and the statement `@Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr exprDef certDef) true` with two constant arguments. That checks the claim's shape; [the certificate check](#bv_decide-certificates) then checks each certificate with cake_lpr. The kernel checks each safe definition and theorem, and only the type of each axiom, which the `Axioms.lean` pins bound, `bv_decide`'s included; like `leanchecker`, it skips `unsafe` and `partial` definitions, which the kernel lets no safe declaration use. Mathlib's, Aeneas's, and other upstream modules are their CI's |
| Charon and Aeneas, with Aeneas's models of `core` and rind's in `Rind/Core.lean` and `Rind/CoreLittleEndian.lean` | the Lean translation computes what the Rust does. It omits drops. [70 drop entries and `rind::KeyPair`](#release-drop-glue) have separate ELF proofs | upstream's tests and [differential tests against checked Rust](../admin/spec-tests) for rind's executable models |
| [Drop-glue lifter](#release-drop-glue), ELF tools, linker and ABI | its semantics of the instruction subset it interprets, its path exploration, the stack, feature cache and heap blocks are disjoint from the value, CPU detection preserves the value and selects supported instructions, and `__rust_dealloc` and `memset` keep the ABI | review of the interpreter, comparison with the Lean certificate on both targets, cosimulation of every entry on the CPU and under SDE or qemu-aarch64, `admin/drop-manifest`, and the whole-value and heap wipe tests |
| Hand models of Rust Aeneas cannot translate, below | each computes what the Rust it quotes does | `admin/prove` fails when a quote no longer matches the source; [the hand-model quest](/quest/m2/verified/aeneas-fn-pointers.md) retires them |
| Rind assembly leakage contracts in `Rind/Leakage.lean` and `Rind/GcmLeakage.lean` | the input domain and public observations capture the intended policy | unaudited. `VgLeakage` and `VgGcmLeakage` check agreement with VG registrations |
| Transliterated upstream specs: s2n-bignum's, mlkem-native's, Vale's, cryptol-specs' SHA-512, SymCrypt's and HACL*'s RSASSA-PSS, AES/CTR, BLAKE2b, Ed25519, agile HMAC/HKDF and agile HPKE | each is the spec it names | review against the pinned upstream file. For AES/CTR, check the FIPS 197 and SP 800-38A vectors in `Rind/HaclAes.lean`, and for BLAKE2b the digests `Rind/Argon2/HaclBlake2Test.lean` checks. For the others, use [`admin/spec-tests`](#the-spec-tests), which runs each on published vectors and random inputs, HACL*'s RSASSA-PSS through `Rind/RsaPssHacl.lean`'s proof that it equals `Rind/Rsa.lean`'s, its Ed25519 through `Rind/HaclEd25519.lean`'s proof that it equals `Rind.Ed25519`'s, and its HMAC and HKDF through `Rind/HaclHmacHkdf.lean`'s, and its HPKE key schedule through `Rind/HaclHpke.lean`'s |
| Rind-authored specs: its transcriptions of FIPS 180-4, 186-5, 197's inverse cipher, 204 and 205, SP 800-38A, 38D's truncated tags and 38F, X.690's DER, and RFCs | each is the standard it names | unaudited, so a theorem stated in one earns at most a ? (maintainer, 2026-12-20). The specifications listed in [`admin/lean_foundations.py`](../admin/lean_foundations.py) additionally await external grounding. `Rind/MlDsaSpec.lean`'s FIPS 204 transcription is not in that list and blocks as an unreviewed module until its proof source is reviewed. [`admin/spec-tests`](#the-spec-tests) runs each on published vectors and random inputs. For RFC 9180, `Rind/HpkeSpecTest.lean` checks Appendix A.1.1 with Lean `#guard`s. For Argon2id and its BLAKE2b, `Rind/Argon2/SpecTest.lean` checks RFC 9106 §5.3 and one five-lane OpenSSL tag with `#guard`s |
| Contracts of routines rind adds to VG's, `verified-garbage/RindIsa/Spec/` | each states what a caller of the routine relies on, as VG's `Spec/` does | review; `RindIsa/Spec/Cbc.lean`'s decryption contract is VG's `aesDecryptContract` but for the key schedule it reads, which its `#guard`s check against the schedules rind's AES-NI decryption keys hold |
| Intrinsic models, `Rind/X86_64/Simd.lean` and `Rind/Aarch64/Neon.lean` | each computes what its instruction does | `admin/simd-vectors.rs`, `admin/neon-vectors.rs`, and `admin/avx512-vectors.rs` run it on hardware |
| Imported theorems restated as axioms, below | an upstream proof is about the Rust wrapper's arguments and result | each docstring cites the theorem at the pinned revision, [the composition rule](/quest/m2/verified/README.md#composition-rule) bounds what it says, `admin/prove quotes` checks the fiat-crypto, Vale, SAW and NSym docstring excerpts and wrapper bindings, and `admin/prove lean` generates VG's bindings from the checked contracts; those under `Generated/` that `admin/hol-axioms` writes, [its rules](#generated-axioms) generate from the theorem's statement, and `admin/prove bytes` fails on any difference |
| HOL Light X25519 definition equivalence | `Rind/HolX25519.lean` transliterates HOL Light's `rfcx25519`, which the x86_64 and aarch64 s2n-bignum contracts and the armv7 `X25519_NEON_SUBROUTINE_CORRECT` contract state. `rind.spec.rfcx25519`, the X25519 spec on every target, runs its ladder, and `rind.spec.hol.rfcx25519_eq` proves the two equal for all numbers | review against the pinned HOL Light files, as the [trust base](#trust-base) lists them, and [the spec tests](#the-spec-tests) |
| Assembly's object code | rind's build emits the instructions a proof is about, assembler and linker included | `admin/prove bytes`, `admin/prove lean`, and `admin/vg-bytes` compare the bytes |
| Instruction models: HOL Light's kernel, s2n-bignum's x86 and Arm models, VG's Lean models, rind's extensions | each instruction does what the CPU does | `admin/prove cosim` checks HOL Light and `admin/prove vg` checks Lean against the CPU, Intel SDE or qemu. Lean's x86_64 checks include directed inputs alongside random ones. The [AArch64 inventory](verified-garbage/Cosim/aarch64-inventory.txt) checks the forms in use and their operand restrictions. [Lean theorems](#the-aarch64-sail-pilot) establish EL0 Sail refinement for rows marked `sail` under the stated memory, linker and ABI assumptions. Unmarked rows rely on cosimulation. For the listed x86_64 register-only GPR forms, `admin/prove cosim` also cross-checks flags and registers between Lean (VG and rind) and upstream HOL Light's model. See [x86_64 flag definedness](#x86_64-flag-definedness). |
| Lean's compiler, where the constructs below appear | compiled code agrees with the kernel's | none |
| The CPU | it implements its architecture manual | none |

Lean's compiler, trusted beyond the kernel wherever one of these appears:

| Construct | Trusts |
|---|---|
| `bv_decide`, `bv_check` | each call adds an axiom that Lean's compiled LRAT checker accepted a SAT solver's certificate. cake_lpr rechecks every certificate against the regenerated CNF ([below](#bv_decide-certificates)), so what stays trusted is the compiled evaluation of the expression, the bit-blaster and the CNF generator, and the axiom's literal claim about Lean's checker |
| `native_decide`, `decide +native` | each would add an axiom that Lean's compiled code evaluated a proposition as the kernel would; `admin/ledger` fails on any |
| `@[implemented_by]`, `@[extern]` | the compiler runs another definition than the one proofs use, as for the AES S-boxes' tables, which `sboxFast_eq` and `invSboxFast_eq` prove equal |

Which axioms each top-level theorem rests on, through every definition it
uses, `Rind/<Arch>/Axioms.lean` pins, so growing it fails the build. `admin/ledger`
groups them by source, by file, and names by declaration the fiat-crypto,
Vale, SAW and NSym axioms whose upstream quotes `admin/prove quotes` checks. It fails CI
on a `sorry`, a `native_decide`, or an axiom its groups do not cover. It holds no counts, which would
go stale whenever another pull request lands first. [The trust base](#trust-base)
says what each trusted item is.

[allowed-axioms.jsonl](allowed-axioms.jsonl) lists the exact assumptions
reviewed against the ledger below. Both strict replay and weekly nanoda
read this file directly. Source comments, open namespaces and theorem
pins cannot grant permission. Lean's `propext`, `Classical.choice` and
`Quot.sound` are built in. The audit checks `bv_decide` certificates
separately by name and type. None of these belong in the file.

### HACL* Agile HMAC and HKDF

[`Rind/HaclHmacHkdf.lean`](Rind/HaclHmacHkdf.lean) transliterates HACL*'s `Spec.Agile.HMAC` and `Spec.Agile.HKDF` at commit [`f557259007db9933442dde10aa995c1b00bd3446`](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446), which `admin/import-hacl` also pins, with the `Lib.Sequence.generate_blocks` and `Lib.LoopCombinators.repeat_gen` loops HKDF-Expand runs. `rind.hacl.correspondence` proves `Rind.HashSpec`'s `hmac`, `hkdfExtract` and `hkdfExpand` equal to them for every hash `H`, assuming for HKDF-Expand only that `H` returns `hashLen` bytes, as HACL*'s result type of `hmac` states.

### `bv_decide` certificates

Each `bv_decide` axiom states `verifyBVExpr exprDef certDef = true`: that
Lean's compiled LRAT checker accepted the certificate `certDef` for the CNF
Lean bit-blasts the expression `exprDef` into. Lean's kernel proves, through
its verified bit-blaster and Tseitin encoding, that the expression is then
unsatisfiable if that CNF is. `admin/prove lean` checks that last fact for
every such axiom of the modules the kernel replay checks, and the
[ArmPilot](#the-aarch64-sail-pilot) replay (in `lean ArmPilot`, full `lean`,
and AArch64 `vg`) for the pilot's closure, with cake_lpr, the LRAT checker
CakeML's verified compiler built from a checker proved sound in HOL4, which
`flake.nix` pins. `admin/check-bv-lrat.lean` fails on any axiom that names
`bv_decide` or its checker in another shape, regenerates each CNF as
`verifyBVExpr` does (a `rfl` theorem fails its build if Lean derives it
another way), and writes the certificate as textual LRAT; `admin/check-bv-lrat`
runs cake_lpr on each pair in parallel, caching passes by the hash of the CNF,
the certificate and the checker. Before each check it confirms cake_lpr
rejects an emptied certificate, a certificate against another CNF, and a
forged axiom pairing one fixture's expression with another's certificate.

That leaves trusted the compiled evaluation of `exprDef`, `certDef`, the
bit-blaster and CNF generator, which must compute what the kernel's
definitions do, and the DIMACS printer; cake_lpr's HOL4 proof, CakeML's
compiler proof, and the C shim, compiler and linker that build it from the
x86_64 or ARMv8 assembly CakeML emitted. The axiom's literal claim
that Lean's compiled checker returned `true` stays an assumption about Lean's
compiler too, which only a proof using the axiom otherwise than through
`unsat_of_verifyBVExpr_eq_true` would rest on. Outside Linux, where
`flake.nix` builds no cake_lpr, `admin/prove lean` names the check as not run
and fails at its end.

When changing an assumption, review its statement and provenance, update
the ledger and theorem pins, and edit the allowlist in the same PR. Put
one fully qualified name per line in compact JSON, sorted by line, with
a string for each text component and an integer for each numeric one.
For example, `["RustAx","subtle"]` names `RustAx.subtle`.
`admin/ledger check` checks the format. Full `admin/prove lean` rejects
both unlisted compiled axioms and entries unused across all replay groups.
The weekly check covers a subset, so it allows unused entries.

In the architecture, NIST, RSA, hash, Curve448 and Argon2 pin files,
`#check_witness` checks one simultaneous assignment to the arguments of each
theorem pinned with `#print axioms`, including implicit arguments, proofs and
binders inside named contracts. `#bv_axioms` always requires a checked witness, including
in the x86_64, ARMv7 and MCU pin files, the SymCrypt bridge (`Rust.lean`)
and the external-kernel fixture.
The shared bitvector checker rejects both unlisted ordinary axioms
and named axioms the theorem no longer uses. For `VG.ConstantTime`,
`Rind/ExecWitness.lean` derives two runs from one concrete non-faulting
execution with matching public inputs.

Every `#check_witness` checks the statement boundary. The witness module's
`#print axioms` handler also checks theorem pins without witnesses, including
ARMv7 P-521. Standalone assembly pins use `#check_spec_boundary` in
each architecture's `AssemblyBoundary.lean`. The check follows
structure fields, types and definitions visible in Lean's environment and
rejects dependencies on `VerifiedGarbage.Spec` modules. Theorem bodies can
use VG for checked equivalences. The separate axiom pins still include
per-routine FFI assumptions whose types reference VG.

`Rind/Leakage.lean` describes the assembly inputs and public observations
without the functional postconditions. `Rind/VgLeakage.lean` and
`Rind/VgGcmLeakage.lean` relate the hashes, authentication results and
prepared GCM context to the registered constant-time proofs.
`Rind/Program.lean` specializes generators that read constants from VG
specifications. Lean checks that the resulting instruction trees are
definitionally equal to the ones in the registrations.

The guard records the witness and the opaque calls it assumes return. For SHA-1
and Ed448 it pins the opaque routines to a concrete compression model and the
portable implementation, respectively. Argon2 pins the allocator outcome for
each success or failure path that assumes one. Direct axiom pins record the
assumptions themselves. A witness that uses axioms beyond those of the pinned
theorem and Lean's logic lists its exact additional dependencies with `with [axiom, …]`. For example,
`getrandom::fill` and the indexed P-256, P-384 and P-521 draws receive a borrowed
slice. Their modeled results carry that slice's length for every status,
leaving the bytes and the system error arbitrary.

<!-- admin/ledger: begin -->
Lean axioms grouped by source and foundation status (`audited`, `mixed`, or `unaudited`). Each quoted upstream axiom is listed by declaration.

| Foundation | Restates | Under `proofs/Rind/` unless linked | Checked |
|---|---|---|---|
| audited | fiat-crypto's Coq synthesis lemmas for 32-bit Montgomery and 32- and 64-bit Solinas arithmetic | `Armv7/Nist/Fiat::fiat_p256_add_spec`, `Armv7/Nist/Fiat::fiat_p256_sub_spec`, `Armv7/Nist/Fiat::fiat_p256_opp_spec`, `Armv7/Nist/Fiat::fiat_p256_from_montgomery_spec`, `Armv7/Nist/Fiat::fiat_p256_to_montgomery_spec`, `Armv7/Nist/Fiat::fiat_p256_nonzero_spec`, `Armv7/Nist/Fiat::fiat_p256_selectznz_spec`, `Armv7/Nist/Fiat::fiat_p256_set_one_spec`, `Armv7/Nist/Fiat::fiat_p256_scalar_add_spec`, `Armv7/Nist/Fiat::fiat_p256_scalar_from_montgomery_spec`, `Armv7/Nist/Fiat::fiat_p256_scalar_to_montgomery_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_add_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_sub_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_opp_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_from_montgomery_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_to_montgomery_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_nonzero_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_selectznz_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_set_one_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_scalar_add_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_scalar_from_montgomery_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_scalar_to_montgomery_spec`, `Armv7/Nist/P384/Fiat::fiat_p384_scalar_set_one_spec`, `X86_64/Curve448Fiat::fiat_p448_add_spec`, `X86_64/Curve448Fiat::fiat_p448_sub_spec`, `X86_64/Curve448Fiat::fiat_p448_opp_spec`, `X86_64/Curve448Fiat::fiat_p448_carry_spec`, `X86_64/Curve448Fiat::fiat_p448_relax_spec`, `X86_64/Curve448Fiat::fiat_p448_selectznz_spec`, `X86_64/Curve448Fiat::fiat_p448_from_bytes_spec`, `X86_64/Curve448Fiat::fiat_p448_to_bytes_spec`, `Aarch64/Curve448Fiat::fiat_p448_add_spec`, `Aarch64/Curve448Fiat::fiat_p448_sub_spec`, `Aarch64/Curve448Fiat::fiat_p448_opp_spec`, `Aarch64/Curve448Fiat::fiat_p448_carry_spec`, `Aarch64/Curve448Fiat::fiat_p448_relax_spec`, `Aarch64/Curve448Fiat::fiat_p448_selectznz_spec`, `Aarch64/Curve448Fiat::fiat_p448_from_bytes_spec`, `Aarch64/Curve448Fiat::fiat_p448_to_bytes_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_add_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_sub_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_opp_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_carry_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_relax_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_selectznz_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_carry_mul_spec`, `Armv7/Nist/P521/Fiat::fiat_p521_carry_square_spec` | `admin/prove quotes` checks the generated contracts, bounds, calls and pinned Rust before and after the importer edits. `admin/prove bytes` checks against upstream. Trust the Rust printer, the edits' semantics and the Lean restatements. |
| audited | Vale's procedures for HACL\*'s AES-GCM | `X86_64/ValeAesGcm::counter_block_spec`, `X86_64/ValeAesGcm::gcm128_encrypt_opt_spec`, `X86_64/ValeAesGcm::gcm256_encrypt_opt_spec`, `X86_64/ValeAesGcm::gcm128_decrypt_opt_spec`, `X86_64/ValeAesGcm::gcm256_decrypt_opt_spec` | `admin/prove quotes` checks the docstring excerpts and wrapper bindings. `admin/prove bytes` checks the upstream pins and object code. |
| audited | aws-lc-verification's SAW proof of SHA-512 (x86_64 AVX) | `X86_64/AwsLc::compress_avx_spec` | `admin/prove quotes` checks the docstring excerpts and wrapper bindings. `admin/prove bytes` checks the upstream pins and object code. |
| audited | aws-lc-verification's NSym proof of SHA-512 (aarch64 scalar) | `Aarch64/AwsLc::compress_aligned_spec` | `admin/prove quotes` checks the docstring excerpts and wrapper bindings. `admin/prove bytes` checks the upstream pins and object code. |
| unaudited | BAIF's [Subtle contract](curve25519-dalek/ForHumans/Specs/External/Subtle/Contract.lean) | `RustAx.subtle` | Trust Choice conversions and logic, equality, conditional operations and CtOption construction. `Armv7/Dalek` pins the axiom name with `#guard_msgs`. |
| unaudited | BAIF's [Zeroize contract](curve25519-dalek/ForHumans/Specs/External/Zeroize/Contract.lean) | `RustAx.zeroize` | Trust the default value, array elements, remaining iterator elements and clearing vectors. `Armv7/Dalek` pins the axiom name with `#guard_msgs`. |
| unaudited | Rust calls to Lean-verified assembly | `Aarch64/Abi::aapcs64_call.aesgcm`, `Aarch64/Abi::aapcs64_call.argon2`, `Aarch64/Abi::aapcs64_call.chacha20poly1305`, `Aarch64/Abi::aapcs64_call.compare`, `Aarch64/VpaesAbi::aapcs64_call.ghashneon`, `Aarch64/Abi::aapcs64_call.mixadd`, `Aarch64/Abi::aapcs64_call.mldsa`, `Aarch64/Abi::aapcs64_call.pointselect`, `Aarch64/Abi::aapcs64_call.vgchacha20`, `Aarch64/Abi::aapcs64_call.vgchacha20poly1305`, `Aarch64/Abi::aapcs64_call.vgp256`, `Aarch64/Abi::aapcs64_call.vgp384`, `Aarch64/Abi::aapcs64_call.vgpbkdf2`, `Aarch64/Abi::aapcs64_call.vgrsa`, `Aarch64/Abi::aapcs64_call.vgsha512`, `Aarch64/VpaesAbi::aapcs64_call.vpaes` | Audit each closed family separately on this architecture, including entry layouts, permitted changes and readback. Review the manual extern mappings in `Abi` against Rust. `admin/prove lean` regenerates the families in `AssemblyLinked` from checked Rust operands and program registrations and checks those in `VgLinked` against Rust calls, VG signatures and argument placement. Rust quotes pin the quoted source only. The Lean job checks release bytes for Rind assembly and `admin/prove vg` checks VG bytes. Lean proves execution, frame and result under the stated bounds. |
| unaudited | Rust calls to Lean-verified assembly | `X86_64/Abi::sysv_x86_64_call.affine`, `X86_64/Abi::sysv_x86_64_call.argon2`, `X86_64/Abi::sysv_x86_64_call.chacha20`, `X86_64/Abi::sysv_x86_64_call.chacha20poly1305`, `X86_64/Abi::sysv_x86_64_call.compare`, `X86_64/Abi::sysv_x86_64_call.copyrow`, `X86_64/Abi::sysv_x86_64_call.ghash`, `X86_64/Abi::sysv_x86_64_call.keccak`, `X86_64/Abi::sysv_x86_64_call.mixadd`, `X86_64/Abi::sysv_x86_64_call.mldsa`, `X86_64/Abi::sysv_x86_64_call.rsamont`, `X86_64/Abi::sysv_x86_64_call.sha256x8`, `X86_64/Abi::sysv_x86_64_call.vaescbc`, `X86_64/Abi::sysv_x86_64_call.vgchacha20`, `X86_64/Abi::sysv_x86_64_call.vgchacha20poly1305`, `X86_64/Abi::sysv_x86_64_call.vgpoly1305`, `X86_64/Abi::sysv_x86_64_call.vpaes` | Audit each closed family separately on this architecture, including entry layouts, permitted changes and readback. Review the manual extern mappings in `Abi` against Rust. `admin/prove lean` regenerates the families in `AssemblyLinked` from checked Rust operands and program registrations and checks those in `VgLinked` against Rust calls, VG signatures and argument placement. Rust quotes pin the quoted source only. The Lean job checks release bytes for Rind assembly and `admin/prove vg` checks VG bytes. Lean proves execution, frame and result under the stated bounds. |
| mixed | s2n-bignum's, mlkem-native's and rind's HOL Light theorems of AArch64 assembly, generated from their statements | `Aarch64/Generated/MlDsaRoutines`, `Aarch64/Generated/MlKemRoutines`, `Aarch64/Generated/RsaMont`, `Aarch64/Generated/S2nAesGcm`, `Aarch64/Generated/S2nBignum`, `Aarch64/Generated/S2nCurve25519`, `Aarch64/Generated/S2nNist`, `Aarch64/Generated/S2nRsa`, `Aarch64/Generated/S2nSha3` | published proofs and rind's own in `proofs/hol-light/`, whose statements `admin/prove hol-light` checks. `admin/prove bytes` regenerates each axiom with `admin/hol-axioms` and checks upstream objects. Trust the vocabulary, dropped premises including Montgomery address bounds, register checks, AAPCS64 call frame and translations of P-256 tabulation, mulcache zetas, GCM and rejection sampling. `admin/prove lean` checks the lattice tables |
| mixed | s2n-bignum's, mlkem-native's and rind's HOL Light theorems of x86_64 assembly, generated from their statements | `X86_64/Generated/S2nAes`, `X86_64/Generated/S2nBignum`, `X86_64/Generated/S2nCurve25519`, `X86_64/Generated/S2nMlDsa`, `X86_64/Generated/S2nMlKem`, `X86_64/Generated/S2nNist`, `X86_64/Generated/S2nRsa`, `X86_64/Generated/S2nSha3` | published proofs and rind's own, including its fork's `mlkem_reduce` and `mlkem_tobytes`, checked by `admin/prove hol-light` along with the committed statements of rind's proofs. `admin/prove bytes` checks the objects except for the P-521 multiply below and regenerates each axiom with `admin/hol-axioms`, trusting its typed vocabulary, the Rust operand and memory bindings, dropped conjuncts and register checks |
| unaudited | s2n-bignum's BIGNUM_MUL_P521_SUBROUTINE_CORRECT and _SAFE, and correspondence of HOL Light runs with RindIsa | `X86_64/MulP521` | Trust the HOL execution projection and `Corresponds` for identical initial memory containing the original code including RET. The inline run has the same address events excluding RET, matching registers with RSP adjusted for RET, and matching final memory outside the released frame. Lean uses disjointness from the return slot to preserve the return address at HOL entry. Disjointness from the data and stack frame lets Lean restore the caller's bytes at the code image while preserving the run and its trace. `admin/prove vg` cosimulates each distinct instruction of both programs. `admin/prove lean` matches the original plus RET to the HOL bytes and the replacement to the release block, then replays the equivalence and contract transfer |
| unaudited | rind's AArch32 HOL Light theorems of its assembly, generated from their statements | `Armv7/Generated/Aes`, `Armv7/Generated/HolLight`, `Armv7/Generated/RsaMont` | rind's proofs in `proofs/hol-light/armv7/`, whose committed statements `admin/prove hol-light` checks against the proven theorems and the bytes rind's Linux build emits; `admin/prove bytes` regenerates each axiom from its theorem's statement with `admin/hol-axioms-armv7`, whose vocabulary, its rules for reading the Rust wrapper's call, binding the memory it reads, and dropping the premises it meets, and its frame check are trusted, and fails on any difference |
| unaudited | rind's own HOL Light proofs of its assembly | `Armv7/ChaCha20Cipher`, `Armv7/GhashNeon`, `Armv7/GhashV8`, `Armv7/Poly1305Asm` | rind's proofs in `proofs/hol-light/`, checked against the bytes rind's build emits |
| unaudited | rind's Lean proofs of its copies of BoringSSL's AVX2 and AVX-512 AES-GCM update kernels (x86_64) | `X86_64/VaesUpdate` | rind's proofs in `Rind/X86_64/AesGcmAvx2Update.lean` and `Rind/X86_64/AesGcmAvx512Update.lean`, checked against the bytes rind's build emits |
| unaudited | Vendored verified-garbage contracts and rind's Lean proofs of AArch64 variable-length comparison, scalar, hardware and four-lane SHA-256, x86_64 variable-length comparison, scalar SHA-256 and SHA-512, and SSSE3 and AVX SHA-256 | `Aarch64/Generated/CompareBytes`, `Aarch64/Generated/Sha256Hw`, `Aarch64/Generated/Sha256Scalar`, `Aarch64/Generated/Sha256x4`, `Aarch64/Generated/VgAesGcm`, `Aarch64/Generated/VgMlKem`, `X86_64/Generated/CompareBytes`, `X86_64/Generated/Sha256Avx`, `X86_64/Generated/Sha256Nohw`, `X86_64/Generated/Sha256Ssse3`, `X86_64/Generated/Sha512Nohw`, `X86_64/Generated/VgAesCtr`, `X86_64/Generated/VgAesGcm`, `X86_64/Generated/VgCurve25519`, `X86_64/Generated/VgHmac`, `X86_64/Generated/VgMlKem`, `X86_64/Generated/VgP256`, `X86_64/Generated/VgP384`, `X86_64/Generated/VgRsa` | `admin/prove lean` derives the wrapper statements from the checked proofs, checks the Rust bindings and regenerates the FFI axioms. For VG, trust the ABI, memory layout, ownership, scratch and stack premises. `admin/prove vg` checks program bytes and cosimulates the ISA |

BAIF's [vector iterator contract](curve25519-dalek/ForHumans/Specs/External/Alloc.lean) `RustAx.alloc` is a theorem over Aeneas's slice iterator. `Rind/Armv7/Dalek.lean` pins its dependencies to Lean's own axioms.

The [x86_64 leakage observer](Foundations/Isa/Observer.lean) is unaudited. Secret independence relying on it stays at `?`. The functional refinements do not import the observer, but still import the unaudited source models under `verified-garbage/`.

Hand models of Rust Aeneas cannot translate, each quoting the Rust it models:

- `Aarch64`: `AesGcmAead`, `AesGcmModel`, `Argon2`, `ChaCha20Poly1305Binding`, `FunsExternal`, `PointSelectBinding`, `Sha256HwBinding`, `Sha256ScalarBinding`, `Sha256x4Binding`, `VgAesGcm`, `VgMlKem`, `VgP256`, `VgP384`, `VgRsa`, `VpaesBinding`
- `Aarch64/Aes`: `FunsExternal`, `TypesExternal`
- `Aarch64/ChaCha20`: `TypesExternal`
- `Aarch64/Kdf`: `VgExternal`
- `Aarch64/MlKem`: `AssemblyExternal`
- `Aarch64/Rsa`: `FunsExternal`
- `Argon2`: `Block`, `FunsExternal`, `Wipe`
- `Armv7/Curve25519`: `FunsExternal`
- `Armv7/Rsa`: `FunsExternal`
- `Mcu`: `WordCast`
- `Mcu/Rsa`: `FunsExternal`
- `Portable`: `Compare`
- `Rind`: `ChaChaSealerModel`, `Hide`, `ReuseCache`
- `X86_64`: `AeadDispatch`, `AesGcmModel`, `AesModesCpu`, `AesNohwCbcModel`, `AesNohwModel`, `AesQuicDispatch`, `AnyKey`, `Argon2`, `AvxIfmaCurve25519`, `CipherConstants`, `CopyRowBinding`, `Curve448Ifma`, `DerLink`, `DigestAlgorithm`, `DigestDispatch`, `Dispatch`, `EcdsaDispatch`, `FunsExternal`, `GcmKey`, `HkdfExpand`, `HmacDispatch`, `KemModel`, `MlDsaApi`, `MlDsaPkcs8`, `MlKemRoutines`, `P256Dispatch`, `P384Dispatch`, `P521Dispatch`, `QuicDispatch`, `RsaDispatch`, `RsaGenerate`, `RsaOaepApi`, `RsaOaepLoad`, `SignatureBuffer`, `SlhDsaApi`, `VaesKeyModel`, `VgAesCtr`, `VgAesGcmModel`, `VgCurve25519`, `VgHmac`, `VgMlKem`, `VgP256`, `VgP384`, `VgRsa`, `VpaesBinding`, `XWingModel`
- `X86_64/ChaCha20`: `TypesExternal`
- `X86_64/Constructors`: `FunsExternal`
- `X86_64/MlKem`: `AssemblyExternal`
- `X86_64/Rsa`: `AssemblyExternal`, `FunsExternal`
- `X86_64/Setup`: `FunsExternal`

Rind-authored specs awaiting external grounding, unaudited until a proof shows each equal to an audited spec ([spec-grounding](/quest/m2/tcb/spec-grounding/README.md)):

- [`Rind.Argon2.BlakeSpec`](Rind/Argon2/BlakeSpec.lean), RFC 7693's BLAKE2b streaming invariant: `Rind.Argon2.Hashes`
- [`Rind.Argon2.BlockSpec`](Rind/Argon2/BlockSpec.lean), RFC 9106's compression function G: every definition
- [`Rind.Argon2.HashSpec`](Rind/Argon2/HashSpec.lean), RFC 9106's H0 and variable-length hash H': every definition
- [`Rind.Argon2.MixingSpec`](Rind/Argon2/MixingSpec.lean), RFC 9106's BlaMka permutation P: `Rind.Argon2.blaMka`, `Rind.Argon2.modifiedAdd`, `Rind.Argon2.permute`
- [`Rind.Argon2.Spec`](Rind/Argon2/Spec.lean), RFC 9106's Argon2id indexing: every definition
- [`Rind.Argon2.TraversalSpec`](Rind/Argon2/TraversalSpec.lean), RFC 9106's memory traversal and tag: every definition
- [`Rind.Curve448`](Rind/Curve448.lean), RFC 7748's X448 and RFC 8032's Ed448: `rind.spec.ed448Sign`, `rind.spec.ed448Verifies`, `rind.spec.rfcx448`
- [`Rind.Der.EcdsaSig`](Rind/Der/EcdsaSig.lean), X.690's DER of ECDSA signatures: every definition
- [`Rind.Der.Keys`](Rind/Der/Keys.lean), X.690's DER of RFC 5280, 5915, 5958, 8017 and 9881 key containers: every definition
- [`Rind.Der.Oid`](Rind/Der/Oid.lean), X.690's DER of object identifiers: every definition
- [`Rind.Exec.Aes`](Rind/Exec/Aes.lean), RFC 9001's AES header protection: `rind.vale.aesHeaderMask`
- [`Rind.Exec.AesKw`](Rind/Exec/AesKw.lean), SP 800-38F's KW and KWP: every definition
- [`Rind.Exec.AesModes`](Rind/Exec/AesModes.lean), SP 800-38A's CTR mode at every counter width, its CBC mode, and RFC 5652's PKCS#7 padding: `rind.vale.ctrBlock`, `rind.vale.aesCtr`, `rind.vale.cbcEncrypt`, `rind.vale.cbcDecrypt`, `rind.vale.pkcs7Pad`, `rind.vale.pkcs7Unpad`
- [`Rind.Exec.ChaCha`](Rind/Exec/ChaCha.lean), RFC 8439's ChaCha20, Poly1305 and AEAD, RFC 9001's ChaCha20 header protection, and draft-irtf-cfrg-xchacha: `rind.spec.chacha20.hchacha20`, `rind.spec.chacha20.headerProtectionMask`, `rind.spec.chacha20poly1305.xKeyNonce`, `rind.spec.chacha20poly1305.xseal`, `rind.spec.chacha20poly1305.xopen`
- [`Rind.Exec.Curve448`](Rind/Exec/Curve448.lean), RFC 7748's X448 and RFC 8032's Ed448: every definition
- [`Rind.Exec.HashSpec`](Rind/Exec/HashSpec.lean), RFC 8018's PBKDF2: `rind.spec.pbkdf2`
- [`Rind.Exec.HpkeSpec`](Rind/Exec/HpkeSpec.lean), RFC 9180's HPKE suite-ID encodings and ExtractAndExpand, its DHKEM scalar derivation, and draft-ietf-hpke-pq's labeled SHAKE256 seed derivation: `rind.spec.hpke.deriveSeedInput`, `rind.spec.hpke.extractAndExpand`, `rind.spec.hpke.deriveX25519`, `rind.spec.hpke.deriveX448`, `rind.spec.hpke.scalarValue`, `rind.spec.hpke.candidate`, `rind.spec.hpke.deriveNist`, `rind.spec.hpke.kemSuiteId`, `rind.spec.hpke.hpkeSuiteId`
- [`Rind.Exec.Rsa`](Rind/Exec/Rsa.lean), RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP, including the CRT private operation: `rind.spec.rsa.rsasp1Crt`, `rind.spec.rsa.emsaPkcs1v15Encode`, `rind.spec.rsa.digestInfoSha1`, `rind.spec.rsa.digestInfoSha256`, `rind.spec.rsa.digestInfoSha384`, `rind.spec.rsa.digestInfoSha512`, `rind.spec.rsa.emeOaepEncode`, `rind.spec.rsa.emeOaepDecode`
- [`Rind.Exec.SlhDsa`](Rind/Exec/SlhDsa.lean), FIPS 205's SLH-DSA: `rind.spec.slhdsa`
- [`Rind.GcmSpec`](Rind/GcmSpec.lean), SP 800-38D's truncated GCM tags: `rind.vale.gcmDecryptTrunc`
- [`Rind.Nist`](Rind/Nist.lean), FIPS 186-5's ECDSA on P-384 and P-521 (P-256 is grounded by HACL*'s audited P-256 specification): `rind.spec.ecdsaP384Sign`, `rind.spec.ecdsaP384Verifies`, `rind.spec.ecdsaP521Sign`, `rind.spec.ecdsaP521Verifies`
- [`Rind.Rsa`](Rind/Rsa.lean), RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP: `rind.spec.rsa.rsassaPkcs1v15Verify`, `rind.spec.rsa.rsassaPkcs1v15Sign`, `rind.spec.rsa.rsaesOaepDecrypt`, `rind.spec.rsa.rsaesOaepEncrypt`
- [`Rind.XWing`](Rind/XWing.lean), draft-connolly-cfrg-xwing-kem: `rind.spec.xwing`

**Compiled-code trust**

`admin/ledger` forbids the listed constructs in `proofs/Foundations/` and checks them in `proofs/Rind/` and `proofs/verified-garbage/` against `admin/tcb-allowlist`. `admin/prove` checks the compiled Rind library, executables and their repository imports against the same list. Source pins name each occurrence’s declaration or elaborator. Separate compiled pins cover generated helpers. The audit excludes arbitrary compiler passes. It forbids `@[extern]`, `@[builtin_init]`, `@[export]`, `Lean.trustCompiler`, and `debug.skipKernelTC`.

- `@[csimp]` theorems, each a kernel-checked equation the compiler substitutes:
  - `Rind/Exec/Keccak.lean`: `rind.spec.compile_keccak`
  - `Rind/Exec/Sha2Test.lean`: `rind.spec.sha256.compile_hash`, `rind.spec.sha2.compile_sha512`
  - `Rind/Exec/Sha3.lean`: `rind.spec.compile_squeeze`
  - `Rind/SpecTest/Keccak.lean`: `Spec.MLKEM.compile_G`, `Spec.MLKEM.compile_H`, `Spec.MLKEM.compile_J`, `Spec.MLKEM.compile_PRF`, `Spec.MLKEM.compile_decapsKeyCheck`, `Spec.MLKEM.compile_sampleNTT`, `Spec.SHA3.compile_sha3_256`, `Spec.SHA3.compile_shake128`, `Spec.SHA3.compile_shake256`, `rind.spec.compile_permutation`
- `@[implemented_by]` overrides, with the theorem equating each in strict scope:
  - `Rind/Exec/AesInverse.lean`: `rind.vale.invSbox` (`rind.vale.invSbox_eq_invSboxFast`)
  - `Rind/Exec/Vale.lean`: `rind.vale.sbox` (`rind.vale.sbox_eq_sboxFast`)
  - `verified-garbage/VerifiedGarbage/Proof/Ecdsa/AArch64/Abi.lean`: `VG.Proof.Ecdsa.AArch64.topAll`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/AArch64/ResidueWin.lean`: `VG.AArch64.RTaintG.forceL`, `VG.AArch64.RTaintG.regsOf`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/Bitslice/Anf.lean`: `VG.Bitslice.Anf.forceP`, `VG.Bitslice.Anf.pand`, `VG.Bitslice.Anf.pror`, `VG.Bitslice.Anf.pxor`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/Bitslice/Lanes.lean`: `VG.Bitslice.atomsAtK`, `VG.Bitslice.mkK`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/KernelList.lean`: `VG.KList.all`, `VG.KList.any`, `VG.KList.append`, `VG.KList.drop`, `VG.KList.filter`, `VG.KList.find?`, `VG.KList.map`, `VG.KList.take`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/Taint.lean`: `VG.Taint.checkBlock`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TaintCT.lean`: `VG.TaintCT.checkBlock`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/X86_64/KeepReg.lean`: `VG.X86_64.KeepReg.run`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/X86_64/ResidueTaint.lean`: `VG.X86_64.RTaint.eqs3`, `VG.X86_64.RTaint.natsEq`, `VG.X86_64.RTaint.ofWords`, `VG.X86_64.RTaint.pbGet`, `VG.X86_64.RTaint.pbLe`, `VG.X86_64.RTaint.pbMeet`, `VG.X86_64.RTaint.pbMod`, `VG.X86_64.RTaint.subl`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/X86_64/Taint.lean`: `VG.X86_64.Taint.slotKeys`, `VG.X86_64.Taint.slotMask`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/X86_64/TaintErase.lean`: `VG.X86_64.KeepReg.runN`
- `partial` definitions, proof helpers the kernel sees as opaque:
  - `Rind/AssemblyAxiom.lean`: `Rind.AssemblyAxiom.conjuncts`, `Rind.AssemblyAxiom.elems`
  - `Rind/HypothesisWitness.lean`: `rind.witness.contractBinders`, `rind.witness.existentialTelescope`, `rind.witness.outsideFact`, `rind.witness.resultFields`
  - `Rind/X86_64/Acct.lean`: `rind.x86_64.acct.innermost`
  - `Rind/X86_64/Sqrx8xTriProof.lean`: `rind.x86_64.sqrx8x.wordTerms`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/FastDecide.lean`: `VG.FastDecide.holds?`, `VG.FastDecide.inst?`, `VG.FastDecide.prove?`, `VG.FastDecide.val?`, `VG.FastDecide.vals?`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/FastElab.lean`: `VG.FastElab.go`, `VG.FastElab.ofRCases`, `VG.FastElab.ofRCasesLo`, `VG.FastElab.ofRCasesMed`, `VG.FastElab.ofTerm`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/FastNames.lean`: `VG.FastNames.ofHead?`, `VG.FastNames.simpArgs?`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/FastOps.lean`: `VG.FastOps.Tree.build`, `VG.FastOps.Tree.toSyntax`, `VG.FastOps.toTree`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/FillCode.lean`: `VG.FillCode.close`, `VG.FillCode.elems?`, `VG.FillCode.emptyBlock`, `VG.FillCode.norm`, `VG.FillCode.prove`, `VG.FillCode.prove'`, `VG.FillCode.sync`, `VG.FillCode.unfoldVars`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/InlineMatch.lean`: `VG.InlineMatch.build`, `VG.InlineMatch.ctorFVars`, `VG.InlineMatch.headReduce`, `VG.InlineMatch.reduceCalls`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/Lit.lean`: `VG.Lit.abstractCalls`, `VG.Lit.antiUnify`, `VG.Lit.betaAll`, `VG.Lit.expandLit`, `VG.Lit.kernelConst`, `VG.Lit.kernelTerm`, `VG.Lit.reaches`, `VG.Lit.replaceFunctions`, `VG.Lit.specialConst`, `VG.Lit.specialConst'`, `VG.Lit.specialTerm`, `VG.Lit.spine`, `VG.Lit.unfoldNotation`, `VG.Lit.unfoldWhere`, `VG.Lit.unfoldWrappers`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/LitShare.lean`: `VG.LitShare.shareBlocks`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/Omega.lean`: `VG.Arith.addProp`, `VG.Arith.build`, `VG.Arith.drain`, `VG.Arith.lit?`, `VG.Arith.norm`, `VG.Arith.solve`, `VG.Omega.Abs.prop`, `VG.Omega.Abs.term`, `VG.Omega.atoms`, `VG.Omega.isArithProp`, `VG.isArith`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/PlainSimp.lean`: `VG.plainSimpNames`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/RegionsSub.lean`: `VG.RegionsSub.all`, `VG.RegionsSub.mem`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/Registration.lean`: `VG.RegistrationTactics.abiConsts?`, `VG.RegistrationTactics.abiFns?`, `VG.RegistrationTactics.eqLhs`, `VG.RegistrationTactics.toSigContract`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/SigEval.lean`: `VG.Sig.Eval.andIntros`, `VG.Sig.Eval.visit`, `VG.Sig.Eval.visitCore`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TacticTemplate.lean`: `VG.TacticTemplate.globalNames`, `VG.TacticTemplate.setInfo`, `VG.TacticTemplate.subst`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TaintBatch.lean`: `VG.checksWithHole`, `VG.decAnd`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/X86_64/ScrubSelAll.lean`: `VG.X86_64.Scrub.splitGoals`
  - `verified-garbage/VerifiedGarbage/TCB/AuditRecords.lean`: `VG.AuditRecords.axiomsOf`, `VG.AuditRecords.overridesOf`
- `unsafe` definitions and terms, elaboration-only helpers:
  - `verified-garbage/VerifiedGarbage/Proof/Framework/Lit.lean`: `VG.Lit.codeToExprUnsafe`, `VG.Lit.evalCodes`, `VG.Lit.evalOnce`, `VG.Lit.materializeTemplate`, `VG.Lit.materializeValue`, `VG.elab.materialize_table`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/LitHidden.lean`: `VG.LitHidden.taintDecideLit`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TaintBatch.lean`: `VG.elab.taint_decide_all`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TaintCT.lean`: `VG.taintDecideCTAt`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TaintOps.lean`: `VG.TaintOps.hintOf`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TaintSum.lean`: `VG.TaintSum.hintChecked`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/TaintTactic.lean`: `VG.taintDecideAt`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/X86_64/ResidueMx.lean`: `elab.keep_for_ops%`
  - `verified-garbage/VerifiedGarbage/Proof/Framework/X86_64/ResidueScrub.lean`: `elab.keep_for%`
  - `verified-garbage/VerifiedGarbage/Proof/MlKem/X86_64/NttR/Lit.lean`: `VG.elab.materialize_pushed`
  - `verified-garbage/VerifiedGarbage/Proof/Weierstrass/AArch64/Forward/Snapshot.lean`: `elab.forward_state`
  - `verified-garbage/VerifiedGarbage/Proof/Weierstrass/X86_64/FieldErase.lean`: `VG.Proof.Weierstrass.X86_64.elab.def_literal`
- proof metadata registered at elaboration:
  - `Rind/HypothesisWitness.lean`: `rind.witness.checked`, `rind.witness.rind.requireWitness`
  - `verified-garbage/VerifiedGarbage/TCB/AuditRecords.lean`: `VG.AuditRecords.constExt`, `VG.AuditRecords.moduleExt`
<!-- admin/ledger: end -->

The hand models [the hand-model quest](/quest/m2/verified/aeneas-fn-pointers.md)
retires stay until Aeneas translates the Rust they quote: the dispatch models,
`Dispatch`, `QuicDispatch`, `DigestDispatch`, `DigestAlgorithm`,
`HmacDispatch`, `AeadDispatch`, `RsaDispatch`, `RsaOaepApi`, `RsaOaepLoad`,
`RsaGenerate`, `EcdsaDispatch`,
`P256Dispatch`, and `P384Dispatch`, on function pointers and calls through `&dyn`
([AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500));
`DigestAlgorithm`'s `Digest` also on `'static` borrows
([#727](https://github.com/AeneasVerif/aeneas/issues/727)); `HkdfExpand` on a
slice of borrowed slices
([#1186](https://github.com/AeneasVerif/aeneas/issues/1186));
`SignatureBuffer` on a closure that returns a borrow of its argument, which no
issue reports; `X86_64`'s `AesGcmModel` and `AesNohwModel`, `Portable`'s `Compare`, and `X86_64`'s
`FunsExternal`'s Keccak and ML-KEM sampler loads and stores, `zeroise`, and
Ed25519's AVX2 `v` and `lanes` on raw pointers, whose model is merged only
into a side branch
([#1428](https://github.com/AeneasVerif/aeneas/pull/1428)), `ptr::eq`,
`transmute`, and zipped iterators
([#1053](https://github.com/AeneasVerif/aeneas/issues/1053)).
`X86_64`'s `AesNohwCbcModel` and the composed loop in `AesGcmModel` also
depend on [mutable chunk iteration](/UPSTREAM.md#aeneas-cannot-translate-several-kinds-of-rust).
`RsaGenerate` keeps the last iteration of the two dynamic random sources
and the primality and distance filters. Aeneas translates the candidate
construction, sorting, exponent derivation and final key checks.
The `Sealer` dispatch in `AeadDispatch` keeps `GcmSealer`'s key borrow
beside its translated `State`, whose steps take the key as an argument.
`ChaChaSealerModel` models ChaCha20-Poly1305's borrow, zipped XORs and saved
keystream. `Poly1305Blocks` relates the scalar state to VG's streaming
Poly1305 update wrappers.
`X86_64/MlKem`'s
`AssemblyExternal`'s `MLKEM_REJ_UNIFORM_TABLE` and `Aarch64/MlKem`'s
`AssemblyExternal`'s `mlkem_rej_uniform_vartime` on its table, too long a
literal for Lean to elaborate; `ReuseCache` on atomics and `UnsafeCell`
(its invariant `Owns c P` requires `P c.value` whenever `c` is ready), and
the `Held` hypothesis on `Cell`, which Aeneas models as pure
([#1525](https://github.com/AeneasVerif/aeneas/issues/1525)); and
`Rind/Core.lean` (and `Rind/CoreLittleEndian.lean` for the native-endian
ones) on the other standard-library items, which Aeneas's library has no
model of. `{X86_64,Aarch64}/MlKem/AssemblyExternal` models `mlkem_keygen_interleaves`
because the translation leaves `crate::low` opaque. `X86_64/FunsExternal`
takes each `Curve::oid` from DER's own translation.

## HOL Light proofs

`hol-light/<arch>/` holds rind's own [HOL Light](https://hol-light.github.io/)
proofs of the `asm!` blocks it runs, for routines whose published proofs do
not cover them, on [s2n-bignum](https://github.com/awslabs/s2n-bignum)'s
instruction models, tactics, and specs in rind's fork of it,
`thirdparty/s2n-bignum`, the revision rind's transliteration pins with rind's
changes, which [its `RIND.md`](/thirdparty/s2n-bignum/RIND.md) lists.
Each proof's object code is the block's bytes as rind's release build emits
them, which `admin/prove` extracts as `hol-light/objects.txt` lists, so no
transliteration is trusted: the proof lists the bytes and fails unless the
build's are the same. An axiom in
`Rind/<Arch>/` that restates one of these theorems names the file, whose
revision is rind's commit. `sh/subshell.sh hol-light -- admin/prove
hol-light` checks them, and the s2n-bignum proofs the fork's `RIND.md` lists
as changed, in nixpkgs' HOL Light, each target's base loaded once and its
proofs in parallel, one per CPU. Each proof runs in a directory holding only
the files `objects.txt` says it reads. `admin/prove hol-light <arch>
<proof>...`, such as `admin/prove hol-light armv7 ct_compare_16`, checks only
those proofs and the proofs that load them, and `admin/prove --fast hol-light
<arch>` skips each proof that passed under its current key before. A session,
below, holds every object file, so check a new read with `admin/prove
hol-light` too.

To develop one, `sh/subshell.sh hol-light -- admin/prove session
<arch> [<file>]` starts a HOL Light session, on Linux, in which a proof
loads as `admin/prove hol-light` compiles it: s2n-bignum's `base.ml` for
`x86_64`, `aarch64`, or `armv7` (the AArch32 model's) loaded, on the same
load path, in the directory
holding the object code the proofs read. Given a file, such as
`proofs/hol-light/armv7/ct_compare_16.ml`, it loads it and exits, failing if
any of it fails; otherwise it reads OCaml from stdin. Loading `base.ml`
takes minutes, so the first session on a set of inputs (HOL Light, DMTCP,
the kernel, and the fork's files) checkpoints it with DMTCP into an image of
about 400 MB in `~/.cache/rind/hol-light/`, which every later session on
those inputs, in any worktree, restores in under a second.

- `x86_64/sha512_block_data_order_avx2.ml`:
  `SHA512_AVX2_SUBROUTINE_CORRECT`, rind's proof that the naked function
  `low::x86_64::sha512::sha512_block_data_order_avx2`, OpenSSL's routine for
  AVX2, computes s2n-bignum's FIPS 180-4 spec, `sha512_hash_blocks`, and
  stores it to the state, on s2n-bignum's x86 model with
  the instructions rind's fork adds (`thirdparty/s2n-bignum/RIND.md`). A
  naked function's object code is its whole section with its relocations and
  the read-only data they reach, here the round constants, which
  `admin/prove` extracts as an object file; the proof checks the constants
  against FIPS 180-4's. Its stack frame, which the routine aligns
  down to 2048 bytes, lies in the 3440 bytes below the stack pointer.
- `x86_64/sha256_block_data_order_avx2.ml`:
  `SHA256_AVX2_SUBROUTINE_CORRECT`, rind's proof that the naked function
  `low::x86_64::sha256::sha256_block_data_order_avx2`, OpenSSL's routine for
  AVX2, computes s2n-bignum's FIPS 180-4 spec, `sha256_hash_blocks`, and
  stores it to the state, as `sha512`'s above, on the same model; the proof
  checks its round constants against FIPS 180-4's. Its stack frame, which the routine aligns down to 1024
  bytes, lies in the 1648 bytes below the stack pointer.
- `x86_64/aes_hw_ctr32_encrypt_blocks.ml` and `x86_64/aes_hw_cbc_encrypt.ml`:
  `AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT`,
  `AES_HW_CBC_ENCRYPT_ENCRYPT_SUBROUTINE_CORRECT`, and
  `AES_HW_CBC_ENCRYPT_DECRYPT_SUBROUTINE_CORRECT`, rind's proofs that the
  naked functions `low::x86_64::aes_ctr::aes_hw_ctr32_encrypt_blocks` and
  `low::x86_64::aes_cbc::aes_hw_cbc_encrypt`, aws-lc's AES-NI routines,
  called in place as `hw_ctr32`, `hw_encrypt`, and `hw_decrypt` call them,
  leave each block of the buffer its CTR32 or CBC result in
  `x86_64/aes_hw_spec.ml`, under an `AES_KEY` of 9, 11, or 13 rounds, on the
  same model; `x86_64/aes_hw_lib.ml` holds what the two proofs share. CTR's
  stack frame lies in the 160 bytes below the stack pointer and CBC's in the
  48. The routines start their own Mach-O sections, aligned to 32 bytes for
  CTR and 16 for CBC. `admin/apple-bytes` checks them against the Linux
  objects that `Rind/X86_64/AesModesLow.lean`'s theorems cover.
- `aarch64/bn_mul_mont.ml`: `BN_MUL_MONT_SUBROUTINE_CORRECT`, rind's
  proof that the naked function `low::aarch64::mont::bn_mul_mont`, aws-lc's
  Montgomery multiplication, writes the Montgomery product
  `x * y / 2^(64k) mod m` of its `k`-word operands, as s2n-bignum's
  `bignum_montmul` states it, given `-m^-1 mod 2^64` and
  `x * y <= 2^(64k) * m`, for every width from two words up: for `k < 2^58`,
  a 16-aligned stack pointer, and `z` and the `16k + 128` bytes below the
  stack pointer disjoint from the code, the inputs, and each other, so `z`
  may not alias `x`. Apple's copy starts its own 32-byte aligned Mach-O
  section. `admin/apple-bytes` checks that its bytes match the proven Linux
  object. At a multiple of four it also needs `x + 32` and `m + 32` not to wrap
  past `2^64`, since the 4x path reads the carry of adding 32 to those
  pointers. On arm64 macOS, [XNU sets the maximum user address](https://github.com/apple-oss-distributions/xnu/blob/f6217f891ac0bb64f3d375211650a4c1ff8ca1ea/osfmk/mach/arm/vm_param.h#L129-L139)
  to `0x00007ffffe000000`, leaving room even with a tagged top byte.
  The theorem covers the dispatch, the stack frame, and the
  callee-saved registers the function restores. It joins one theorem for
  each routine the dispatch reaches, each with that routine's own frame:
  `BN_MUL_MONT_GENERIC_SUBROUTINE_CORRECT` for a width that is not a multiple
  of four, which the width-generic path runs in up to `8k + 72` bytes;
  `BN_MUL_MONT_MUL4X_SUBROUTINE_CORRECT` for a multiple of four, through
  `__bn_mul4x_mont` in `8k + 160` bytes, except a multiple of eight with
  `x = y`; and `BN_MUL_MONT_SQR8X_SUBROUTINE_CORRECT` for that case, the
  squarings `__bn_sqr8x_mont` runs in `16k + 128` bytes.
  `Rind/Aarch64/RsaMont.lean` derives the joined theorem from a generated axiom on the
  wrapper `low::aarch64::mont::mul_mont` and proves rind's `mont_mul` and
  `mont_sqr` return their products for inputs in `MontArgs`.
  The function has no relocations.
- `x86_64/sha256_compress_blocks_shaext.ml` and
  `x86_64/sha256_finish_shaext.ml`: `SHA256_COMPRESS_BLOCKS_SHAEXT_CORRECT`
  and `SHA256_FINISH_SHAEXT_CORRECT`, rind's proofs that the blocks in
  `low::x86_64::sha256::sha256_compress_blocks_shaext` and
  `sha256_finish_shaext`, its routines for the SHA extensions, compute
  s2n-bignum's FIPS 180-4 spec, `sha256_hash_blocks`. The first stores it to
  the state over its blocks, any number of them. The second leaves the
  digest's bytes in xmm2 and xmm1, over its blocks and then the padded block,
  or two, that it builds from the tail's whole 16-byte lanes in memory, the
  lane where the message ends as r10 and r11, and the length's word in r8.
  Both run one round body, which `x86_64/sha256_shaext_rounds.ml` proves
  once, `SHA256_SHAEXT_ROUNDS_CORRECT`. They read the round constants and
  the byte-swap mask through rcx from the static `low::x86_64::sha256::K`,
  whose bytes `admin/prove` extracts and the proof checks against FIPS
  180-4's. `Rind/X86_64/Sha256Shaext.lean` derives both wrapper contracts and
  proves that the finish's padding, plain Rust above its block, builds the
  block, or two, that FIPS 180-4 pads.
- `armv7/ct_compare_16.ml` and `armv7/ct_compare_bytes.ml`: `CT_COMPARE_16_CORRECT` and `CT_COMPARE_BYTES_CORRECT`,
  that the blocks in `low::arm::cpu::ct_compare_16` and `ct_compare_bytes` return zero exactly when their inputs are equal,
  and `CT_COMPARE_16_SAFE` and `CT_COMPARE_BYTES_SAFE`, in s2n-bignum's style,
  that their trace of loads and branches is a function of the addresses and
  length alone, each load in bounds. They are A32 routines in a
  `global_asm!`. `admin/prove` finds them by their symbols without rind's
  version, and the
  theorems, on the fork's AArch32 model below, cover each from entry to
  return for a caller in A32 or T32, so every armv7 target, the Thumb-2
  Rust of `armv7-linux-androideabi` and the `thumbv7` targets included,
  runs the code they are about. `ct_compare_bytes` saves R4 and LR in the
  8 bytes below SP, which its theorems assume aligned, below 2^32, and
  apart from the code and, for `CT_COMPARE_BYTES_CORRECT`, the strings.
- `armv7/gcm_init_neon.ml` and `armv7/gcm_ghash_neon.ml`:
  `GCM_INIT_NEON_SUBROUTINE_CORRECT` and
  `GCM_GHASH_NEON_SUBROUTINE_CORRECT`, rind's proofs that aws-lc's NEON
  GHASH in `low::arm::ghash_armv4`, which armv7 runs without the crypto
  extension, computes SP 800-38D's GHASH. `gcm_init_neon` stores the key H
  twisted, H times x modulo POLYVAL's polynomial x^128 + x^127 + x^126 +
  x^121 + 1, as s2n-bignum's `ghash_twist` states it, and `gcm_ghash_neon`
  leaves in Xi `nist_ghash`, the fork's SP 800-38D spec, of its blocks
  under H from Xi, for one block up. Its loop builds each 64x64 carry-less
  product from eight `vmull.p8` byte products; `PMUL_P8_CONV` proves each
  of the three a Karatsuba step needs, and the shift reduction after them
  is Gueron's Proposition 3, `polyval_reduce_prop3`, as one bit-blasted
  identity, so each block is s2n-bignum's `polyval_dot` with the twisted
  key, which its `NIST_GHASH_IS_POLYVAL` relates to `nist_ghash`. Both are
  A32 routines in a `global_asm!` that `admin/prove` finds by their
  symbols, and the theorems cover each from entry to return for a caller in
  A32 or T32, so every armv7 target. `GCM_INIT_NEON_SAFE` and
  `GCM_GHASH_NEON_SAFE` prove that each one's branch and memory-access trace
  depends only on its addresses, block count, and return address, and every
  access stays within H, the table, Xi, or the input.
  `Rind/Armv7/GhashNeon.lean` restates the functional theorems about
  `NeonTable::new` and `NeonTable::ghash`, and `Rind/Armv7/AesGcm.lean`'s
  `neon_new_ghashFor` proves the table `new` builds hashes as `GhashFor`
  asks, which `Parts::tagged`'s proof takes.
- `armv7/poly1305_arm.ml`: `OPENSSL_POLY1305_NEON2_ADDMULMOD_SAFE` proves
  that the two-lane add-multiply routine's branches and memory accesses
  depend only on its four pointers, entry point, and return address. It
  reads the first 40 bytes of each input and writes the first 40 bytes of
  the output, including when the output aliases the accumulator.
  `OPENSSL_POLY1305_NEON2_ADDMULMOD_CORRECT` proves that the stored
  digits in both lanes equal `poly1305_addmul26`. When the limbs of
  `x + c` fit in 28 bits and those of `y` in 27, `POLY1305_ADDMUL26`
  bounds the result limbs to 27 bits and gives the field value
  `(x + c) * y mod (2^130 - 5)` in each lane.
  `OPENSSL_POLY1305_NEON2_BLOCKS_SAFE` proves the trace through return for
  every 32-bit length, including zero. Branches and addresses depend only
  on the arguments, stack pointer and return address. Reads stay within the
  input, accumulator, key table and stack frame. The routine returns zero
  for empty input and `(len - 1) % 32 + 1` otherwise.
  `OPENSSL_POLY1305_NEON2_BLOCKS_CORRECT` proves both stored lanes through
  return for the same lengths. Each 64-byte iteration computes
  `h*r⁴ + m₀*r² + m₁` per lane, and the optional 32-byte iteration computes
  `h*r² + m`, including the high bit of each full block. `POLY1305_RUN_FIELD`
  proves these equations modulo the prime. With 28-bit accumulator limbs
  and 27-bit table limbs, consuming a pair leaves all limbs below 2²⁷.
  The blocks routine restores SP and the callee-saved NEON registers Q4–Q7.
  A call that consumes zero pairs preserves the incoming accumulator.
  In Lean, `Rind/Armv7/Poly1305Mac.lean`'s `mac_spec` proves that the
  Aeneas translation of the Rust constructor, any sequence of `add_bytes`
  calls, and `finish` returns RFC 8439's tag. The invariant keeps the
  unconsumed suffix and both accumulators' outstanding powers of the key.
  The proof covers the empty message, partial blocks, and updates spanning
  multiple one-MiB assembly calls, the translated one-MiB cap and
  consumed-byte subtraction in `blocks` included. `Rind/Armv7/Axioms.lean`
  checks its dependencies on the squaring, in-place add-multiply and
  `neon2_blocks` contracts, which state only the assembly calls.
- `armv7/sha1_armv4.ml` proves that each of aws-lc's three routines,
  `sha1_block_data_order_hw`, `_neon`, and `_nohw`, stores the FIPS 180-4
  compression of one or more blocks from an arbitrary chaining state.
  `SHA1_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT` covers the crypto
  extension's routine from entry through return to an A32 or T32 caller,
  including its 64-byte stack frame.
  `SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT` and
  `SHA1_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` cover the NEON and
  integer routines from entry through return with the 120 and 360 bytes
  below the stack pointer that their frames use. The three functional
  theorems express the message as big-endian word reads and the state as
  little-endian word reads. The NEON routine aligns its frame down to 16 bytes, so
  its proof names the frame by an offset of at most 16 from the region's
  base. Its last block reloads that block's words, which the proof steps
  through. For each routine a `_TRACE` theorem also proves that the code,
  state and message addresses, block count, incoming stack pointer and
  return address determine its trace through return. The NEON routine's
  `ldrne r9, [sp]` is conditional: after the last block, SP is already
  restored and the load is skipped. So
  `SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_SAFE` also bounds that routine's
  trace with `memaccess_inbounds`: every load stays inside the 120 bytes
  below the stack pointer, the state, the message, or the four round
  constants, and every store inside the stack region or the state. The other
  two routines' traces carry no such bound. The shared
  specification, `sha1_spec.ml`, checks the padded `abc` block against its
  known digest. The proof reads the four round constants from the same
  release object as the instruction bytes.
  `Rind/Armv7/Sha1Entry.lean` derives the three wrapper contracts from
  `Rind/Armv7/Generated/HolLight.lean`, over `Rind/HolSha1.lean`'s
  transliteration of `sha1_spec.ml`, and proves that the Rust block
  dispatch computes the FIPS 180-4 block function on every armv7 CPU,
  including its empty-input return. As for SHA-256 below,
  `Rind/Armv7/ShaBlocks.lean` composes it with the padded tail, the
  generated `Rind/Armv7/Sha.lean` proves the SHA-1 `Hash` impl, and
  `Rind/Armv7/DigestApi.lean`'s `sha1_context` covers the `SHA1` static
  through `Context::new`, `update`, `finish`, and `Digest::as_ref`.
- `armv7/sha256_armv4.ml`: `SHA256_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT`,
  rind's proof that aws-lc's `sha256_block_data_order_hw` in
  `low::arm::sha_armv4`, which armv7 runs where the CPU has the crypto
  extension, stores to the state s2n-bignum's FIPS 180-4 spec,
  `sha256_hash_blocks`, of its blocks from the state, for one block up.
  Stepping keeps each Q register a `sha256_quad` of the spec's words, so
  each `sha256h` and `sha256h2` pair is four of the spec's rounds,
  `SHA256H_STEP`, and each `sha256su0` and `sha256su1` pair four words of
  its message schedule. The routine reaches K256 through an offset in a
  literal word before it, so `admin/prove` extracts the code from K256
  through the routine's end, `K256..sha256_block_data_order_hw`, with
  `sha256_block_data_order_nohw` and `_neon` between, and the proof reads
  K256's words and the literal from that code. The theorem covers the
  routine from entry to return for a caller in A32 or T32, so every armv7
  target. `SHA256_BLOCK_DATA_ORDER_HW_CORE_TRACE` gives the crypto-extension
  routine's exact sequence of loads, stores, and jumps from entry through
  the state store for any positive block count the routine accepts.
  `SHA256_BLOCK_DATA_ORDER_HW_SUBROUTINE_TRACE` adds the final jump to
  the caller's return address. `SHA256_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT` and
  `SHA256_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` prove the same of the
  NEON and integer routines, which armv7 runs without the crypto extension,
  over the message as one region of memory. Stepping names each state word
  by the spec's round that computes it, `SHA256_NOHW_ROUNDS` and
  `SHA256_NEON_ROUNDS`, and the NEON routine's Q registers as quads of
  schedule words; each loop runs its 48 scheduling rounds unrolled.
  The corresponding `_SUBROUTINE_TRACE` theorems obtain each block's
  observations in that same execution. They compose the blocks with the
  loop branches, the prologue and the pop that reads the saved registers
  and jumps to the caller. For all three routines the public inputs are
  the code, state and message addresses, block count, incoming stack
  pointer and caller's return address. Two calls to the same routine
  agreeing on these inputs emit identical traces, including the aligned
  NEON frame accesses, the pop's stack read and the final jump destination.
  The integer and NEON routines' traces hold conditional accesses: the
  integer routine's `ldreq r3, [sp, #0x40]`, and the NEON routine's
  `strne r1, [sp, #0x44]`, `ldrne r2, [sp]` and `ldreq sp, [sp, #0x4c]`,
  each recorded with length zero when skipped. So
  `SHA256_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_SAFE` and
  `SHA256_BLOCK_DATA_ORDER_NEON_SUBROUTINE_SAFE` bound those traces with
  `memaccess_inbounds`: every load stays inside the 112 or 136 bytes below
  the stack pointer, the state, the message, K256 with its terminator, or
  the NEON routine's literal, and every store inside the stack region or
  the state. The crypto extension routine has no conditional access, and
  its trace carries no such bound.
  `Rind/Armv7/Sha256Entry.lean` derives the three wrapper contracts from
  the generated axioms and proves that the Rust block dispatch computes the FIPS 180-4 block
  function on every armv7 CPU, including its empty-input return.
  `Rind/Armv7/ShaBlocks.lean` composes the dispatch with the padded tail.
  The generated `Rind/Armv7/Sha.lean` then proves the SHA-256 `Hash` impl,
  including streaming updates and finalization. The lines `Sha.lean` and
  `Blockwise.lean` mark armv7's add a hypothesis that each slice a call
  takes is under 2^32 bytes, the routines' length limit, rather than
  assuming the platform's word size; the accumulated byte count can exceed
  it.
  `Rind/Armv7/DigestApi.lean` composes that proof through the public digest
  dispatch. `sha256_context` covers the `SHA256` static, `Context::new`, any
  partition of a message into `update` calls, and the bytes `finish` returns
  through `Digest::as_ref`. The shared `Context.finish_reset_spec` carries
  each digest result over to `finish_reset` and proves the context is fresh.
  `admin/prove` derives its dispatch model from the
  x86_64 model whose Rust quotes it checks. `Rind/Armv7/Axioms.lean` checks
  the new theorems use only the generated SHA-256 assembly axioms
  beyond Lean's axioms.
  HMAC over SHA-1 and SHA-256 composes both `Hash` impls' proofs: the
  generated `Rind/Armv7/Hmac.lean`, `HmacDispatch.lean`, and `HmacApi.lean`
  are x86_64's with the target renamed and with only the SHA-1 and SHA-256
  statics, keys, and computations in the HMAC API model. The digest model
  also covers the SHA-512 family. The HMAC proofs cover `Key::new` with keys of any
  length, `sign`, `verify`, updates, `Context::sign`, keyed restart with
  `Context::sign_reset`, and cloning the
  streaming state under a `Context` on every armv7 CPU, and
  `Rind/Armv7/Axioms.lean` checks they rest only on the SHA-1 and SHA-256
  generated axioms above and, for `verify`, the constant-time compares'.
- `armv7/sha512_armv4.ml`: `SHA512_BLOCK_DATA_ORDER_NEON_SUBROUTINE_CORRECT`,
  rind's proof that aws-lc's `sha512_block_data_order_neon` in
  `low::arm::sha_armv4`, which armv7 runs where the CPU has NEON, stores to
  the state s2n-bignum's FIPS 180-4 spec, `sha512_hash_blocks`, of its
  blocks from the state, for one block up. Its first 16 rounds are
  straight-line D-register code and its other 64 a loop of four 16-round
  passes on a constant counter, which stepping unrolls, so stepping a
  block's 2,897 instructions keeps each Q register a join of two of the
  spec's words:
  each state word is the round's `a` or `e` it was, the round's sums fold
  into the next round's, and the schedule's vector operations, split into
  their lanes, fold into `sha512_msg_schedule`. The routine reaches K512
  through an `adr` back to it, so `admin/prove` extracts the code from
  K512 through the routine's end, `K512..sha512_block_data_order_neon`,
  with `sha512_block_data_order_nohw` between. The theorem covers the
  routine from entry to return for a caller in A32 or T32, so every armv7
  target. `Rind/Armv7/Sha512Entry.lean` derives the contract of
  `compress_neon` from its generated axiom. For the integer routine,
  `SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_CORRECT` proves the same result
  for `compress_nohw`. A round invariant tracks the eight working words and
  the last sixteen schedule words as SP moves down eight bytes per round.
  The block proof composes all 80 rounds with feed-forward. The outer loop
  advances by 128 bytes per block and restores the caller's registers from
  the 752-byte frame. `SHA512_BLOCK_DATA_ORDER_NOHW_SUBROUTINE_SAFE`, in
  s2n-bignum's style, proves its trace of loads, stores, and branches from
  entry to return a function of the code's address, the three arguments,
  SP, and the return address alone, each access in K512, the blocks, the
  state, or the 752 bytes below SP, and each store in the last two. Each
  round's trace is proven once per body and branch and chained 80 times;
  the low byte of K512's word that ends each loop decides only a
  predicated `orr`, whose value the proof takes from K512's bytes.
- `armv7/vpaes_encrypt.ml`: `VPAES_ENCRYPT_FIPS197_SUBROUTINE_CORRECT`,
  rind's proof that aws-lc's `vpaes_encrypt` in `low::arm::vpaes_armv7`,
  which armv7 runs for an AES block without the crypto extension, stores
  FIPS 197's cipher of its block, as the fork's `common/fips197.ml` states
  its rounds, under AES-128, AES-192, or AES-256 round keys in the form
  `vpaes_schedule` gives them: the first through vpaes's input transform,
  the middle ones mixed, transformed, and xored with 0x5b, and the last
  xored with 0x63, each permuted as ShiftRows has left that round's state.
  It rests on `VPAES_ENCRYPT_SUBROUTINE_CORRECT`, that the routine computes
  `vpaes_cipher`, vpaes's rounds of `vtbl` lookups as the code runs them,
  and `VPAES_CIPHER`, that those rounds are FIPS 197's on a state whose
  bytes pass through vpaes's GF(2)-linear transform, permuted as ShiftRows
  has left them; each round's lanes are a bit-blasted identity over the
  S-box outputs, once the 256 bytes check the S-box tables. Stepping keeps
  each `vtbl` lane folded until its index is known and names each round's
  intermediate values. `admin/prove` extracts the code from
  `_vpaes_consts` through the routine's end, resolving its two calls to
  `_vpaes_preheat` and `_vpaes_encrypt_core` as the linker does. The
  theorem covers the routine from entry to return for a caller in A32 or
  T32, so every armv7 target. `VPAES_ENCRYPT_SAFE` proves that its branch
  and memory-access trace depends only on the round count and addresses.
- `armv7/vpaes_ctr32.ml`: `VPAES_CTR32_FIPS197_SUBROUTINE_CORRECT`, rind's
  proof that aws-lc's `vpaes_ctr32_encrypt_blocks` in
  `low::arm::vpaes_armv7`, which armv7 runs for the CTR32 blocks bsaes
  leaves, called in place as rind calls it, xors each block with FIPS 197's
  cipher of its counter block, `aes_ctr32_block` of `armv7/aes_ctr32_spec.ml`,
  under round keys in `vpaes_schedule` form. Each block goes through
  `_vpaes_encrypt_core`, whose own theorem, `VPAES_ENCRYPT_CORE_CORRECT` in
  `armv7/vpaes_encrypt.ml`, the loop applies whole; `vpaes_encrypt` applies
  it too. `admin/prove` extracts the code from `_vpaes_consts` through the
  routine's end, whose first 0x320 bytes are `vpaes_encrypt.ml`'s.
  `VPAES_CTR32_ENCRYPT_BLOCKS_SAFE` proves a secret-independent trace
  for every supported block count, including zero.
- The `VPAES_SET_ENCRYPT_KEY_{128,192,256}_SUBROUTINE_CORRECT` theorems in
  `armv7/vpaes_set_encrypt_key.ml` prove that key setup returns zero and
  stores the round count and all 11, 13 or 15 FIPS 197 round keys in
  `vpaes_schedule` form. The AES-192 expansion in `common/fips197_192.ml`
  is checked against all 52 words in FIPS 197 Appendix A.2.
  `VPAES_SET_ENCRYPT_KEY_SAFE` proves that the key length and public
  addresses determine the trace and all memory accesses stay in bounds.
- `VPAES_ENCRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT` in
  `armv7/vpaes_encrypt_key_to_bsaes.ml` proves that the conversion
  `NeonKey::new` runs once at setup turns round keys in `vpaes_schedule`
  form into `bsaes_schedule` form and stores the round count plus one.
  `bsaes_schedule` and `bsaes_round_key`, in `armv7/bsaes_schedule.ml`,
  are the plain layout `_bsaes_key_convert` reads and the bsaes proofs
  take. `VPAES_ENCRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT`
  states the same for any source keys, and
  `VPAES_ENCRYPT_KEY_TO_BSAES_SAFE` proves that the round count and
  public addresses determine the trace and all memory accesses stay in
  bounds.
- `VPAES_DECRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT` in
  `armv7/vpaes_decrypt_key_to_bsaes.ml` proves the matching conversion for
  `NeonDecKey::new`. The source contains equivalent inverse keys in
  decryption order. The routine undoes the byte transform and the row
  permutations, then writes `bsaes_schedule` and the round count plus one.
  `VPAES_DECRYPT_KEY_TO_BSAES_SAFE` proves the trace and memory bounds.
- `armv7/vpaes_set_decrypt_key.ml` proves the three
  `VPAES_SET_DECRYPT_KEY_*_SUBROUTINE_CORRECT` theorems for AES-128,
  AES-192, and AES-256. They reuse the encryption expansion, writing the
  keys in reverse order with InvMixColumns applied to the middle keys.
  The expansion loop leaves zero in R0. `VPAES_SET_DECRYPT_KEY_SAFE`
  proves the trace and memory bounds.
- `VPAES_DECRYPT_FIPS197_SUBROUTINE_CORRECT` in `armv7/vpaes_decrypt.ml`
  proves the single-block inverse cipher under that schedule. The four
  lookup pairs contribute the coefficients of InvMixColumns.
  `VPAES_DECRYPT_SAFE` proves the trace and memory bounds. Both theorems
  allow the input and output to alias.
- `BSAES_DECRYPT8_ALT_CORRECT` in `armv7/bsaes_cbc_encrypt.ml` proves the
  eight parallel inverse ciphers after the first key and shuffle loads.
  The inverse S-box proof checks each bit of the circuit against its
  truth table. `BSAES_DECRYPT8_CORE_SAFE` covers the trace from entry.
  `AES_EQ_INV_CIPHER` in `armv7/neon_aes_inverse.ml` relates their round
  order to `aesv8_decrypt` for each AES key size.
- `BSAES_CBC_ENCRYPT_SUBROUTINE_CORRECT` in the same CBC file proves
  in-place CBC decryption for eight or more blocks with remainder 0, 6,
  or 7 modulo eight. The caller supplies a byte count and a writable IV.
  The routine returns the last original ciphertext in the IV.
  `BSAES_CBC_ENCRYPT_SAFE` proves that every access stays in bounds and
  the public counts and addresses determine the trace through return.
- `BSAES_CTR32_SUBROUTINE_CORRECT` in `armv7/bsaes_ctr32.ml` proves that
  aws-lc's `bsaes_ctr32_encrypt_blocks` xors each block in place with FIPS
  197's cipher of its `aes_ctr32_block` counter, from eight blocks on,
  with round keys in `bsaes_schedule` form for AES-128, AES-192, or AES-256.
  The routine converts the keys into its stack frame, encrypts batches of
  eight counter blocks, and writes only the remaining blocks in a short
  tail. The ABI proof covers entry through return and restores the
  caller's saved registers. `BSAES_CTR32_ENCRYPT_BLOCKS_SAFE` proves that
  the whole call's branch and memory-access trace depends only on the
  public addresses, block count, and round count, and every access stays
  within the declared regions.
- `BSAES_ENCRYPT8_CORE_CORRECT` in `armv7/bsaes_ctr32.ml` proves that aws-lc's
  `_bsaes_encrypt8_alt`, the bitsliced cipher `bsaes_ctr32_encrypt_blocks`
  in `low::arm::vpaes_armv7` runs on each eight counter blocks, returns
  FIPS 197's cipher of each block, `aes_fips_cipher` of
  `armv7/aes_cipher_spec.ml` (which `vpaes_encrypt.ml` states its rounds in
  too), from its entry to its return, given the blocks and round key 0 in
  `bsaes_round_key` form, the middle round keys bitsliced as
  `_bsaes_key_convert` stores them, and after them the last round key in
  memory order, xored with 0x63 as `bsaes_ctr32_encrypt_blocks` stores it;
  the keys carry the S-box's xor with 0x63. Each block of the code is a theorem of its own: the S-box circuit's
  outputs are checked against FIPS 197's S-box by a 256-entry truth table
  per output bit, the bitslice, MixColumns, key xors, and unbitslice bit by
  bit, and each round's byte orders against FIPS 197's rounds lane by lane.
  `admin/prove` extracts the code from `_bsaes_decrypt8` through
  `bsaes_ctr32_encrypt_blocks`, since `bsaes_cbc_encrypt` between them
  calls `_bsaes_decrypt8`. `BSAES_KEY_CONVERT_CORRECT` proves the
  conversion from `bsaes_schedule` to that frame.
- `Rind/Armv7/AesNeon.lean` derives the contracts for both translated
  constructors, `NeonKey::new` and `NeonDecKey::new`, from the axioms
  `admin/hol-axioms-armv7` generates for `Schedule::vpaes`,
  `Schedule::to_bsaes`, `Schedule::vpaes_dec`, and `Schedule::to_bsaes_dec`.
  It uses the generated block, CTR32 and CBC contracts to prove both
  ciphers and their key schedules agree with Vale. `Rind/Armv7/AesSpec.lean`
  transliterates the HOL Light definitions, leaving opaque the byte
  transforms each vpaes schedule applies to link key setup to the ciphers.
  `Rind/Armv7/AesGcm.lean` proves that the
  translated `NeonKey::ctr32`, bsaes over the run `bsaes_blocks` picks and
  vpaes from the counter `add32` steps past it, XORs in GCTR's keystream.
- `armv7/x25519_neon.ml`: `X25519_NEON_SUBROUTINE_CORRECT`, rind's proof
  that BoringSSL's `x25519_NEON` in `low::arm::curve25519`, SUPERCOP's
  `neon2` Montgomery ladder, which armv7 runs for X25519's shared secret
  where the CPU has NEON, writes HOL Light's `rfcx25519` of the scalar and
  the point. It goes block by block: stepping names each 64-bit lane of the
  Q registers, and a lift follows the names back to the block's inputs,
  giving each lane's signed value as an integer expression with numeral
  bounds that rule out overflow, and checks the block's outputs congruent
  mod 2^255 - 19 to its result. Between blocks a field element is ten
  signed 32-bit limbs at radix 2^25.5, each within a bound every
  multiplication's input meets and its output keeps. The ladder's 255 bits
  are one theorem over the ladder's invariant, the inversion's addition
  chain its 12 rounds, and the routine's theorem composes them, the
  scalar's clamping, the point's unpacking, and the final freeze as big
  steps. The routine aligns its frame down to 32, so the theorem takes the
  832 bytes below sp, of which it uses at most 828. It covers the routine
  from entry to return for a caller in A32 or T32, so every armv7 target,
  and `Rind/Armv7/Curve25519.lean` derives `ladder_neon`'s statement from
  the axiom generated from it.
  `X25519_NEON_SUBROUTINE_SAFE` proves that the three buffer addresses,
  code location, caller's SP, and return address determine the branch
  and memory-access trace. The routine reads only the scalar, point,
  and frame, and writes only the output and frame.
- `armv7/aes_hw_set_key.ml`, `armv7/aes_hw_encrypt.ml`,
  `armv7/aes_hw_ctr32_encrypt_blocks.ml`, `armv7/gcm_init_v8.ml`, and
  `armv7/gcm_ghash_v8.ml`: rind's proofs that aws-lc's `aesv8-armx` and
  `ghashv8-armx` routines in `low::arm::aesv8_armx` and
  `low::arm::ghashv8_armx`, which armv7 runs where the CPU has the crypto
  extension, write FIPS 197's round keys
  (`AES_HW_SET_ENCRYPT_KEY_SUBROUTINE_CORRECT`), encrypt a block under them
  (`AES_HW_ENCRYPT_SUBROUTINE_CORRECT`), XOR CTR's keystream into blocks in
  place (`AES_HW_CTR32_ENCRYPT_BLOCKS_SUBROUTINE_CORRECT`), store the first
  two powers of the twisted GHASH key (`GCM_INIT_V8_SUBROUTINE_CORRECT`),
  and fold blocks into GHASH's state as `nist_ghash` does
  (`GCM_GHASH_V8_SUBROUTINE_CORRECT`), over `armv7/aesv8_spec.ml` and
  `armv7/aes_ctr32_spec.ml`. `Rind/Armv7/AesHw.lean`, from the axioms
  `admin/hol-axioms-armv7` generates, and `Rind/Armv7/GhashV8.lean` restate
  them about the Rust wrappers, and
  `AesHw.lean` proves the cipher and key schedule they state Vale's.
  `AES_HW_SET_DECRYPT_KEY_SUBROUTINE_CORRECT` in `armv7/aes_hw_set_key.ml`,
  `armv7/aes_hw_decrypt.ml`, and `armv7/aes_hw_cbc_encrypt.ml` prove the
  decryption key schedule, block decryption, and CBC, encryption over the
  cipher above and decryption over `armv7/aesv8_spec.ml`'s AESD and AESIMC
  rounds. `AesHw.lean` restates those contracts and proves the decryption
  schedule and rounds equal FIPS 197's equivalent inverse cipher. CBC's
  next-IV writeback updates a local copy that the wrapper discards.
  `AES_HW_SET_ENCRYPT_KEY_SAFE`,
  `AES_HW_SET_DECRYPT_KEY_SAFE`, `AES_HW_ENCRYPT_SAFE`, `AES_HW_DECRYPT_SAFE`,
  `AES_HW_CTR32_ENCRYPT_BLOCKS_SAFE`, `AES_HW_CBC_ENCRYPT_SAFE`,
  `GCM_INIT_V8_SAFE`, and `GCM_GHASH_V8_SAFE` prove that the addresses, key
  length or round count, block count, CBC's direction, incoming stack pointer,
  and return address determine each routine's trace through return, and that
  every access stays in its buffers, key schedule, IV, table, stack
  arguments, and frame, or, for the key setup, the code's round constants.
  Each loop's trace is `ENUMERATEL` of its iterations' traces, each a
  function of the iteration's addresses and of whether it is the last.
- `armv7/chacha_armv4.ml`: `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT` and
  `CHACHA20_CTR32_NEON_SUBROUTINE_CORRECT` prove aws-lc's ChaCha20 routines
  in `low::arm::chacha_armv4` from entry to return for an A32 or T32
  caller. Called in place, each leaves the buffer equal to the fork's RFC
  8439 `chacha20_encrypt` under the key, wrapping 32-bit block counter and
  nonce. The integer theorem covers every nonempty buffer. `CHACHA_DR`
  proves one double round, `CHACHA_ROUNDS` proves all ten, and `CHACHA_LOOP`
  composes the blocks and final byte loop.
  The NEON theorem covers buffers of at least 192 bytes. `CHACHA_NEON_ROUNDS`
  proves ten interleaved double rounds on three vector states and one integer
  state. `CHACHA_NEON_OUT` proves the in-place writes for full and partial
  groups. A remainder of 1–128 bytes after a full group returns to the
  integer loop on a different stack frame. `CHACHA_NEON_HANDOFF` proves
  that the routine restores D8–D15 before reusing their save area.
  Both routines use ADR to reach assembler-local constants.
  `ChaCha20_ctr32_nohw-32..ChaCha20_ctr32_neon` therefore extracts the 32
  bytes before the integer entry through the end of the NEON routine,
  including the integer loop used by the handoff. The theorems assume 4-byte alignment
  of SP, the key pointer and the counter-and-nonce pointer. The code, buffer,
  key, counter and nonce, and stack frame must each fit below 2^32. The
  frame (176 bytes for integer, 256 for NEON) must be separate from the
  other inputs and the code, and the buffer must be separate from the code.
  For both routines, the `_ROUNDS_SAFE` theorems give
  the trace of the ten double rounds, including their loop branches. Each
  double round makes six word loads and six word stores within the 32-byte
  spill area. The `_TAIL_SAFE` theorems give the trace
  of the byte loops: each iteration reads a stack byte and a buffer byte,
  writes the buffer byte, and branches on the number of bytes left.
  `CHACHA20_CTR32_NOHW_SUBROUTINE_SAFE` proves the scalar trace from entry
  to return depends only on the buffer address and length, the two input
  pointers, SP, and the code and return addresses. Its bounds include the
  four-byte slot at the caller's SP containing the counter-and-nonce pointer.
  `CHACHA_NEON_LOOP_SAFE` extends the NEON trace across successive
  256-byte groups, including the output stores and byte tail. It gives
  the public remaining length and buffer address when the routine hands
  up to 128 bytes to the integer loop. `CHACHA20_CTR32_NEON_SUBROUTINE_SAFE`
  proves the same entry-to-return trace contract as the scalar routine,
  including this handoff. Its bounds cover the 256-byte frame, 32 bytes of
  constants, and the caller's four-byte argument slot.
  `Rind/Armv7/ChaCha20Cipher.lean` restates both correctness theorems and
  proves the dispatch's result over them; its module doc names both
  `_SUBROUTINE_SAFE` theorems, which HOL Light checks on their own.
  It also proves counter advancement and the block-zero call that derives
  the one-time Poly1305 key. Without NEON, Poly1305 is HACL\*'s streaming
  `Hacl_MAC_Poly1305`, which rind copies into `low/portable/mac_poly1305.rs`
  so that Aeneas translates it, with its finish's `eq_mask` and `gte_mask`
  copied there too, behind the `low::ct::opaque` barrier the proofs model as
  the identity. `Rind/Armv7/HaclPoly1305Buffer.lean` proves
  the arithmetic of its pending bytes and RFC 8439's accumulator over whole
  blocks, `Rind/Armv7/HaclPoly1305Block.lean` its block init, update, and finish,
  and `Rind/Armv7/HaclPoly1305.lean` the translated `reset`, `update`, and
  `digest` against RFC 8439's tag. `Rind/Armv7/ChaCha20Poly1305.lean` proves
  HACL\*'s `chacha20_init`, composes ChaCha20 with either Poly1305 into RFC
  8439's AEAD, and carries it through `mid::chacha20poly1305` to the public
  `aead::Key` theorems. Disjoint live ranges for the AAD, in-place buffer,
  and Poly1305 state give the cumulative MAC length bound HACL\*'s 32-bit
  length counter needs. `Rind/Armv7/XChaCha20Poly1305.lean` proves HACL\*'s
  HChaCha20 and the subkey against draft-irtf-cfrg-xchacha-03 and carries
  the same glue through `mid::xchacha20poly1305` to `RandomizedNonceKey`'s
  seal and open. Its `Vec<u8>` seal takes at most 2^30 - 16 bytes: the
  `Vec` model tracks no capacity, and below that bound std's amortized
  growth, at most twice the old capacity, stays within armv7's `isize::MAX`
  whatever the capacity, so `extend` appends as the model says.
  `Rind/Armv7/ChaCha20Api.lean` proves `cipher::ChaCha20`'s
  `apply_keystream`, refusing a buffer the 32-bit block counter cannot cover,
  for a buffer in the 32-bit address space.
- `armv7/bn_mul_mont_nohw.ml` and `armv7/bn_mul8x_mont_neon.ml`, over the
  little-endian word load lemma of `armv7/montgomery.ml`:
  `BN_MUL_MONT_NOHW_SUBROUTINE_CORRECT` and
  `BN_MUL8X_MONT_NEON_SUBROUTINE_CORRECT`, rind's proofs that aws-lc's
  Montgomery multiplication routines in `low::arm::mont`, from entry to
  return for an A32 or T32 caller with `k` 32-bit words, write
  `x * y / 2^(32k) mod m` to the output when `x * y <= 2^(32k) * m`, given
  `-m^-1 mod 2^32`. The integer theorem covers `k >= 2`, with a frame of
  `4k + 52` bytes below SP and the two stack arguments above it, and
  `BN_MUL_MONT_NOHW_SUBROUTINE_SAFE` proves its trace depends only on the
  pointers, `k`, SP, and the code and return addresses. The NEON theorem
  covers `k` a multiple of eight below 8192, the most for which each
  column's two 64-bit lanes, worth `L + 2^16 H`, stay below `2^63`; it may
  write the `16k + 288` bytes below SP and reads the stack arguments above
  them. `BN_MUL8X_MONT_NEON_SUBROUTINE_SAFE` proves its trace, too,
  depends only on the pointers, `k`, SP, and the code and return addresses.
  `admin/hol-axioms-armv7` generates both results in
  `Rind/Armv7/Generated/RsaMont.lean`, reading each operand's `4k` byte
  prefix with `readLimbs` under the hypothesis that its slice spans it, and
  checks each frame against the manifest's linear bound. `Rind/Armv7/Mont.lean`
  derives `mont.nohw` and `mont.neon` from them, checks the little-endian
  32-bit limbs against Rust's 64-bit words and proves `mont_mul` and
  `mont_sqr` for RSA widths through 8192 bits. When the integer routine
  writes one fewer limb, `Rind/Armv7/MontReduce.lean` proves that
  `reduce_limb` ignores the stale high half and divides by the missing
  factor of `2^32` modulo the modulus.
  `Rind/Armv7/Rsa.lean` supplies the products to the public exponentiation
  and verification proofs shared with the portable backend. These cover
  PKCS#1 v1.5 with SHA-1, SHA-256, SHA-384 and SHA-512 and PSS with the
  three SHA-2 hashes. As in the ARMv7 hash proofs, the input message
  slice must be shorter than `2^32` bytes. The signature API proof covers all six SHA-2 statics,
  PKCS#1 and SPKI public key loading and loading from components.
  `Rind/Armv7/Rsa/Axioms.lean` pins their dependencies. The products also
  apply to private primes. The proof stops short of RSA signing on armv7.

The fork adds what these proofs need to s2n-bignum: specs from s2n-bignum
pull requests not yet merged, rind's own RFC 8439 spec of ChaCha20,
Poly1305, and ChaCha20-Poly1305, `common/chacha20poly1305.ml`, whose
known-answer tests `admin/prove hol-light` runs, the SHA extensions and
other instructions an s2n-bignum pull request adds to the x86 model, rind's
own additions to it, which `x86/proofs/rind_cosim.ml` checks against the CPU
with the pull request's, and `aarch32/`, an AArch32 model of the A32
instructions armv7's assembly runs, which `aarch32/proofs/simulator.ml`
checks against qemu-arm.
`sh/subshell.sh hol-light -- admin/prove cosim` runs both
CPU cosimulations and the Lean-to-HOL comparison below, on an x86_64 CPU with AVX2.

## Release Rust

Run `sh/subshell.sh prove -- admin/prove lean RindIsa.Rust` for the release
ELF checks, including assembly and drop glue. Use `admin/prove lean Rind.Rust`
for the [SymCrypt bridge](Rind/Rust.lean). The full Lean run includes both. On Linux x86_64 and
aarch64 the same release rlibs as [drop glue](#release-drop-glue) supply
two complete sections per architecture.

- `ct_copy::<32>` keeps each output byte for a one and copies the
  corresponding input byte for a zero. The trace theorem allows any
  condition word.
- `Coeffs::from_message_bits` writes all 256 coefficients in LSB-first
  order. For bit b, FIPS 203 (4.8) rounds 3329b/2 to the nearest integer,
  ties up. The proof covers the inlined `ct_select_i16(b, 1665, 0)` at
  every lane. There is no general standalone select in these objects.

The optional portable-only comparator is outside this calibration. Its
variable-length loop and x86 tail require different loop invariants.
Extending the calibration beyond these two functions requires an automated
ELF-to-RindIsa decoder.

[The programs](verified-garbage/RindIsa/Rust.lean) use the same
`Rind.AArch64` and `Rind.X86_64` instructions, encoders and semantics as
the assembly proofs. [The ELF reader](../admin/drop-glue) requires unique
whole-section definitions. It compares both sections with `rind-asm rust`,
including alignment, return bytes and the x86_64 message's one relocation,
which loads its mask. The message calls nothing. The reader resolves the
mask by the relocation's symbol-table index, checks that
`.rodata.cst16` is allocated and read-only, and compares the selected
16 bytes. Local names can repeat.
[The regression test](../admin/test-rust-mask) redirects that index between
two same-named locals. All other relocations in these sections fail the check.

[Arm](Rind/Rust/Arm.lean) and [x86](Rind/Rust/X86.lean) each prove a
terminating execution, restoration of the stack and callee-saved registers,
and VG's `ConstantTime` for both programs. The loop invariant tracks the
input and all completed 16-byte output rows. VG determinism gives the same
result for every execution. [The bridge](Rind/Rust.lean) extracts each
little-endian halfword and proves equality to SymCrypt's
`Polynomial.Decompress 1 (ByteDecode B)`. The instruction cases run in
`admin/prove vg` on each architecture.

The proofs assume the shared ISA models, correct ELF extraction and
linking, disjoint valid buffers and stack, ABI alignment and a public
return path. Both x86 programs are leaves that can write their 128-byte
System V red zone. The x86 message destination is 16-byte aligned. Rust
fills it with a vector that is not one repeated byte, so the compiler
emits inline stores instead of a call to the C library's `memset`. The
proof covers the standalone release symbols up to the ABI return. Copies inlined
elsewhere in the crate, call-site binding, downstream LTO and timing outside
VG's leakage model remain out of scope.

### Calibration

On desktop (Linux x86_64, rustc 1.98.1, Lean 4.36.0), before the bridge's
witnesses, checking the five files sequentially with warm imports took
9.94 s wall time and 2,133,672 KiB peak RSS. The shared ISA programs occupy 89 lines. The proof files
total 952 lines including comments, hypothesis witnesses and axiom checks
(142 common, 251 AArch64, 349 x86_64 and 210 for the bridge). This excludes the shared
ISA definitions and release builds. To repeat from `proofs/` after both
scoped checks, run the following in the prove shell.

```sh
lake env /usr/bin/time -f '%e %M' bash -ec '
  (cd verified-garbage && lean RindIsa/Rust.lean)
  lean Rind/Rust/Common.lean
  lean Rind/Rust/Arm.lean
  lean Rind/Rust/X86.lean
  lean Rind/Rust.lean
'
```

Adding `-C opt-level=2` to `build_asm` in place of release's level 3
inlined the copy and scalarized both message loops. Neither architecture
matched. Such changes need a new lift before the gate can pass.

Forcing `#[inline(never)]` on the select cost 2835 instructions per
decapsulation (2560 in the 256 calls alone), so it stays inline.
`sh/subshell.sh bench -- swole sim origin/main -- -p rind-bench --bench mlkem`
on x86_64 measured increases of 3.22%, 2.69% and 2.02% at ML-KEM-512,
768 and 1024, with unchanged aws-lc-rs instruction counts.

## Release drop glue

For Linux x86_64 and aarch64, `admin/prove lean` builds
[one downstream instantiation](../admin/drop-glue.rs) of
`core::ptr::drop_in_place::<T>` per type with optimizations, aborting panics
and no LTO. The helper exports each target's `size_of::<T>()`. The checked-in
[certificates](verified-garbage/RindIsa/Drop.lean) cover 70 entries and
the enum `rind::KeyPair`. The table gives each value's size in bytes, excluding
heap allocations. For the `boxed_*` entries the proof covers the freed block,
leaving the pointer itself outside the wipe requirement, and for the rest the
whole value. Every entry must wipe the heap blocks it frees before
deallocation, except ML-DSA's public expansion (below).

| Type | Entry | x86_64 | aarch64 |
|---|---|---:|---:|
| `aead::Key` | `aead_key` | 896 | 512 |
| `aead::RandomizedNonceKey` | `aead_randomized_nonce_key` | 32 | 32 |
| `aead::Sealer<'static>` | `aead_sealer` | 200 | 192 |
| `cipher::Aes` | `aes` | 288 | 272 |
| `cipher::AesCbcDecryptingKey` | `aes_cbc_decrypting_key` | 304 | 288 |
| `cipher::AesCbcEncryptingKey` | `aes_cbc_encrypting_key` | 304 | 288 |
| `cipher::AesCtr` | `aes_ctr` | 304 | 288 |
| `key_wrap::AesKek` | `aes_kek` | 40 | 40 |
| `agreement::Scalar` | `agreement_scalar` | 80 | 80 |
| `argon2::Secret` | `argon2_secret` | 16 | 16 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>>` | `boxed_ml_dsa_44` | 8 | 8 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>>` | `boxed_ml_dsa_65` | 8 | 8 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>>` | `boxed_ml_dsa_87` | 8 | 8 |
| `Boxed<rind::rsa::KeyPair>` | `boxed_rsa_key_pair` | 8 | 8 |
| `cipher::ChaCha20` | `chacha20` | 32 | 32 |
| `ecdsa::KeyPair` | `ecdsa_key_pair` | 2864 | 2864 |
| `ecdsa::Scalar` | `ecdsa_scalar` | 80 | 80 |
| `ed25519::KeyPair` | `ed25519` | 304 | 304 |
| `ed25519::Seed` | `ed25519_seed` | 32 | 32 |
| `ed448::KeyPair` | `ed448_key_pair` | 816 | 816 |
| `ed448::Seed` | `ed448_seed` | 57 | 57 |
| `aead::gcm::Key` | `gcm_key` | 960 | 528 |
| `hkdf::Prk` | `hkdf_prk` | 160 | 160 |
| `hkdf::Salt` | `hkdf_salt` | 160 | 160 |
| `hmac::Key` | `hmac` | 160 | 160 |
| `hmac::Context` | `hmac_context` | 384 | 384 |
| `hpke::Exporter` | `hpke_exporter` | 176 | 176 |
| `hpke::PrivateKey` | `hpke_private_key` | 432 | 432 |
| `hpke::PrivateKeyBytes` | `hpke_private_key_bytes` | 80 | 80 |
| `hpke::Recipient` | `hpke_recipient` | 1152 | 720 |
| `hpke::Sender` | `hpke_sender` | 1152 | 720 |
| `kem::DecapsulationKey<rind::kem::MlKem1024>` | `kem_decapsulation_key_1024` | 4872 | 4872 |
| `kem::DecapsulationKey<rind::kem::MlKem512>` | `kem_decapsulation_key_512` | 2568 | 2568 |
| `kem::DecapsulationKey<rind::kem::MlKem768>` | `kem_decapsulation_key_768` | 3720 | 3720 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem1024>` | `kem_decapsulation_key_bytes_1024` | 3168 | 3168 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem512>` | `kem_decapsulation_key_bytes_512` | 1632 | 1632 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem768>` | `kem_decapsulation_key_bytes_768` | 2400 | 2400 |
| `kem::DecapsulationKey<rind::kem::XWing>` | `kem_decapsulation_key_xwing` | 5000 | 5000 |
| `kem::EncapsulationKey<rind::kem::MlKem1024>` | `kem_encapsulation_key_1024` | 1616 | 1616 |
| `kem::EncapsulationKey<rind::kem::MlKem512>` | `kem_encapsulation_key_512` | 848 | 848 |
| `kem::EncapsulationKey<rind::kem::MlKem768>` | `kem_encapsulation_key_768` | 1232 | 1232 |
| `kem::EncapsulationKey<rind::kem::XWing>` | `kem_encapsulation_key_xwing` | 2480 | 2480 |
| `kem::Message` | `kem_message` | 32 | 32 |
| `kem::Seed<rind::kem::MlKem1024>` | `kem_seed_1024` | 64 | 64 |
| `kem::Seed<rind::kem::MlKem512>` | `kem_seed_512` | 64 | 64 |
| `kem::Seed<rind::kem::MlKem768>` | `kem_seed_768` | 64 | 64 |
| `kem::Seed<rind::kem::XWing>` | `kem_seed_xwing` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem1024>` | `kem_shared_secret_1024` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem512>` | `kem_shared_secret_512` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem768>` | `kem_shared_secret_768` | 32 | 32 |
| `kem::SharedSecret<rind::kem::XWing>` | `kem_shared_secret_xwing` | 32 | 32 |
| `KeyPair` | `key_pair` | 2872 | 2872 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>` | `ml_dsa_key_pair_44` | 4016 | 4016 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>` | `ml_dsa_key_pair_65` | 6128 | 6128 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>` | `ml_dsa_key_pair_87` | 7632 | 7632 |
| `ml_dsa::Seed` | `ml_dsa_seed` | 32 | 32 |
| `pbkdf2::Secret` | `pbkdf2_secret` | 168 | 168 |
| `encoding::Pkcs8` | `pkcs8` | 16 | 16 |
| `agreement::PrivateKey` | `private` | 240 | 240 |
| `aead::quic::HeaderProtectionKey` | `quic_header_protection_key` | 320 | 304 |
| `rsa::DecryptingKey` | `rsa_decrypting_key` | 12528 | 10472 |
| `rsa::KeyPair` | `rsa_key_pair` | 12528 | 10472 |
| `encoding::Sec1` | `sec1` | 336 | 336 |
| `agreement::SharedSecret` | `secret` | 67 | 67 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128f>` | `slh_dsa_sha2_128f` | 96 | 96 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192f>` | `slh_dsa_sha2_192f` | 144 | 144 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256f>` | `slh_dsa_sha2_256f` | 192 | 192 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128f>` | `slh_dsa_shake128f` | 96 | 96 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192f>` | `slh_dsa_shake192f` | 144 | 144 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256f>` | `slh_dsa_shake256f` | 192 | 192 |

The release check lifts exactly the helper's `glue!` entries and compares
every effect with the certificate for that target. Copies inlined into
downstream callers and stack scratch are outside the proof.

The helper is the manifest. [`admin/drop-manifest`](../admin/drop-manifest),
which `just ci` runs on any change to it, `rind/src/zeroize_on_drop.rs`,
`rind/src/high/signature/any.rs` or `rind-tests/tests/zeroing.rs`, fails
unless it names every type `zeroing.rs` checks. Under rind's `zeroize`
feature, which CI tests `zeroing.rs` with, each checked type must implement
`ZeroizeOnDrop`, which rind implements only in `zeroize_on_drop.rs`; the
script fails if any other file under `rind/src` names the trait, or if that
file names it anywhere it cannot read as an impl. It
requires a line per type listed there and, for a generic type, one
per parameter set `zeroing.rs` instantiates, with a `Boxed` line, named
`drop_boxed_*`, for each variant `any.rs` boxes. `rind::KeyPair` has no drop
of its own, so a caller can move a key out, and keeps its tag. Its own glue
`drop_key_pair` is lifted with a `variant!` line per variant `any.rs`
declares, which the script also requires: each exports an accessor that
returns the variant's payload or null by rustc's own `match`. Lifting the
accessors gives the tag's offset and width, each variant's tag range and its
payload's offset, so the enum's certificate requires, on every tag value of
a variant, every path taken to wipe exactly that payload, or for a `Boxed`
variant to leave the value and free the payload's block. The precondition
that the value is valid bounds a tag LLVM switches on with no compare
(below). The lifter fails
unless each object exports exactly the entries for its build, each by
its own symbol, so glue LLVM merges into an alias is lifted from the
section that holds it and still listed under its own name and size.

[The lifter](../admin/drop-glue) runs each entry symbolically, following
direct calls and tail calls through the ELF relocations into the same
release rlib that the byte check uses. Every path is explored: a switch on
an enum discriminant, a null pointer or a single bit (AArch64 TBZ, TBNZ and
TST) forks, pruned only by the outcomes the path already fixed (a constant
wider than the zero-extended field it is compared with never equals it, and
a bit above that width is clear), and each FEATURES test forks once per path. It records
each path's effects in order: calls of the proven wipes and `memset(p, 0,
n)`, stores of zero (immediates, the zero register, or vector registers
cleared by `xorps`, `pxor`, `vxorps`, `vpxor` or `movi`, so unrolled vector loops
count), other stores, and `__rust_dealloc`. Pointers and lengths are
tracked as offsets into the value or into a block whose pointer a field held
on entry, so a length may be such a field.

An indirect transfer is followed only where relocations name its target:
AArch64 BLR, or an x86 CALL or JMP, through a register holding a relocated
symbol's address, including one loaded from a static table's slot; an x86
CALL or JMP through a GOT or static table slot; and a jump table, x86's of
PC32 entries or AArch64's compact ADR, LDRB or LDRH, ADD and BR one, once
per entry its index can select. A compare bounds the index; an enum tag no
compare narrowed is bounded by the table itself, which runs to the next
table the function addresses in its section, as the drop's precondition is
a valid value, whose tag rustc's range metadata gives an entry. Any other
transfer stops its path: a function pointer read from the value or its heap
blocks, or a table slot without its own relocation.

One function pointer from the value is followed: an HPKE key's `ops` table,
in `Key<T, F>::free` only. hpke.rs builds each `#[repr(C)]` `KeyOps` only
through `KeyOps::new`, which sets its first word, `free`, to
`ZeroableBox::<T>::free`, and the lifter checks that text. LLVM merges the
`Key::free` bodies for every `T`, so the call says nothing of which `T`, and
the value's table decides at run time. It prints as one effect, `k.<off>`,
the free of the 8-byte box at `<off>` of the value, which stands for any of
the `box_*` entries: the lifter lifts every `ZeroableBox::free` whose address
a static table in the release rlib takes, and the certificate checks that
each writes only its own box and frees only blocks it owns, each wiped. The
lifter requires the box to sit next to the table pointer it reads, and the
certificate that no write reaches the box or its block before the call and
nothing touches the block after. Which `ZeroableBox::free` functions the
release rlib can call through a key table, and that the box is the key's, are
trusted.

ML-DSA's cached public expansion is public, so its `free_expansion`, which
must stay a call of its own, frees it unwiped: the lifter marks a free within
it `r`, a release, which needs no wipe but is otherwise a free.

Anything else also stops its path: an instruction outside the interpreted
subset, a call into a panic, a read of freed memory or of bytes only partly
stored, a loop on an unknown bound, or a callee-saved register not restored.
The other paths still run, then the lifter fails, listing every stop and
printing no certificate.

The lifter's instruction semantics, the ELF tools, linker, calling conventions
and disjoint stack are trusted. We assume `FEATURES` is disjoint from the value
and selects supported instructions, `detect_once` returns a valid mask,
preserves callee-saved registers and leaves the value untouched, and
`__rust_dealloc` and `memset` keep the ABI and touch only their arguments.

`rind-asm drops <arch>` must match the lifted effects and sizes on each
target. [Drop.lean](verified-garbage/RindIsa/Drop.lean) checks by `decide`
that each entry of the certificate has a path, and for each path: writes to
the value have constant lengths within it, the last write to every byte is a wipe, and each freed block was
wholly wiped before `__rust_dealloc` (byte by byte for a constant length,
or by one wipe of the same symbolic length after any other write) and is
untouched after. No write to a block freed with a constant length may pass
that length. The check does not bound the earlier writes to a block freed with
a symbolic length, or any write to a block the path never frees. A release
need not be wiped. A box free counts as a clobber of the box. A `Boxed`
wrapper's pointer is no secret, so its entry is marked `block`: every path must instead leave the value unwritten and free
the block its pointer names, which the heap check requires wiped. `run_eq`
covers only the writes to the value: its model applies those and treats
every heap wipe, store and free as leaving memory unchanged. It proves, for
any memory and any bytes the other stores write, that the value's writes on
a covering path leave it wiped (as it was for `block`) and change nothing
outside it. It says nothing of what heap blocks hold afterwards: that each
is wiped before its free rests on the `decide` check of the effect list, with
no theorem about memory. Heap blocks are taken as disjoint from the value and
each other, by the allocator's contract. `admin/drop-glue <arch> ... lean`
prints the certificate entries to commit.

`admin/prove vg` cosimulates the lifter on its host architecture. It links
[a runner](../admin/drop-cosim.rs) with the same glue object and runs every
entry and every `rind::KeyPair` variant on values built through rind's API,
including keys with their lazily made heap state, on the CPU and under Intel
SDE or qemu-aarch64. An allocator hook records each block freed during the
drop with its bytes. [The checker](../admin/drop-cosim) requires every drop to
match some lifted path, reading its bases and lengths from the memory before
the drop: the same blocks freed in order with the same sizes, each wiped
byte zero when freed or after the drop, each other byte unchanged, nothing
allocated, and a box free as some path of some box entry. It requires every
entry, variant and box to run, and reports how many lifted paths ran. It
validates the lifter's semantics on the paths values reach; the paths no
value reaches rest on review.

[Zero.lean](verified-garbage/RindIsa/Zero.lean) proves the loop invariant
for the AVX2, SSE2 and AArch64 programs. For any pointer and 64-bit length,
VG execution succeeds with only that region writable, zeroes its bytes and
preserves the rest of memory. It also preserves the register in which
two-call glue saves `self` across the first field drop (RBX or X19).
`rind-asm` binds the entire Linux routines through
RET, `admin/prove vg` cosimulates their instructions on the host architecture,
and the theorems are in the replay `admin/prove lean` runs.

## verified-garbage's models

[pyca/verified-garbage](https://github.com/pyca/verified-garbage) (VG)
proves its routines in Lean against its own models of x86_64 and aarch64,
and prints each routine from the same Lean code twice: as assembly text, and
as a Rust naked function of machine code from its own encoder. Those models
are VG's trusted base, and VG's CI checks its encoder only against golden
tests, so before a routine rind takes from VG counts as proven, rind checks
both against hardware.

rind maintains one registration per public assembly root in
[`VerifiedGarbage/Artifacts/`](verified-garbage/VerifiedGarbage/Artifacts/)
and [`VgOwned/`](verified-garbage/VgOwned/). Each registration supplies
the selected routine's `VerifiedScrubbed` proof and its instances directly.
The two RSA precomputations share the proof that their postconditions read
only output words from final memory. Their cleanup proofs need no FFDH proofs.

`admin/import-vg-models` follows these imports and the internal proofs back
to the models, specs and implementations at the commit `admin/import-vg`
pins for the assembly. It applies the [BTR flag correction](#x86_64-flag-definedness)
and its taint proof, removes the SM4-GCM sections from both architectures'
AES-GCM proofs and uses ML-KEM's existing vector load lemma in place of
RC4's. Import and check apply the same edits. The importer also generates
a pin under `Rind/VgAudit/` for each architecture and symbol, where Lean
checks the registered name. The internal RSA variants and SHA-512 compression
have their own proofs. Each `rind.vg.Source` includes a kernel-checked
equality between its code and the lookup by symbol in the list that
`vg-print` consumes. This checks even distinctions the printer loses,
such as grouping instructions into blocks. `Rind/VgAvxIfma.lean` supplies
the checked X25519 exchange to the re-encoding proof and binds both AVX-IFMA
routines to the VEX list. The `Vg*Ct.lean` theorems project the constant-time
proofs at the stated contracts, and `Rind/X86_64/VgMlKem768Scrub.lean` the
scratch and register guarantees of ML-KEM-768’s `VerifiedScrubbed` proofs. Each constant-time theorem's
hypothesis witness pairs a run from the registration's non-vacuity proof with
itself and proves public agreement. Each `#print axioms` admits only
`propext`, `Classical.choice` and `Quot.sound`.

The default `Rind` target imports these modules, so `admin/prove lean`
includes them in Lean's kernel replay and compiled axiom audit.
A standalone driver, `admin/vg-contracts.lean`, reads each checked
`Source` in the parent Lean environment. It projects the signature, precondition
and postcondition from `VG.Sig.contract`, reducing ABI widths and HMAC
instances to definitionally equal spec terms. Internal SHA-512 and RSA
contracts instead use explicit register and stack bindings. The driver
checks the expected raw contract, including the CRT stack gap.

`admin/vg-bridges` checks Rust declarations against `VG.Sig.rust` and
renders `Rind/<Arch>/Generated/Vg*.lean`. Most VG calls still use
routine-specific FFI axioms. ChaCha20-Poly1305, the ChaCha20 stream and, on
AArch64, SHA-512 and the five P-256 and P-384 curve calls each use a family ABI
rule on their respective targets. `Generated/VgLinked.lean` fixes the register and stack
locations, checked against `VG.Abi.args` and each `VG.Sig` in the generated bridge.
The generated interface binds the opaque Rust call
to the program, register and stack arguments, Rind memory layout, frame
and result reads. Each conditional theorem needs an execution of that
program satisfying the checked contract. The family rules remain
unaudited. Their types pass `#check_spec_boundary`.

The ordinary proofs take this execution evidence as `AeadRuns` only as far
as `Seals` and `Opens`, and as `StreamRuns` only as far as each target's
`chacha20_apply_keystream`, streaming sealer and, on x86_64, separate
passes. Each target's generated `VgAeadAudit.lean` and `VgStreamAudit.lean`
match the programs to the registrations' `printed` proofs and apply their
`functional` proofs. `ChaCha20Poly1305Audit.lean` and `ChaCha20Audit.lean`
supply that evidence to the wrapper and dispatch theorems, and `Axioms.lean`
checks the closed results and witnesses.
The generated interfaces import only translations and specifications,
plus the shared ABI and layout definitions and the target and program
definitions of their families: ChaCha20-Poly1305 and ChaCha20 on both targets,
and on AArch64 SHA-512 and the P-256 and P-384 programs and tables in
`Generated/VgCurvePrograms.lean`. `admin/prove lean` checks the latter
interfaces' and ABI modules' transitive imports so the registrations stay out of weekly
nanoda replay. It compares the generated files in both directions,
including obsolete bridges. `admin/ledger` rejects hand-written VG axioms.

Rust quotes pin dispatch, cache behavior and conversions. Dispatch
variants share a bridge only when their contracts agree. Wrapper proofs
also discharge the cached ML-KEM hash premise and RSA length and
precomputation premises.
Run `admin/upstream verified-garbage` and then
`admin/import-vg-models --check .tmp/upstream/verified-garbage` to compare
both the sources and the pins. Omit `--check` to refresh them.

The cosimulation is a Lake package of its own. Its models import only Lean
core. For this CPU's target, `sh/subshell.sh vg -- admin/prove vg` checks

- that every instruction of VG's compiled naked functions, and of each `vg_*`
  routine rind vendors, is the instruction its assembly text gives, which
  `admin/vg-bytes` assembles with nixpkgs' LLVM; a branch or call need only
  reach the same instruction or function, since the assembler lays those
  out, and an encoding that differs but disassembles the same is reported;
  each static a vendored routine reaches, through its relocations and those of
  the statics it reaches, has VG's size, bytes, and relocations;
- that `vg-print` prints every assembly root, and that each program and its
  callees print as VG's assembly. `admin/vg-bytes --progs` compares the text
  from `Cosim/ProgsAArch64.lean` and `Cosim/ProgsX86_64Roots.lean` with that
  assembly. The vendored printer remains trusted to translate code faithfully;
- that each distinct instruction of VG's code ends, from random states, in
  the state VG's model gives. `Cosim/` parses each instruction's text back to
  every instruction of the model that prints as exactly that text, runs the
  model on random states, weighted toward edge values, with each memory
  operand in a window of the runner's data, and `admin/vg-cosim-runner.rs`
  runs VG's machine code for it on the CPU, or under Intel SDE or
  qemu-aarch64 for an instruction that needs a feature the CPU lacks, and
  compares every register, flag the model defines, and byte of the data.
  A conditional branch is checked for whether it is taken, and a call or
  indirect call with the `ret` that returns from it. A table load is checked
  with random table words at the address it reads.

On AArch64, `admin/prove vg` also compares the
[instruction inventory](verified-garbage/Cosim/aarch64-inventory.txt)
with the constructor families actually in use. The first column names the
source. The `rind` rows come from the functions and inline blocks in
`RindIsa/Proven.lean` and the programs in `RindIsa/Rust.lean`. The `vg` rows come
from the AArch64 roots of `admin/import-vg` and the routines they reach.
The cosimulation also exercises VG routines outside that set.

`admin/vg-bytes` writes every occurrence in the imported routines to
`.tmp/prove/vg/imported.tsv` before redirecting branches or deduplicating
CPU cases. `vg-cosim aarch64 --inventory` checks the compiled word against
every matching model encoder, including both interpretations of a load
that can also read a static table. It re-encodes conditional and
unconditional branches and BL at their original signed offsets, checks the
return word and checks each ADRP or ADD relocation placeholder separately
before linking. Applying the symbol theorem requires adjacent sites using the
same register and symbol. The bytes check independently compares relocation
targets. For RindIsa the inventory checks layout and
word bounds and walks the original programs. Before grouping operands
by constructor, the inventory rejects any instance of a covered form
outside its theorem's domain. When a form appears or disappears, inspect
the diff against `.tmp/prove/vg/inventory.txt` and update the list.

Rows marked `sail` have an encoded-word refinement. CPU cosimulation checks
every row and is the only check of instruction semantics for unmarked forms.
The only unmarked rows are scalar and vector UMULL and vector UMLAL. AESD and
AESIMC have Sail refinements used by the single-block, schedule and CBC
decryptor proofs.
The inventory covers the instructions in
the programs above, including their layout sequences. Some rows require
additional assumptions even when their bytes match a proved word.

- `adrSym`, `adrOffset`, `layout.sym` and `layout.adr` need the linker's page
  and low-offset relocations, or lld's NOP and ADR in their place, to resolve
  the intended symbol plus its addend. The CPU comparison runs each RindIsa
  address load as both pairs, against a random target in each pair's
  reach. `ldrTbl` and `ldrqTbl` need
  immutable table contents there. Their leakage addresses are byte offsets
  from a public table base, while the CPU accesses base plus offset.
- `align` depends on function placement and the assembler's NOP padding.
  The CPU comparison uses a representative NOP.
- Calls, indirect branches, veneers and returns rely on target resolution,
  the calling convention, preserved registers and the return address.
  Barrier ordering, completion and speculation guarantees lie outside
  this sequential state model.

[ArmPilot's layout proofs](verified-garbage/ArmPilot/Layout.lean) relate
the branch words to their targets given the subprogram encodings and
branch ranges. They cover the shared round entry, the odd and even
paths into a pair loop, all three key sizes' exits to a common transform,
CBC's two returns and `bignum_eq`'s branch into its loop's test. A
branch skipping alignment skips only NOPs.
RindIsa reserves these program shapes for the corresponding shared
layouts. If duplicated code or tests disagree, encoding fails. A generic
layout would put the labels and relocations at different offsets.
[Call and return proofs](verified-garbage/ArmPilot/Link.lean) carry x29
through the modeled BL, veneer and RET. The callee proof accounts for
any changes to x29 inside the call.

Keep the hardware checks for every form, including any newly added instructions awaiting proofs.

For each x86_64 straight-line instruction, including rind's extensions,
`Cosim/X86_64.lean` also tries 1,456 fixed start images. Every pair of
general-purpose registers sees every pair from 0, 1, 2, the two signed
64-bit limits, −2 and −1 with all 16 combinations of CF, ZF, SF and OF.
The images rotate zero, all ones and distinct lanes through the vector
registers, and zero, single bits and all ones through the opmasks.
Operand setup replaces address registers as needed to put accesses at
the window edges and at unaligned addresses. RIP-relative operands keep
the address in the encoding. A model fault skips that image and counts
toward the reported total. If the model accepts a misaligned access and
the CPU faults, the check fails. Every block still requires its random
cases to run. This tests the encodings in use, including their masking modes.

Not cosimulated: the `jmp`/`b` and the address of a static (`lea`, or
`adrp` and `add`), which the assembler and linker resolve and the bytes
check covers, and `ret` alone, which each call's case runs. The `prove`
workflow runs it on x86_64 and aarch64, each Sunday with a new seed.

A gap in what the models allow across instructions is beyond what
cosimulating one instruction at a time can catch. Reviewers found one: a
freed frame's bytes kept their values in the models, so a proof could read
back a value a signal handler may have overwritten on hardware
([pyca/verified-garbage#5321](https://github.com/pyca/verified-garbage/issues/5321)).
VG fixed it in both models before the commit `admin/import-vg` pins.

### x86_64 flag definedness

`Cosim/HolFlags.lean` builds register-only GPR cases from VG and rind
`Instr` values using their encoders. The matrix uses zero and nonzero inputs,
multiply with and without overflow, and shift counts zero, one and two where
the Lean model accepts them. Faulting Lean inputs are omitted. Neither Lean
model has scalar bit scans. The pinned mnemonics, widths and case counts in
[`x86_flag_coverage.tsv`](hol-light/x86_flag_coverage.tsv) record the shared
forms using upstream's model names where they distinguish forms. The list
uses `MUL2` for MUL, `MULX4` for MULX and `IMUL3` for three-operand IMUL.
The cross-check covers only flags and registers on those listed forms.
It does not establish general equivalence between the Lean and HOL Light models.

On x86_64, `admin/prove vg` regenerates
[`x86_flag_cases.tsv`](hol-light/x86_flag_cases.tsv) and rejects drift. Its
columns are the shared form name, GPR width (zero for operandless instructions),
decimal code bytes, input GPRs, input flags, output GPRs, defined-flag mask
and output flags. GPR order is RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI and
R8 through R15. The flag bits from low to high are CF, ZF, SF and OF.
`admin/prove cosim` replays the committed rows against the pinned
`admin/upstream s2n-bignum` checkout in four shards, before the CPU
campaigns start, each capped at ten minutes of CPU time (about 90 seconds per
shard on an idle 24-CPU machine). The replay requires a single
upstream decode, one completed step, matching RIP and GPRs, and a residue of
`T` for the equality of every Lean-defined flag. Any mismatch fails; none is
allowlisted. The fixture, coverage list, driver, and inlined upstream model
enter the cosim result key.

For 64-bit BT and BTR, Intel preserves ZF and AMD leaves it undefined.
Like upstream `x86/proofs/x86.ml`, rind's `bt` and vendored `execBtr` define
only CF, the previous value of the selected bit. The defined-flag mask is 1.

### Proofs using VG's specs and models

`Rind/VgChaCha20.lean` proves the keystream of VG's RFC 8439 spec,
`VerifiedGarbage.Spec.ChaCha20`, is `Rind/Spec.lean`'s, and that the spec's
view of the streaming state reads only its 768 bytes.
`Rind/X86_64/VgChaCha20.lean` uses the generated bridges to VG's theorems
about the x86_64 ChaCha20 routines rind runs, `Stream.init_verified` and
`Stream.apply_verified` for AVX2 and AVX-512 VL, through the shared
`sysv_x86_64_call.vgchacha20` rule at each wrapper in `low::x86_64::chacha20` given
`VgStreamAudit`'s checked executions, and proves `cipher::ChaCha20` from them, with rind's
proof of HACL*'s loop, as "What is proven"
lists.
`Rind/Aarch64/VgChaCha20.lean` does the same for aarch64's,
`Stream.init_scrubbed` and `Stream.apply_verified` at its NEON and
SVE2 variants, about the wrappers in `low::aarch64::chacha20`, with rind's
proof of cifra's scalar loop, `Rind/Aarch64/ChaCha20Scalar.lean`. Both take what
they share about the key's and counter and nonce's words from
`Rind/VgChaCha20Glue.lean`.

`Rind/X86_64/VgCurve25519.lean` uses the generated bridges to VG's theorems about its x86_64
AVX-512 IFMA X25519 and Ed25519 routines, one axiom per wrapper in
`low::x86_64::curve25519_ifma`, over its specs as `Rind/VgCurve25519.lean`
reads them. `Rind/X86_64/X25519.lean` and `Rind/X86_64/Ed25519Ifma.lean`
prove rind's X25519 and Ed25519 from them, as "What is proven" lists.

`verified-garbage/` also holds the `Spec` modules whose definitions the
generated FFI bridges use, such as
`VerifiedGarbage.Spec.Rsa.PrivatePrecompute`, which `Rind/X86_64/VgRsa.lean`
imports, with `VerifiedGarbage.Spec.Rsa` through it, VG's FIPS 203 spec,
`VerifiedGarbage.Spec.MlKem`, which `Rind/VgOutcome.lean` imports, and `VerifiedGarbage.Spec.ChaCha20`,
which `Rind/VgChaCha20.lean` imports, with its contracts, which
`Rind/X86_64/VgChaCha20.lean`'s proofs use, VG's RFC 7748 and
RFC 8032 specs, `VerifiedGarbage.Spec.X25519` and
`VerifiedGarbage.Spec.Ed25519` with the SHA-512 spec it states, with the
contracts `Rind/X86_64/VgCurve25519.lean`'s proofs use, and
`VerifiedGarbage.Spec.Pbkdf2.Generic` with the hash and HMAC specs it imports,
which `Rind/VgPbkdf2.lean` proves rind's and `Rind/Aarch64/VgPbkdf2.lean`'s
proofs use. Rind's ML-DSA theorems and [spec tests](#the-spec-tests) use
`Rind/MlDsaSpec.lean`, adapted from the vendored FIPS 204 transcription
with Rind's SHAKE functions. `Rind/VgMlDsa.lean` proves agreement for
framing, key generation, signing and verification at every loop bound,
using the SHAKE equivalences in `Rind/VgSha3.lean`.
For ML-DSA-44, ML-DSA-65, and ML-DSA-87, `Rind/MlDsaRounding.lean` proves
that the coefficient functions in s2n-bignum's AVX2 and NEON postconditions
for decomposition and hint use agree with FIPS 204 Algorithms 36 and 40.
`Rind/<Arch>/MlDsaRoutines.lean` composes these results with the extracted
NEON and AVX2 wrappers, including aarch64's copy before in-place hint use. The scalar
lemmas also cover the integer rounding formula in key generation (Algorithm
35) and the endpoint tests for making a hint in signing (Algorithm 39).
`pointwiseAcc_spec` there proves each multiply-accumulate dispatch, for
the 4, 5, or 7 rows of each parameter set, writes the rows' summed pointwise
products times `2^-32` mod `q`, within `q - 1` in magnitude, when the first
input's coefficients are within `q - 1` and the second's within `9q - 1`.
Both targets allow the two shared inputs to overlap.
The generated ML-DSA accumulation theorems and the x86_64 pointwise product
instantiate `aapcs64_call.mldsa` or `sysv_x86_64_call.mldsa` in `Rind/<Arch>/Abi.lean`.
`Generated/AssemblyLinked.lean` uses `assembly_call%` to derive the opaque
call, registered program, entry, frame and readback from the same `Binding`
used to check the theorem. Each ABI rule takes a closed relation for one
family on one architecture. Lean follows every constructor of that relation
when collecting dependencies, so the ML-DSA rule covers all row counts
without reaching unrelated bindings. The generated VG families and manual
extern families have their own relations. Each rule stays unaudited until
its layouts and linkage have been audited on that architecture.
The execution proof supplies the frame and arithmetic result. Only coefficients
inside each borrow are related to machine memory, as `accSum_congr` suffices
to transfer the sum without assumptions about adjacent memory.
`Rind/X86_64/MlDsaPointAsm.lean` and `Rind/Aarch64/MlDsaAccAsm.lean`
prove the three blocks on each target with one induction over the rows
inside a 16-iteration loop. Each iteration writes 16 coefficients
and preserves the completed prefix, the memory outside the destination and
every register outside the Rust clobbers. `Rind/S2nMlDsa.lean` proves the
signed bound and Montgomery residue of the high word after reduction.

The AVX2 pointwise product uses ten batches of 24 coefficients and a tail
of 16, with both inputs bounded by `9q - 1`. Its result has the same scale
and bound. The four AVX2 proofs require 32-byte alignment, preserve RCX
and write only the 1024-byte output. `admin/assembly-wrapper-bindings`
reads the registers and alignment from Rust. The product loads all of
`POINTWISE_QDATA` and the accumulations load the first 64 bytes of `QDATA`,
with the two vectors reversed. `registered_tables` in `MlDsaPointBridge.lean`
checks the registered words against s2n-bignum's constants, and
`MlDsaRoutines.lean` checks the translated arrays. `admin/prove lean`
compares the instructions and table prefixes against the Linux release
object. `admin/apple-bytes` compares both statics with the Apple build.

`MlDsaRoutines.lean` also restates
s2n-bignum's theorems for the NTTs, aarch64's pointwise product, `caddq`, the norm check, `z`'s unpacking, and the rejection sampling
of `ExpandA`'s first 840 bytes and `ExpandS`'s first block, and on x86_64 for
the reduction and `nttunpack`, whose order the AVX2 NTTs keep, with the
kernel checking the tables rind passes against s2n-bignum's, x86_64's
rejection table through the `const fn` that builds it; `Rind/S2nMlDsa.lean`
transliterates their postconditions and bridges the NTTs' to FIPS 204's
Algorithms 41 and 42, which `Rind/MlDsaNtt.lean` puts in closed form.
The shared proofs in `Rind/X86_64/MlDsa*.lean` read NTT-domain coefficients
through `MlDsaRoutines.layout` and `nttPoly`. On x86_64, `RunsSha3` already
says the AVX2 probe returns. With a token, the wrappers use the AVX2
permutation. Without one, they use natural order. Both paths meet the same
bounds and rejection sampling contracts, including the generic loops that
finish short assembly batches. `admin/prove` copies the API proofs to
aarch64 and Portable, which call their routines directly. Portable uses
its own `--cfg rind_portable` translation and `Rind/Portable/Keccak.lean`.

`Rind/X86_64/MlDsaPortable.lean` proves, on no axiom, the Rust port of
mldsa-native's portable C in `low::generic::mldsa_poly`, which x86_64 runs
when the AVX2 check returns no token, in natural coefficient order, against
the statements the AVX2 wrappers' specs make: the Montgomery reduction and
pointwise product, `mldsa_pointwise_acc_spec` (the multiply-accumulate, through
`i64` sums of at most seven products), the reduction, `caddq`, the norm check,
`nttunpack` (the identity), the decompositions and hint uses (s2n-bignum's
`mldsa_decompose_32`/`_88` and `mldsa_use_hint_32`/`_88` HOL definitions,
for canonical coefficients and hint bits), and `z`'s unpacking (`2^17` or
`2^19` less each 18- or 20-bit field of the bytes' little-endian number).

`Rind/X86_64/MlDsaPortableNtt.lean` proves the two counted transforms on the
same translation. The kernel checks all 255 Montgomery roots. Each block
implements the corresponding fold of FIPS 204 Algorithm 41 or 42, with a
bound that grows only on coefficients already written. From inputs of
magnitude below `q`, the forward output stays below `9q`. The inverse's final
multiply includes both `256⁻¹` and the Montgomery factor `2^32`, and its output
stays below `q`. Portable shares both arithmetic proofs and
`MlDsaNatural.lean`, which relates signed coefficients to the rounding,
hint and pointwise product specifications.

`Rind/X86_64/MlDsaCt.lean` and `Rind/Aarch64/MlDsaCt.lean` prove
`VG.ConstantTime` for the three multiply-accumulates on each target and
x86_64's pointwise product, forward and inverse NTTs, and reduction.
The taint checks treat all memory as secret. Two completed executions agree
on branches and addresses given the same argument pointers (and on
aarch64 the same stack pointer). This requires neither separation of the
two shared inputs nor bounds on the operands. The BINSEC regions
`ct_binsec_mldsa_44`, `_65`, and `_87` exercise the Rust wrappers during key
generation and signing.

`RindIsa/Proven.lean` lists these `asm!` blocks in `provenBlocks`.
`admin/prove lean` compares their encodings, including the loop branches,
with the entire block extracted from each Linux release function and rejects
relocations. `admin/prove vg` cosimulates their instructions and conditions,
including the signed widening multiplies on both targets, NEON's post-indexed
vector accesses, and AVX2's memory forms of VPBROADCASTD and VPERMQ.

`Rind/X86_64/MlDsaVerifyFips.lean` proves ML-DSA verification on each target
for each parameter set: `verify_mu_44`, `verify_mu_65`, and `verify_mu_87`
show `mid::mldsa::verify_internal`, given `μ`, accepts exactly when the public
key and signature have their encoded lengths and `verifyMu` (Algorithm
8 from `μ` on) returns `some true`; `verify_internal_44`, `_65`, and `_87`
state the same against `verifyInternal`, for `μ` computed from the public
key and the formatted message. Each holds for any bounds within which
`ExpandA` and `SampleInBall` finish, since rind's rejection loops read
SHAKE's unbounded output, and whatever the bounds for a signature of the
wrong length or one that fails the checks needing no sampling (`SigShapeOk`:
hints that decode and `‖z‖∞ < γ₁ - β`), which rind refuses before sampling.
Each takes as hypotheses that the CPU runs the
SHA-3 routines (`RunsSha3`) and that `Mcdt::enter` returns. The guard
sets the MXCSR mitigation where needed on x86 and x86_64, including
portable builds, and does nothing on other architectures. They take a
key whose ready cache holds the expansion of its encoded bytes (`Owned`), which
`MlDsaApi.new_spec` and the key pair constructors give the key they make:
from `Rind/ReuseCache.lean`'s hand model of `ReuseCache`, `MlDsaVerify.lean`
proves that `get_or_build` returns nothing or what that build returns
(`kept_of_owned`, and `kept_div_of_owned` for a build
that may diverge).
`verify_internal_44_returns` through `verify_internal_87_returns` assume no
bounds: whenever `verify_internal` returns, some bounds make `verifyInternal`
return its verdict, or it refused, before sampling, a signature of the wrong
length or one that fails `SigShapeOk`, which `verifyInternal` rejects within
every bound that lets it finish (`VerifyReturns`). So rind refuses such a
signature even where FIPS 204's `ExpandA` or `SampleInBall` never finishes,
and otherwise does not return when no bounds let them finish. Beneath
them, for any parameter set whose constants meet their hypotheses,
`Rind/X86_64/MlDsaVerify.lean` proves
`verify_internal`, `verify_expanded`, and `expand_public`;
`MlDsaExpand.lean` `ExpandA` (Algorithm 32), over `Rind/MlDsaSample.lean`'s
closed form of `RejNTTPoly`; `MlDsaPack.lean` `pkDecode`'s `t1` and
`sigDecode`'s `z`, over `Rind/MlDsaCoding.lean`'s bitwise packings;
`MlDsaHints.lean` `HintBitUnpack`, over `Rind/MlDsaHints.lean`'s closed form;
`MlDsaW1.lean` `UseHint` and `w1Encode`; and `MlDsaBall.lean`
`SampleInBall`.

`Rind/X86_64/MlDsaApi.lean` proves the signature API above them:
`verify_44`, `verify_65`, and `verify_87` show `rind::ml_dsa::PublicKey::verify`
of a key holding its bytes and `tr = H(pk, 64)`, which `new_spec` shows
`PublicKey::new` returns for an encoding of the parameter set's length, is
FIPS 204's `ML-DSA.Verify` (Algorithm 3): it accepts exactly when the
context has at most 255 bytes (`formatPure`, proved equivalent to VG’s `formatMessage` in `Rind/VgMlDsa.lean`), the signature its length,
and `verifyInternal` of the formatted message accepts. Aeneas cannot
translate a parameter set's `Params` impl, so each theorem takes it as an
argument that `IsSet` and `IsImpl` describe, a hand model of the `params!`
macro and of the arrays' `ByteArray` impl, which the file quotes and
`admin/prove` checks are unchanged; each also takes as a hypothesis that
the entry guard returns. `verify_44`, `verify_65`, and `verify_87` take a
key whose cached expansion matches its encoding (`Owned`), which `new_spec` and
the key pair constructors conclude. `verify_44_returns`, `verify_65_returns`,
and `verify_87_returns` state the same with no bounds, as
`verify_internal_*_returns` do.

`Rind/X86_64/MlDsaKeygen.lean` proves ML-DSA key generation:
`keygen_44`, `keygen_65`, and `keygen_87` show `mid::mldsa::keygen` writes
exactly the public and private keys `keyGenInternal` (Algorithm 6)
returns for the seed `ξ`, for any bounds within which its `ExpandA` and
`ExpandS` finish, taking `RunsSha3`, `Mcdt::enter` returning, and `IsSet` as
hypotheses. Beneath them, `keygen_spec` holds for any parameter set whose
constants meet its hypotheses, over `MlDsaExpandS.lean` `ExpandS` (Algorithm
33), over `Rind/MlDsaSample.lean`'s closed form of `RejBoundedPoly`;
`MlDsaKeyPack.lean` `BitPack` of `s₁`, `s₂`, and `t₀`, `SimpleBitPack` of
`t₁`, and `Power2Round` (Algorithm 35); and `MlDsaComputeT.lean`
`t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂`.

`Rind/X86_64/MlDsaKeyPair.lean` proves the key pair API above `keygen`:
`from_seed_44`, `from_seed_65`, and `from_seed_87` show
`rind::ml_dsa::KeyPair::from_seed` of a 32-byte seed `ξ` keeps `ξ` and the
private key `keyGenInternal` returns, a public key holding its public key
and `tr = H(pk, 64)`, as `MlDsaApi`'s `verify_*` take it, and the expanded
polynomials `MlDsaSignApi`'s `sign_*` read (`Holds`), and refuses a seed of
another length; `generate_44`, `generate_65`, and `generate_87` show
`KeyPair::generate` is the same of the 32 bytes the system random source
draws (`ML-DSA.KeyGen`, Algorithm 1), and refuses a failed draw. For each
candidate key pair, `Generates` proves both directions. A successful draw
produces that pair exactly when some rejection bounds suffice for Algorithm 6
to produce it. Its stored expansion satisfies `Holds` at every bound because
any two completed matrix samplers read the same first 256 coefficients.
A failed draw returns `RngFailed` even if the unused bytes would never finish
sampling. The witness leaves the draw arbitrary. Each theorem takes
`IsKeygen`, the hand model of the `params!` macro's `keygen` that `MlDsaApi`
quotes, as a hypothesis. `from_seed_44_returns` through `generate_87_returns`
assume no bounds: whenever `from_seed` or `generate` returns a key pair, some
bounds make `keyGenInternal` return its keys, so rind returns no key pair that
FIPS 204's unbounded loops would not. They rest on `keygen_diverges`: `keygen`
does not return when no bounds let `ExpandA` and `ExpandS` finish, from each
sampler's own such lemma, proved by fixpoint induction (`dspec_induction`).

`Rind/X86_64/MlDsaSignFips.lean` proves ML-DSA signing:
`sign_mu_44`, `sign_mu_65`, and `sign_mu_87` show `mid::mldsa::sign_internal`,
given `μ` and `rnd`, succeeds and writes exactly the signature `signMu`
(Algorithm 7 from `μ` on) returns, for a private key whose expanded
polynomials `keygen` stored (`Holds`: `Â`, and `ŝ₁`, `ŝ₂`, and `t̂₀` in the
NTT routines' domain), for any bounds within which its `ExpandA`,
`SampleInBall`, and signing loop finish, the last within `κ`'s 16 bits; and
returns `Fault` when, within bounds whose signing bound is rind's own limit,
`signAttempts`, the `65535 / ℓ` attempts rind's `MAX_KAPPA` limit (`κ + ℓ ≤ 65535`) allows, past FIPS 204
Appendix C's minimum of 814 (`minBounds_le_signAttempts`), every attempt
rejects (`SignMuOutcome`). Given the expanded matrix, `SignsExactly` proves
the converse too, for every candidate outcome. It equates a return with
that outcome to the existence of fitting sampler and loop bounds. Neither
direction assumes that signing terminates. The witnesses for the expanded
keys use Algorithm 6 on a zero seed. The kernel checks the accepted sample
counts for each parameter set in `Rind/MlDsaSeed{44,65,87}.lean`, leaving
the key bytes symbolic.
`sign_mu_44_returns` through `sign_mu_87_returns` assume bounds only for
`ExpandA` and state the loop at `signAttempts` (`SignsOrRejects`): whenever
`sign_internal` returns `Ok`, some `SampleInBall` bound makes `signMu`, with
that many attempts, return its signature, and otherwise it returns `Fault`
and some bound makes every one of those attempts reject (`signMuRejects`). An
attempt whose `SampleInBall` finishes within no bound does not return
(`attempt_diverges`), and `SampleInBall` returns the same within any larger
bound, so one bound serves every attempt the loop ran. Beneath them,
`MlDsaSign.lean` proves one iteration of the signing loop: `w` row by row,
`Decompose`, `w1Encode`, and `c̃`; `z = y + c s₁` and its norm check;
`w₀ - c s₂` and its check, which `Rind/MlDsaSigning.lean` shows are
Algorithm 7's `LowBits(w - c s₂)` and its check; the hints, with
`HintBitPack` and the `ω` check; and the signature's layout, `sigEncode`.
`MlDsaMask.lean` proves `ExpandMask` (Algorithm 34) and `MlDsaPackZ.lean`
`BitPack` of `z`. `Rind/X86_64/MlDsaSignApi.lean` proves the API above
them: `sign_44`, `sign_65`, and `sign_87` show `rind::ml_dsa::KeyPair::sign`
of a key pair holding what `sign_internal` reads of its private key (`Signs`),
as `from_seed`, `generate`, and loading an expanded private key leave it, is
FIPS 204's hedged `ML-DSA.Sign` (Algorithm 2). It refuses a context over 255
bytes, then a failed draw of `rnd` from the system random source, and
otherwise returns `signInternal` of the formatted message and `rnd`, or
`Fault` where every attempt at rind's limit rejects. The draw
is a hypothesis, and `IsSign` is the hand model of the `params!` macro's
`sign`. `sign_44_returns`, `sign_65_returns`, and `sign_87_returns` show
that whenever `KeyPair::sign` returns, it refused as above, returned a
signature that `signInternal` of the formatted message `M′` and `rnd` returns
at rind's attempt limit within some `SampleInBall` bound, or returned `Fault`
where every attempt rejects within one (`SignReturns`), for a key pair whose `ExpandA` finishes within the bounds it holds `Signs`
for, as one from `from_seed` or `generate` does (`keyGen_expandA`), and one
`from_secret_key` loads (`from_secret_key_*_returns`).

On all three targets, `MlDsaStream.lean` proves
`KeyPair::signer` and `PublicKey::verifier` reject contexts over 255 bytes
with `WrongLength` (one-shot verification uses `BadSignature`).
For every list of chunks, including empty chunks, `sign_mu` and `verify_mu`
show that `Signer::sign` and `Verifier::verify` after those updates pass
`μ = H(tr ‖ M′, 64)` for the concatenated message to the same internal
operations. The concatenation need not fit in a slice. When it does,
`sign_eq` and `verify_eq` prove equality with the one-shot results for the
same random draw and a valid context. The key pair invariant `Valid` ties
the public key hash the signer absorbs to the private key's stored `tr`.

`Rind/X86_64/MlDsaLoad.lean` proves loading an expanded private key:
`from_secret_key_44`, `from_secret_key_65`, and `from_secret_key_87`
show `mid::mldsa::KeyPair::from_secret_key` refuses a key of the wrong length
and one that fails mldsa-native's `mld_sign_pk_from_sk` checks (`SkValid`:
`skDecode`'s `s₁` and `s₂` within `η`, and its `t₀` and `tr` those
`t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂` and the public key `pkEncode(ρ, t₁)` give),
and otherwise keeps it with the expanded polynomials `Holds` describes,
which `sign_*` take, and returns that public key, for any bounds within
which `ExpandA(ρ)` finishes. `from_secret_key_44_returns` through
`from_secret_key_87_returns` assume no bounds: whenever `from_secret_key`
returns, it refused a key of the wrong length or some bounds within which
`ExpandA(ρ)` finishes give what it returned, as `public_key_from_secret` does
not return when none do (`public_key_from_secret_diverges`). `keyGen_loads`
shows every private key `keyGenInternal` writes passes the checks and gives
back its public key.
Beneath them, `public_key_from_secret_spec` holds for any parameter set whose
constants meet its hypotheses, over `unpack_eta_spec`, `BitUnpack(·, η, η)`
(Algorithm 19). `IsLoad` is the hand model of the `params!` macro's
`public_key_from_secret`.

On all three targets, `MlDsaPkcs8.lean` proves what `KeyPair::from_pkcs8` returns
for all three parameter sets. It proves the loader returns whenever the
required sampling finishes. Malformed DER and a wrong length for the seed
or standalone expanded key require no sampling. When both fields are present,
the loader checks the expansion's length and contents after key generation.
`Rind/Der/Keys.lean` proves the shared decoder reads
only DER for RFC 9881's seed, expanded key, or sequence of both inside RFC
5958's OneAsymmetricKey. It requires the parameter set's OID and absent
parameters. Attributes remain opaque. `HasOid` links the quote-checked
parameter sets to the constants proved in `Rind/Der/Oid.lean`. The loader
checks an expansion against the seed byte for byte when both are present,
applies `SkValid` when the seed is absent, and checks any v2 public key
against the derived one. All successes establish `Valid`, preserving the
seed exactly when present.

On all three targets, `MlDsaSpki.lean` proves what `PublicKey::from_spki` returns
for all three parameter sets (`from_spki_44`, `from_spki_65`, `from_spki_87`),
with no sampling, so it always returns. It refuses malformed DER, another
algorithm, present parameters, and a key of the wrong length (`Loads`). A key
it returns is the SPKI's bytes, whose DER is exactly a `SubjectPublicKeyInfo`
naming the parameter set's OID with absent parameters around them
(`loads_der`, over `Rind/Der/Keys.lean`'s `decodeSpki_der`). Its `tr` and
expansion cache meet the key hypotheses of `MlDsaApi`'s `verify_*`
(`holds_verifies`).

A pin that changes the
ChaCha20 or PBKDF2 specs, or VG's SHAKE128 or SHAKE256, needs no review
of them: what rests on ChaCha20's is stated over `Rind/Spec.lean`, and
`Rind/VgPbkdf2.lean` and `Rind/VgSha3.lean` prove PBKDF2's, its hashes', and
SHAKE's equal to rind's, so a
change their proofs cannot absorb fails the Lean build. A
pin that changes the others, VG's SHA3-256 and SHA3-512 among them, which its
FIPS 203 spec hashes with, shows the change in its diff, against which that
re-pin must review the adaptation, for a change to the spec, and the axioms,
for one to the contracts. A re-pin regenerates the bridges and rechecks the proofs
that project the results of the wrappers. `admin/vg-binding` reads the
generated Source names and checks them against VG's assembly.
Every root in `admin/import-vg` needs its own binding or an explicit `UNCOVERED`
entry. Routines called only by other VG routines can be covered through the
calls in VG's text. The checker also scans VG's Lean source for `sorry` and
`axiom`.

For every imported root, the architecture's `Axioms.lean` checks the witness
and axioms of its `_ct` theorem. [TESTING.md](../TESTING.md) lists the
corresponding BINSEC regions. On a re-pin, compare each public observation in
the registered contract with the Rust call and the stub in `admin/ct-binsec`.
The harness checks the set of imports and that each region calls its routines,
but cannot detect a changed observation in an unchanged signature.

`Rind/<Arch>/VgP256.lean` uses the generated bridges to VG's contracts for the P-256 public key,
ECDH, and ECDSA verification routines rind runs, one per wrapper in
`low::<arch>::p256_vg`, over `VerifiedGarbage.Spec.EcKey`, `Spec.Ecdh`, and
`Spec.Ecdsa`, whose contracts `admin/import-vg-models` vendors too. On
x86_64 each bridge is an axiom. On aarch64 each is a theorem from its
curve's ABI rule (`aapcs64_call.vgp256` or `aapcs64_call.vgp384`) and a
closed `VgP256Linked` or `VgP384Linked` constructor, given the routine's
checked execution (`vg_p256_*_exec`), whose program and comb table
`Generated/VgCurvePrograms.lean` specializes from VG's source and whose
Rind-owned leakage inputs `Rind/VgLeakage.lean` proves are VG's. The
P-256 and P-384 theorems take the resulting wrapper specs as hypotheses
(`RunsP256Vg`, `RunsP384Vg`), so they import no VG proof, and
`Rind/Aarch64/VgCurveAudit.lean` proves them from VG's checked executions,
as `Rind/Aarch64/VgSha512Audit.lean` does for SHA-512.
`Rind/VgNist.lean` proves those specs are rind's for any VG curve that
`Matches` one of rind's NIST curves: VG's points add and multiply as
`nist.add` and `nist.pow`, through Mathlib's group of points
(`Rind/NistGroup.lean`), its key validation is `nist.OnCurve`, its octet
strings `beNat`'s, and its ECDSA verification `nist.ecdsaVerifies`.
`Rind/VgP256.lean` proves VG's P-256 matches rind's, and its ECDH is
`p256Pow`'s x-coordinate. `Rind/<Arch>/VgP384.lean` uses the generated bridges to VG's contracts
for the P-384 public key and ECDSA verification routines, over
`VerifiedGarbage.Spec.EcKey.P384` and `Spec.Ecdsa.Verify.P384`, and
`Rind/VgP384.lean` proves VG's P-384 matches rind's. The P-256 and P-384
theorems below rest on them.
The theorems in `Rind/<Arch>/VgP256Ct.lean` and `Rind/<Arch>/VgP384Ct.lean`
prove `VG.ConstantTime` of VG's P-256 and P-384 routines, over its `Prog` of
each (the routine and the scrub VG appends, from the vendored `Impl/` closure,
whose two tables of points `admin/import-vg-models --tables` writes and checks
are VG's), which `vg-print` and `admin/vg-bytes --progs` bind to VG's assembly
text. BINSEC checks both architectures' Rust calls in `ct_binsec_vg_ec`,
the IFMA agreement and verification calls in `ct_binsec_p256_ifma_ecdh`
and baseline P-384 multiplication in `ct_binsec_p384_base`.
Since `Rind.X86_64.Axioms` imports them, and so reaches the
ignored tables, a direct Lake build or an editor session needs
`admin/import-vg-models --tables` run first, as `admin/prove` does.

`Rind/VgPbkdf2.lean` proves VG's SHA-1, SHA-256, SHA-384, SHA-512, HMAC,
and PBKDF2 specs, which `VerifiedGarbage.Spec.Pbkdf2.Generic` imports, are
`Rind/HashSpec.lean`'s and `Rind/Sha2.lean`'s, PBKDF2's refusing a key longer
than `2^32 - 1` blocks as VG's does. `Rind/Aarch64/VgPbkdf2.lean` proves
`low::aarch64::pbkdf2_vg::Pbkdf2::derive` through one generated bridge and
the closed `aapcs64_call.vgpbkdf2` rule. `Rind/Aarch64/VgPbkdf2Audit.lean`
matches each hash's printed program, stack and indirect calls against its
registration and proves `RunsPbkdf2`, which `Rind/Aarch64/Pbkdf2Vg.lean`
uses for `pbkdf2::Secret`. `Rind/Aarch64/VgSha512.lean` proves the wrapper for VG's SHA-512 block function
from `aapcs64_call.vgsha512`. `Rind/Aarch64/VgSha512Audit.lean` supplies the checked execution theorem
for the SHA-512 instructions, an internal routine
whose contract, `compressAArch64`, is in VG's proofs, via the generated binding for
`low::aarch64::sha512::compress_hw`, from which it proves the wrapper
computes `Rind/Sha2.lean`'s `compress`.

`Rind/X86_64/VgHmac.lean` uses the generated bridge to VG's contract for HMAC-SHA-384's and
HMAC-SHA-512's key setup with AVX-512 FP16, `initAnyKeyContract` of `sha384I`
and `sha512I`, through a generated axiom per wrapper in `low::x86_64::hmac_vg`. The
two arrays it returns hold the hash values of `K₀ ⊕ ipad` and `K₀ ⊕ opad`
after one block. From these arrays and the translated Rust that builds the
states, it proves that `HmacKey::with_key` keys HMAC as
`HmacKey::new` does. `Rind/X86_64/Axioms.lean` pins the dependencies of the
HMAC API theorems. aarch64, portable, and mcu get no joint pad states from
`low::generic::hmac_vg`. `admin/prove` writes their `VgHmac.lean` and
`HmacDispatch.lean`.

`Rind/VgOutcome.lean` and `Rind/<Arch>/VgMlKem.lean` restate VG's contracts
for the ML-KEM-768 routines rind runs through a generated axiom per wrapper in
`low::<arch>::mlkem768_vg`. Each states only what the wrapper returns,
not VG's wipe of its scratch or what the routine may leak. The contracts
they use, VG's `Spec/MlKem/Contract.lean` and `Spec/MlKem/EncapsH.lean`,
are vendored by `admin/import-vg-models` with the modules of VG's `Impl/` the
x86_64 leakage proofs below need, so a re-pin that changes them fails
`admin/import-vg-models --check`. `MlKemKem.encaps_mitigated_fips` and
`parse_mitigated_fips`, `MlKemDecapKey.keygen_mitigated_fips`,
`decaps_undecoded_fips`, and `decaps_parsed_fips`, and the `MlKemApi`
theorems over them, rest on them, with rind's glue in `mid/mlkem.rs` and its
fallback to rind's arithmetic proven around them. The twelve theorems in
`Rind/X86_64/VgMlKem768Ct.lean` state `VG.ConstantTime` of x86_64's key
generation and decapsulation with AVX-512 and of encapsulation, with `H(ek)`
given or not, at each of its four widths, and of both checks of an
encapsulation key, whose every input is public, over VG's own
`Prog` terms (each function as VG emits it with its cleanup, `Fn.keyGen` and
the others), which `vg-print` and
`admin/vg-bytes --progs` bind to VG's assembly text; no theorem about rind's
wrappers uses them. BINSEC checks the wrappers in
`ct_binsec_mlkem768_vg`, `ct_binsec_mlkem768_vg_fallback` and
`ct_binsec_mlkem768_widths`, including both key checks.
The ten in `Rind/X86_64/VgMlKem768Scrub.lean` state `VG.VerifiedScrubbed` of
the same programs with the same entry conditions and public observations.
They project the scratch clause of each registered postcondition. On return
each byte of the 32 KiB scratch buffer is zero or unchanged. The register,
flag and stack guarantees are those of `VG.X86_64.NoResidue`.

On aarch64, `Rind/Aarch64/VgMlKem768Ct.lean` checks the encapsulation key
check and the four encapsulation programs in `Cosim.ProgsAArch64` against the registered proofs, including
their constant tables and Keccak callees. The only input bytes the traces of encapsulation
may reveal are the public matrix seed ρ at the end of the encapsulation key.
`low::aarch64::mlkem768_vg::ct_binsec_mlkem768_vg_aarch64` checks the Rust
key check and both encapsulation variants, with and without the cached hash.

`Rind/Aarch64/VgChaCha20Poly1305.lean` uses the generated bridges to VG's theorems about the
aarch64 SVE2 and NEON ChaCha20-Poly1305 routines rind runs, `Fn.sealWhole` and
`Fn.openZero` at each variant (`seal_framed` and `open_framed` with the
clearing of their stack and registers), through generated theorems and
`aapcs64_call.vgchacha20poly1305` for `low::aarch64::chacha20poly1305`, over VG's AEAD spec,
`VerifiedGarbage.Spec.ChaCha20Poly1305` with its ChaCha20 and Poly1305
specs, which `Rind/VgChaCha20Poly1305.lean` imports and proves is
`Rind/Spec.lean`'s, so a re-pin that changes the spec fails there. Each wrapper theorem states its returned result.
Stack wiping and leakage are separate properties. The contracts they use, VG's
`Spec/ChaCha20Poly1305/Contract.lean`, are vendored by `admin/import-vg-models`
with the modules of VG's `Impl/` they need, so a re-pin that changes them
fails `admin/import-vg-models --check`. The four leakage theorems in
`Rind/Aarch64/VgChaCha20Poly1305Ct.lean` state `VG.ConstantTime` of the SVE2
and NEON seal and open, and the two in
`Rind/X86_64/VgChaCha20Poly1305Ct.lean` of the IFMA ones, over VG's own `Prog` terms, and `vg-print` with
`admin/vg-bytes --progs` binds those terms to VG's assembly text.
`Rind/X86_64/VgChaCha20Poly1305.lean` uses the generated bridges to VG's theorems about the x86_64 AVX-512 IFMA routines the same way, VG's
theorems `ScrubFn.seal_scrubbed` and `ScrubFn.open_scrubbed` at the `ifma`
variant, which add the clearing of the routines' stack and registers to
`Shared.seal_verified` and `Shared.open_verified`, through generated theorems and
`sysv_x86_64_call.vgchacha20poly1305` for `low::x86_64::chacha20poly1305`.

### The AArch64 Sail pilot

[ArmPilot](verified-garbage/ArmPilot/) checks single instructions in the
EL0 projection of the pinned Arm model. The [scope](verified-garbage/ArmPilot/Scope.lean)
defines the same forms and operand restrictions the inventory checks.
For each ordinary legal instance, the encoder emits a natural number equal to the
unsigned value of one 32-bit word. Given related states and a successful
model step, dispatch and execution of **that word** succeed. The result
relates registers, NZCV, DIT, memory, next PC and ordered data addresses.
Straight-line instructions advance PC by four. The witnesses in
[Witness.lean](verified-garbage/ArmPilot/Witness.lean) exhibit successful
states for every legal instance of `pilot`, `rindPilot` and `framePilot`.
For the separate two-word `adrOffset` theorem, `adrOffsetSucceeds` places
ADRP on the target page to satisfy the signed displacement bound.

- `pilot` covers VG and its RindIsa embedding. It includes both scalar
  widths of register and immediate ADD/SUB, flag-setting register forms,
  ADC/SBC with and without flags, ADD from SP, conditional selects
  and negation, CCMP, register logic and rotates, TST, EXTR, MOVK, MOVZ, MOVN,
  REV, LSL, LSR, MUL, MADD and UMULH. Memory forms include unsigned scaled
  LDR/STR, SP-relative LDR/STR, bytes, Q registers, 64-bit LDP/STP
  and STP Q with offsets from 0 to 1008 in steps of 16. Both store sources
  may name the same register.
  AdvSIMD includes MOVI, DUP, INS, bitwise logic and selects, ADD/SUB,
  comparisons, UMIN, ADDV, UADDLV, shifts and shift inserts, REV, ZIP,
  UZP, TRN, TBL/TBX, EXT and UMOV. It covers 16- and 32-bit lane
  MUL/MLA/MLS and SQDMULH, 16-bit SQRDMULH and UMLAL, indexed
  halfword products, both halves of byte and 64-bit polynomial
  multiplication, AESE, AESMC, the SHA-1, SHA-256 and
  SHA-512 round and schedule instructions, and SHA3 (BCAX, EOR3, RAX1
  and XAR). SVE2 XAR covers 32-bit elements.
- `rindPilot` covers RindIsa's frame pointer move and restore, CMP,
  flag-setting immediate ADD/SUB, 32- and 64-bit NEG, ADD with LSR or LSL, ADDS with LSL,
  ADC with XZR on either side, ADCS, SBC, SBCS and CSEL with XZR,
  CSET CS/CC/EQ, CSETM CS/CC,
  flag-only SBCS, ADDS and SUBS with zero operands, MOV, MOVN, MVN,
  LSRV, AND, ORR and EOR immediate, single-bit TST,
  word BIC and EOR with LSR, low-mask AND W, single-bit UBFX W, vector MOVI, signed
  widening SMULL/SMLAL/SMLSL and 32-bit SQRDMULH. It covers byte
  loads with a register offset, SP offset or pre-decrement, byte stores
  with post-increment, SP-relative S loads, D loads, post-indexed
  Q transfers, scaled register-offset LDR X and STR Q, scaled and
  unscaled register-offset STR X, scaled register-offset STR XZR,
  unscaled register-offset LDR X from a register or SP base,
  LD1 into any S lane,
  SUBHN and SUBHN2 from words to halfwords, UMOV of a byte and 8-byte vector EOR and EXT. It also
  covers word loads with writeback, word and doubleword pairs, single
  and paired transfers through SP or x29, SP adjustments, paired saves
  and restores with writeback, the 16- and 128-byte frame
  operations, D and Q pairs, and the inventoried LD1, ST1, LD2 and LD4R forms.
  Loads reject duplicate destinations and writeback to a destination.
  VG preserves x29. RindIsa relates it to the model's frame pointer,
  which can change. Both preserve x18.
- `framePilot` checks VG push, pop, allocation and release. VG assumes
  16-byte SP alignment for SP accesses and frames. Each frame step
  preserves alignment and tracks the model's region stack and unknowns.
  RindIsa checks alignment on its own SP accesses. After release, a
  separate environment step may replace individual inactive bytes as VG's
  `lose` specifies. It appends no CPU access. Reusing 16 bytes with a push
  writes only the low eight. The upper eight retain the previous values
  or the replacements selected by the unknowns.

[Block.lean](verified-garbage/ArmPilot/Block.lean) composes single-word
refinements for straight-line RindIsa blocks (including embedded VG words)
whose addresses need no expansion and whose instructions need no extra
alignment premise or relocation. `vgBlock` embeds a VG execution while preserving x29.
`directFunction` checks the emitted words
through RET. `armCopy` applies it to the compiler's `ct_copy::<32>` image.
Given a successful model execution, Sail reaches a related final state
and appends exactly the model’s data addresses to its incoming trace.
`armCopy_leakage` lifts a model constant-time proof and two successful
runs to identical Sail address suffixes for that same image.
[ArmSail.lean](Rind/Rust/ArmSail.lean) discharges the run, constant-time
and return-link obligations using the copy contract.

[Inputs.lean](verified-garbage/ArmPilot/Inputs.lean) composes finite
prefixes of VG environment choices for any remaining input stream.
Each call consumes four words. Releasing a frame consumes one mask and
one value per eight bytes. Total correctness supplies a run for each
stream, and constant time fixes the trace length across streams.
[Sail.lean](Rind/Aarch64/Sail.lean) uses this bound for loop induction
and constructs the stream while following linked RindIsa code.
[SailTrace.lean](Rind/Aarch64/SailTrace.lean) recovers fetched PCs
and expanded address traces from model observations.
[VpaesSail.lean](Rind/Aarch64/VpaesSail.lean) applies these proofs to
one-block VPAES encryption and decryption, including both calls and
the shared loop entry. The image hypotheses specify fetched words,
relocations and veneer destinations. Veneers are silent in the PC trace.
[RindWords.lean](Rind/Aarch64/RindWords.lean) proves once, for every
RindIsa instruction, that execution preserves unused inputs and symbols,
and decides per word whether its encoding is refined (`supportedCode`).
[SailImage.lean](Rind/Aarch64/SailImage.lean) composes RindIsa block
certificates, including shared entries and exits, for supported programs.
A call-free program reads no environment inputs, so
[RindSail.lean](Rind/Aarch64/RindSail.lean) lifts each of its model runs,
and any model constant-time theorem, to Sail through an optional final RET,
with the x30-preservation precondition carried through the boundary.
[RindRoutines.lean](Rind/Aarch64/RindRoutines.lean) checks instruction support
for registered blocks and call-free functions. Its registry guards pin
the unsupported functions and VPAES callers. A function lift through RET
also requires a checked model x30-preservation theorem under its precondition.

[RindPlacement.lean](Rind/Aarch64/RindPlacement.lean) separates plain word
and static address loading (`LoadedCode`) from call resolution. Its
`placed` check follows a call-free program through the emitted function in
the generic layout: blocks with their address loads and alignment NOPs,
loops tested at their tail, rounds sharing their entry, branches skipping
one arm and two-armed branches, whose branch skips any NOPs aligning the
taken arm. `LoadedCode.function` turns a passing check into the layout and
final RET. Every call-free registered function passes, and
`proven_loaded` lifts them from their loaded words. `Placed.align` takes
any run of NOP words, so placement assumes no alignment of the function
entry: the NOPs are a silent step wherever they end.
[Sha256ScalarSail.lean](Rind/Aarch64/Sha256ScalarSail.lean) places scalar
SHA-256 this way, including its K256 relocation pair, both loop branches
and the final RET. It derives x30 preservation from `Post.abi`
and execution determinism. Public-equivalent calls have the same fetch
and data traces in the machines' own word-by-word runs, each returning
its own digest with the model's memory and ABI guarantees.
[AesCtr8Sail.lean](Rind/Aarch64/AesCtr8Sail.lean) lifts the three AES-CTR
loop kernels the same way, through `proven_loaded`: calls that agree on the
pointers and chunk count fetch the same PCs and append the same data
addresses, each XORing its own keystream into its own chunks.
[AesCbcSail.lean](Rind/Aarch64/AesCbcSail.lean) lifts CBC encryption for
all three key sizes through RET with the same guarantees for calls that
agree on the pointers and block count. [AesBlockSail.lean](Rind/Aarch64/AesBlockSail.lean)
lifts the single-block and forward and inverse schedule kernels, and
[AesCbcDecSail.lean](Rind/Aarch64/AesCbcDecSail.lean) lifts CBC decryption.

Key setup and the schedule core have a common model trace across all
helper-call input streams. `vpaesScheduleCoreInputs` keeps the caller's
original setup fixed. [VpaesPlacement.lean](Rind/Aarch64/VpaesPlacement.lean)
checks the emitted words and relocations for both key setup callers, the
schedule core and its six helpers. All three schedule sizes use the same
CBZ for entry and repetition. Zero exits to the shared final round and
fall-through reaches an unconditional jump back to the head.
`Loaded` assumes the image contains the unrelocated words, loads each
address pair's static and resolves CALL26 relocations. Under those assumptions, `vpaesScheduleCoreSail` and `vpaesSetKeySail`
construct matching fetch and data traces through RET for public-equivalent
calls, each with its own schedule and return address. The traces omit
veneer PCs.

`vpaesModeInputs` supplies a fixed-trace run for every stream with the
original job's output, IV and memory guarantees. `vpaesEmptyInputs` preserves
the ABI, frame pointer and memory outside the empty call's save area.
`vpaesModeSail` and `vpaesEmptySail` lift paired calls through RET under
the same loading and relocation assumptions. The certificates check CTR,
both CBC directions and their preheat, single-block and pair helpers.
CBC's even branch skips an alignment NOP that odd fall-through executes. `ThroughRet.branch` lets decryption use
a different RET from encryption and the empty path. Empty CBC accesses
no data, while empty CTR saves and restores its 80-byte stack frame.

[VgImage.lean](Rind/Aarch64/VgImage.lean) follows VG programs directly,
including scoped frames, BLR dispatch and fetched alignment NOPs.
[VgLinked.lean](Rind/Aarch64/VgLinked.lean) requires an aligned stack
and tables that remain readable and unchanged under writes to the
caller's writable regions and the maximum stack footprint. The execution
witness chooses zero release masks. [VgDispatch.lean](Rind/Aarch64/VgDispatch.lean)
uses the observed target to select a callee. [VgWords.lean](Rind/Aarch64/VgWords.lean)
relocates table offsets when constructing the data trace.

[VgRoutines.lean](Rind/Aarch64/VgRoutines.lean) applies
[VgContracts.lean](Rind/Aarch64/VgContracts.lean) to the registered VG
contracts, including SHA-512. Each registration takes a `Lifts` proof for
the printed program from its entry symbol to a fetched RET. This proof
supplies matching Sail executions and a unique translation of model traces
to fetched PCs and data accesses.

[VgPlacement.lean](Rind/Aarch64/VgPlacement.lean) derives `Placed` and the
fetched RET from `Emission.Loaded`. The registry guard compares each root
and callee with `printer.function`, including labels and cold branches.
The image must supply the words, alignment NOPs, relocated or relaxed
address pairs, direct CALL26 targets and tables. Dispatch alternatives
share one BLR. Each of the 26 `_emitted` theorems uses `Placed.liftsDirect`
and `Registered.direct` to give the caller's postcondition and equal fetch
and data traces for public-equivalent inputs over `Image.Runs`.

VPAES and VG calls that resolve through silent veneers give conditional
matching executions only. Stronger claims about arbitrary linked runs or
foundation discharge require word-by-word Sail execution and a checked BL
target equal to the symbol address. A link that uses a veneer is excluded
until the veneer instructions and their fetch and data traces are proven.
`VgImage.lean` binds each placed direct-call target to its symbol and rejects
linker veneers, while `VgDispatch.lean` retains the conditional veneer
witness for general images.

[SailRun.lean](Rind/Aarch64/SailRun.lean) reads the image without veneers
(`Image.direct`), so a loading contract over it requires each BL's encoded
target to be the callee's symbol. `SailExec.run` shows that every Sail
execution there is the machine's own run (`Image.run`): each step executes
the word fetched at the current PC, and the run is a function of its start
and the loaded words. `Paired im.Runs` states a paired lift for those runs.
`sha256ScalarSail` concludes it from `LoadedCode` alone, since a call-free
function needs no call resolution. The VPAES schedule
core, key setup, both modes, empty calls and one-block wrappers conclude it
from direct loading (`vpaesScheduleCoreDirect`, `vpaesSetKeyDirect`,
`vpaesModeDirect`, `vpaesEmptyDirect` and `block_direct`). The run fetches
the image's words, which the routine's stores must leave unchanged.

`admin/prove lean RindIsa.Rust` runs the release check alone. It links
rind's AArch64 release objects with lld's defaults, rooting the RindIsa
functions, the Rust functions containing the eight inline bignum blocks
and all 26 VG registrations. `admin/linked-words` compares each block at
the offset of its `asm!` in the release object, stopping at its continuation.

[`vg-words`](verified-garbage/Cosim/WordsMain.lean) emits Lean's
[word layout](verified-garbage/Cosim/VgLayout.lean) for each registration
and attached callee. The standalone tool computes branch displacements,
cold arm offsets and alignment without an assembler. In the Sail build,
`Emission.checked` checks that listing at each placement offset alongside
the printer equality. The release sections must match every word and
every relocation by offset, type, target and addend. The
fourteen read-only tables must contain the Lean constants. PBKDF2 and
ML-KEM build their BLR dispatch tables on the stack and in registers.
For each registration, the function addresses loaded must cover exactly
its indirect alternatives. The word comparison checks the load, store
and BLR instructions, including which address goes into each slot.

In the linked ELF, every plain word must still match, every BL must reach
its callee directly, and each address pair must load the named symbol plus
its addend. `AddressWords` allows ADRP and ADD or the NOP and ADR to which
lld relaxes a near pair. The check mutates individual linked words to
exercise rejection. This tests one link. The loaded image and runtime
memory permissions remain hypotheses for consumers.

[Branch.lean](verified-garbage/ArmPilot/Branch.lean) checks CBZ, CBNZ,
B.cond and B for every in-range signed displacement from the branch PC.
Only the PC changes. [Layout.lean](verified-garbage/ArmPilot/Layout.lean)
checks RindIsa's loops, conditional skips, two-arm branches, shared
loop header and loop entered at its test. The shared header branches on
EQ for the initial test and inverts the model's subsequent NE
observations, with a fixed jump back to CMP. For the loop entered at its test,
`entry_layout` proves where the branches land. The first B.NE outcome
is opposite to the model's EQ test by the meaning of NE and EQ.
VG's printer emits label references. The proofs check their direction
and placement for loops, conditionals and cold paths after the return.
They assume the assembler resolves each reference to that label's word
position. The remaining printer translation from programs to text, the
binding to compiled routines and label resolution still rely on the
printer and independent comparisons in `admin/vg-bytes`.

[Link.lean](verified-garbage/ArmPilot/Link.lean) checks each prefix of
the alignment padding, including zero words. It assumes a 64-byte-aligned
function start and NOP fill. Sail decodes NOP through HINT with CRm and
op2 zero, ahead of the later exact alias. BL and BLR copy PC + 4 to x30.
BLR reads its target first, including when the target register is x30.
RET through x30 reaches the saved link on a successful VG return.
Call entry instantiates VG's unknown link, x16, x17 and NZCV with the
observed values. A linker veneer must reach the intended callee,
preserve the link and other registers, and add no data accesses.
The projection assumes `AArch64_BranchAddr` leaves every target unchanged,
as when instruction address top-byte ignore is disabled. It excludes
guarded pages, GCS and pointer authentication.
`callMismatch` in [Witness.lean](verified-garbage/ArmPilot/Witness.lean)
shows why an arbitrary successful VG execution cannot be lifted through
calls. With all unknowns zero, an empty callee returns with x30 zero in VG.
Executing BL at address zero and then RET in Sail leaves x30 equal to four.
A caller proof must account for the choice of unknowns at each call.

[Symbol.lean](verified-garbage/ArmPilot/Symbol.lean) checks the ADRP
and ADD placeholders in a single-instruction block at any starting offset.
The object check verifies relocation sites in complete routines. The
execution proofs check the register and PC after each linked word.
The linker must resolve the same symbol plus addend at both sites. It may
leave ADRP and ADD, with the signed page delta from the ADRP PC fitting
21 bits, or relax the pair to NOP and ADR, with the signed byte offset
from the ADR PC fitting 21 bits (`AddressWords`). Sail decodes ADR
through its own clause, which shares ADRP's decoder and executor with the
page bit clear. For `adrOffset` the inventory checks that
the nonnegative addend fits ELF64's signed field. The execution proof
works for any natural addend, adding it modulo 2⁶⁴ before extracting the
page and low bits, so it may cross a page boundary.
[Tables.lean](verified-garbage/ArmPilot/Tables.lean)
assumes that reading each immutable 64-bit word at that symbol yields
the emitted value. It derives both 32-bit halves, the 64-bit load and
the ordered 128-bit load from this assumption. The base is public.
Adding it to VG's reported offset gives the exact machine address.

The trace logs logical data addresses in transfer order.
[Pair.lean](verified-garbage/ArmPilot/Pair.lean) checks both addresses
of a pair. For general-register pairs the slice projects a combined LSE2
access to its two little-endian halves. It makes no atomicity claim.
[Trace.lean](verified-garbage/ArmPilot/Trace.lean) expands each reported
16-byte block of LD1, ST1 or LD2 into consecutive element starts, including
both blocks of a 32-byte LD2. [Group.lean](verified-garbage/ArmPilot/Group.lean)
checks the resulting order together with register wraparound, lane placement,
memory and writeback. LD4R reads four words and replicates each into one
register. The eight-byte ST1 records eight byte addresses.

The slice assumes A64 at EL0, an aligned PC, SCTLR_EL1.A=0, SA0=1, E0E=0
and PSTATE.SM=0. FP, AdvSIMD, AES, PMULL, SHA1, SHA256, SHA512, SHA3 and SVE2
are enabled. Instruction fetch succeeds and data memory is ordinary,
accessible, flat and little-endian. There are no interrupts within a step,
tag faults, debug events or profiling. DIT preservation makes no timing
guarantee. VG sees the low 128 bits of each Z register. Higher inputs are arbitrary. This
release allows lengths of 128, 256, 512, 1024 and 2048 bits. Region
permissions restrict successful VG loads and stores. A model rejection
for overlap, alignment, permissions or saturation implies nothing about
hardware faults. The proofs do not establish address translation,
whole-program execution or instructions outside the checked scope.

Arm's 2023-03 ASL snapshot (including glue unavailable in the public XML)
is the source of [sail-arm's Armv9.4-A](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a).
Reproduction starts at that published translation. On AArch64 Linux with
GMP, download the [Sail 0.20.3 archive](https://github.com/rems-project/sail/releases/download/0.20.3-binary/sail-Linux-aarch64.tar.gz)
and run `admin/upstream sail-arm` then
`admin/sail-snapshot /path/to/sail-Linux-aarch64.tar.gz`. This checks the
archive digest and compiler revision and runs the upstream Lean target
with the bundled Z3. It prunes unrelated instruction declarations, keeps
the arithmetic and replaces system operations with external hooks. It
[works around exporter bugs](../UPSTREAM.md#sail-lean-output-and-tuple-assignments)
before capturing the complete selected Lean declarations.
For each retained clause Python checks that its mask implies the top-level
group and misses every higher-priority group and clause. SEE starts at −1.
MOVI uses cmode 1110. The immediate shifts require nonzero immh, which
excludes the earlier modified-immediate class. The retained paths never
retry decode. The slicer checks the same masks,
field order, SEE updates and dispatch priority in the Lean output.
Clauses in one group may share a decoder or executor when the complete
bodies agree. The slicer maps Sail primitives and state operations to
Lean core, rejects unsupported paths, collapses
NZCV writes in bit order and packs loops that write disjoint lanes.
It specializes DecodeBitMasks to full-width elements, flattens integer ADDV
using associativity modulo the element width, and rejects any saturated
doubling multiply. [Saturation.lean](verified-garbage/ArmPilot/Saturation.lean)
proves that exactly the product of two minimum signed values would
saturate, with or without rounding. No successful model step sets FPSR.QC.
[Mix.lean](verified-garbage/ArmPilot/Mix.lean) checks the MixColumns
coefficients on all 256 bytes. The slicer unrolls the four SHA-1 and
SHA-256 rounds, retaining the rotation of
the concatenated state. [Sha.lean](verified-garbage/ArmPilot/Sha.lean)
proves each round equivalent to VG's lane operations. The
EL0 hooks project register reads and writes, flag updates, memory and the
next PC. Vector writes choose Sail's permitted zeroing of bits
above VL. AdvSIMD clears the bits above 128. SVE2 XAR computes all
active lanes. Only their low 128 bits enter the refinement.

The AArch64 inventory has 324 instruction-form rows. Of these, 321 are
marked `sail`. The Argon2 compressions use three unmarked forms, scalar and
vector UMULL and vector UMLAL. AESD and AESIMC are Sail-refined in the
single-block, schedule and CBC decryptor proofs. VPAES key setup, the
schedule core, CTR/CBC and both one-block wrappers have linked Sail runs under
the loading assumptions above, including zero-count calls. `blockLayout`
checks each wrapper's emitted calls, helper bodies and return.

`admin/regenerate` checks the source and snapshot digests and compares the
exact generated file set using Python. To update the snapshot after a pin
change, inspect the output of `admin/sail-snapshot` with `--write`, including
the decoder and EL0 assumptions. `admin/import-sail --write` regenerates the
slice alone. Sail, OCaml and the lean-sail runtime are absent from both
the regeneration shell and proof builds. Trust includes ASL-to-Sail, the
Sail Lean backend, the Python importer and the EL0 interface. The importer
checks source patterns and emits hand-written Lean replacements for
operations including register extension, bit masks, byte reversal within
scalar containers, SP alignment for unscaled scalar transfers, polynomial products,
MixColumns, table lookup, doubling multiplies, SHA rounds, single-lane LD1 and ST1,
SUBHN and its partial vector write (`Vpart_set`). The proofs
compare VG and RindIsa with the emitted slice. The correspondence of these
replacements to the captured Sail definitions remains trusted. The
[BSD 3-Clause Clear notice](../admin/sail/LICENSE) covers the snapshot and
generated files and grants no patent rights.

[`contract`](Rind/Aarch64/Sha1NohwRoutine.lean) proves aws-lc's scalar
`sha1_block_data_order_nohw` on ArmPilot for any positive block count, chaining
value and input separate from the digest and the 96-byte frame: from entry
through RET it stores the [`sha1.compress`](Rind/HashSpec.lean) fold, writes
only the digest and the frame, restores x18–x30 and SP, and fetches and
accesses exactly the public addresses of [`Contract`](Rind/Aarch64/Sha1NohwContract.lean).
[`Sha1NohwCode.lean`](Rind/Aarch64/Sha1NohwCode.lean) lists the 1,018 words
and the kernel checks their Sail decoding; `Sha1NohwBlock.lean` proves one
block against [`HolSha1.block`](Rind/HolSha1.lean) for an arbitrary chaining
value, which `block_words` equates with `sha1.compress`.
`sh/subshell.sh prove -- admin/prove lean Rind.Aarch64.Sha1NohwRoutine`
extracts the symbol from the AArch64 release library and runs
[Sha1NohwCheck.lean](Sha1NohwCheck.lean) on it, as does the full Lean run. It
checks the bytes hold the proven words (`released`, from which
`placed_release` gives the contract's code hypothesis), then executes one to
three blocks from unaligned input with two chaining values and compares the
result, ABI, memory and traces with the contract as a differential test.

[`contract`](Rind/Aarch64/Sha1HwRoutine.lean) proves the crypto-extension
`sha1_block_data_order_hw` the same way, for any table holding FIPS 180-4's
constants and any digest, input and table separate from the 16-byte frame:
it stores the same fold, writes only the digest and the frame, preserves
x18–x30, SP, v8–v15 and v23–v31, and fetches and accesses exactly the public
addresses of [`Contract`](Rind/Aarch64/Sha1HwContract.lean). Sail's SHA1C,
SHA1P, SHA1M, SHA1H, SHA1SU0 and SHA1SU1 run four rounds or schedule words per
instruction; `Sha1HwBlock.lean` relates each group of four to
[`HolSha1`](Rind/HolSha1.lean)'s steps and schedule, partly by `bv_decide`.
The code's only relocations are the table's ADRP and ADD, which
`ArmPilot.Symbol`'s `adrp_page` and `add_low` resolve as the linker does.
[Sha1HwCheck.lean](Sha1HwCheck.lean) checks that the release bytes hold the
proven words with both immediates zero, that the relocations are exactly
those two with no addend, and that their target holds the constants, from
which `placed_release` gives the code hypothesis for the symbol linked at
address 0 with the table anywhere ADRP reaches. At another address `Placed`
is `ArmPilot.Symbol`'s model of the linker resolving the same checked words.
The check then runs the linked symbol on the release table, off its page,
like the scalar check. The Rust dispatcher `sha1_compress_blocks` stays opaque to the
translation, so no wrapper axiom or mark rests on either contract yet.

`sh/subshell.sh vg -- admin/prove lean ArmPilot` builds the standalone
library and replays the pilot and all local imports through a fresh Lean
kernel. Full `admin/prove lean` and AArch64 `admin/prove vg` run it too.
The standalone replay uses an empty allowlist, admitting only Lean’s three axioms and checked certificate shapes.
The axiom check pins the exact dependencies. For each native LRAT check
in `bv_decide`, Lean 4.36's `Lean.Meta.nativeEqTrue` adds a separate
`_native.bv_decide.ax_…` axiom stating that the certificate checker
returns true, whose certificate cake_lpr then checks over the same closure,
as [`bv_decide` certificates](#bv_decide-certificates) describes. The axiom ledger alone cannot
establish instruction coverage.

### rind's own proofs on VG's models

New proofs of the assembly rind runs are Lean theorems on VG's models, as
VG's own are, about the bytes rind's build emits. VG's aarch64 model lacks
some of what aws-lc's code uses, so `verified-garbage/RindIsa/AArch64.lean`
extends it, trusted as VG's is: its state is VG's with the frame pointer
`x29`, and its instructions are VG's, with VG's semantics, and LD1 and ST1 of
one to four registers, aws-lc's frame of `x29` and `x30`, and the rest of
what aws-lc's NEON ChaCha20-Poly1305 uses (LD4R, CMP, SUBS, and ADDS of an
immediate, AND of a bit mask, ADC of the zero register, NEG, MOV between
registers, post-index LDP, byte loads and stores, UMOV of a byte, and STP
and LDP of `d` registers through `sp`), and what aws-lc's eight-way
AES-192-GCM kernels use (LDP and STP of `q` registers, LDR of a `d` register,
post-indexed LDR of a `q` register, CMP of two registers, MOVI of zero to
eight or sixteen bytes, EOR of eight bytes, LSRV, ADD with LSR, and MVN,
STP through `sp` and CSEL with `xzr`). For mlkem-native it also models
LD2, 8-byte ST1, MOVI of a byte and SQRDMULH of 32-bit lanes, and accepts
negative offsets for LDP of `q` registers. Its branches are VG's CBZ and CBNZ
and B.cond on the flags, and it lays an `ite` out as a branch to the `then`
code placed after the `else` code and a jump over it, or, with no `then`
code, a branch past the `else` code, and a `loop` as its body and a branch
back. The byte comparison shares the entry and loop-tail zero tests.
Its `cmp; b.eq exit; body; b header` layout requires the same register in
both tests. After the initial test, the emitted exit branch inverts the
modeled continuation decision and the unconditional jump is fixed.
Most routines use a `Code` program like the one in `RindIsa/AArch64/Sha256Hw.lean`.
`RindIsa/Proven.lean` lists each with the Rust path of the naked function
and the statics it reads. [BnMulMont](verified-garbage/RindIsa/AArch64/BnMulMont.lean)
uses a labeled graph for its three returns and jumps between paths.
`Run` and the encoder use the same blocks and exits. `Proven.lean` exposes
the blocks and branch tests as `Code` pieces for cosimulation.
`admin/prove lean` builds `rind-asm`, which prints
each program's machine code from the model's encoder, its `adrp` and `add`
relocations, and each static's leading bytes, and fails unless rind's Linux
release build emits the same: the function's `.text`, its relocations against
the static's `.rodata`, and the static's bytes. `admin/prove vg` cosimulates
each distinct instruction and branch condition of those programs, including
the unconditional `B` added by layout (`Cosim/Rind.lean`, `--rind`) as it does VG's, comparing `x29` too, but for
the final `ret`, as VG's is not. It runs each address load as the ADRP and
ADD the linker fills and as the NOP and ADR lld may relax them to.
On both targets, `rind-asm` also prints the bytes of each `provenBlocks` entry.
The release check matches the whole relocation-free inline block, excluding
the compiler's prologue, epilogue and return. The cosimulation includes the
block's instructions and branch conditions.

`verified-garbage/RindIsa/X86_64.lean` extends VG's x86_64 model the same
way: its state is VG's with `lo`, the lowest address the stack may reach, and
it adds the push, `lea`, `neg`, `dec`, `shrd`, aligned 128-bit load and
store, and `ja` aws-lc's code uses, and the rest of what aws-lc's AVX2
ChaCha20-Poly1305 seal uses (pop, `add` and `sub` of `rsp`, `inc`, `cmov` on
its own conditions, the signed branches and `jbe`, SSE4.1's byte insert and
extract and `pextrq`, legacy SSE instructions with an aligned memory
source, aligned `vmovdqa`, and operands RIP-relative to a static, which
address memory as any other), a stack pointer move that claims the region it
passes over as writable and forgets what a release leaves below it, and the
padding (`.align` and the `jmp` over it), which runs as no instructions. It
lays out `ite` and `loop` as the AArch64 model does. For BoringSSL's AVX2
AES-GCM code it adds `vpshufd` from memory and RIP-relative operands
(`rip`) that read the start of a static, as the words the program names,
leaking offset 0 as VG's table instructions do, among them a `vmovdqu` of
one, and `prefetcht0`, which changes no state and leaks its address; and
for its AVX-512 key
setup `vpternlogd` and `vbroadcasti32x4` of a static, the EVEX forms
`vpxord` of `ymm` registers, `vshufi64x2`, and `vmovdqu8` to memory, and a
32-bit `dec`; for its AVX-512 update kernels EVEX.512 forms of all 32 vector
registers, of a static, and from memory, `vmovdqu8` loads and the opmask
registers `k1`–`k7` its masked `vmovdqu8` loads, stores, and moves read and
`kmovq` writes, a masked access leaking its mask with its address,
`bzhi`, and `vpxord` of `xmm` registers. For mlkem-native it adds `vmovd`,
`vpextrw`, `vpackuswb`, `vpmaddubsw` and `vpblendvb`. For s2n-bignum's ML-KEM
and Keccak it adds `endbr64`, `mov` and `and` into `rsp`, `not`, `xchg`, `rol`,
`vmovsldup`, register `vmovdqu`, loads with `vmovq`, `vpinsrq`, `vpbroadcastq`,
`vpermd` and `vpermq`, and stores with `vmovq` and `vmovhpd`. P-256 mixed
addition uses `bt`, a memory multiplier and RIP-relative loads from `POLY`.
For its local calls, `function` appends the helpers in the registered order,
aligns each entry to 32 bytes and resolves the relative displacements.
It takes each helper from the calls themselves and rejects calls that give
the same label different bodies. Cosimulation follows those calls too.

`admin/prove lean` compares each naked x86_64 function's bytes and
relocations with the Linux build the same
way, `rind-asm x86_64` printing them: the function must be the whole of its
own section, and each RIP-relative operand's `R_X86_64_PC32` relocation must
reach the static it names, with the program's addend, whose bytes must begin
with the program's words. `admin/prove vg` cosimulates its instructions and
branches (`Cosim/RindX86_64.lean`), a `rip` operand reading words placed
after its instruction and any other RIP-relative operand's displacement
pointed at the data the case compares, but for the padding, whose bytes that
comparison checks; its cases compare the opmask registers too, which the
runner loads and stores where the CPU has AVX-512, and VG's, whose model has
none, do not.

- `Rind/X86_64/S2nMlKemCt.lean` and `S2nKeccakCt.lean` prove
  `VG.ConstantTime` for s2n-bignum's x86_64 ML-KEM NTT and inverse,
  base products for all three ranks, multiplication cache, conversion to
  Montgomery form, conversion to and from bytes, unpack, and both scalar
  and four-way Keccak-f1600. In two fault-free runs the pointers alone
  determine branches and addresses. No shared inputs need be disjoint.
  Scalar Keccak spills its loop count just past its 200-byte scratch
  state. The proof requires that spill to be separate from the caller's
  mutable state and proves both rounds' stores miss it even as the state
  pointers swap. BINSEC checks the surrounding Rust in the three
  `ct_binsec_mlkem` parameter sets and `ct_binsec_digest`.
- `Rind/X86_64/MixAddProof.lean` proves execution, the register and memory
  frame, and constant-time leakage of the inline `p256_montjmixadd` and
  `p384_montjmixadd` blocks and both `_alt` variants. Only the three
  argument addresses and stack pointer are public. The buffers may
  overlap. The proof covers the saves and restores and shows that a caller's
  return slot outside the output is preserved. The blocks end before the
  return. `MixAddRun.lean` proves that any two executions with the same
  Jacobian input and affine x have the same output z. `Rind/NistMixAdd.lean`
  supplies a different affine y with the same x. For equal or opposite
  inputs, the modified sum is infinity. The upstream theorem accepts any
  reduced coordinates for unequal points, so `Rind/X86_64/S2nNist.lean`
  derives z = 0 for the modified inputs and transfers it to the originals.
- [Rind/Aarch64/BnMulMont.lean](Rind/Aarch64/BnMulMont.lean) proves
  `bn_mul_mont_generic_correct` from the dispatch through return for
  `2 ≤ k < 2^58` with `k` not divisible by four. The read-only inputs can
  overlap. The output and the `8k + 72` bytes below the aligned stack
  pointer must be disjoint from each other and the inputs. Given the
  inverse word, the routine preserves the callee-saved registers and
  returns 1. If `a·b ≤ 2^(64k)·m`, it writes the Montgomery product.
  Only X0–X5 and SP are public in the branch and address trace proof.
  The `BnMont*` modules share the word arithmetic in `Rind/Word64.lean`,
  the pass recurrence in `Rind/MontPass.lean` and the final subtraction in
  `Rind/MontSub.lean` with x86_64. The wrapper still uses the joined HOL
  Light theorem for all three paths.
- [Rind/Aarch64/BnMul4xMont.lean](Rind/Aarch64/BnMul4xMont.lean) proves
  `bn_mul4x_mont_correct` for the same program when `k < 2^58` is a nonzero
  multiple of four, except a multiple of eight with `x = y`, which squares.
  It covers the dispatch, `__bn_mul4x_mont` and the return, with the same
  result, inverse, alignment and register conditions as the generic theorem
  and the same public inputs. Its frame is the `8k + 160` bytes below the
  stack pointer, disjoint from the output and the inputs. `x + 32` and
  `m + 32` must not wrap, since the code reads the carry of adding 32 to
  those pointers. The `BnMont4x*` modules fold four words of `y` per row.
- [Rind/Aarch64/BnSqr8xMont.lean](Rind/Aarch64/BnSqr8xMont.lean) proves
  `bn_sqr8x_mont_correct` when the input pointers coincide and `k < 2^58`
  is a positive multiple of eight. The triangle of cross-products, doubled
  and added to the diagonal squares, gives the full input square before
  reduction. With a valid inverse and `a² ≤ 2^(64k)·m`, both exits write
  the Montgomery square. The aligned `16k + 128` byte frame must be
  separate from all buffers and the output separate from the modulus.
  The output can overlap the input. The branch and address trace needs
  only the public arguments, alignment, width and memory permissions.
- [BnMontSail.lean](Rind/Aarch64/BnMontSail.lean) lifts all three paths to
  paired Sail runs through RET. Every graph label is checked against
  `BnMulMont.code`. Equal model traces determine the same fetched PCs and
  data addresses. The square also retains its weaker trace precondition.
- [BignumSail.lean](Rind/Aarch64/BignumSail.lean) combines termination
  and taint proofs for the eight inline bignum blocks. Each run needs
  permission for every limb in its aligned, non-wrapping buffers.
  [BignumModinv.lean](Rind/Aarch64/BignumModinv.lean) also requires
  `k < 2^57`, three k-limb scratch buffers and 32 writable bytes below
  a 16-byte-aligned SP, including the stack saves when k is zero.
  The equal Sail traces end just before RET. The first B.NE of `bignum_eq` implements the
  inverted entry test and doubles as the loop latch. Both sets of lifts
  assume related initial states and the emitted words loaded at entry.

- `Rind/X86_64/MontNohwProof.lean` proves `bn_mul_mont_nohw_correct`
  for aws-lc's scalar Montgomery multiplication. It shares the 4x
  multiplier's arithmetic, stack walk and register restoration. Its
  first and inner loops jump into the middle of the body. RindIsa emits
  one copy of the entry block and test after checking that the two
  visits agree. The proof covers both the initial test and every back
  edge, including the two-word case that skips the aligned head.

- `Rind/X86_64/Mul4xProof.lean`: `bn_mul4x_mont_correct`, that
  `low::x86_64::mont::bn_mul4x_mont`, aws-lc's 4x Montgomery multiplication
  without BMI2 and ADX, run from a state its `Pre` holds of (a width `k`
  that is a multiple of four from eight and below `2^32`, `n0` the
  `-m⁻¹ mod 2^64` of `m`, `a` below `m`, writes to `rp` only, `rp` disjoint
  from `m`, every argument outside the `8k + 1104` bytes below the stack
  pointer it owns, and room for that frame above `lo`), writes the Montgomery
  product `a·b·2^(-64k) mod m` to `rp`, below `m`, returns 1, and changes no
  other memory outside that frame and no register SysV makes the callee
  save; that its trace is a function of its pointers, width, and stack
  pointer (`ConstantTime`); and that some state meets `Pre`. The other
  `Mul4x*` files build it. `Mul4xModel` and `Mul4xSub` re-export the shared
  pass and subtraction lemmas. `Mul4xRun` supplies the block tactics that
  `Mulx4x*` and `Sqrx8x*` share. `Mul4xAsm` and `Mul4xHeadAsm` define the
  blocks. `Mul4xHead` proves the prologue and page walk, `Mul4xLoop` and
  `Mul4xOuter` prove the passes, and `Mul4xTailAsm` and `Mul4xFinal` cover
  subtraction and the constant-time copy.
  `Rind/X86_64/RsaMont.lean` proves `mul4x_spec` from `mul4x_spec_generated`.

- `Rind/X86_64/Mulx4xProof.lean`: `bn_mulx4x_mont_correct`, the same of
  `low::x86_64::mont::bn_mulx4x_mont`, aws-lc's 4x Montgomery multiplication
  by `mulx`, `adcx`, and `adox`, which `mul4x` runs given BMI2 and ADX, for a
  width below `2^29`, since the routine scales it to bytes in 32 bits, and a
  frame of `8k + 248` bytes, 128-byte aligned. The other `Mulx4x*` files
  build it: `Mulx4xModel` the words a pass computes, `Mulx4xAsm` the passes'
  blocks, `Mulx4xHead` the prologue, page walk, and frame's slots,
  `Mulx4xLoop` and `Mulx4xPass` the passes, and `Mulx4xTail` and
  `Mulx4xFinal` the subtraction and the constant-time copy, over
  `Rind/MontSub.lean`'s selection.
  `Rind/X86_64/RsaMont.lean` proves `mulx4x_spec` from `mulx4x_spec_generated`.

- `Rind/X86_64/Sqrx8xInternal.lean`: `bn_sqrx8x_mont_correct`, the same of
  the Montgomery square of `low::x86_64::mont::bn_sqrx8x_mont`, rind's copy
  of aws-lc's `bn_sqr8x_mont` that always squares by `bn_sqrx8x_internal`
  (`RindIsa/X86_64/Sqrx8xMont.lean`), which `sqr8x` runs given BMI2 and ADX,
  for a width that is a multiple of eight from eight and below `2^29`, a
  frame of `48k + 184` bytes, and a stack pointer below `2^63`, as every
  user-space stack is, since the squaring's carry chain needs its frame not
  to straddle `2^63`. The routine calls `bn_sqrx8x_internal`
  (`RindIsa/X86_64/Sqrx8x.lean`), rind's structured copy of aws-lc's, which
  `rind-asm` and `admin/prove` check is the function the call's relocation
  names. `bn_sqrx8x_internal_correct` proves its contract, `Sqrx8xSpec`'s
  `InPre` and `InPost`: it leaves `(a² + Q·m)/2^(64k)` for some `Q` below
  `2^(64k)` in the frame's upper `k` words and a carry bit in `rax`, with a
  trace of its width, pointers, and frame alone. The other
  `Sqrx8x*` files build it: `Sqrx8xSetup` the entry and the frame's zeroing,
  `Sqrx8xTri*`, `Sqrx8xRow`, `Sqrx8xPass`, and `Sqrx8xOuter` the triangle of
  cross products, `Sqrx8xShift*` their doubling and the squares' sum,
  `Sqrx8xSquare` those joined, `Sqrx8xRed*` the reduction, and
  `Sqrx8xMontHead`, `Sqrx8xMontTail`, `Sqrx8xMontFinal`, and
  `Sqrx8xMontProof` the routine around the call, its subtraction, and its
  constant-time copy.
  `Rind/X86_64/RsaMont.lean` proves `sqrx8x_spec` from `sqrx8x_spec_generated`.

- `Rind/X86_64/Sqr8xInternal.lean`: `bn_sqr8x_mont_correct`, the same of
  `low::x86_64::mont::bn_sqr8x_mont`, rind's copy of aws-lc's `bn_sqr8x_mont`
  that squares by `bn_sqr8x_internal` (`RindIsa/X86_64/Sqr8xMont.lean`),
  which `sqr8x` runs without BMI2 and ADX, with the same width, frame, and
  stack pointer bounds, and `n` ending below the top of the address space,
  as no Rust slice's end is null, since the reduction compares a pointer into
  `n` with its end. It runs `bn_sqrx8x_mont`'s blocks but its setup and
  post, and calls `bn_sqr8x_internal` (`RindIsa/X86_64/Sqr8x.lean`), rind's
  structured copy of aws-lc's, which `rind-asm` and `admin/prove` check is
  the function the call's relocation names. `bn_sqr8x_internal_correct`
  proves its contract, `Sqr8xSpec`'s `InPre` and `InPost`: as
  `bn_sqrx8x_internal` does, it leaves `(a² + Q·m)/2^(64k)` for some `Q`
  below `2^(64k)` in the frame's upper `k` words and a carry bit in `rax`,
  with a trace of its width, pointers, and frame alone. The other `Sqr8x*` files build it: `Sqr8xAsm` the
  run tactic, `Sqr8xSpec` the phases' contracts, `Sqr8xTri*` the triangle of
  cross products, `Sqr8xShift*` their doubling and the squares' sum,
  `Sqr8xRed*` the reduction, and `Sqr8xMontTail` and `Sqr8xMontProof` the
  routine around the call.
  `Rind/X86_64/RsaMont.lean` proves `sqr8x_spec` from `sqr8x_spec_generated`.

- `Rind/X86_64/PolyHashAdProof.lean`: `poly_hash_ad_internal_correct`, that
  rind's copy of aws-lc's AAD hash `poly_hash_ad_internal`, laid out as
  structured code (`RindIsa/X86_64/PolyHashAd.lean`), which each of rind's
  copies of aws-lc's x86_64 seal and open inlines, run from a state its `Pre` holds of
  (`rcx` pointing to `r8` bytes of AAD, readable if there are any, and `rbp`
  to `r`'s two words, each below `2^60` as clamping leaves them), leaves in
  `(r10, r11, r12)` an accumulator below `5 · 2^128` that is, modulo `p`,
  RFC 8439's with that `r` over the AAD zero-padded to whole blocks
  (`padBlocks`), and
  changes no memory and no register but `rax`, `rdx`, `rcx`, `r8`, `r9`, and
  `r10` to `r15`; that its trace is a function of the AAD's address and
  length and `r`'s address (`ConstantTime`); and that some state meets
  `Pre`. `Rind/Poly1305Limbs.lean` holds what the x86_64 and aarch64 proofs
  of aws-lc's one-pass routines share: `padBlocks`, the three limbs and the
  partial reduction both keep the accumulator below `5 · 2^128` with, and
  memory as bytes.
  `PolyHashAdModel` proves the limbs aws-lc's `poly_mul` computes are that
  reduction of the product (`limbs_reduceT` the reduction alone, which its
  `mulx` multiply shares), and `PolyHashAdAsm` runs the program's blocks,
  the add of a block from any memory operand built on registers other than
  `r10`, which the add changes (`addAt_ok`), among them.
  No axiom restates it yet: the proofs of seal and open that inline it will.

- `Rind/X86_64/GcmInitAvx2.lean`: `gcm_init_vpclmulqdq_avx2_correct`, that
  `low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx2`, BoringSSL's key
  setup for its AVX2 AES-GCM routines, run from a state its `Pre` holds of
  (reads of the key's 16 bytes, writes of the table's 256, the return
  address outside the table), writes H^8 down to H^1 of the key at `rsi`,
  each shifted as Vale's `shift_key_1` does, to the table's first 128 bytes
  and each one's halves XORed, in BoringSSL's order, to the next 64, and
  changes no other memory, the table's last 64 bytes included, and no
  general register; that its trace is a
  function of its two pointers (`ConstantTime`); and that some state meets
  `Pre`. `VaesKey.lean` connects the assembly's outputs to the Rust table.

- `Rind/X86_64/GcmInitAvx512.lean`: `gcm_init_vpclmulqdq_avx512_correct`,
  the same of `low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx512`,
  BoringSSL's key setup for its AVX-512 AES-GCM routines: from the same
  `Pre`, it writes H^16 down to H^1 of the key at `rsi`, each shifted as
  Vale's `shift_key_1` does, to the table's 256 bytes (`VaesKernel::powers`'
  layout, which `Avx512Powers` states), and changes no other memory and no
  general register but `rax` and `r8`; its trace is a function of its two
  pointers.

- `Rind/X86_64/VaesKey.lean`: both assembly initializers produce the
  blocks of the Rust model in `VaesKeyModel.lean`. The constructor
  theorems prove `VaesKernel::low_powers` (the table's H^8 down to H^1, read
  in place) is the PCLMULQDQ `Clmul` view on both tiers, the AVX2 path
  supplies Vale's short-open table, and the AVX-512 path supplies the sixteen
  powers the by-16 path uses.

- `Rind/X86_64/VaesRound.lean`: VG's AES instruction semantics compute
  Vale's middle and final AES rounds, with agreement on all 256 S-box
  inputs checked in Lean. The byte shuffle reverses a lane and packed
  addition increments its low counter word modulo 2^32.

- `Rind/X86_64/AesGcmAvx2Asm.lean`: `enc_update_constant_time` and
  `dec_update_constant_time`, that rind's copies of BoringSSL's AVX2 AES-GCM
  update kernels, `RindIsa/X86_64/AesGcmAvx2.lean`'s `encUpdate` and
  `decUpdate`, which `admin/aes-gcm-x86/generate` writes, take the same
  branches and addresses for any two states that agree on the arguments
  `rdi`, `rsi`, `rdx`, `rcx`, `r8`, and `r9` and the stack pointer, whatever
  the key, counter block, GHASH accumulator, and data: `check` accepts each
  program, which the kernel computes. `AesGcmAvx2Reduce.lean` proves the
  two-block GHASH accumulation and final reduction shared by both tails.
  With the last two powers and no pending terms, the combined blocks
  compute GHASH over both ciphertext blocks from the supplied accumulator.
  `AesGcmAvx2Update.lean` proves the whole update.

- `Rind/X86_64/AesCbcVaesAsm.lean`: `constant_time`, that rind's AES-CBC
  decryption on VAES, `RindIsa/X86_64/AesCbcVaes.lean`'s `prog`, which
  `admin/aes-cbc-vaes` writes to `low::x86_64::aes_cbc::aes_cbc_decrypt_vaes`
  as bytes, takes the same branches and addresses for any two states that
  agree on its six arguments and the stack pointer, whatever the key
  schedule, chaining value, and data: `check` accepts the program.
  `Rind/X86_64/AesCbcVaesCorrect.lean`'s `correct` proves it meets
  `Rind.Spec.Cbc.aesDecryptInvContract`.

- `Rind/X86_64/AesGcmAvx512Asm.lean`: the same of rind's copies of
  BoringSSL's AVX-512 update kernels, `RindIsa/X86_64/AesGcmAvx512.lean`'s
  `encUpdate` and `decUpdate`, which mask their last partial vector's load
  and store: they take the same branches, addresses, and masks. `check`
  follows the opmask registers, which only `kmovq` and `vpcmpq` write, as it
  does the general registers.

- `Rind/Aarch64/CompareAsm.lean` proves both fixed-register comparison
  blocks in `low::aarch64::cpu`. The 16-byte comparison reads only registers,
  preserves flags, and changes only x0 and x1. The byte loop reads the
  shorter prefix of each slice, including when they overlap or are empty.
  Its addresses and branches depend only on the pointers and length, even
  for an arbitrary initial accumulator. Starting from zero, the accumulator
  stays below 256. Both blocks return zero exactly for equal inputs over
  the compared length. `CompareBinding.lean` binds the register pairs.
  `CompareBridge.lean` binds the byte reads to the Rust arguments and the
  low byte to the `u8` result.

- `Rind/Aarch64/BignumEqCt.lean` proves `VG.ConstantTime` for s2n-bignum's
  `bignum_eq` inline block, `RindIsa/AArch64/BignumEq.lean`, through its
  last instruction before RET. The lengths m and n (x0, x2) and the limbs'
  addresses (x1, x3) are public. Any limbs give the same branches and
  addresses for m < n, m > n, m = n and zero lengths. `Taint.lean`'s
  `check` proves it. The functional contract stays upstream's
  `BIGNUM_EQ_CORRECT` in `Generated/S2nBignum.lean`, and the existing byte
  and constant-time checks stay.

- `Rind/Aarch64/BignumCmpLtCt.lean` proves the same for `bignum_cmp_lt`,
  s2n-bignum's `bignum_lt`, `RindIsa/AArch64/BignumCmpLt.lean`: the whole
  inline block, whose first RET is a B to its end. The public inputs are
  bignum_eq's. The limbs reach only x5, x6, the flags after the first limb
  comparison and the result. The contract stays `BIGNUM_LT_CORRECT`.

- `Rind/Aarch64/BignumMuxCt.lean` proves the same for `bignum_mux`'s
  inline block, `RindIsa/AArch64/BignumMux.lean`, including k = 0. The
  length k (x1) and the addresses of z, x and y (x2 to x4) are public; the
  selector p (x0) is not. The contract stays `BIGNUM_MUX_CORRECT`.

- `Rind/Aarch64/BignumModAddCt.lean` and `BignumModSubCt.lean` prove the
  same for `bignum_modadd`'s and `bignum_modsub`'s inline blocks,
  `RindIsa/AArch64/BignumModAdd.lean` and `BignumModSub.lean`, including
  k = 0. The length k (x0) and the addresses of z, x, y and m (x1 to x4)
  are public. The contracts stay `BIGNUM_MODADD_CORRECT` and
  `BIGNUM_MODSUB_CORRECT`. `BignumDemontCt.lean` and
  `BignumMontmulCt.lean` prove the same trace equality for the generic
  Montgomery blocks, including k = 0 and k = 1. Only SP, the length and
  the pointers must agree (x0–x3 for `bignum_demont`, x0–x4 for
  `bignum_montmul`). `BignumModinvCt.lean` proves the same for
  `bignum_modinv`'s block, `RindIsa/AArch64/BignumModinv.lean`, whose
  length, output, input, modulus and scratch pointers (x0–x4) must agree.
  All three blocks are in `Rind.AArch64.provenBlocks` for byte checks and
  cosimulation.

- `Rind/X86_64/CompareAsm.lean` proves the two comparisons in
  `low::x86_64::cpu`. The fixed block compares two pairs of 64-bit words
  without branching or reading memory. The byte loop reads both shorter
  prefixes and exits before the first load when the length is zero. Its
  trace depends only on the addresses and length. Both blocks preserve
  memory and return zero exactly on equality, and the byte loop keeps
  its accumulator below 256 when initialized to zero. The fixed block
  may change RAX, RCX and arithmetic flags. The loop may also change RDI,
  RSI, RDX and R8. `CompareBinding.lean` maps the fixed block's operands to
  registers. `CompareBridge.lean` does the same for the byte loop. The
  layout shares the loop's `cmp`/`je` header to reproduce the emitted bytes.

- `Rind/Aarch64/MixAsm.lean` proves the complete inline P-256 and P-384
  mixed additions execute with an address trace determined by x0–x2 and SP.
  The cores write only the result and six temporary field elements.
  The surrounding blocks restore SP after using 192 or 352 bytes of stack,
  including P-384's saves of x19–x26. `MixCore.lean` checks register, flag
  and memory dependencies through every instruction. With the Jacobian
  input and affine x fixed, the output z is independent of affine y.
  `MixBinding.lean` binds this fact to the arrays in the Rust wrappers.
  `Rind/NistMixAdd.lean` and `Rind/Aarch64/S2nNist.lean` use s2n-bignum's
  unequal-point theorem, which accepts any reduced coordinates. For equal
  or opposite inputs, change the affine y to a different decoded value at
  the same x. The sum is then infinity, so its reduced z is zero, and the
  original operation has the same z. This also covers y equal to zero.

- `Rind/Aarch64/Sha256HwAsm.lean`: `sha256_block_data_order_hw_correct`,
  that `low::aarch64::sha256::sha256_block_data_order_hw`, aws-lc's routine
  for the SHA-256 instructions, run from a state its `Pre` holds of (at least
  one block, a 16-byte-aligned stack pointer, reads of the blocks and `K256`
  and reads and writes of the state and the frame only, a frame that overlaps
  none of the others, and `K256` holding FIPS 180-4's constants), computes s2n-bignum's FIPS 180-4 spec,
  `sha256_hash_blocks`, of the blocks into the state, changing no memory but
  the state and the 16-byte frame below the stack pointer and no register
  AAPCS64 makes the callee save, and returning with `x29`, `x30`, and the
  stack pointer as they were; that its trace of addresses and branches is a
  function of its arguments, the stack pointer, and the table's address
  (VG's `ConstantTime`); and that some state meets its precondition. It
  replaces HOL Light's `SHA256_HW_SUBROUTINE_CORRECT`, whose conclusions it
  keeps under weaker hypotheses: the state may overlap the blocks or the
  table, and the table's address is a symbol, not an `adrp` range.

- `Rind/Aarch64/Sha256ScalarAsm.lean` proves the same block result, ABI
  preservation and leakage bound for `sha256_block_data_order_nohw` on
  nonempty inputs whose byte count fits in 64 bits. The scalar code uses
  144 bytes of stack. It writes the state after each block, so the state
  must be separate from the blocks and table. The proof tracks all sixteen
  schedule words through the registers and four spill slots. It checks
  the zero after the 64 constants that ends the round loop, and supplies a
  concrete entry state.

- `Rind/Aarch64/Vpaes.lean` proves the register-only schedule transform,
  AES-192 smear, low round and full round. It checks the change of basis
  and substitution on all 256 byte values and proves that the helpers have
  empty branch and address traces. `VpaesPreheat.lean` proves the three
  sets of table loads, reading rows of VPAES_CONSTS at the addends in
  the checked relocations. `VpaesCt.lean` proves that both directions'
  one- and two-block cores leak only public information. The address of
  the schedule, its four-byte round count, the stack pointer and the
  address of VPAES_CONSTS may be public. The cores share a loop entry
  and tail, which the encoder checks are identical before emitting the
  jump to the shared code.

- `Rind/Aarch64/VpaesSetKey.lean` proves that both key setup calls return
  zero and store the public round count and every round key in the layout
  the cores read. `VpaesBlock.lean` proves the single-block calls against
  FIPS 197, including in-place decryption. `VpaesModes.lean` proves the
  in-place CTR and CBC calls for zero, odd and even block counts. It
  tracks the wrapping big-endian counter or CBC chain and the stack frame
  across the one- and two-block helpers. The public layout determines the
  trace. The helper calls allow linker veneers to clobber x16, x17 and
  flags. The count lives in x12, which the importer checks no helper uses.

- Aeneas translates the VPAES key constructors, block calls, CTR32 and
  CBC, and the NEON GHASH table and fold. `Aes/AssemblyExternal.lean`
  leaves the eight raw-pointer adapters opaque. `VpaesBinding.lean` quotes
  them and the key and table layouts, and binds each call's arguments to
  its assembly entry state under the `aapcs64_call.vpaes` and
  `aapcs64_call.ghashneon` axioms, whose buffers stay below Rust's object
  bound of 2^63 bytes. `VpaesFfi.lean` proves that the
  constructors pass the correct bit count and accept the return code, and
  the block, CTR, CBC and GHASH results. `GhashDispatch.lean` proves the
  zero-padded tail. The assembly proofs cover Linux objects. Apple's
  release targets enable crypto at compile time and omit the software key
  setup and scalar SHA-256.

- `Rind/Aarch64/Taint.lean`: `constantTime_of_check`, that a program of
  rind's AArch64 model that `check` accepts is constant-time (VG's
  `ConstantTime`) for two states agreeing on the registers it starts from,
  the stack pointer, and the statics it names. `check` tracks which
  general-purpose registers, and whether the flags, agree between two such
  runs, finds each loop's invariant by iterating to a fixed point, treats
  memory and the vector registers as secret, and fails at an address or
  branch condition it cannot show agrees or an instruction it does not know.

- `Rind/Aarch64/GhashNeonInit.lean` proves that `gcm_init_neon` loads
  the two little-endian words of H, high word first as `NeonTable::new`
  passes them, and writes s2n-bignum's `ghashTwist H` to the table.
  The proof limits writes to that 16-byte entry and preserves every
  general register and all but six scratch vector registers.

- `Rind/Aarch64/GhashNeonProduct.lean` proves that eight byte-lane PMULLs
  and the shuffles around them compute one 64-bit carry-less product.
  `GhashNeonReduce.lean` proves the shifts and XORs that reduce the three
  Karatsuba terms compute the same two folds as Vale's `reduceModel`.
  `GhashNeonBlock.lean` uses both results to prove one loop iteration.
  `GhashNeon.lean` proves that, given the twisted key, the static masks,
  and a nonempty sequence of whole blocks, `gcm_ghash_neon` terminates
  and writes SP 800-38D's GHASH from the supplied accumulator in network
  byte order. It changes no other memory. The Rust wrapper handles empty
  input before the call.

- `Rind/Aarch64/GhashNeonCt.lean` proves that two completed calls to
  `gcm_init_neon` take the same branches and access the same addresses
  when the two pointers and stack pointer agree. It proves the same for
  `gcm_ghash_neon` given the three pointers, byte count, stack pointer
  and mask address. `admin/prove lean` matches both programs in
  `RindIsa/AArch64/GhashNeon.lean` to the emitted functions. BINSEC uses
  the update theorem at the call and treats all 16 output bytes as secret.

- `Rind/Aarch64/ChaCha20Poly1305Asm.lean`: `seal_constant_time` and
  `open_constant_time`, that rind's copy of aws-lc's NEON ChaCha20-Poly1305
  seal and open, `RindIsa/AArch64/ChaCha20Poly1305.lean`'s `sealProg` and
  `openProg`, take the same branches and addresses for any two states that
  agree on the arguments `x0`–`x5`, the stack pointer, and the constants'
  address, whatever the key, nonce, message, and AAD: `check` accepts each
  program, which the kernel computes.

- `Rind/Aarch64/ChaCha20Poly1305Seal.lean` and `ChaCha20Poly1305Open.lean`:
  `seal_correct` and `open_correct`, that from a state `Pre` holds of, the
  programs end with RFC 8439's ciphertext or plaintext in place and the tag
  over the AAD and the ciphertext in the data block's first 16 bytes,
  memory elsewhere but the 64 bytes below the stack pointer and AAPCS64's
  callee-saved registers as they were, and that some state meets `Pre`: the
  output is the input, fewer than 2^62 bytes, the AAD fewer than 2^63, the
  data block's counter word zero, the stack pointer 16-byte aligned, and the
  regions the routine reads and writes apart as the wrappers pass them.
  The generated proofs for `seal_aws_lc` and `open_aws_lc` apply `aapcs64_call.chacha20poly1305`
  with the register and memory layouts in `ChaCha20Poly1305Binding.lean`.

- `Rind/Aarch64/ChaCha20Poly1305Named.lean`, `ChaCha20Poly1305Poly.lean`,
  and `ChaCha20Poly1305Ad.lean`: parts of that proof.
  `ChaCha20Poly1305Named` restates `sealProg` and `openProg` in named
  blocks, `sealNamed` and `openNamed`, equal to them by `rfl`: Poly1305's
  multiply-and-reduce, all 31 copies; the inlined AAD hash; and ChaCha20's
  double round over one, two, or three blocks. `ChaCha20Poly1305Poly` runs
  Poly1305's block step on the model and proves it a step of RFC 8439's
  accumulator modulo `p` (`acc_step`), from `Rind/Poly1305Limbs.lean`'s
  `limbs` and `reduce`. `ChaCha20Poly1305Ad` proves the inlined AAD hash,
  `ad_ok`: from the flags of `cmp x4, #16`, `x4` bytes of AAD at `x3`,
  fewer than `2^63` and readable if any, 1 in `x15`, `r` in `(x16, x17)`,
  each word below `2^60`, and an accumulator below `5 · 2^128`
  (`Ctx.Ok`, `BInv`), it leaves the accumulator over the AAD
  zero-padded to whole blocks (`padBlocks`), changes no memory and no
  register but its scratch ones and `v20`, and its trace is a function of
  the AAD's address and length. `Rind/Aarch64/Asm.lean` holds the symbolic
  execution they share.

- `Rind/Aarch64/ChaCha20Poly1305Rounds.lean`, `ChaCha20Poly1305Block.lean`,
  `ChaCha20Poly1305Load.lean`, `ChaCha20Poly1305Stream.lean`,
  `ChaCha20Poly1305Hash.lean`, `ChaCha20Poly1305Mix.lean`,
  `ChaCha20Poly1305Finish.lean`, `ChaCha20Poly1305Tail.lean`,
  `ChaCha20Poly1305Partial.lean`, `ChaCha20Poly1305OpenTail.lean`,
  `ChaCha20Poly1305SealLoop.lean`, `ChaCha20Poly1305OpenBlocks.lean`,
  `ChaCha20Poly1305OpenLoop.lean`, and `ChaCha20Poly1305OpenMain.lean`: the
  rest of it. ChaCha20's double rounds run as lane-wise operations on four
  32-bit lanes and match RFC 8439's `innerBlock`; the blocks around them
  load the state, add it back, and turn vertical lanes into rows of the key
  stream, which `ksOf_encrypt` shows is RFC 8439's encryption; Poly1305's
  block step, interleaved with the rounds in the main loops, hashes the
  buffer from memory; and the tails and `finish` leave the last bytes and
  the tag.

- `Rind/Aarch64/AesGcm8x192Loop.lean`: `encLoop_ok` and `decLoop_ok`, one
  iteration of the main loops of aws-lc's eight-way AES-192-GCM kernels,
  `low::aarch64::aes_gcm::aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192`,
  whose programs `RindIsa/AArch64/AesGcm8x192.lean` transcribes. From a state
  `LoopPre` holds of (the thirteen lane round keys at `x11`, s2n-bignum's `htable8` of the twisted GHASH key at
  `x6`, the reduction constant at `x10`, counter blocks `c` to `c + 4` in
  `v0` to `v4` and `c + 5` in `v30` reversed by words, the counter's step in
  `v31`, the eight blocks at `x0` readable and the eight at `x2` writable),
  an iteration writes to `x2` the eight blocks at `x0` XORed with Vale's
  AES-192 (`evalCipher .AES_192`) of counter blocks `c` to `c + 7`, leaves
  in `v19` SP 800-38D's GHASH, s2n-bignum's `nist_ghash`, of the eight
  blocks it started with in `v8` to `v15` from the state in `v19`, leaves
  the blocks it wrote (encrypting) or read (decrypting) in `v8` to `v15`
  and counter blocks `c + 8` to `c + 13` where it found `c` to `c + 5`,
  steps `x0` and `x2` past the blocks, sets the flags as `cmp x0, x5`, and
  changes no other memory, no other general register, and no vector
  register but `v0` to `v30`. `Rind/Aarch64/AesGcm8x192Ops.lean` proves
  what the loops' instructions compute: AESE and AESMC are Vale's rounds,
  PMULL is the carry-less product, REV64 is SP 800-38D's byte order with its
  halves swapped, REV32 and ADD on 32-bit lanes step the counter, the
  reduction is `reduceModel`'s, and GHASH by the table's powers is the
  one-reduction sum `reduceAll` (`nistGhash_reduceAll`); `aes192Cipher`
  states AES-192 in s2n-bignum's form, and `keystream_eq` restates the
  iterations' keystream as its `aes_ctr_block`. `encLoop_constant_time`
  and `decLoop_constant_time`: each main loop, run any number of times,
  takes the same branches and addresses in any two runs that agree on
  `x0`, `x2`, `x5`, `x6`, `x10`, `x11`, and the stack pointer (`LoopPub`),
  which `check` shows.

- `Rind/Aarch64/AesGcm8x192MainLoop.lean`: `encMainLoop_ok` and
  `decMainLoop_ok`, each main loop run in place from iteration 0 (`LoopInv`)
  until its compare says stop after `m + 1` iterations, within the `N`
  groups of eight blocks `LoopStatic` allows (the keys, table, and constant
  readable and outside the buffer, the buffer writable, `128 N` below
  `2^64`): the buffer's first `m + 1` groups hold their AES-192 CTR outputs
  (`memAfter`), `v19` the GHASH of every group it hashed (`accAfter`),
  and `v8`–`v15` hold the last group's ciphertext for the next GHASH step.
  `LoopInv` holds at iteration `m + 1`. The comparison is unsigned so a
  non-wrapping buffer may span address `2^63`.

- `Rind/Aarch64/AesGcm8x192Frame.lean` proves the save and restore of
  the 80-byte frame. `AesGcm8x192Prologue.lean` proves the initial counter
  streams and the address of the first tail byte for both directions.
  `AesGcm8x192First.lean` and `AesGcm8x192Delayed.lean` prove the first
  eight stores, how many groups the main loop runs and how its delayed
  GHASH consumes ciphertext. `AesGcm8x192Memory.lean` relates those stores
  to the blockwise output. `AesGcm8x192Vector.lean` and
  `AesGcm8x192Slices.lean` split the vector registers into the lanes each
  instruction reads, so `AesGcm8x192PrepretailEnc.lean` and
  `AesGcm8x192PrepretailDec.lean` prove the prepretail, which hashes the
  last full group while it computes the tail's eight streams, and
  `AesGcm8x192Full.lean` composes the first group, the main loop, and the
  prepretail (`full_ok`). `AesGcm8x192Entry.lean` proves the tail's first
  block (`tail_ok`); `AesGcm8x192Tail.lean` states the tail's invariant
  (`TailInv`), which `AesGcm8x192Steps.lean` and `AesGcm8x192Shifts.lean`
  carry through each step of the one-to-eight-block chain and
  `AesGcm8x192Chain.lean` composes (`chain_ok`); `AesGcm8x192Last.lean` and
  `AesGcm8x192TailEnd.lean` prove the final block from the accumulated
  products, including the counter and tag stores, and that its hash is SP
  800-38D's GHASH (`tailEnd_ok`).

- `Rind/Aarch64/AesGcm8x192Asm.lean` checks both complete programs for
  constant time. The public inputs are the pointers and bit count in
  `x0`–`x6` and the stack pointer.

- `Rind/Aarch64/AesGcm8x192Kernel.lean`: `enc_correct` and `dec_correct`.
  From a state `KernelPre` holds of (`0 < n < 2^57` whole blocks in place
  at `x0` and `x2`, `x1` their length in bits, the tag at `x3`, the counter
  block at `x4`, the 13 lane round keys at `x5` and the table of the twisted
  hash key's powers at `x6` readable, the blocks, tag, counter block, and
  the 80 bytes below the 16-byte aligned stack pointer writable, and the
  regions apart as distinct Rust objects and the free stack are),
  `encProg` and `decProg` end in a state `KernelPost` relates it to: each
  block XORed with AES-192 of its counter block, the tag SP 800-38D's GHASH
  of the ciphertext from the tag it held, the counter block advanced by
  `n`, the rest of memory unchanged, and the registers AAPCS64 makes the
  callee keep, with `x29`, as they were. Each also states the program's
  constant time and a state `KernelPre` holds of (`witness_pre`), and
  `Rind/Aarch64/AesGcm192.lean` uses the shared AAPCS64 rule to prove the wrapper contracts.

- `Rind/X86_64/Taint.lean`: `constantTime_of_check`, the same check for
  rind's x86_64 model. It tracks CF apart from ZF, SF, and OF, since `dec`
  and `inc` keep CF, the stack pointer as a register, and the opmask
  registers, whose values a masked access leaks.

- `Rind/X86_64/ChaCha20Poly1305Asm.lean`: `seal_avx2_constant_time`,
  `open_avx2_constant_time`, `seal_sse_constant_time`, and
  `open_sse_constant_time`, that rind's copies of aws-lc's AVX2 and SSE4.1
  ChaCha20-Poly1305 seal and open, `RindIsa/X86_64/ChaCha20Poly1305.lean`'s
  `sealAvx2`, `openAvx2`, `sealSse`, and `openSse`, take the same branches and addresses for any
  two states that agree on the arguments `rdi`, `rsi`, `rdx`, `rcx`, `r8`,
  and `r9`, the stack pointer, and the constants' address, whatever the key,
  nonce, message, and AAD: `check` accepts each program, which the kernel
  computes. `Rind/X86_64/ChaCha20Poly1305Correct.lean` combines those
  traces with the four functional proofs and a concrete entry witness.

- `Rind/X86_64/ChaCha20Poly1305Poly.lean`: the first part of that proof,
  Poly1305's block step. `admin/chacha20poly1305-x86/generate` names its
  parts in the programs wherever each is one run of instructions: the add
  of a block and the bit above it, from memory (`PolyHashAd.addAt o`) or,
  for the last, partial block, from `(r13, r14)` (`PolyHashAd.addTail`),
  then aws-lc's multiply-and-reduce, by `mul` (`PolyHashAd.mul`, as
  `poly_hash_ad_internal` runs it) or by `mulx` (`polyMulx`). The
  multiplies aws-lc spreads among ChaCha20's rounds stay unnamed.
  `Multiplies` is what both multiplies leave, `reduce` of the product, and
  `hash_ok` and `hashTail_ok` run a block hashed from memory and the partial
  one, by either: from an accumulator in `(r10, r11, r12)` below
  `5 · 2^128` that is `a` modulo `p`, and `r` at `rbp`, each word below
  `2^60`, they leave one below `5 · 2^128` again that is RFC 8439's next,
  `(a + m + 2^128) · r` modulo `p` for `m` the block as a number, and change
  no memory. `Rind/Poly1305Limbs.lean`'s `reduce_block` is that step as
  numbers, which the x86_64 and aarch64 proofs share.

- `Rind/X86_64/ChaCha20Poly1305Lanes.lean` and `ChaCha20Poly1305Rounds.lean`:
  the second part, ChaCha20's rounds. `generate` names the halves of a
  double round wherever the programs run them on blocks one at a time, with
  their registers as parameters: `colSse` and `diagSse` on one block's rows
  in four `xmm` registers, and `colAvx2` and `diagAvx2` on two blocks', one
  in each 128-bit lane of four `ymm` registers. It names the halves on four
  register groups (four blocks with SSE4.1, eight with AVX2, an instruction
  to each group in turn) as fixed lists, `col4Sse`, `diag4Sse`, `col4Avx2`,
  and `diag4Avx2`, where they run whole, in the seals' init rounds and the
  first round of the AVX2 seal's main loop; the main
  loops and the AVX2 512-byte tails spread Poly1305's instructions among
  theirs, so there they stay unnamed. `ChaCha20Poly1305Lanes` states the quarter round on
  four rows as VG's `paddd`, `pxor`, `pshufb`, `pslld`, and `psrld` compute
  it (`qrV`), the masks and the shift pairs rotating each 32-bit word
  (`rotV`), and proves that a half then the rows turned by `palignr`
  (`colV`, `diagV`) is RFC 8439's column or diagonal round (`colV_rows`,
  `diagV_rows`). `ChaCha20Poly1305Rounds` runs each half once on VG's model,
  for any five distinct registers (`colSse_eq` to `diagAvx2_eq`), so a block
  of rounds runs by rewriting with them, and proves the short paths' loops,
  ten double rounds on three blocks with SSE4.1 and on four or six with
  AVX2, as seal and open take their first 128, 192, and 320 bytes
  (`upTo128Rounds_loop`, `upTo192Rounds_loop`, `upTo320Rounds_loop`): each
  leaves `innerBlock^[10]` of every block in its rows (`rows_*_iter`) and
  changes no other vector register but the scratch, no general-purpose
  register but `r10`, and no memory (`vec_*_iter`, `frame_iter`). They assume the
  constants' `pshufb` masks readable at their addresses (`Masks`,
  `MasksY`), which the whole program's proof discharges from the static.

- `Rind/X86_64/ChaCha20Poly1305Rounds4.lean`: the halves on four register
  groups. Every register holds a row, so the last group's third row goes to
  the frame at `rbp+80` (SSE4.1) or `rbp+128` (AVX2) while `xmm8` holds a
  mask or a rotation's scratch. `col4Sse_eq` to `diag4Avx2_eq` run each
  once: each group's rows become `colV` or `diagV` of theirs (`quad`), the
  slot holds that third row before it is turned, and nothing else changes
  but, with AVX2, every vector register's bits above 255, which clear; they
  assume the slot aligned, writable, and apart from the masks (`Spill`,
  `SpillY`). A store's state is named (`withMem`) and pushed under the
  register writes, so a run's terms grow linearly with its length, and the
  AVX2 halves run in pieces (the spill, two `stepY` halves of the quarter
  round, and `tailY`'s reload and turns), since the kernel ran out of memory
  checking either in one run. `initRoundsSse_loop` and `initRoundsAvx2_loop`
  are the seals' init rounds, ten double rounds on four and eight blocks,
  which leave `innerBlock^[10]` of every block in its rows (`rows_*_iter`),
  and change no general-purpose register but `r10`, no static, and no memory
  but the slot (`frame_*_iter`).

- `Rind/X86_64/ChaCha20Poly1305Interleave.lean` proves that the scalar
  and vector subsequences of a fused block can run separately. The scalar
  run supplies the general registers and flags, the vector run the vector
  registers and memory. Both use the same frame pointer. Every scalar load
  in the trace must miss the vector spill slot. `ChaCha20Poly1305Schedule`
  checks the subsequences against the generated main rounds and tails.
  `ChaCha20Poly1305TailRounds` runs the vector halves, including the SSE4.1
  open's two different scratch saves and the AVX2 open's extra diagonal.

- `ChaCha20Poly1305MainRounds` and `ChaCha20Poly1305AvxRounds` prove one
  fused double round in each main loop. `ChaCha20Poly1305AvxLoops` and
  `ChaCha20Poly1305SealRounds` run the AVX2 inner loops for ten double
  rounds and prove the accumulator is `padBlocks` of the original ciphertext
  prefix modulo `p`. Open hashes 480 bytes before feed-forward. Seal hashes
  416 in the first batch and 480 thereafter. Its loop header splits a
  column round after 41 instructions. The proof joins the two halves across
  the branch and states the invariant at the end of each complete round.

- `ChaCha20Poly1305SseLoops` proves both nested SSE4.1 loops. The inner
  loop runs through zero on its first visit and once on each later visit.
  The outer loop adds a hash on every visit. Ten double rounds hash the
  first seal batch's 192 bytes or a full 256 bytes in open and later seal
  batches.

- `ChaCha20Poly1305SseTail` and `ChaCha20Poly1305OpenTail` prove the
  256-byte SSE4.1 and 512-byte AVX2 open tails up to feed-forward. Both
  hash every whole ciphertext block before XOR, including the blocks
  left after the ten rounds. `ChaCha20Poly1305AvxTail` proves the shared
  AVX2 hash schedules and `ChaCha20Poly1305SealTail` runs the nested
  seal tail loop over 448 or 480 bytes of previous output.

- `ChaCha20Poly1305WideFeed` connects both loop invariants to the
  ChaCha20 rows after ten double rounds. It identifies the common
  feed-forward instructions on each backend. Given the saved rows, the
  additions produce four consecutive blocks on SSE4.1 and eight on AVX2.
  Each group of four packed additions updates two blocks and leaves the
  other groups unchanged.

- `ChaCha20Poly1305Small` proves the six smaller seal tails' nested
  loops, using the same signed count tests as the 512-byte tail. The
  register-only rounds leave the Poly1305 key and ciphertext intact.
  `ChaCha20Poly1305Indexed` runs open's offset loops, including the two
  optional hashes after the 192-byte rounds. `ChaCha20Poly1305Cursor`
  proves the 256- and 384-byte AVX2 open loops, the restoration of the
  input pointer and length, and the last whole-block hashes.

- `ChaCha20Poly1305TailCount` proves the six open hash counts and the
  pointer swaps from the byte length. `ChaCha20Poly1305TailRows` projects
  each live group onto RFC 8439's rows, including the reversed AVX2 sweep.
  `ChaCha20Poly1305TailFeed` adds the saved rows back, reading only the
  counter slots used by that width. `ChaCha20Poly1305SmallLoops` combines
  these results for seal and open. Given the initial rows, saved slots,
  key, masks, accessible input and seal's pending hash count, the loops
  return the accumulator and consecutive keystream blocks ready for XOR.

- `ChaCha20Poly1305TailInit` and `ChaCha20Poly1305TailSave` prove the
  smaller tails' shared vector setup, from the preceding counter or pair
  to the saved rows for every live block. `ChaCha20Poly1305TailStart`
  carries the key, mask and ciphertext reads through those writes.
  `ChaCha20Poly1305SmallPath` composes setup, hashing, rounds and
  feed-forward. It takes the length range, preceding batch's registers,
  readable data, static and disjoint frame slots from dispatch and stops
  before XOR.

- `ChaCha20Poly1305Buffer` tracks the complete in-place XOR prefix and
  untouched input suffix. `ChaCha20Poly1305StreamRows` ties the last
  register group to the RFC 8439 stream, including the AVX2 permutation.
  `ChaCha20Poly1305OpenXor` and `ChaCha20Poly1305OpenLast` run both
  vector loops and AVX2's optional 16-byte store. Given that group,
  the completed prefix, frame and accumulator, `OpenXor.from_rows`
  proves the whole output, tag and restored registers through return.
  `ChaCha20Poly1305BufferFinish` joins the partial block to the completed
  prefix for both directions.

- `ChaCha20Poly1305Batch`, `ChaCha20Poly1305BatchSse`,
  `ChaCha20Poly1305BatchAvx` and `ChaCha20Poly1305BatchGroups`
  prove the earlier full-group stores and preservation of later groups.
  `ChaCha20Poly1305Scratch` carries the original input and caller's
  frame across the counter stores. `ChaCha20Poly1305OpenPath`,
  `ChaCha20Poly1305OpenGroups` and `ChaCha20Poly1305OpenBranch` join
  these proofs to the generated branches. `OpenTail.dispatch` in
  `ChaCha20Poly1305OpenBranches` runs the smaller open tails' unsigned
  comparisons through return, given the preceding batch's counter,
  cursor, authenticated prefix, key and frame, with at most 192 bytes
  left on SSE4.1 or 384 on AVX2.

- `ChaCha20Poly1305SealHash`, `ChaCha20Poly1305SealStore` and
  `ChaCha20Poly1305SealStep` prove one in-place store followed by
  authentication of the newly written ciphertext. `ChaCha20Poly1305Slide`,
  `ChaCha20Poly1305SealXor` and `ChaCha20Poly1305SealLast` run the
  register shifts, vector loop and optional 16-byte AVX2 store.
  `ChaCha20Poly1305Pending` proves that the hash loop closes the gap
  between RDI and RSI. `ChaCha20Poly1305SealGroups` and
  `ChaCha20Poly1305SealPath` join both loops to the stores.
  `Seal.dispatch` in `ChaCha20Poly1305SealBranches` proves the smaller
  seal branches through return given the preceding batch's pending
  ciphertext, registers, key, frame and masks, with the same length
  limits as open.

- `ChaCha20Poly1305TailLayout`, `ChaCha20Poly1305Table` and
  `ChaCha20Poly1305Previous` derive the counter slots, vector loads and
  mask addresses from the caller's regions, the generated static and
  the previous batch's saved rows. `ChaCha20Poly1305TailEntry` uses
  these to supply the smaller tails' setup. `ChaCha20Poly1305Handoff`
  proves seal's pending counts from the pointer updates and the two
  extra AVX2 hashes. `ChaCha20Poly1305OpenExit` runs open's post-batch
  zero test and width comparison through return for the same limits.

- `ChaCha20Poly1305WideOpen` and `ChaCha20Poly1305WideSeal` prove
  the largest tails. `OpenOuter`, `OpenFirst`, `SealFirst`, `SealAvxFirst`
  and `ShortOpen` connect the post-AAD state to the outer loops and tails.
  `Entry.sse` and `Entry.avx` start with the input pointers and lengths.
  They derive the one-time key, run the inlined AAD hash, and prove the
  output and tag through return for every branch, including the short
  paths at 128, 192 and 320 bytes.

- `ChaCha20Poly1305Claim`, `ChaCha20Poly1305Prologue` and
  `ChaCha20Poly1305Abi` establish that starting state. Six pushes and
  the 320-byte reservation leave enough space for every aligned slot.
  The proof reads the key, zero counter and nonce from the caller's
  memory. `ChaCha20Poly1305Correct` proves the in-place RFC 8439 result,
  tag, callee saves and preservation of memory outside the frame and
  output. The public trace stops before the final return stack read.

- `ChaCha20Poly1305Finish` proves the common suffix of all four programs.
  Given the next keystream row, the accumulator for AAD and whole ciphertext
  blocks, the frame contents and memory bounds, `Finish.correct` proves
  the last 0–15 output bytes, the RFC 8439 tag in `rdx ++ rax`, and the
  return to the caller. `ChaCha20Poly1305Partial` runs the byte loops and
  `ChaCha20Poly1305Epilogue` proves the register restores and stack release.

- `Rind/X86_64/ChaCha20Ssse3.lean` proves equal branch and address traces
  for the Linux four-way SSSE3 ChaCha20 routine, including the byte loop
  and REP RET's stack read. The public inputs are the five argument
  registers, stack pointer, and two table addresses. The model uses VG
  loops inside a graph because the first group skips the reload and all
  partial-block paths share a byte loop. `RindIsa/Proven.lean` registers
  the graph for the release-object check and instruction cosimulation.
  The object check covers the 2,516 bytes of code, five relocations, and
  the alignment and used bytes of ZERO and ROT16.

  `ChaCha20Ssse3Core.lean` proves the common path from four initial
  states through the ten double rounds, feed-forward, transpose, and
  length comparison. `ChaCha20Ssse3Bytes.lean` applies
  `ChaCha20Ssse3Tail.lean` to an in-place fragment of 1 to 63 bytes with
  index zero and a disjoint stack block. `ChaCha20Ssse3Proof.lean`
  composes the initial broadcasts, counter reloads, complete-block
  stores and tail setup by induction over the four-block groups. It
  proves the exact RFC 8439 XOR and System V frame through stack
  restoration and supplies an entry witness. `ChaCha20Ssse3Binding.lean`
  binds that theorem and trace to the in-place Rust call. The System V
  rule fixes the graph execution relation and its start label. The
  caller proves the slice fits a Rust object.

### The AVX-IFMA re-encoding

On CPUs with AVX-IFMA and no AVX-512, rind runs VG's AVX-512 IFMA X25519
exchange and Ed25519 verification as `admin/avx-ifma` re-encodes them with
VEX, in `low::x86_64::avx_ifma`. `verified-garbage/AvxIfma/` proves the
exchange meets VG's `exchangeContract`, its functional and constant-time
parts, from VG's theorem of its own code:

- `Progs.lean` writes the code rind runs as `Prog`s of VG's model: the
  ladder's loop with its body re-encoded by the converter's plan
  (`Plan.lean`, which `admin/avx-ifma` writes), in a 96-byte frame that
  saves the registers the three accumulators VEX cannot name displace, and
  that nothing zeroes once it is freed.
  Ed25519 verification needs no renaming, so its `Prog` is VG's.
- `Check.lean` is a checker over VG's code and the re-encoding, run by the
  kernel's `decide` (`Exchange.lean`'s `chkAll_ok`), whose abstract state
  says where each of VG's vector registers lives in the re-encoding, and
  which bytes of the freed frame still hold the re-encoding's saves; `Sim.lean`
  proves that code it accepts simulates VG's, step for step, with a trace
  determined by VG's (`TR.det`). After the loop no instruction reads those
  bytes: VG's model faults on any access outside the regions it tracks, which
  the checker keeps clear of them, the inversion's call writes its return
  address over the frame's top 8 bytes, and every later frame, such as the
  closing scrub's, lies above the rest. So the two runs end alike but for
  the vector registers and those bytes, which the contract does not read.
- `Exchange.lean`'s `exchange_verified` composes them: from VG's `Verified`
  of its exchange with 24 bytes of stack, the re-encoded exchange meets the
  same contract with 120. `Axioms.lean` pins it to Lean's standard axioms.

`admin/prove vg` builds it, and `admin/vg-bytes --vex-progs` checks each
function of `low::x86_64::avx_ifma` is the text `vg-print x86_64-vex`
prints of those `Prog`s, byte for byte, with `vpmadd52luq` and
`vpmadd52huq` encoded with VEX, whose model the cosimulation checks on the
CPU. `Rind/X86_64/AvxIfmaCurve25519.lean` restates the theorem, and VG's of
its verification, for the wrappers in `low::x86_64::curve25519_avx_ifma`.

## curve25519-dalek's proofs

[Beneficial AI Foundation](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork)
(BAIF) proves curve25519-dalek's serial backends in Lean, through Charon and
Aeneas. rind vendors and checks the proofs of the operations X25519 and
Ed25519 call on armv7 and the portable backend. `admin/import-dalek`
follows the imports of the
individual proof modules and copies the translation, specs, lemmas and
license into [curve25519-dalek/](curve25519-dalek/RIND.md). Its hash-pinned edits
isolate external models that also occur in `Rind/Core.lean`, prove
`RustAx.alloc` from Aeneas's slice iterator and prove a Montgomery
coordinate equality over any field to keep kernel replay from unfolding
division in `ZMod p`. They leave the generated
`Curve25519Dalek/Types.lean` and `Funs.lean` unchanged. `admin/regenerate`
and `admin/prove dalek` check the entire import.

Lake builds these modules with rind's Lean and Aeneas libraries and its
[elliptic-curve fork](elliptic-curve/RIND.md). The full `admin/prove lean`
replays them through Lean's kernel and audits their compiled axioms.
`Rind/Armv7/Dalek.lean` pins the proved
iterator contract and the remaining assumptions `RustAx.subtle` and
`RustAx.zeroize` from the [ledger](#tcb--axiom-ledger).
The Ed25519 and X25519 public-key proofs use only `RustAx.subtle` of
those two. X25519 agreement also uses `RustAx.zeroize` for the ladder.
Portable X-Wing key generation uses only `RustAx.subtle`, while
encapsulation and decapsulation use both contracts.
These are functional contracts. They give no guarantee about timing or
physical memory erasure.

`Rind/Armv7/Curve25519/TypesExternal.lean` uses BAIF's `32bit-tables` Edwards point,
with its own `toPoint`, curve equation and limb bounds.
`FunsExternal.lean` calls the vendored functions, copying the bytes and
choice flag between the two translations of `Scalar` and `CtOption`.
`Dalek.lean` derives the step rules for Montgomery multiplication,
Edwards decompression, compression, negation, base and double-scalar
multiplication, scalar reduction from 32 and 64 bytes, canonical decoding,
multiplication and addition from their checked theorems.
`Rind/DalekEdwards.lean` proves, with no axiom, that BAIF's group of Edwards
points is `Rind/Ed25519Group.lean`'s, and that its encoding and lenient
decoding are `Rind/Ed25519.lean`'s on the encodings rind passes it.

BAIF's theorems are about its translation of the fork's source, and rind
builds the crates.io release, so `admin/prove dalek`, which `admin/prove
lean` runs, checks that the two are the same code. It translates the release
with rind's Charon and Aeneas, checking that the translator's revision
matches Lake's Aeneas library. BAIF used an older translator for its fork.
Both translations use BAIF's patches, Charon options, four configurations
and the features rind's manifest asks of dalek. `admin/dalek-closure`
checks every definition these functions reach on armv7 (32-bit with
precomputed tables) and portable X25519 and Ed25519 (32- and 64-bit with precomputed
tables) against the vendored translation Lake compiles. For the 64-bit
field, the release computes the limbs of 16p with a const function. Before
translation, the driver writes the limbs out as BAIF does and adds a Rust
const assertion checking each limb against the original initializer.
There are no exceptions to the text comparison. A patch
that does not apply to the release is reported and skipped, so a
definition it would have changed fails that comparison if the roots reach it.
One patch writes the code of the ladder's `mul_bits_be` and `bits_le` into
their caller, so the comparison reads BAIF's copy: `admin/prove`'s
`dalek_copied` names them, and their source must be the fork's. The
filename and SHA-256 of every translation patch are pinned alongside
`dalek_copied`. A patch change requires reviewing what the roots reach
before updating those pins.

## What is proven

The x86_64 and aarch64 curve proofs use their own NIST or Curve25519
translation. The `*Agreement` and `*AgreementKeyLoad` modules apply them
through `Dispatch` and the shared Curves translation.

X25519 on x86_64 and aarch64, from the agreement API's `PrivateKey` to
s2n-bignum's routines, on x86_64 CPUs with AVX-512 IFMA to
pyca/verified-garbage's, and agreement on those with AVX-IFMA alone to rind's
re-encoding of VG's ladder, in `Rind/X86_64/X25519Agreement.lean`, which `admin/prove`
also writes for aarch64, armv7 and portable. On portable,
`Rind/Portable/Curve25519.lean` proves both multiplications through dalek
without a CPU check. The portable agreement model leaves the NIST curves
and X448 opaque. Both pointer widths run the same four-word glue and zero check.

- `x25519_generate`: the key's scalar is the 32 drawn bytes, read
  little-endian, it holds its public key, and a failed draw is refused;
- `x25519_from_scalar`: a loaded key's scalar is the 32 given bytes, read
  little-endian, it holds its public key, and any other length is refused;
- `x25519_public_key`: the public key a key holds is the 32 little-endian
  bytes of `cpuX25519Base o scalar`;
- `x25519_agree`: a peer key that is not 32 bytes is refused, so is an
  all-zero result, and otherwise the secret is the 32 little-endian bytes of
  `cpuX25519 o (scalar, u)`, for the peer's bytes `u` read little-endian;
- `x25519_shared_secret`: the secret's bytes are those.

`cpuX25519 o` is `rind.spec.rfcx25519` for every dispatch path covered by
the proofs. The x86_64 IFMA theorems `vg_x25519_base_spec` and
`vg_x25519_exchange_spec` state VG's byte-oriented spec, which
`vgX25519_eq_rfcx25519` proves equal to the numeric one. The s2n-bignum
axioms use the [HOL Light definition equivalence](#trust-base).
`cpuX25519Base o` fixes the peer coordinate to 9.
On x86_64 the agreement theorems take `CurveIfmaLadder o`, which for
`o = none` also takes the AVX-IFMA check's result: a CPU with AVX-IFMA alone
runs VG's ladder re-encoded by `admin/avx-ifma`, and its theorems rest on
`avx_ifma_x25519_spec`, which `Rind/X86_64/AvxIfmaCurve25519.lean` restates
from rind's proof that the re-encoding meets VG's contract
([below](#the-avx-ifma-re-encoding)). Key generation and loading take
`CurveIfma o`, since both base-point routines have proofs. On aarch64
`CurveIfmaLadder o` is `CurveIfma o` alone.

On armv7, `admin/prove` writes the same five theorems from
`Rind/X86_64/X25519Agreement.lean` over `Rind/Armv7/Curve25519.lean`'s dispatch and
`NeonCheck o`. The shared secret runs on BoringSSL's NEON ladder when the
CPU has NEON and on curve25519-dalek's serial 32-bit backend otherwise.
The public key runs on dalek on every CPU. `dalekX25519_eq_rfcx25519`
relates the spec of `dalek_mul_base_clamped_spec` and
`dalek_mul_clamped_spec` to the common result.
`ladder_neon_spec` uses the HOL Light definition equivalence.

On x86_64 and aarch64, `Rind/X86_64/X448.lean` and its generated copy
prove X448 against `rind.spec.rfcx448`. The Armv7 and portable dispatch
models leave X448 opaque.

- `x448_generate` and `x448_from_scalar` retain the original 56 bytes
  little-endian. They reject a failed draw and a wrong length respectively.
  `x448_public_key` gives the 56-byte encoding for base point 5.
- `Curve448Base.lean` tracks the homogeneous pair (y² : x²) for adjacent
  multiples of the Edwards base point through the RFC ladder. Only the
  projective scale must be nonzero. This includes 4L, where x = 0.
  On both targets Aeneas translates the clamping, reduction, division by
  four, portable comb and encoding. `x448_base_mul_spec` gives the
  untwisted point and `public_key_spec` cancels its scale in (Y/X)².
  Only the x86_64 extraction includes the IFMA conversion helpers.
- `x448_agree` checks the peer length, decodes all 448 bits and rejects
  an all-zero output through the target's `ct_equal_spec`. Otherwise
  `x448_shared_secret` exposes the 56 little-endian result bytes.
- The translated ladder clamps a copy of the scalar. Its invariant relates
  the remaining bits and swap flag to the RFC ladder, including inversion
  at zero. `Curve448Field.lean` proves the shared 8×56-bit Karatsuba products
  and the loose bound for `AA + 39081 E`. The last carry folds into limbs
  0 and 4 because 2^448 is congruent to 1 + 2^224 modulo p448.
  `Curve448Fiat.lean` supplies the quote-checked fiat-crypto contracts.
  Ed448 field equality uses the generated fixed-block and byte comparison
  contracts. Equal encoding lengths make the compared prefix the whole
  encoding, and only a zero result means equality.

On x86_64 and aarch64, `Curve448Points.lean` proves Ed448 seed expansion
and public key derivation, signing, public key decoding and verification.
The aarch64 translation calls the portable point routines directly.
Only x86_64 needs `IfmaDispatchValid` for base multiplication and
verification. Both targets pin the mid-level proofs separately from the
[public entry points](#panic-freedom).

On armv7, `Rind/Armv7/Nist/` proves the P-256 operations on eight
32-bit limbs. `Pack` and `Coordinates` connect them to the 64-bit words of
the shared point representation. `Wide` and `Square` prove the exact
512-bit intermediates. `Prime` bounds the signed columns throughout the
sparse reduction, and `Scalar` proves cancellation a word at a time for
the order. Both use `Montgomery` for the last conditional subtraction.
`Invert` and `ScalarInvert` check the two exponentiation chains, including
every index into the scalar power table. `Jacobian` and `Group` prove
the coordinate formulas against `nist.add`, including the zero Z that
mixed addition returns on equal or opposite finite inputs. `Multiply`
checks the signed Booth windows and variable-base multiplication.
`Row`, `Comb`, `Generator` and `Base` prove the constant-time scan of each
of the 43 generator rows, the signed radix-64 expansion, and fixed-base
multiplication through `p256_scalarmulbase`.
`Rind/Armv7/P256Multiply.lean` uses the variable-base proof and the shared affine
conversion to prove the multiplication called by `p256_agree`.
`P256Scalar` connects the four-word scalar operations to the 32-bit
order proofs. `Mux` covers the mask and the word selection used to
decompress SEC 1 points. The shared key-loading and ECDSA proofs run
over those contracts, the ARMv7 SHA-256 proof and the DER decoders.
`Nist/Axioms` pins the dependencies of the public API theorems below.
The arithmetic relies on the quoted fiat-crypto synthesis lemmas for
32-bit limbs. The Rust printer and the importer's edits are trusted.

On armv7, `Rind/Armv7/Nist/P384/` checks the P-384 operations on twelve
32-bit limbs. `admin/prove` replays the common product, square, scalar
reduction and Jacobian proofs over P-384's translation. `Prime` proves
the sparse reduction for 2³⁸⁴ − 2¹²⁸ − 2⁹⁶ + 2³² − 1. `Invert` checks the
field addition chain. `ScalarInvert` checks all 96 digits of n − 2 against
the Rust exponent, including the use of the Montgomery encoding of one for
zero digits. The order dispatch proves its inputs reduced before calling
fiat-crypto. `Row` proves the scan of both 16-entry tables, with 12 words
per affine point and 18 per Jacobian point. `Precomp` verifies the chain
that builds P through 16P and its packing into the scan table. `Multiply`
proves all 77 Booth windows of variable-base multiplication for a scalar
below n. At a nonzero digit the shifted prefix cannot equal that digit
modulo n, so the incomplete addition formula never has to double.
`P384Keygen` checks the 3,840-word generator table and the comb. The
agreement and signature proofs include PKCS#8 and SEC 1 key loading,
fixed-length and DER signatures, and verification with uncompressed,
compressed and hybrid SEC 1 keys. `P384Decompress` checks the square root
and parity choice. `EcdsaPublicKey` composes it with both verification
algorithms, including the four cached slices of a reused public key.
`Nist/P384/Axioms` pins these dependencies.
`Rind/Armv7/Sha512.lean` proves SHA-384 through the `Hash` trait under
`RunsSha512`, over the same block and context proofs as Ed25519.

On armv7, `Rind/Armv7/Nist/P521/` proves the P-521 backend. Its field
uses 19 Solinas limbs of 27 or 28 bits. `Fiat` quotes the tight and loose
bounds at every position. `Cut` extracts each digit from one or two words,
and `Normalize` proves that subtracting p and conditionally adding it back
produces the canonical nine-word encoding. `Invert` checks the field
addition chain. Scalars use 18 full 32-bit limbs. `Fold` reduces a
576-bit input modulo n in two passes. `Montgomery` checks each product
row and the cancellation of its low word. `ScalarInvert` checks the
four-bit windows of n − 2, including skipped leading zeros.

`Multiply` proves variable-base multiplication, including reflection above
n/2 and the signed Booth windows. The generator comb scans the same
18-word row width as P-384's Jacobian table. `PublicSum` handles infinity,
equal points and inverses in the accumulator shared by the width-5 NAF
walk and the four cached slices. `P521Walk` connects these proofs to
verification. The agreement and SHA-512 ECDSA theorems below also hold
on armv7, including PKCS#8 and SEC 1 key loading, all three SEC 1 point
forms for verification and both signature encodings. The SHA-512 proof
requires each borrowed message slice to fit in 32 bits.
`Nist/P521/Axioms` records the assumptions for each API theorem.

P-256 ECDH on x86_64 and aarch64, from the same `PrivateKey` to s2n-bignum's
routines, in `Rind/X86_64/P256Agreement.lean` and `Rind/X86_64/P256AgreementKeyLoad.lean`, which
`admin/prove` also writes for aarch64. Key generation multiplies the
generator as each target's `Rind/<Arch>/P256Base.lean` states it: aarch64 by
s2n-bignum's `p256_scalarmulbase`, and x86_64 by rind's Booth driver, which
selects each table row's point by rind's Rust select and adds it by aws-lc's
mixed addition, `ecp_nistz256_point_add_affine` or its BMI2 and ADX form,
which `Rind/X86_64/AffineProof.lean` proves. The API proofs cover

- `p256_generate`: the key's scalar is the first of up to 64 draws whose
  bytes, read big-endian, are in [1, n), it holds its public key, and the key
  is refused if a draw fails before one is, or none is;
- `p256_from_scalar`: a loaded key's scalar is the 32 given bytes, read
  big-endian, refused unless they are 32 bytes and in [1, n), and it holds
  its public key;
- `p256_from_pkcs8`, `p256_from_sec1`: a key loaded from PKCS#8 or SEC 1 is
  refused unless `Rind/Der/Keys.lean`'s `decodeSec1Pkcs8` or `decodeSec1`
  decodes it, below, and then unless the private key it holds, read
  big-endian at any length, is in [1, n) and the public key it may hold is
  the scalar's, X9.62 uncompressed, compressed, or hybrid (`ecLoadDer`, in
  `Rind/X86_64/KeyLoad.lean`); otherwise the key's scalar is that private
  key, and it holds its public key;
- `p256_public_key`: the public key a key holds is the X9.62 uncompressed
  encoding of the scalar times G;
- `p256_agree`: a peer key is refused unless it is a 65-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 32 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p256_shared_secret`: the secret's bytes are those.

On those two targets every P-256 API theorem, ECDSA's below included, covers pyca/verified-garbage's
P-256 too, which rind takes on x86_64 with BMI2, ADX, AVX, and AVX2 and on
every aarch64 CPU. Verification switches to rind's four-slice path once
the key's table is ready. Each theorem assumes `RunsP256`, that VG's checks return, which
read no input (on aarch64 also that VG's routines compute rind's spec, which
`Rind/Aarch64/VgCurveAudit.lean` proves), and proves both what rind's own code and what VG's routine
computes, the latter from `Rind/<Arch>/VgP256.lean`'s theorems, which use
VG's theorems, and `Rind/VgP256.lean`, which proves VG's spec of P-256 is
the one stated here. `p256_agree` takes a scalar below n, as every key
`p256_generate`, `p256_from_scalar`, `p256_from_pkcs8`, and `p256_from_sec1`
make has, since VG's ECDH refuses any other.

`p256Pow` is HOL Light's `group_pow p256_group`, defined as HOL Light does
once for the NIST curves in `Rind/Spec.lean`, and `Rind/NistGroup.lean`
proves it is multiplication in Mathlib's group of points on such a curve. `Rind/P256Multiples.lean` proves G's order n: the kernel
computes (n - 1)·G by doubling and adding, checking each step's coordinates
against the group law, and finds -G, and `Rind/N256Prime.lean` proves n
prime. So a scalar in [1, n) times G is a finite point. `p256_order` gives
every finite point order n too, by `Rind/NistOrder.lean`'s count of the
curve's points, but `p256_agree` does not yet use it to rule out its fault
case for the peer's point.

P-256 ECDSA with SHA-256 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to s2n-bignum's
routines, in `Rind/X86_64/P256Signature.lean` over
`Rind/X86_64/P256Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over each target's generator multiplication, as for ECDH, and its check of a
key pair's public key, `Rind/<Arch>/P256KeyCheck.lean`: aarch64 compares it
with the key's own encoding, and x86_64 compares an uncompressed one's point
with the generator multiplication's Jacobian result, without encoding it:

- `p256_ecdsa_generate`: the key pair's scalar is in [1, n), it holds the
  public key below, and generation is refused only if the system source's
  draws fail;
- `p256_ecdsa_from_scalar_and_public_key`: a scalar that is not 32 bytes
  is refused, so is one outside [1, n), and so is a public key that is neither
  X9.62 encoding, uncompressed, compressed, or hybrid, of the scalar times G, and
  otherwise the key pair's scalar is the scalar, and it holds the public key
  below;
- `p256_ecdsa_from_pkcs8`, `p256_ecdsa_from_sec1`: a key pair loaded from
  PKCS#8 or SEC 1 is refused as `p256_from_pkcs8`'s key is, and otherwise
  its scalar is the private key the DER holds, and it holds the public key
  below;
- `p256_ecdsa_sign`: a signature signing returns is 64 bytes, the big-endian
  r and s of the ECDSA signature of the message's SHA-256 under the scalar,
  for some nonce in [1, n), neither zero, and signing is refused only if the
  nonce's random input cannot be drawn;
- `p256_ecdsa_key_pair_public_key`: the public key's bytes are the X9.62
  uncompressed encoding of the scalar times G;
- `p256_ecdsa_public_key_new` (in `Rind/X86_64/EcdsaPublicKey.lean`): a
  public key is refused unless it is a 65-byte uncompressed point whose
  coordinates are below p and on the curve, a compressed point SEC 1's
  decompression takes (`P256Decompress.decompress`), or a hybrid point whose prefix
  agrees with its y's parity and whose uncompressed form is such a point
  (`P256.sec1Outcome`), and otherwise its `verify` accepts exactly the
  signatures ECDSA verifies with that point: 64 bytes, r and s in [1, n), and the x-coordinate of
  e/s·G + r/s·Q, a finite point, equal to r mod n;
- `p256_ecdsa_key_pair_verify`: a key pair's public key verifies the same
  way, with its point the scalar times G;
- `p256_ecdsa_public_key_new_asn1` (in `Rind/X86_64/EcdsaPublicKey.lean`): a
  public key for `P256_SHA256_ASN1` is refused the same way, and otherwise
  its `verify` accepts exactly DER's `Ecdsa-Sig-Value` of an r and s ECDSA verifies with that point, each
  INTEGER in its fewest bytes (`derSig`).

The ECDSA signing dispatch is modeled for all 18 exported `sign::*` descriptors in `Rind/X86_64/EcdsaDispatch.lean`. `Rind/X86_64/KeyLoad.lean` and the curve signature modules factor the PKCS#8, SEC 1, and scalar-plus-public-key loaders once per curve. `Rind/X86_64/EcdsaPanicFree.lean` instantiates those facts for every ASN.1 and fixed-width descriptor. `admin/prove` mirrors these modules to aarch64 and armv7 and quote-checks the complete signing matrix.

DER signatures' decoding, `high::ecdsa::der_to_fixed` and the `high::asn1`
parser below it, is the same Rust on every target, generic over no curve, so
`admin/prove` translates it once, into `Rind/Der/{Types,Funs}.lean`, which
each target's `TypesExternal.lean` imports and `FunsExternal.lean` links as
its own `der_to_fixed`. `Rind/Der/EcdsaSig.lean` proves `der_to_fixed_correct`:
with `fixed` two halves of L ≤ 16000 bytes, it accepts exactly `derSig r s`
for r and s below 256^L, a SEQUENCE of two INTEGERs, each length definite and
in its fewest bytes, each INTEGER nonnegative and in its fewest bytes, with
nothing after, and writes r and s big-endian into the halves; any other input
it refuses. A total-correctness statement, it also shows the decoding never
panics; the translation has no loop or recursion, so its work is a fixed
number of slice operations, none longer than the input. `der_verifies_iff` turns that into the verdict
above for any check, such as ECDSA's, that holds only of r and s that fit L
bytes. The decoding translation leaves the ASN.1 encoding methods and
`Debug` opaque. The x86_64 RSA translation includes the encoder for the
public key cached by OAEP. `Rind/Der/FunsExternal.lean`
takes `low::ct::into_public` at `bool`, the identity, since Aeneas writes the
`==` passed to it as a `Prop`.

DER key containers' decoding is translated there too: `sec1::decode` and
`decode_pkcs8`, which load EC keys from SEC 1 and PKCS#8,
`rsa::pkcs1_components` and `spki_components`, which read an RSA public key
from PKCS#1 and `SubjectPublicKeyInfo`, each target's `FunsExternal.lean`
linking them, with the curve OIDs `Rind/Der/Oid.lean` evaluates, and
`rsa::private_components` and `pkcs8_private_components`, which read an RSA
private key's integers from PKCS#1 and PKCS#8 for `SigningKey::from_pkcs1_der`
and `from_pkcs8_der`, both of which x86_64's translation reaches, its
`FunsExternal.lean` linking them. All three ML-DSA targets also link
`ml_dsa::decode_pkcs8` and `decode_spki` for RFC 9881 private and public keys.
`Rind/Der/Keys.lean` states each as a pure reader over the input
(`decodeSec1`, `decodeSec1Pkcs8`, `pkcs1Components`, `spkiComponents`,
`privateComponents`, `pkcs8PrivateComponents`, `decodeMlDsa`, `decodeSpki`) with a total-correctness spec
(`sec1_decode_spec`, `sec1_decode_pkcs8_spec`, `pkcs1_components_spec`,
`spki_components_spec`, `private_components_spec`,
`pkcs8_private_components_spec`, `ml_dsa_decode_pkcs8_spec`, `ml_dsa_decode_spki_spec`), so no input panics or
diverges, and its work is a fixed number of steps over the input, the only
loops `ObjectId::is_one_of`'s over the algorithms its caller names and
`Integer::into_usize`'s over at most a usize's bytes. It then states DER of
each container as an encoder and proves that whatever the readers accept is
that encoding of the container they parse, whose fields hold what they return
(`decodeSec1_der`, `decodeSec1Pkcs8_der`, `pkcs1Components_der`,
`readSpki_der`, `decodeSpki_der`, `privateComponents_der`, `pkcs8PrivateComponents_der`, `decodeMlDsa_der`):
minimal lengths and INTEGERs, no trailing octets at any
level, a BIT STRING with no unused bits, an empty NULL, and the algorithm,
its parameters, and the curve compared whole. A PKCS#8 document's
`attributes`, which rind skips as aws-lc does, are opaque octets under their
checked tag and length. One EC key still has several such containers, since
SEC 1's curve and public key are optional and PKCS#8 adds `attributes`.

`ecdsaP256Sign` and `ecdsaP256Verifies` in `Rind/Spec.lean` are FIPS 186-5's,
over `p256Pow` and `p256Add`. `Rind/P256Multiples.lean` proves, from
`Rind/NistGroup.lean`'s group, the group laws used to prove that both the
windowed twin multiplication and the four-slice sum compute e/s·G + r/s·Q,
and `Rind/N256Prime.lean` that n is prime, so
every nonzero scalar has an inverse. The sum also needs Q's order n. A key
pair's Q is its scalar times G, whose order follows from G's. A parsed public
key's is any point on the curve, whose order n is `p256_order`, HOL Light's
`P256_GROUP_ELEMENT_ORDER`: Mathlib has no Hasse bound to count the curve's
points, so `Rind/NistOrder.lean` counts them elementarily. Each x gives at
most two points, so the group has at most 2p + 1 < 3n; n divides its order,
as G has order n; and an order of 2n would give a point of order 2 by Cauchy,
whose x would be a root of x³ - 3x + b mod p, which the kernel checks has
none. So the order is n, a prime. The message's
SHA-256 is FIPS 180-4's (`sha256E`), through the SHA-256 proof below, so
signing and verification take its `Sha256Blocks` and messages of at most
`maxInput` bytes. Signing draws nonces until r and s are both
nonzero, with no bound, so `p256_ecdsa_sign` says what a returned signature
is, not that one returns. The nonces come from RFC 6979's HMAC-DRBG, hedged
with 16 bytes from the system source. `Rind/X86_64/Rfc6979.lean` proves
the signing premise `Drbg` for the translated wrapper. Instantiation and
each draw preserve the digest length, including the deferred update before
each draw after the first. The signing theorems use only `Drbg`'s
`DrawsAt` contract. It rules out a panic and preserves the invariant, allows
an inner `RngFailed` error and makes no distribution claim. The system source need only return on the
zeroed buffer the code supplies, 16 bytes for the hedge and 32, 48 or 66
for key generation. The inner result may be an error. `Held` assumes that
the entry guard holds. `Rind/ReuseCache.lean` models the lock-free
caches. A ready verifying key cache holds four slices of Q (`Caches` in
`VKey`), and a ready signing key cache holds a 65-byte uncompressed encoding
of the scalar times G (`SigningKeyOf`). Loaders establish these invariants
and `vk_clone_spec` preserves the verifying key's. On x86_64,
`Rind/X86_64/P256KeyCheck.lean` proves that storing a checked encoding
preserves `SigningKeyOf` (`key_check_keeps`). Only the length and the bytes
in use matter.

P-384 ECDH's agreement on x86_64 and aarch64, from the same `PrivateKey` to
s2n-bignum's routines, in `Rind/X86_64/P384Agreement.lean`, which `admin/prove` also
writes for aarch64:

- `p384_agree`: a peer key is refused unless it is a 97-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 48 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p384_shared_secret`: the secret's bytes are those.

P-521 ECDH's agreement on x86_64 and aarch64, from the same `PrivateKey` to
s2n-bignum's routines, in `Rind/X86_64/P521Agreement.lean`, which `admin/prove` also
writes for aarch64, over s2n-bignum's `p521_jscalarmul` and
`Rind/X86_64/P521Msm.lean`'s `Field.as_affine_spec`, the conversion of its
Jacobian result to affine coordinates:

- `p521_agree`: a peer key is refused unless it is a 133-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 66 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p521_shared_secret`: the secret's bytes are those.

P-521's key generation on x86_64 and aarch64, in `Rind/X86_64/P521Agreement.lean`
and, from PKCS#8 and SEC 1, `Rind/X86_64/P521AgreementKeyLoad.lean`, which
`admin/prove` also writes for aarch64:

- `p521_generate`: the key's scalar is the leftmost 521 bits of the first of
  up to 64 66-byte draws from the system source that, so read, are in [1, n),
  as RFC 6979's `bits2int` reads them, and generation is refused if a draw
  fails first or none is;
- `p521_from_scalar`: a scalar that is not 66 bytes is refused, so is one
  outside [1, n), and otherwise the key's scalar is the scalar;
- `p521_from_pkcs8`, `p521_from_sec1`: P-256's, at P-521;
- `p521_public_key`: a key's public key is the X9.62 uncompressed encoding of
  its scalar times G.

rind computes P-521's k·G with its own comb in Rust, P-384's layout: 105
Booth-recoded 5-bit windows added from 27 tables of 1 to 16 times 2^(20j)·G,
with five doublings between the four teeth, by s2n-bignum's `p521_jmixadd`
and `p521_jdouble` on reduced Jacobian coordinates. `Rind/P521Comb.lean`
proves the windows' digits sum to the scalar and that no mixed addition meets
the equal points `p521_jmixadd` excludes, for a scalar below n: the top
window's digit is at most 2, so an equal accumulator would need a scalar of
2^522 - n. `Rind/X86_64/P521Table.lean` has the kernel check the translated
tables against G. The draws are modelled in `Rind/X86_64/P521Dispatch.lean`,
above the translated `PrivateKey::from_draw`, which keeps a draw's leftmost
521 bits, and the table lookup is the comb's row select below, which each
target's `Rind/<Arch>/P521Select.lean` states under `Runs`.

P-521 ECDSA with SHA-512 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to
s2n-bignum's routines, in `Rind/X86_64/P521Signature.lean` over
`Rind/X86_64/P521Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over the comb above for k·G and each target's `Rind/<Arch>/P521KeyCheck.lean`:
P-521 has no uncompressed fast path either. The theorems are P-384's, with
66-byte scalars, 133-byte points, 132-byte signatures, and the message's
SHA-512 (`sha512E`), whose 64 bytes ECDSA reads whole:
`p521_ecdsa_generate`, `p521_ecdsa_from_scalar_and_public_key`,
`p521_ecdsa_from_pkcs8`, `p521_ecdsa_from_sec1`, `p521_ecdsa_sign`,
`p521_ecdsa_key_pair_public_key`,
`p521_ecdsa_from_uncompressed`, `p521_ecdsa_key_pair_verify`, and
`p521_ecdsa_from_uncompressed_asn1`, which
`Rind/X86_64/EcdsaPublicKey.lean`'s `p521_ecdsa_public_key_new` and
`p521_ecdsa_public_key_new_asn1` extend to every point form over
`P521.decompress`, SEC 1's decompression, whose root is the right side to
the 2^519 that `FieldElement::sqrt_candidate`'s 519 squarings compute.
`ecdsaP521Sign` and `ecdsaP521Verifies` in
`Rind/Nist.lean` are `Rind/Spec.lean`'s FIPS 186-5 ECDSA at P-521's p, n, and
G. On first use or during cache construction, verification reads
522-digit width-5 NAFs of e/s and r/s over the generator comb's first
table and Q's first eight odd multiples. On reuse, `build_slices_spec`
proves that one batch inversion gives the first four odd multiples of
2^(131j) Q for j from 0 to 3. `Rind/P521Multiples.lean` proves every
finite point has order n, so all 16 entries are finite and each addition
in the build has unequal inputs. `sliced_multiply_spec` splits the
zero-extended 525-digit width-4 NAF of r/s across those rows and adds
the signed comb windows of e/s at offsets 15, 10, 5 and 0. Both walks
compute e/s·G + r/s·Q in Mathlib's group of points, skipping doublings
at infinity and using `public_add_affine`, which `Rind/X86_64/P521Msm.lean`
proves for any points. The theorems assume `Drbg`, the same system and
entry checks as P-256, and the cache invariants for public key encodings
and the four slices.
Loading and cloning preserve the latter through the quote-checked
`Rind/ReuseCache.lean` model.

P-384's key generation on x86_64 and aarch64, in `Rind/X86_64/P384Agreement.lean`,
which `admin/prove` also writes for aarch64, as P-256's is on aarch64:

- `p384_generate`: the key's scalar is the first of up to 64 draws from the
  system source whose bytes, read big-endian, are in [1, n), and generation is
  refused if a draw fails first or none is;
- `p384_from_scalar`: a scalar that is not 48 bytes is refused, so is one
  outside [1, n), and otherwise the key's scalar is the scalar;
- `p384_from_pkcs8`, `p384_from_sec1`: P-256's, at P-384, in
  `Rind/X86_64/P384AgreementKeyLoad.lean`;
- `p384_public_key`: a key's public key is the X9.62 uncompressed encoding of
  its scalar times G.

P-384 ECDSA with SHA-384 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to
s2n-bignum's routines, in `Rind/X86_64/P384Signature.lean` over
`Rind/X86_64/P384Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over the comb above for k·G and each target's `Rind/<Arch>/P384KeyCheck.lean`,
which reads its own translation of the public-key check: P-384 has no
uncompressed fast path, so both targets compare a given public key with the
key's own encoding. The theorems are P-256's, with 48-byte scalars, 97-byte
points, 96-byte signatures, and the message's SHA-384 (`sha384E`), through
the SHA-384 proof below, so signing and verification take its `RunsSha512`:
`p384_ecdsa_generate`, `p384_ecdsa_from_scalar_and_public_key`,
`p384_ecdsa_from_pkcs8`, `p384_ecdsa_from_sec1`, `p384_ecdsa_sign`, `p384_ecdsa_key_pair_public_key`,
`p384_ecdsa_from_uncompressed`, `p384_ecdsa_key_pair_verify`, and
`p384_ecdsa_from_uncompressed_asn1`, which
`Rind/X86_64/EcdsaPublicKey.lean`'s `p384_ecdsa_public_key_new` and
`p384_ecdsa_public_key_new_asn1` extend to every point form, as P-256's do.
`ecdsaP384Sign` and `ecdsaP384Verifies` in `Rind/Nist.lean` are
`Rind/Spec.lean`'s FIPS 186-5 ECDSA at P-384's p, n, and G. One-shot
verification in Rust reads width-5 NAFs of e/s and r/s over the comb's
first table and Q's first eight odd multiples. The second verification
builds four rows of 1, 3, 5 and 7 times 2^(96j)·Q in one batch inversion.
`build_slices_spec` proves the invariant that `Caches` requires of a ready
table. `sliced_multiply_spec` splits the 385 digits of the width-4 NAF of
r/s across those rows, including bit 384 in the top row. It interleaves
the four generator teeth at columns 5t, reusing `combAcc` to show their
weights. `Rind/P384Multiples.lean` proves the laws by which the sum is
e/s·G + r/s·Q and that every finite point on the curve has order n
(`p384_order`). Verification adds each term by s2n-bignum's
`p384_montjmixadd` first and compares y's only when the sum's z is zero, which
rind proves for equal or opposite points in Lean on both architectures.
The theorems assume `Drbg`, the same system and entry checks as P-256,
and correct cached slices and public key encodings.

Where pyca/verified-garbage's checks pass, P-384 runs VG's routines: its
`d·G` for key generation and each signature's k·G, on every x86_64 and
aarch64 CPU, and its ECDSA verification until a key's multiples are ready
on x86_64 with AVX2, BMI2 and ADX and on aarch64. `Rind/<Arch>/VgP384.lean` uses
their theorems, as axioms on x86_64 and through the shared ABI rule on aarch64,
and the P-384 theorems assume only `RunsP384`, that the checks return (and on
aarch64 that VG's routines compute rind's spec, which
`Rind/Aarch64/VgCurveAudit.lean` proves), so cover rind's code and VG's alike. VG's contracts state
SEC 1 and FIPS 186-5 over its own transcription, which `Rind/VgNist.lean`
proves rind's for any of its curves that `Matches` one of rind's NIST curves,
and `Rind/VgP384.lean` proves P-384 does, as `Rind/VgP256.lean` does P-256.

rind computes k·G with its own comb in Rust, aws-lc's layout: 77 Booth-recoded
5-bit windows added from 20 tables of 1 to 16 times 2^(20j)·G, with five
doublings between the four teeth. `Rind/P384Comb.lean` proves the windows'
digits sum to the scalar and that no mixed addition meets the equal points
s2n-bignum's `p384_montjmixadd` excludes, for a scalar below n, and
`Rind/X86_64/P384Table.lean` has the kernel check the translated tables
against G. The draws are modelled in `Rind/X86_64/P384Dispatch.lean`, as
P-256's are. The table lookup is the row select below,
which each target's `Rind/<Arch>/P384Select.lean` states under `Runs`.

`p384Pow` is HOL Light's `group_pow p384_group`, whose group law
`Rind/Spec.lean` defines once for the NIST curves, and `Rind/NistGroup.lean`
proves it is multiplication in Mathlib's group of points on such a curve. `Rind/P384Group.lean` proves p and n prime,
by Pratt certificates that `Rind/Pratt.lean` checks, and G's order n.

The comb's constant-time row select, `bignum_aff_point_select_p384`, on
x86_64 with P-256's and P-521's in `Rind/X86_64/PointSelect.lean`, and on
aarch64 in `Rind/Aarch64/PointSelect.lean`, over the lemmas both share in
`Rind/RowSelect.lean`:

- `bignum_aff_point_select_p256_spec`, `_p384_spec`, `_p521_spec`: x86_64's
  `select`, which Aeneas translates, returns row `index` of a table of 8-,
  12-, or 18-word affine points, counting from 1, or zeros for an index of
  0 or past the last row. It masks the row s2n-bignum's
  `bignum_copy_row_from_table` copies, or for 18-word rows, where
  `HaveAvx2::check` finds AVX2, the AVX2 row copy below, under a branchless
  range mask;
- `bignum_aff_point_select_p384_rows16`: the same on P-384's 16-row comb
  tables, as P-384's key generation takes it.

On x86_64 the table has 64 rows for P-256 and 16 for P-384 and P-521.
The CPU check must return.

On aarch64, Aeneas translates P-384's wrapper, which masks s2n-bignum's
`bignum_copy_row_from_table` under a branchless range mask; its
`bignum_aff_point_select_p384_spec` rests on that routine's HOL Light
contract. P-521's wrapper calls `bignum_aff_point_select_p521_neon`, a
naked NEON routine that loads all 16 rows and keeps the one whose counter
matches the index with BIT. `Rind/Aarch64/PointSelectAsm.lean` proves its
RindIsa program, `RindIsa/AArch64/PointSelect.lean`, returns row `index`
or zeros, keeps x30, and passes the taint check with only X0 and X1
public. `Rind/Aarch64/PointSelectBinding.lean` quotes the wrapper, and
`bignum_aff_point_select_p521_spec` reads the result through
`aapcs64_call.pointselect`. Both take the exact table length.

`Rind/X86_64/CopyRow.lean` proves the AVX2 kernel on the program in
`RindIsa/X86_64/CopyRow.lean`. Each 16-word block starts with zero accumulators
and scans every row. The width-18 path takes the last two words in the same
scan. Other tails scan once per word. The program returns zeros when the
zero-based index is out of range. Its entire trace is fixed by the pointers,
stack address and dimensions. The proof uses rind's unaudited x86_64 model.
`CopyRowBinding.lean` quotes the Rust wrapper, and `CopyRowSpec.lean` reads
the result through `sysv_x86_64_call.copyrow`. The scalar fallback uses s2n-bignum's
HOL Light contract. s2n-bignum's row copy alone, for P-521's selects and
RSA's gathers, made P-521 key generation 19% and signing 15% slower, and
RSA-2048 signing 16% and RSA-4096 9% slower, on an Intel Core Ultra 7 270K
Plus (2026-12-20).

ChaCha20 QUIC header protection on x86_64, aarch64, armv7, and the portable
backend, from `HeaderProtectionKey` to HACL*'s rounds, in
`Rind/X86_64/ChaChaQuic.lean` and `Rind/X86_64/ChaCha20.lean`, which `admin/prove` also writes for the others:

- `chacha20_new`: a key that is not 32 bytes is refused, and otherwise the
  key holds its bytes;
- `chacha20_mask`: the mask is RFC 9001's, the first five bytes of RFC 8439's
  keystream block for the key, with the sample's first four bytes as the
  little-endian block counter and the rest as the nonce.

HACL*'s rounds are Rust, so they are translated and proven with the rest, and
no axiom stands in for HACL*'s proof of them. `chacha20_mask` assumes only
`RunsChaCha20`, that the entry guard admits it, which each target's `Runs`
implies.

On armv7 on every tier, `Rind/Armv7/AesModes.lean` proves `mid::aes::Aes` key expansion
and block encryption against FIPS 197, and AES QUIC header protection
against the first five bytes of the encrypted sample. It proves that
`low::arm::aes_ctr::apply` increments the low 32 bits in big-endian order,
including wrap and a partial final block, over either tier's counter mode
(`ctr_blocks_spec` takes it as `Ctr32Is`, NEON's from `Rind/Armv7/AesGcm.lean`'s
`neon_ctr32_vale`), and that `low::arm::aes_cbc` encrypts whole blocks in
place using SP 800-38A's chaining, NEON's through `NeonKey::cbc_encrypt`'s
translated loop over `vpaes_encrypt` (`neon_cbc_encrypt_vale`).
On decryption, `expand_dec_key_spec` connects the key copy in `mid::aes` to
the backend constructor. The crypto extension's proof uses `AesHwDecKey::new`.
On NEON, `neon_cbc_decrypt_vale` proves the translated split and tail loop.
Each nonempty bitsliced prefix has at least eight blocks and its length modulo eight
is 0, 6, or 7. The routine writes its last input block back to the IV, which
chains the first single-block decryption. The empty prefix preserves the IV.
`neon_dec_key_new_vale` relates both stored schedules to Vale's equivalent
inverse schedule. The block and bulk proofs use the corresponding
restatements of the HOL Light theorems in `Rind/Armv7/AesNeon.lean`.
On the bitsliced tier, `Rind/Armv7/AesNohwCtr.lean` proves CTR, and the
portable `AesDecKey` holds the cipher's schedule, under which
`Rind/Armv7/AesNohwInverse.lean` proves that `decrypt_batch` is FIPS 197's
equivalent inverse cipher, as `Rind/X86_64/AesNohwCipher.lean` proves for the
same Rust, with the inverse S-box built from the forward circuit between two
inverse affine maps and `InvMixColumns` as `MixColumns` after a
`[05 00 04 00]` step, which `Rind/AesInvMix.lean` proves against FIPS 197.
The `Armv7.Cbc` translation uses the key types and batch cipher from
`Armv7.Aes`. Aeneas cannot translate the mutable iterators in the portable
CBC loops. `Rind/Armv7/AesNohwCbc.lean` proves the iterator model over
the translated batch cipher. `Rind/Armv7/AesModesCbc.lean` then covers
the portable, NEON and crypto-extension branches of the dispatcher.
Both mode key constructors assume `CpuChecks`, that the CPU checks return.
`aes_new` assumes `RunsAes`, which also requires the entry guard to pass.
The CBC theorems require byte lengths that fit in 32 bits.
`Rind/Armv7/AesModesApi.lean`, which `admin/prove` writes from x86_64's,
covers the cipher API's AES-CTR and CBC operations over these theorems.

The bitsliced AES armv7 runs with neither NEON nor the crypto extension,
`low/generic/aes_nohw.rs` in 32-bit words, is proven from the key to the
block: `new_schedule_spec` in `Rind/Armv7/AesNohwKey.lean` proves that
`NohwKey::new` and `NohwKey::schedule` turn a 16-, 24-, or 32-byte key into a
schedule holding Vale's `key_to_round_keys_LE` of its words, and
`schedule_encrypt_block` that such a schedule's `encrypt_block` is Vale's
`aes_encrypt_LE` under that key. Under them, `setup_key_128_spec`,
`setup_key_192_spec`, and `setup_key_256_spec` state each key expansion
against `Rind/Aes.lean`'s round key recurrences, a step of the schedule at a
time in compact words (`rot_step`, `sub_step`, and AES-192's `step192_a` and
`step192_b`), and `encrypt_block_spec` in `Rind/Armv7/AesNohwBlock.lean`
proves that `Schedule::encrypt_block` is `cipherRounds`, Vale's `eval_cipher`
for the schedule's number of rounds, on the round keys the schedule holds, and
`encrypt_batch_spec` the same of both blocks of a batch.
`Rind/Armv7/AesNohw.lean` proves the S-box circuit, `AesNohwRound.lean`
`ShiftRows`, `MixColumns`, and `AddRoundKey`, and `AesNohwBatch.lean` the
compact form and the transpose, each at every bit position by `bv_decide`, as
`AesNohwKey.lean` proves each key schedule step at every byte,
against the FIPS 197 functions Vale's spec names: `sbox` and `mixColumns` are
irreducible definitions rather than opaque ones, so these proofs alone unfold
them, through `sbox_eq` and `mixColumns_eq`, and `Rind/AesSbox.lean` has the
kernel check the S-box table against a decision tree on its input's bits.

AES-GCM on that tier, `mid/portable/aes_gcm.rs`'s `Portable`, is proven from
the key to the API. `admin/prove` specializes the shared
`Rind/X86_64/AesNohwCtrLoop.lean` proof for Armv7's two-block batches.
`Rind/Armv7/AesNohwCtr.lean` uses it to prove that `ctr32` XORs in
GCTR's keystream from the counter block it is handed (`ctr32_spec`,
`aes_key_ctr32_spec`). `Rind/Armv7/GhashNohw.lean` proves the 32-bit
Karatsuba multiply. The shared `Rind/X86_64/GhashFold.lean`, copied into
`Rind/Armv7/`, proves the reduction and GHASH fold against
`Rind/Gf128.lean`. `Rind/Armv7/GhashNeon.lean` proves the same GHASH
contract for NEON's `NeonTable` using the HOL Light proofs of its routines.
`Rind/Armv7/AesHw.lean` and `Rind/Armv7/GhashV8.lean` restate the crypto
extension's AES and GHASH proofs. `Rind/Armv7/AesGcm.lean` proves `Parts::tagged`, which
encrypt and decrypt share, for any `Parts` whose table hashes, whose
`encrypt_block` is AES, and whose `ctr` is GCTR (`PartsFor`, `tagged_spec`),
`portable_partsFor` that `Portable` is one, and `arm_partsFor` that any
`Arm` is whose block key encrypts and counts as AES and whose table hashes,
`hw_partsFor` that the crypto extension's is, over `Rind/Armv7/AesHw.lean`'s
and `Rind/Armv7/GhashV8.lean`'s restatements of its AES and GHASH proofs, and
`neon_partsFor` that NEON's is, over `Rind/Armv7/AesNeon.lean`'s of the vpaes
and bsaes proofs and `Rind/Armv7/GhashNeon.lean`'s of NEON GHASH's. Under `RunsAesGcm`, that the entry guard passes and the CPU checks
return, `aes_gcm_new_spec` keys the crypto extension's `Arm`, NEON's, or
`Portable`, whichever they pick, with the key's words. On any
`GcmReady` key, one whose tier's `Parts` are `PartsFor`,
`aes_gcm_encrypt_spec`, `aes_gcm_decrypt_spec`, `aes_gcm_encrypt_any_spec`,
and `aes_gcm_decrypt_any_spec` state `AesGcm`'s API against Vale's
`gcm_encrypt_LE` and `gcm_decrypt_LE` under x86_64's names, refusing the
lengths x86_64's refuse with `WrongLength`, so
`Rind/Armv7/AesGcmApi.lean` and `Rind/Armv7/GcmKey.lean`, which
`admin/prove` writes from x86_64's, prove the AEAD API's `Key` and
`aead::gcm::Key` above them, over `Rind/Armv7/AeadDispatch.lean`, x86_64's
model. The tag check rests on
`Rind/Armv7/CtEqual.lean`, which derives the compares' statements from the
axioms `Rind/Armv7/Generated/HolLight.lean` generates from their HOL Light
proofs; `#bv_axioms` in
`Rind/Armv7/Axioms.lean` admits only those, the crypto extension's, NEON's,
and `bv_decide`'s. Those theorems give armv7's AES-GCM rows their ?, unaudited, in
`benchmarks/verified.toml`, whose rubric asks for functional correctness. The
crypto extension's and NEON's AES and GHASH routines also have HOL Light
proofs of secret-independent traces, but the Rust ports of aws-lc's
constant-time AES and integer GHASH that CPUs without NEON run have no
constant-time proof: `admin/ctgrind`'s no-NEON armv7 run checks them, and
`admin/ct-vartime` scans the armv7 release build.

Theorems that run an entry guard assume `Runs`: rind's CPU-feature checks
pass, which no input affects. `Rind/<Arch>/P256Table.lean` proves that each
target's generator table holds the multiples of G its generator
multiplication reads, on aarch64 those s2n-bignum's proof of
`p256_scalarmulbase` assumes, and `Rind/<Arch>/P256Base.lean` that its first
row holds G to 32G for one-shot twin multiplication. Its `generator_row`
proves the multiples in every row for four-slice verification. No theorem
assumes anything of the tables.
On x86_64, `Rind/X86_64/P256Base.lean` proves that `base_multiply`, rind's
port of aws-lc's Booth-recoded generator multiplication, computes k·G for k
below n (`base_multiply_spec`, and `jac_base_multiply_spec` before its affine
conversion): `Rind/P256Booth.lean` proves the recoded digits sum to k and that
no addition doubles, and `Rind/X86_64/P256Table.lean` that its 37-row table
holds j·2⁷ⁱ·G. Its table select copies the row with s2n-bignum's
`bignum_copy_row_from_table`, as `Rind/X86_64/PointSelect.lean` proves.
`Runs` also supplies
the result of `HaveBmi2Adx::check` to `p256_point_add_affine_spec` in
`Rind/X86_64/S2nNist.lean`. The two generated bindings connect its in-place
calls to `Rind/X86_64/AffineProof.lean`. For both aws-lc routines (mulq and
BMI2/ADX), Lean proves the four local helpers and all 17 calls. The public
trace tracks the output pointer through XMM0. The System V stack is aligned
to 16 bytes at the call and the 200-byte `POLY` table has the same alignment.
Each Apple routine starts its own section so the helpers' 32-byte alignment
also aligns the entry. `admin/apple-bytes` checks the calls and table against
the Linux objects. The proofs handle either infinity and unequal finite
points, including inverses, by the same field argument as Armv7 in
`Rind/NistJacobian.lean`.
`Rind/<Arch>/Axioms.lean` checks the axioms each theorem rests on.

SHA-1 and SHA-256's padding and finalization, and HMAC's keyed states over
any hash, on x86_64 and aarch64, in `Rind/X86_64/{Blockwise,Sha,Hmac}.lean`,
against FIPS 180-4 and RFC 2104 as `Rind/HashSpec.lean` transliterates them:

- `sha256_hash`, `sha1_hash`: a message's digest, one-shot, and
  `sha256_hashSpec`, `sha1_hashSpec`: every method of each `Hash` impl,
  streaming included;
- `hmac_key_new_spec`, `hmac_sign_spec`, `hmac_start_spec`,
  `hmac_update_spec`, `hmac_finish_spec`: `HmacKey` and `Hmac` over any hash
  meeting `HashSpec`, and `hmac_sha256_sign`, `hmac_sha1_sign` over SHA-256
  and SHA-1.

Below rind's padding, these theorems take `Sha1Blocks` or `Sha256Blocks` as
a hypothesis, in each target's own `Rind/<Arch>/ShaBlocks.lean`. No proof
covers a SHA-1 block function rind runs on x86_64 or aarch64, or SHA-256's on x86_64 without the
SHA extensions or AVX2, so there each states that every such routine computes
FIPS 180-4's block function, x86_64's SHA extensions' routine for SHA-1's
padded last blocks pads as FIPS 180-4 does, and that rind's checks pass.
`Rind/X86_64/Sha256Shaext.lean` derives `sha256_compress_blocks_shaext_spec`
and `finish_padded_spec` from the generated SHA-extension axioms and proves that
the finish's padding, `padded` and `ended`, gives FIPS 180-4's last blocks.
`Rind/X86_64/ShaBlocks.lean` derives `sha256_compress_blocks_avx2_spec`
from the generated axiom for OpenSSL's AVX2 routine.
On aarch64, `Sha256Blocks` assumes the CPU check returns and rind's entry
checks pass. `Rind/Aarch64/Sha256Hw.lean` proves the dispatch for either
CPU check result from the two generated wrapper axioms, and
`Rind/S2nSha256.lean` proves that s2n-bignum's word-level block function
(`s2n.block_eq`) and `HashSpec`'s byte-level one (`sha256.compress_eq_fips`)
both compute `fips256.compressBlock`. Their composition, `s2n.block_words`,
is the single-block step of `s2n.hashBlocks_eq`.
`Rind/<Arch>/HashAxioms.lean` checks the axioms each theorem rests on: those
for SHA-256 on x86_64 and aarch64. Armv7 reuses the SHA-1 and SHA-256 padding
and `Hash` proofs in `Rind/Armv7/Sha.lean`, over its own `ShaBlocks.lean`,
where `Sha1Blocks` and `Sha256Blocks` state only rind's checks.
`Rind/Armv7/Axioms.lean` checks each hash's three assembly restatements.
An input is at most `maxInput`
(2^61 - 1) bytes, under FIPS 180-4's 2^64-bit limit. `Rind/HashSpecTest.lean`
checks the transliterations against FIPS 180-4's, RFC 1321's, RFC 4231's,
RFC 5869's, and RFC 6070's vectors.

MD5, on every target, in `Rind/X86_64/Md5.lean`, against RFC 1321 as
`Rind/HashSpec.lean` transliterates it. rind computes MD5 only in portable
Rust, `low::generic::md5` below `mid::md5`, so each target's translation
proves the same code with no hypothesis about a block function:

- `md5_compress_blocks_spec`: the block function computes RFC 1321's
  compression of each whole block in turn. Each step is one of four
  functions the unrolled rounds call with the working variables renamed, so
  one lemma covers each round's sixteen steps. Their sum passes through
  `hide`, an empty `asm!` barrier `Rind/Hide.lean` models as the identity;
- `md5_digest_api_spec`, `md5_context_spec`: `digest::digest` and
  `digest::Context` over `digest::legacy::MD5`, padding included, for any
  input length, as RFC 1321 keeps the length's low 64 bits. `RunsMd5`
  assumes only the entry checks, as no dispatch picks a routine.

SLH-DSA's SHA2 sets use two multi-way SHA-256 compression kernels. Each
theorem gives FIPS 180-4's `rind.spec.sha256.compress` independently for
every 64-byte input block and its eight chaining words.

- `Rind/Aarch64/Sha256x4Asm.lean` proves the naked four-lane routine
  computes four independent `s2n.hashBlocks` results. The lane proof
  composes across the four register sets, then across rounds and blocks.
  Inputs may alias one another, including the duplicated final lane.
  The proof covers the public trace and the 64-byte frame that saves
  D8–D15. `admin/prove lean` compares the instructions, relocations and
  shared K256 table with the release build and generates the contract
  for `compress_x4` from the assembly theorem.
- `Rind/X86_64/Sha256x8Proof.lean` proves, over RindIsa's unaudited x86_64
  model, the inline assembly of `sha256x8::compress`, registered in
  `RindIsa.Proven` as `RindIsa/X86_64/Sha256x8.lean`. The block byte-swaps
  and transposes the eight blocks and chaining values into 2304 aligned
  bytes below RSP, runs 48 rounds that expand the schedule sixteen words
  ahead and 16 that only consume it, adds the chaining values, and
  transposes them back. It writes only the chaining values and the stack
  below RSP, restores RSP, and leaks only its pointers (`Sha256x8Ct.lean`).
  `Sha256x8Round.lean` checks one round of each loop by evaluating an
  abstract interpreter (`Sha256x8Sim.lean`, proven sound) by
  `decide +kernel`, and `Sha256x8Loop.lean` runs those rounds through the
  block's two loops. `admin/assembly-wrapper-bindings` checks the Rust
  operands and `Sha256x8Binding.lean` names the entry layout, so
  `admin/prove` turns `compress_correct` into `Generated/Sha256x8.lean`'s
  theorem on the opaque Rust call, through `sysv_x86_64_call.sha256x8`.
  `SlhDsaGlueSpec.lean` discharges its table hypothesis from the translated
  `TABLE`.

`Rind/<Arch>/Axioms.lean` pins each theorem's axioms.
The padding and the callers that select and group lanes are SLH-DSA's
multilane glue, which the SLH-DSA proofs below cover.

The APIs above them, on x86_64 and aarch64, over SHA-1 and SHA-256 and, where
they take an HMAC algorithm, SHA-384 and SHA-512, against RFC 2104, RFC 5869,
and RFC 8018 as `Rind/HashSpec.lean` transliterates them:

- `digest_spec`, `digest_ctx_new_spec`, `digest_ctx_update_spec`,
  `digest_ctx_finish_spec` (`Rind/X86_64/DigestApi.lean`): `digest::digest`
  and `digest::Context` over SHA-1 and SHA-256;
- `key_new_spec`, `sign_spec`, `verify_spec`, `context_with_key_spec`,
  `context_update_spec'`, `context_sign_spec` (`Rind/X86_64/HmacApi.lean`):
  `hmac::Key`, `sign`, `verify`, and `Context`, also on armv7 over SHA-1 and
  SHA-256 alone (its generated `Rind/Armv7/HmacApi.lean`);
- `kdf.salt_extract_spec`, `kdf.prk_fill_spec`, `kdf.hkdf_fill`,
  `kdf.prk_new_fill` (`Rind/X86_64/Hkdf.lean`): HKDF's extract and expand,
  and expand from a PRK loaded from bytes;
- `kdf.derive_spec`, `kdf.verify_spec` (`Rind/X86_64/Pbkdf2.lean`): PBKDF2's
  `Secret::derive` and `Secret::verify` on rind's loop;
- `kdf.secret_new_spec`, `kdf.secret_derive_spec`, `kdf.secret_verify_spec`
  (`Rind/Aarch64/Pbkdf2Vg.lean`, aarch64 only): `Secret::new`, which keys
  pyca/verified-garbage's routine through `mid::pbkdf2_vg`, keeping HMAC's
  key, the secret or its hash past a block, or rind's loop, proven to key the
  secret on whichever it picks but not that it picks by the CPU's
  instructions, and assuming the opaque crypto-extension check returns,
  whatever it finds; and `Secret::derive` and `Secret::verify` on either,
  from `Rind/Aarch64/VgPbkdf2.lean`'s theorems. VG's branch also takes the
  iteration count to be positive, which its `NonZeroU32` holds and the
  translation forgets. `Rind/Aarch64/Kdf/VgExternal.lean` models the slice
  wipe by replacing each byte with zero. Only aarch64 translates `mid::pbkdf2_vg`; the other targets'
  second pass leaves it opaque, as no CPU of theirs runs it.

HKDF's `prk_expand_spec` proves that `Prk::expand` passes exactly the requested
HKDF-Expand bytes to the key constructor. Its concrete instances are in `Rind/X86_64/Hkdf.lean`,
`Rind/X86_64/HkdfAes.lean`, and `Rind/X86_64/HkdfAead.lean` on both targets:

- `expand_hmac_spec`, `expand_prk_spec`: the `hmac::Key` and `Prk` are keyed
  under the algorithm with the `tag_len` bytes of HKDF-Expand;
- `expand_chacha_header_spec`: ChaCha20 header protection holds the 32 bytes of
  HKDF-Expand, through `header_new_spec` over `chacha20_new`;
- `expand_aes_gcm_spec`: an AES-128-GCM, AES-192-GCM, or AES-256-GCM key holds AES-GCM for
  the `4 * nk` bytes of HKDF-Expand, under `RunsAesGcm`, through
  `aead_key_new_spec` over `aes_gcm_new`;
- `expand_chacha20_poly1305_spec`: a ChaCha20-Poly1305 key holds the
  32 bytes of HKDF-Expand, through `aead_key_new_chacha20_poly1305_spec` over
  `chacha20_poly1305_new`;
- `expand_aes_header_spec`: AES-128 or AES-256 header protection holds
  FIPS 197's round keys for the `4 * nk` bytes of HKDF-Expand, under
  `RunsAes`, through `aes_header_new_spec` over `aes_header_new`.

`Rind/X86_64/Kdf/FunsExternal.lean`'s `new` wrappers turn a model's refusal into the panic its `expect` makes, so
each key constructor panics exactly where its `expect` does.

HPKE's key schedule and contexts (RFC 9180), in `Rind/X86_64/Hpke.lean` on x86_64 and
aarch64 (`admin/prove` writes the aarch64 file), against `Rind/HpkeSpec.lean`,
RFC 9180's labeled functions transliterated over HKDF's spec, with its
known-answer tests from RFC 9180's A.1.1 in `Rind/HpkeSpecTest.lean`. The
second pass translates `high::hpke`'s key schedule beside HKDF, with
`high::agreement` and the AEAD opaque below it. The KEM statics supply
constructor tables. `Kdf/TypesExternal.lean` keeps the table type and a
table for each identifier opaque together. The schedule reads the identifier
and never calls the constructors. Every caller-supplied input is
taken to be at most 2^56 bytes, below the hashes' 2^61-byte limit:

- `kdf.shared_secret_dh_spec`, `kdf.shared_secret_kem_spec`:
  `SharedSecret::dh` is DHKEM's `ExtractAndExpand(dh, enc || pk_rm)` under
  the KEM's suite ID, and `SharedSecret::kem` holds a post-quantum KEM's
  shared secret as it is;
- `kdf.exporter_schedule_spec`: export-only base mode's `KeySchedule` yields
  the exporter of `exporter_secret`;
- `kdf.schedule_spec`: base mode's `KeySchedule` yields the AEAD key of the
  suite's `Nk` bytes, the 12-byte `base_nonce`, sequence number zero, and the
  exporter of `exporter_secret`. `HpkeAead.key_spec` applies the key setup
  proofs in `HkdfAead.lean` for AES-128-GCM and AES-256-GCM under
  `RunsAesGcm`, and for ChaCha20-Poly1305. The resulting key satisfies
  `KeyReady` or `ChaChaKeyHolds` for those exact bytes;
- `kdf.sealing_step_spec`: the sequence number is refused at 2^64 − 1.
  Otherwise the nonce is the base nonce XOR the 96-bit big-endian sequence
  number. The zip in `Nonce::from_sequence` is modelled in
  `Kdf/FunsExternal.lean` against the Rust quote in `AeadDispatch.lean`.
- `kdf.sender_seal_spec` and `kdf.recipient_open_spec` prove the translated
  context operations against AES-GCM and ChaCha20-Poly1305, including tag
  append on a vector with room and counter advancement only after success.
  ChaCha20-Poly1305 requires `Seals` or `Opens`, discharged by `seals` and
  `opens` on aarch64 and by the same theorems on x86_64 under
  `RunsSeal` or `RunsOpen` for the selected CPU and message length.
- `kdf.labeled_derive_seed_spec` proves draft-ietf-hpke-pq's labeled SHAKE256
  derivation through the translated sponge, including the KEM ID and seed length.
- `kdf.exporter_export_spec` and `kdf.context_export_spec`: the exporter and
  both context wrappers compute
  RFC 9180's `LabeledExpand(exporter_secret, "sec", exporter_context, L)`,
  and refuse an `L` over `255 * Nh`.

`Rind/X86_64/HpkeSetup.lean` and its aarch64 copy use a separate translation of
the Rust key enums, DHKEM transcript and setup entry points. The results are
conditional on the matching suite and key descriptors and the results of
the underlying agreement or KEM operations.

- `setup.x25519_parse` and `setup.x448_parse` check the length and preserve
  all 32 or 56 bytes respectively.
  `setup.p256_parse`, `p384_parse` and `p521_parse` apply the shared SEC 1
  proof to agreement. Compressed and parity-correct hybrid encapsulations
  produce an uncompressed point for agreement. `recipient_length`,
  `recipient_hybrid` and `recipient_parse` cover the stricter DH recipient
  key parser. `dh_encap` and `dh_decap` use the KEM's KDF and hash the
  original encapsulation followed by the recipient's public encoding.
- `setup.dh_derive_x25519` and `setup.dh_derive_x448` connect the expanded
  bytes to scalar loading. KEM 0x0021 uses HKDF-SHA512 and 56 bytes. `dh_derive_p256`, `dh_derive_p384` and `dh_derive_p521` connect
  the translated `find_map` to `deriveNist` through `find_map_u8_spec`.
  Each attempt expands the one-byte counter, masks the first octet and
  invokes the curve's scalar loader. The result is the first accepted
  key pair or `ScalarOutOfRange` after all 256 attempts. These statements
  take the selected DH descriptor and KDF as inputs.
- `setup.dh_private` proves scalar serialization, including the P-521 order
  bound. X448 serializes the original unclamped bytes under RFC 9180
  erratum 7121. `mlkem_seed` and `xwing_seed` prove serialization of retained seeds.
  `PublicHandle` and `PrivateHandle` associate each concrete variant with
  its live `KemModel` key. `pq_encap` and `pq_decap` transfer the KEM outputs
  to HPKE. Both ciphertext parsers reject incorrect lengths.
- `setup.sender_new` and `recipient_new` establish `Ready` from successful
  KEM operations. `first_seal`, `first_open` and `export_context` consume it.
  `export_sender`, `export_recipient` and `export_only` use AEAD ID 0xffff.
  The ChaCha20-Poly1305 conditions above still apply.

`Rind/X86_64/HpkeConstructors.lean` and its aarch64 copy translate the public
constructors above Setup. `Constructors/FunsExternal.lean` identifies each
static's operation table by its unique KEM ID. The quotes cover those static
definitions, the macros and the calls through the table. As in
`Setup/FunsExternal.lean`, they detect source drift. The mapping from a live
boxed key to its KEM, allocation and drop remain trusted.

- `derive_x25519`, `derive_x448`, `derive_p256`, `derive_p384` and `derive_p521` apply
  the translated scalar derivations with the corresponding descriptor.
  `load_x25519`, `load_x448` and `load_nist` wrap the scalar loaders. `encap_dh` keeps
  the random draw and key-generation outcome, then applies each curve's
  agreement proof. `decap_dh` composes the SEC 1, X25519 or X448 parse,
  agreement and transcript, including rejection.
- `derive_mlkem` covers ML-KEM-512, ML-KEM-768 and ML-KEM-1024.
  `derive_xwing` covers MLKEM768-X25519. Both pass the labeled SHAKE256
  seed to the KEM's proof and preserve its key invariant. `load_pq` and
  `parse_pq` lift the seed loader and public parser contracts through the
  public wrappers. `mlkem_encap`, `mlkem_decap`, `xwing_encap` and
  `xwing_decap` instantiate the KEM operations, including implicit
  rejection, under the primitive CPU and random draw conditions.
  The `_div` theorems propagate nonterminating SampleNTT through the
  constructors, sender and recipient setup and export-only setup. A parsed
  X-Wing key with a decoded matrix needs no new sampler witness.

The `_result` pins bind the inputs shared by the outcomes of each operation.
The original theorems follow by selecting the relevant implication. For
example, `mlkem_encap_result` and `xwing_encap_result` take one random draw
with arbitrary status and bytes. They prove the ciphertext and shared secret
when the draw succeeds and sampling finishes, propagate divergence when
sampling runs forever, and return `RngFailed` when the draw fails.
`HpkeWitnesses.lean` supplies a single set of inputs for each contract.
It need not find a nonterminating sample or assume a successful draw.

The `hpke` section of `admin/spec-tests` runs the schedule, nonce, export
and AEAD specs against RFC 9180 and draft-ietf-hpke-pq, exercises all twelve
Wycheproof HPKE files including retries and replay, and compares random
X25519 and ML-KEM-512 messages and NIST private key derivation with rind.

`hmac::Key` and `Context` reach each hash through function pointers, which
`Rind/X86_64/HmacDispatch.lean` models. HKDF and PBKDF2 call that model, so
`admin/prove` translates `high::hkdf` and `high::pbkdf2` in a second pass,
into `Rind/<Arch>/Kdf/{Types,Funs}.lean`, with the first pass's items and the
HMAC model opaque below it; `Rind/X86_64/HkdfExpand.lean` models
`Prk::expand_into`, whose slice of borrowed slices Aeneas cannot translate.
The theorems over an HMAC algorithm assume `RunsHmac`: `Sha1Blocks` for SHA-1,
`Sha256Blocks` for SHA-256, and `RunsSha512` for SHA-384 and SHA-512, so `Rind/<Arch>/Axioms.lean`
checks their axioms.
`benchmarks/verified.toml` gives HMAC-SHA384, HMAC-SHA512, HKDF-SHA384, and
HKDF-SHA512 the same mark on exactly the CPUs and operating systems where it gives
SHA-512 its own, which are where `RunsSha512` holds, as defined with SHA-512's
theorems below. Their theorems are the generic ones over every HMAC algorithm,
where SHA-384 and SHA-512 select `RunsSha512`, so `Rind/<Arch>/Axioms.lean`'s
`#print axioms` lists the axioms of every hash's routines at once, SHA-256's
included, and the SHA-384 and SHA-512 cases use only SHA-512's.
`hmac::verify` and `Secret::verify` compare through `low::generic::ct_equal`,
which `Rind/X86_64/CtEqual.lean` proves returns whether its inputs are equal,
using contracts generated from Lean proofs of the inline assembly on
x86_64 and AArch64.

Argon2id's shared x86_64 and aarch64 proofs are in `Rind/Argon2/`.
`admin/prove` checks that both targets give the same
extraction of `derive`, `verify`, the streaming hash, scalar permutation and traversal,
byte for byte but for the wrapping of `def` headers, once each target's
kernel and comparison functions take shared names.
`Mixing.lean` proves that the extracted scalar GB (RFC 9106 §3.6) and
BLAKE2b G (RFC 7693 §3.1) perform `MixingSpec.lean`'s eight word updates
for any four in-bounds indices. The BlaMka proof truncates each operand to
32 bits before multiplying and wraps the doubled product and sums at 64 bits.
The 16-word permutation and BLAKE2b round use the same column and diagonal
schedule, with any in-bounds message indices for BLAKE2b.
`Block.lean` applies the permutation to the eight rows and then the eight
columns of word pairs. It proves the scalar G, including both Set and Xor,
against `BlockSpec.lean`. Aeneas translates `compress_block`, including
`xor_blocks` and `permute_block`, and both output loops, `compress_set`
and `compress_xor`. The quote in `Block.lean` covers the dispatch on the
borrowed destination. `FunsExternal.lean` models the quoted `write_word`
as a bounds-checked array update. The Set proof works for arbitrary
initial contents because every word is overwritten before use.

`Rind/Argon2Avx2/` proves the AVX2 instruction lists implement four-lane
BlaMka, the rotations using the linked shuffle masks, and two scalar
permutations per group of rows or columns. `X86_64/Argon2Avx2Correct.lean`
composes the stack, loads, loops, register rounds and stores into a proof
of G for Set and Xor against `BlockSpec.lean`. Both that proof and the
address and branch trace proof in `Argon2Avx2Asm.lean` use the same
`RindIsa` program checked against ELF and Mach-O. The dispatch proof
crosses the existing `sysv_x86_64_call.argon2` boundary. The x86_64 instruction
model remains unaudited.

`Rind/Argon2Avx512/` proves the ZMM instruction lists implement
eight-lane BlaMka with `vprorq` rotations, and four scalar permutations
per group of rows or columns. The `vshufi32x4` half and quarter swaps
gather and scatter each group, and `vpermq` keeps each 256-bit half on
its own line. `X86_64/Argon2Avx512Correct.lean` proves the two
two-iteration loops compute G for Set and Xor. Its unaligned 64-byte
loads, stores and memory-operand xors need no block alignment, and it
reads no static data. The byte check and `Argon2Avx512Asm.lean`'s trace
proof use the same program.

`Rind/Argon2Ssse3/` proves that the eight XMM registers implement one
scalar line, including the two-lane BlaMka and the diagonal shuffles.
`X86_64/Argon2Ssse3Correct.lean` proves the two eight-iteration loops
compute G for Set and Xor. The byte check and `Argon2Ssse3Asm.lean`'s
trace proof use the same program. SSSE3 shares the AVX2 shuffle masks,
public inputs and SysV calling convention. All three x86_64 proofs
share `Argon2/Permutation.lean`'s scalar schedule.

`Rind/Aarch64/Argon2Rounds.lean` proves that each pair of lines computes
two scalar permutations. Baseline NEON overlaps a vector line with a
scalar line. SHA3 uses two vector lines with UMLAL and XAR.
`Argon2Correct.lean` proves G for Set and Xor over the complete program,
including the row and column loops, stack frame and saved registers.
`Argon2Ct.lean` checks the branch and address trace for each program
with public pointers and output mode. The byte checks cover both ELF
and Mach-O. Dispatch crosses `aapcs64_call.argon2`. The AArch64 instruction
model remains unaudited.

The AVX2 and NEON translations also extract each target's kernel
constructor. `Rind/<Arch>/Argon2.lean` proves that every combination of
feature checks selects a driver that implements G. Each arm of the quoted
dispatch on the borrowed output carries its own proof of Set and Xor.
`admin/prove` supplies the shared translation with a backend parameter
after comparing the two targets. It omits unused discriminant instances
on error enums whose generated names collide with the DER translation.

`Compression.lean` proves BLAKE2b compression against `BlakeSpec.lean`,
including little-endian decoding, all twelve schedules, the 128-bit
byte counter, the last-block flag and feed-forward. `Streaming.lean`
maintains equality with the one-shot hash for every continuation. An
exact fill stays buffered until more input arrives or the hash finishes.
Finalization pads only the last block and truncates to the requested
digest size. `Hash.lean` proves RFC 9106's length prefixes, H′ for short
and long outputs and the conversion from H′ to each 1 KiB seed block.
`HashSpec.lean` specifies these hashes and the H₀ transcript.
`HaclBlakeSpec.lean` proves `BlakeSpec.lean`'s BLAKE2b equal to
`HaclBlake2.lean`'s transliteration of HACL\*'s `Spec.Blake2` at
f557259007db, for every message and digest length up to 64 bytes.

`Indexing.lean` proves the rounded lane geometry, the reciprocal lane
reduction for every 32-bit word, and the reference column for the rank in
RFC 9106 §3.4.2. `Caller.lean` proves that the extracted selection returns
the RFC's lane and column for an arbitrary 64-bit address word, and that
both reads then lie inside the initialized prefixes `Memory.lean` defines
and differ from the destination. The proofs cover the forced first-slice
lane and the reciprocal that wraps to zero for one lane.

`FunsExternal.lean` models the memory wrapper, whose `MaybeUninit`
reservations and raw-pointer reads Aeneas cannot translate, as a count of
set blocks per lane, with each assertion failing the model as it panics the
Rust. `admin/prove` checks its quote. Prefetch is a no-op. Both addressing and
matrix writes call the selected driver and use its proof of the result.
`fill_seed_spec` proves the first two blocks of every lane equal the specified
seeds. `compress_spec` proves that each write sets the destination in the
first pass and xors into it in later passes, preserving all other blocks.
`Addresses.lean` proves that each independent stream starts with the
pass, lane, slice, rounded block count, pass count and type. It tracks the
counter and both applications of G across the two skipped seeds, every
128-word refresh and each lane in the group. After the first two slices of
pass zero the address comes from the preceding block.

`TraversalSpec.lean` specifies the matrix independently of the extracted
fill. It folds over positions in a legal serial order within each slice,
visiting up to four lanes in lockstep. `visible` hides the uninitialized
part of each lane. `Traversal.lean` proves by induction over the seed,
pass, slice, group, index and lane loops that the visible matrix equals
the specified one and the memory counters match the initialized prefixes.
Every compression reads two set blocks, both distinct from its destination.
Each prefetch uses the same reference calculation. `traversal_spec` starts
from every cost `Params::new` accepts and the zero counters of a successful
allocation, and ends with every block set and its contents specified.
`params_new_legal` and `recommended_legal` cover the constructor and both
recommended costs.

`Final.lean` proves the xor of all last-column blocks and its little-endian
serialization. `Derive.lean` proves the geometry from the requested cost
and relates derive and verify to `tag`, which uses H₀ with the requested
memory cost, the rounded matrix, the final xor and H′. Both public routines
use empty secret and associated data. The proofs include wrong lengths and
refused allocations, with unchanged output on derive failure. Verify calls
the wipe even when matrix allocation fails after reserving the key.
`Backend.lean` specializes both contracts to `blockG`. The target proofs
require a legal cost and room for twice the requested block count in
the modeled `usize` range. The start and offset of a reference are
each below the rounded lane length, so their sum fits before it wraps.
Every 32-bit memory cost meets this bound on both 64-bit targets.
Derivation uses only
Lean's standard axioms. Verification reuses the `CtEqual.lean` proof over
this translation and the two generated assembly comparison contracts on
each target. `Wipe.lean` models the quoted vector, eight-byte and single-byte
stores and proves that either vector width zeroes the full scratch slice.
Both paths use unsigned comparisons against the remaining length.
This functional model does not cover physical memory effects or Rust
destructors. The heap wipe tests check the allocations at deallocation.

`SpecTest.lean` checks the complete tag with scalar G against RFC 9106
§5.3 and a five-lane OpenSSL vector with a partial group and rounded memory.
`mid::argon2::tests::reference_area_matches_rfc9106` checks the Rust selection
against independently enumerated reference areas and simulates the prefix
lengths on small legal matrices. The Argon2id known-answer tests exercise the
Rust traversal and memory wrapper together.

`PrivateKey` reaches each curve's `Agree` impl through function pointers
(`Algorithm`'s `generate` and `load`, and `Keyed`'s `Ops`), and `HeaderProtectionKey` each
cipher's `Mask` impl (`Algorithm`'s `new` and `Masker`'s `mask`), which Aeneas
cannot translate. `Rind/X86_64/Dispatch.lean` models the agreement dispatch
and the AES header-protection statics, and `Rind/X86_64/QuicDispatch.lean` the
rest of the header-protection dispatch, by hand, in Lean definitions beside
the Rust they model, with an agreement `Algorithm` as which static it is.
P-256's key generation draws through a `dyn
RandomSource`, which Aeneas cannot translate either, and
`Rind/X86_64/P256Dispatch.lean`, which `admin/prove` also writes for aarch64,
models it the same way, for `Rind/<Arch>/Dispatch.lean` to call. The signature API's `ecdsa::KeyPair` reaches each curve's code, and
`ecdsa::PublicKey` each ECDSA key's parser and verifier, through function
pointers, and P-256's and P-384's ECDSA key generation draws through a `dyn
RandomSource`; `Rind/X86_64/EcdsaDispatch.lean`, which `admin/prove` also
writes for aarch64, models them for P-256 with SHA-256, P-384 with SHA-384, and
P-521 with SHA-512, each with fixed-length signatures, and verification on each
curve with any of the three hashes and either encoding, over `Rind/X86_64/SignatureBuffer.lean`'s model of
`Buffer::write`, whose closure returns a borrow of its argument.

SHA-384, SHA-512, and SHA-512/256, from the digest API to aws-lc's block
routine, in `Rind/X86_64/Sha512.lean`, which `admin/prove` also writes for
aarch64:

- `sha512_family_digest`: `digest`'s bytes are the hash of the message;
- `sha512_family_context`: a `Context` given the message in any chunks, then
  finished, returns its hash, for messages under 2^64 bytes.

The hash is cryptol-specs' FIPS 180-4 SHA-512, in `Rind/Sha2.lean`, with its
block compression `processBlock_Common` transliterated from FIPS 180-4 and
checked by `Rind/Sha2Test.lean` against its examples. Each theorem assumes
`RunsSha512`: on x86_64 that rind picks aws-lc's AVX routine, on an Intel CPU
with AVX but without the feature set below, or OpenSSL's AVX2 routine, on a
CPU with AVX2, BMI1, BMI2, POPCNT, and SSSE3,
whose proof is rind's HOL Light proof above. From its generated axiom
`Rind/X86_64/AwsLc.lean` proves `sha512_block_data_order_avx2_spec`.
On aarch64 `RunsSha512` requires only that rind's checks pass,
as both routines there have proofs: aws-lc-verification's of aws-lc's
scalar routine, which assumes 8-byte-aligned input, so rind copies input
that is not, a block at a time, to an aligned block on the stack, and
`Rind/Aarch64/AwsLc.lean` restates the proof as the axiom
`compress_aligned_spec`, about a wrapper only aligned input reaches, and
proves both paths over a hand model of the address check, which Aeneas
cannot translate, that covers either answer; and pyca/verified-garbage's Lean proof of its routine for
the SHA-512 instructions, which `Rind/Aarch64/VgSha512Audit.lean` uses to prove the
theorem `vg_sha512_compress_sha512_spec`. For the HOL Light proof,
`Rind/S2nSha512.lean` proves s2n-bignum's spec `Rind/Sha2.lean`'s, and for
VG's, `Rind/VgPbkdf2.lean` proves VG's spec `Rind/Sha2.lean`'s. The
digest API reaches each hash through function pointers too, which
`Rind/X86_64/DigestDispatch.lean` models, and `Rind/X86_64/DigestAlgorithm.lean`
models the `Algorithm` statics that hold them, and `Digest`, whose
`&'static Algorithm` Aeneas cannot end a borrow of `Digest` across.

SHA3-256, SHA3-384, and SHA3-512, and the generic SHAKE sponges ML-KEM and
ML-DSA use, from rind's Rust sponge to s2n-bignum's Keccak-f routines,
OpenSSL's on armv7, or rind's own on the portable backend, in
`Rind/X86_64/Sha3.lean`, which `admin/prove` also writes for aarch64,
armv7 and the portable backend. The four-way
Keccak proof covers the permutation interleaved ML-KEM-768 key generation shares
across its lanes, and `Rind/X86_64/MlKemKeygenRow.lean` (copied to aarch64) how
it schedules the lanes' inputs.

- `sha3_family_digest`: `digest`'s bytes are the hash of the message;
- `sha3_family_context`: a `Context` given the message in any chunks, then
  finished, returns its hash;
- `sha3Family_fips202`: those hashes are FIPS 202's SHA3-256, SHA3-384, and
  SHA3-512;
- `sponge_absorb_spec`, `sponge_finish_spec`, `squeezing_squeeze_spec`: a
  `Sponge` absorbs any message in any pieces, and once finished, each
  `squeeze` writes FIPS 202's sponge on it from the next whole rate block,
  skipping what the last call left of its block, as ML-KEM's J (SHAKE256)
  and its matrix sampling's tail draw;
- `shake128x4_new_spec`, `shake128x4_squeeze_spec`: `SqueezingSponge4xShake128`
  writes the first 504 bytes of SHAKE128 on each of four 34-byte inputs, and
  returns the sponges to squeeze the rest;
- `shake256_batch_spec`: `shake256_batch` writes the first 128 bytes of
  SHAKE256 on each of its 33-byte inputs, up to eight at a time;
- `shake_new_spec`, `shake_read_spec`: a `Shake` reader on a `Sponge` that
  has absorbed a message fills each `read`'s output with the next bytes of
  SHAKE on it, as ML-DSA's H (SHAKE256) and SampleInBall;
- `shake8x_new_spec`, `shake8x_squeeze_spec`: `Shake8x` absorbs one to eight
  inputs shorter than a block, and each `squeeze` writes each lane's next
  whole blocks of SHAKE on its input, as ML-DSA's ExpandA (SHAKE128),
  ExpandS, and ExpandMask (SHAKE256), and ML-KEM-512's noise (SHAKE256).

The sponge is `Rind/Sha3.lean`'s, over bytes, which `sha3_256_eq` and its
siblings, `shake128_eq` and `shake256_eq`, prove FIPS 202's as SymCrypt's
Lean spec (`Rind/SymCrypt/Sha3.lean`, MIT) states it. Keccak-f is
s2n-bignum's `keccak 24` on lanes, the spec its routines' theorems state,
which `Rind/Keccak.lean` proves SymCrypt's KECCAK-f[1600].
`Rind/<Arch>/KeccakDispatch.lean` proves what rind's dispatch to the one-,
two-, four-, and eight-state routines computes, from those theorems and, on
x86_64 with AVX-512, from `Rind/X86_64/Keccak8Avx512.lean`'s proof of rind's
own eight-way Keccak-f, which `Shake8x` and ML-KEM's samplers run. That proof
is over `Rind/X86_64/Simd.lean`'s models of the AVX-512 intrinsics the kernel
calls and `Rind/X86_64/FunsExternal.lean`'s hand model of `set_row`, its one
store through a pointer: each round of its 25 vectors is `keccakRound` on
each state's lanes, by unfolding both, and its transposes transpose. Each
theorem assumes `RunsSha3`: rind's entry guard and CPU checks pass.

SLH-DSA's SHAKE sets hash many inputs of under a rate at once, each given in
parts. `Rind/X86_64/Shake4xAvx2.lean` proves rind's four-way AVX2 SHAKE256,
`low::x86_64::sha3_keccak4x_avx2::shake256`, and its AVX-512 VL copy, and
`Rind/X86_64/Shake8Avx512.lean` its eight-way one-block SHAKE256,
`sha3_keccak8_f1600::shake256`, around the eight-way permutation above:

- `keccak4x.shake256_spec`, `keccak4x.shake256_vl_spec`, `keccak8.shake256_spec`:
  given parts that agree in length across the inputs, whole 8-byte words,
  under SHAKE256's 136-byte rate in all, and, for the intrinsic rounds, FIPS
  202's round constants, each output is the first 32 bytes of SHAKE256 on its
  input's parts in turn.

`absorb` and `part` pack one word per input into each vector before padding
(`load_spec`). With AVX2 the 24 rounds are the inline assembly of
`sha3_keccak4x_avx2::permute`, registered in `RindIsa.Proven` as
`RindIsa/X86_64/KeccakPermute.lean`. `KeccakPermuteProof.lean` proves, over
RindIsa's x86_64 model, that the block leaves in the first five vectors the
first row of each state's lanes permuted by FIPS 202's Keccak-f[1600] (all
the digests read), writes only the vectors and the 832 bytes below RSP,
restores RSP, and leaks only its pointers (`KeccakPermuteCt.lean`):

- `KeccakPermuteRound.lean` checks one round by evaluating an abstract
  interpreter (`KeccakPermuteSim.lean`, proven sound) over symbolic lanes, by
  `decide +kernel`, and `nextT_eval` equates its result with `keccakRound`.
- `KeccakPermuteLoop.lean` runs that round 24 times through the block's loop,
  each round reading the buffer the previous one wrote, with RAX counting
  down and RDX stepping through the round constants.

`admin/assembly-wrapper-bindings` checks the Rust operands of `permute` and
`KeccakPermuteBinding.lean` names its entry layout, so `admin/prove` turns
`permute_correct` into `Generated/KeccakPermute.lean`'s theorem on the opaque
Rust call, through `sysv_x86_64_call.keccak`. `Shake4xAvx2.lean` discharges its
table hypothesis from the translated `CONSTANTS`. The AVX-512 VL rounds are
`keccakRound` on each state by unfolding `Rind/X86_64/Simd.lean`'s models of
the intrinsics (`Keccak4xAvx2.lean`). `Rind/X86_64/KeccakTranspose.lean`
proves the register shuffle, which `Keccak4xAvx2.lean` identifies with
a four-by-four transpose. `KeccakStore.lean` proves the complete registered
block transposes the first four words of four states, writes four consecutive
32-byte digests in little-endian order, preserves other memory and all
registers outside the first eight vector registers, and leaks only the
destination address.
`KeccakStoreBinding.lean` connects the Rust operands to that proof through
the same closed Keccak ABI rule. The eight-way kernel calls the block once
per half of its four input vectors.
No theorem assumes `RunsSha3`: the kernels' callers
pick them by CPU feature.

SLH-DSA is proven against `Rind/SlhDsa.lean`'s transliteration of FIPS 205
for every parameter set of its table 2 (`P ∈ all`): the SHA2 and SHAKE sets
at each security category, small and fast. Each proof is written once, in the
`Rind/X86_64/SlhDsa*.lean` files below. `admin/prove` replays them over
separate SLH-DSA translations for aarch64 and 64-bit portable. The dispatch
proofs include x86_64 without AVX2 and aarch64 without crypto instructions.
Portable shares aarch64's serial SHA-256 loop and inactive SHAKE kernels,
using portable Keccak-f for full and partial groups of four states. Each
target's `Axioms.lean` pins verification's panic freedom and the following
signature API theorems:

- `api_verify_spec` (`SlhDsaApi.lean`): `rind::slh_dsa::PublicKey::verify` is
  `slh_verify` (algorithm 24), over `verify_spec`:
  `mid::slhdsa::verify` is `slh_verify_internal` (algorithm 20) of the prefix
  and message. The API refuses a context over 255 bytes, and the mid layer
  refuses a public key or signature of another length.
- `api_sign_spec` (`SlhDsaSign.lean`): `KeyPair::sign` is the hedged
  `slh_sign` (algorithm 22) with `addrnd` the `n` bytes the system random
  source draws. It refuses a context over 255 bytes or a failed draw, over
  `key_pair_sign_internal_spec`: `slh_sign_internal` (algorithm 19).
- `api_generate_spec` (`SlhDsaSign.lean`): `KeyPair::generate` is
  `slh_keygen` (algorithm 21), `slh_keygen_internal` (algorithm 18) of the
  `3n` bytes the system random source draws, `SK.seed`, `SK.prf`, and
  `PK.seed` in turn, and refuses a failed draw.
- `from_secret_key_spec` (`SlhDsaSign.lean`):
  `mid::slhdsa::KeyPair::from_secret_key`, which `KeyPair::from_pkcs8` loads
  through, keeps a private key exactly when algorithm 18 makes it from its
  own seeds, and refuses others as `WrongLength` or `MismatchedPublicKey`.

Beneath them, `SlhDsaAddress.lean` proves `Address`'s setters and SHA-2
address compression (table 1 and figures 2 and 18); `SlhDsaHash.lean` the
keyed hashes `F`, `H`, `T_l`, and `PRF` one input at a time;
`SlhDsaDigits.lean` `to_int` and the WOTS+ message and checksum digits;
`SlhDsaChains.lean` WOTS+ public key recovery (algorithm 8), which hashes
the chains in lane groups, longest first; `SlhDsaVerify.lean` the climb to a
tree's root and FORS's indices and public key recovery (algorithm 17);
`SlhDsaHt.lean` hypertree verification (algorithm 13); `SlhDsaMessage.lean`
`H_msg`, `PRF_msg`, and the indices algorithms 19 and 20 read from the
digest; `SlhDsaTreehash.lean` TreeHash over a tree whose leaves come a group
of lanes at a time, which `SlhDsaFors.lean` (algorithm 16) and
`SlhDsaXmss.lean` (algorithms 6, 9, and 10) instantiate; and
`SlhDsaSign.lean` hypertree signing (algorithm 12), `sign_internal`, and key
generation's `top_root`. `Rind/SlhDsaTree.lean` holds the target-independent
address normal form and tree lemmas, `Rind/SlhDsaChainOrder.lean` the
counting sort's chain order, and `Rind/SlhDsaWots.lean` that the WOTS+
signature reconstructs the public key TreeHash computes while signing.

Each theorem takes as hypotheses that each hash's dispatch runs the routines
proven above (`Sha256Blocks`, `RunsSha512`, `RunsSha3`) and that the entry
guard returns. Aeneas cannot translate a parameter set's `Params` impl, so
each takes the set's constants (`Consts`) and that each key's `ByteArray`
impl is its byte array's (`IsBytes`). Aeneas translates
`mid::sha3::shake256_xn`, including the batch eligibility test, lane
selection and four-state fallback.
`SlhDsaShake.lean` proves absorption, padding, permutation and output stores
over that fallback. Aeneas translates the four- and eight-lane batch
adapters too, and `SlhDsaLanes.lean` proves both paths. The in-place path,
which a full batch of 32-byte outputs takes, flattens the outputs and
rechunks them by 32. `SlhDsaShake.lean`'s `in_place_views` proves that
writing the kernel's lanes back through those views writes the first
outputs, as the copying path does.
Aeneas translates the four- and eight-lane entry points and the check
for eight-lane support into each target's `SlhDsa/Kernels.lean`.
`SlhDsaGlue.lean` proves that dispatch selects the verified kernels
on x86_64 and declines both widths on AArch64 and portable.
`admin/prove` checks the x86_64 pointer operations against their Rust quotes.
Aeneas translates the eight-way SHA-256 finish too: its serial loop, the
x86_64 AVX2 path down to `compress`'s generated theorem, and the AArch64
four-lane path down to `compress_x4`'s generated contract.
`SlhDsaGlueSpec.lean` proves each against `sha256Finished`, and its `Glue`
holds only that x86_64's SHA extensions check returns. `SlhDsaLanes.lean`
proves that the SHAKE dispatch hashes each lane under `PartsAgree`, which
its caller establishes, and that `Hasher::thash` is `F`, `H`, and `T_l`
of each lane. The random draws are
hypotheses, outside the functional spec. A message is within the SHA-2
proofs' `maxInput`, less the bytes `H_msg`, HMAC, and the API's prefix add.

The portable backend's Keccak-f, which its SHA-3, ML-KEM, and ML-DSA run, in
`Rind/Portable/Keccak.lean`, over a translation of `low/portable/keccak.rs`
under `--cfg rind_portable`: `keccak_f1600_rc_spec`, `keccak4_f1600_rc_spec`,
and `keccak_nof4_f1600_rc_spec` give each routine over any round constants
that are FIPS 202's, and nothing of the CPU. Each round is `keccak_round`
written out, which `keccak_round_spec` proves by unfolding.
`Rind/Portable/KeccakDispatch.lean` states them as `Rind/<Arch>/KeccakDispatch.lean`
does, over `mid::sha3::RC`, with `generic::keccak8`'s eight states four at a
time, as on aarch64, and assumes `RunsSha3`, the entry guard alone.

On armv7, `hol-light/armv7/keccak_f1600_neon.ml` checks the release bytes of
OpenSSL's NEON permutation and wrapper, proving its 24-round public trace,
literal loads, scratch accesses, lane transfers, and AAPCS save and restore.
`hol-light/armv7/keccak_f1600_int.ml` checks the integer permutation's release
bytes, its 12 round pairs, two stack buffers, loop branch, and return copies.
Both proofs bound their instruction, state, and stack accesses and read the
round constants from the anchored release image. The Lean lane proofs in
`Rind/Armv7/Keccak.lean` cover the interleave and deinterleave arithmetic.
`Rind/Armv7/KeccakDispatch.lean` combines those lemmas with the generated
HOL Light contracts. It proves that both CPU paths permute one state or
the first N of four, preserving the rest. The shared SHA-3 and SHAKE proofs
use these results and the generic eight-state split. Coverage remains
`?` because the AArch32 model is unaudited.

ML-KEM's polynomial arithmetic, against FIPS 203 as SymCrypt's Lean spec
(`Rind/SymCrypt/MlKem.lean`, MIT) states it, and of rind's Rust the coding
below it and, on portable, armv7, aarch64 and x86_64 with AVX2 or without, the construction
above it for ML-KEM-512, ML-KEM-768, and ML-KEM-1024: the matrix sampling,
K-PKE, the key encapsulation, the decapsulation key parsing, and the API, with
ML-KEM-1024's eight-way matrix sampling on x86_64 with AVX-512 VBMI and VBMI2:

- `NTT_get`, `NTTInv_get` (`Rind/MlKem.lean`): Algorithms 9 and 10 compute
  the residues FIPS 203's Equations (4.12) and (4.13) define, and back;
- `forwardNtt_eq`, `inverseNtt_eq`, `mulcache_eq`, `basemul2Even_eq`,
  `basemul2Odd_eq` and their rank-3 and rank-4 kin, and `tomont3329_eq`
  (`Rind/S2nMlKem.lean`): the specs
  s2n-bignum's aarch64 ML-KEM routines' theorems state are FIPS 203's `NTT`,
  its `NTTInv` times 2^16, and its `MultiplyNTTs` times 2^-16;
- `avx2ForwardNtt_eq`, `avx2InverseNtt_eq`, `avx2Mulcache_eq`, and
  `pmulaccred0K3_eq` and its siblings: the same for the x86_64 routines, which
  keep FIPS 203's coefficients in the AVX2 order.

`admin/prove` translates ML-KEM in a pass of its own on each target, into
`Rind/<Arch>/MlKem/{Types,Funs}.lean`, in the namespace `rind.<arch>.mlkem`
under the target's, so an edit to it rebuilds only the proofs below, which
`open` that namespace, and not every proof of the target. That pass leaves
the rest of rind opaque, and reaches the target's translation for it, as the
HKDF and PBKDF2 pass does. It translates the error types, whose constructors it
builds, too. `admin/prove` drops the shared declarations after checking
that they match without doc comments and the proved slice inequality default.
`Rind/<Arch>/MlKem/FunsExternal.lean` gives SHAKE's padding byte, which the
target reads as a value, as the computation this pass calls.
On x86_64 and aarch64, `MlKem/AssemblyExternal.lean` keeps the opaque
polynomial routines beside the translated family types they use. The portable
family translates those operations directly. armv7 runs the portable backend's
ML-KEM Rust over its own Keccak-f, so `admin/prove` translates the same family
for armv7 and writes `Rind/Armv7/`'s boundary, routines, layout, and dispatch
proofs, and its entry guards' `Runs` (`Entry.lean`), from portable's by renaming
the target. Its copies of the shared proofs keep x86_64's SHA-3 dispatch
hypotheses (`RunsSha3`, with armv7's NEON check) and add the 32-bit length bound
armv7's constant-time compares take. The generated ARMv7 Keccak-f and compare
contracts rest on the unaudited AArch32 model, so its coverage is `?`.

ML-KEM's decompression, message coding, and CBD sampling, in
`Rind/X86_64/MlKemCoding.lean`, which `admin/prove` also writes for aarch64,
armv7, and portable. They are the same Rust for ML-KEM-512, 768, and 1024, and rest
on no axiom:

- `decompress_spec`: `mid::mlkem::decompress::<D, L>` writes FIPS 203's
  `Decompress_D(ByteDecode_D(bytes))`, each coefficient in `[0, q)`, for
  every `D` from 1 to 11 and `L = 32 * D` bytes, so for the 4, 5, 10, and 11
  bits a ciphertext's halves take;
- `from_message_bits_spec`: K-PKE's message, as a polynomial, is
  `Decompress_1(ByteDecode_1(m))`;
- `to_message_bits_spec`: the message K-PKE decrypts is
  `ByteEncode_1(Compress_1(f))` of a polynomial `f`, given Rust coefficients
  each in `[0, q)` and equal to `f`'s modulo `q` (`Holds 0 3328`), so its
  caller must show the coefficients canonical, not only congruent: `-1`
  stands for the same element as 3328 but does not meet it;
- `sample_cbd2_spec`, `sample_cbd3_spec`: `mid::mlkem::sample_cbd2` and
  `sample_cbd3` write FIPS 203's `SamplePolyCBD_2` and `SamplePolyCBD_3` of
  their bytes, each coefficient in `[-η, η]` (`Holds (-η) η`). Each sums
  bits with masked adds: `sample_cbd2` adds a byte's even bits to its odd
  bits, which `cbd2_byte` checks for all 256 bytes by `decide`, and
  `sample_cbd3` sums each field of a word at once, which `cbd3_field` shows
  carries nothing into the next field, by arithmetic rather than
  `bv_decide`.

`Rind/X86_64/MlKemGeneric.lean` proves that `low::generic::mlkem::compress`
writes FIPS 203's `ByteEncode_D(Compress_D(f))` for `D = 4, 5, 10, 11` and
coefficients in `[0, q)`, and, as aarch64's below, that `mlkem_frombytes`
writes each raw 12-bit field. The x86_64 extraction covers the Rust shared by
x86_64 without AVX2, armv7, and the portable backend.

On aarch64, where s2n-bignum has no routine for it, rind runs
`low::generic::mlkem`'s Rust for 12-bit unpacking, which
`Rind/Aarch64/MlKemGeneric.lean` proves, on no axiom: `mlkem_frombytes`
writes each raw 12-bit field, in `[0, 4096)`, so each coefficient is
`ByteDecode_12`'s modulo `q` but not yet reduced (`Holds 0 4095`); the
`mlkem_reduce` after it makes it canonical.
Ciphertext compression there is mlkem-native's NEON assembly, which HOL Light
proves, and `admin/prove bytes` checks rind's build of it, and of x86_64's
AVX2 compression, against the code those proofs list, and the constant table
statics it configures against the proofs' tables; which table a wrapper passes
is not part of that check.

`Rind/{Aarch64,X86_64}/MlKemCompressCt.lean` proves `VG.ConstantTime` for
each of the eight bodies in `verified-garbage/RindIsa/{AArch64,X86_64}/MlKemCompress.lean`
using the target's `Taint.lean` checker. Two completed runs agree on every
branch and memory address given the same input and output pointers, table
pointer where present, and on AArch64 the same stack pointer. All memory
bytes and vector registers may differ. Only NEON's 4- and 5-bit routines
branch, both on a counter initialized to four.

As in VG, the model faults if a doubling multiply saturates, which requires
both inputs to be the most negative signed lane value. The 4-, 10- and
11-bit routines build their multipliers (`0x09d8`, `0x275f6ed0`, `0x4ebedda0`)
from immediates. The 5-bit routine loads its multiplier from the table
at X2. Rind's `COMPRESS_D5_TABLE` supplies `0x013b` in every lane. The
theorem excludes faulting runs with other tables.

The traces end before the ABI return to the caller's public address.
`admin/prove lean` compares the release bytes including that return and
AVX2's preceding `vzeroupper`. `admin/prove vg` cosimulates the instructions
and branch conditions registered through `RindIsa/Proven.lean`. BINSEC
checks the Rust calls in `decaps_rind`'s re-encryption through
`kpke_encrypt` on both targets.

`Rind/Aarch64/MlKemRoutines.lean` derives its contracts from one generated
axiom per wrapper in
`low::aarch64::mlkem`: s2n-bignum's NTT, inverse NTT, mulcache, base
multiplication for ranks 2, 3, and 4, reduction, Montgomery conversion, 12-bit
packing, and rejection sampling, and mlkem-native's compression to 4, 5, 10,
and 11 bits, the widths a ciphertext's halves take. The zeta tables the
theorems assume are not trusted: `admin/prove` writes s2n-bignum's from its HOL Light sources into `MlKemTables`, and the
kernel checks rind's against them. The rejection sampler's 4096-byte table,
too long a literal for Lean, is the exception: its wrapper stays opaque, and
`admin/prove` checks the table's text is s2n-bignum's. The specs after the
axioms state each routine in FIPS 203's terms.

`Rind/X86_64/MlKemRoutines.lean` does the same for x86_64 with AVX2
(`HasAvx2`), where `low::x86_64::mlkem`'s dispatching wrappers are translated
and each generated axiom covers the AVX2 routine a wrapper calls, including s2n-bignum's NTT,
inverse NTT, mulcache, base multiplication for ranks 2, 3, and 4, reduction,
12-bit packing and unpacking, and reordering, and mlkem-native's compression
to 4, 5, 10, and 11 bits.
The rejection sampler's axiom is about s2n-bignum's routine called with its
table, which stays opaque. The kernel checks rind's `Q_DATA` against s2n-bignum's
`qdata_full`, which `admin/prove` writes into `X86_64/MlKemTables`, and
`admin/prove` checks the rejection table's text as on aarch64. Each routine
takes its arrays as `MlkemPoly`, `MlkemMulCache`, or `QData`, whose types
align them to 32 bytes, so the axioms' alignment premise holds for every safe
call. The AVX2 routines keep a polynomial in the NTT
domain in their own order, so the specs state it in the layout `avx2Layout`
(`LHolds`): the forward NTT writes it, the inverse NTT reads it, and 12-bit
packing and unpacking read and write it, which is FIPS 203's `ByteEncode_12`
and `ByteDecode_12` because s2n-bignum's reordering is the same permutation
(`avxUnorder_eq`).

`Rind/X86_64/MlKemPortable*.lean` prove, on no axiom, the Rust port of
mlkem-native's portable C arithmetic in `low::generic::mlkem_poly`, which
x86_64 runs when the AVX2 check returns no token, as armv7 and the portable
backend do, keeping FIPS 203's coefficient order: the Barrett and Montgomery
reductions and scaled field multiplication over FIPS 203's field, the
polynomial reduction and Montgomery conversion, `mlkem_ntt_spec` (FIPS 203's
`NTT`, each coefficient within 22327 of 0, inside s2n-bignum's 23594, by a
bound that grows each layer), `mlkem_intt_spec` (its `NTTInv` of coefficients
times 2^-16), `mlkem_mulcache_compute_spec`, `mlkem_basemul_k2_spec`,
`mlkem_basemul_k3_spec`, and `mlkem_basemul_k4_spec` (two, three, or four
`MultiplyNTTs` summed, times 2^-16, through one loop whose `i32` sums of at
most eight products stay below 2^30), `mlkem_tobytes_spec` (`ByteEncode_12`),
and `mlkem_rej_uniform_vartime_spec`, which keeps the candidates s2n-bignum's
routine keeps (`rejOut`). The loops are counted rather than zipped or
chunked, which Aeneas's translation takes. Each NTT layer runs its blocks a
chunk at a time and each block's butterflies a tile at a time, so LLVM
vectorizes it within blocks, which made decapsulation faster than the zipped
loops did on x86_64, without AVX2 and on the portable backend (armv7 is
unmeasured); the layer proofs hold for any chunk of whole blocks (a multiple of
twice the block's half) dividing 256 and any tile dividing the block's half.

`Rind/<Arch>/MlKemLayout.lean` gives every target's routines one set of names:
`Simd`, what the CPU needs (on x86_64 that the AVX2 check returns, with AVX2
or without, and nothing on aarch64 or portable); `lay`, where a coefficient in the NTT
domain sits (`avx2Layout` on x86_64 with AVX2, and otherwise FIPS 203's own
order); `NHolds` and its kin, the specs in that order; and a `poly_*_spec` per
routine. So the construction's proofs above it are written once, in
`Rind/X86_64/`, and `admin/prove` writes aarch64's, armv7's, and portable's copies, dropping the lines
between `-- BEGIN x86_64` and `-- END x86_64` that only x86_64's translation
needs, and x86_64's hypothesis that its AVX-512 probe answers for a rank-4
matrix (`Probes8x`). Each proof is over a parameter set `ps`, and unrolls
FIPS 203's loops over the rank `k` by cases. `Rind/X86_64/MlKemPoly.lean` lifts the routines to `mid::mlkem`'s
vectors: the NTT, mulcache, inverse NTT, dot product, reduction, 12-bit
coding, and coefficient-wise sums and differences. The following proofs use
the contracts of the routines and sponge on each backend. On x86_64 and
aarch64 these include axioms for the assembly they call. On portable, Lean
proves the contracts over the Rust translation with no additional axioms.

`kpke_decrypt_fips` (`Rind/X86_64/MlKemPke.lean`): on all four targets,
`DecapKey::kpke_decrypt` is FIPS 203's `K-PKE.Decrypt` (Algorithm 15) for
each parameter set. Aeneas does not translate a set's
`Params` impl, so the theorem takes it as a parameter, and `IsSet` states what
the set's is: its constants, and its types' `FixedArray` impls those of
arrays.

`sample_poly_cbd_spec` (`Rind/X86_64/MlKemCbd.lean`, which `admin/prove` also
writes for aarch64, armv7, and portable): `mid::mlkem::sample_poly_cbd` with η of 2 or 3 writes
FIPS 203's `SamplePolyCBD_η(PRF_η(σ, N))` into each polynomial it fills, `N`
counting up from its first, each coefficient in `[-η, η]`, hashing up to eight
inputs at once, through `shake256_batch_spec` for η = 2 and the eight-lane
`shake8x_squeeze_spec` for η = 3.

`kpke_encrypt_fips` (`Rind/X86_64/MlKemEncrypt.lean`): on all four targets,
`Decoded::kpke_encrypt` is FIPS 203's `K-PKE.Encrypt` (Algorithm 14) for
each parameter set, given a `Decoded` whose `t̂` and transposed matrix are those the
encapsulation key encodes (`DecodedHolds`). `kpke_encrypt_spec` states the ciphertext from rind's side, and
`encrypt_eq` unrolls the spec's loops to the same terms.

`decoded_new_spec` (`Rind/X86_64/MlKemSample.lean`): on all four targets,
`Decoded::new` of an encapsulation key decodes `t̂` and samples the
transposed matrix as `DecodedHolds` states, so `kpke_encrypt_fips` holds of
the key's bytes. With AVX2 or on aarch64 it also uses s2n-bignum's rejection
sampling axiom. It returns `DecodedHolds` when FIPS 203's `SampleNTT` finishes on every matrix
input (`Halts`), and diverges without failing or panicking otherwise. `sample_ntt_spec`
covers `sample_ntt` for every rank: on x86_64 a rank-4 matrix runs the
eight-way sampler `sample_ntt_fips` below proves where the CPU has AVX-512
with VBMI/VBMI2, eight-way SHAKE128 squeezing (`shake128_8x_squeeze_spec`)
followed by separate rejection sampling where it has AVX-512 F and VL without
VBMI/VBMI2, and the four-way sampler on each half where it does not
(`samples8x_fallback`), so there it assumes the CPU's AVX-512 probe answers
(`Probes8x`). The four-way
sampler hashes four polynomials at a time through `shake128x4_squeeze_spec` and the
rest one at a time, takes each one's first three blocks through the rejection
sampler and then a block at a time through `tail_case`, and writes SHAKE128's
first 256 12-bit candidates below `q`. `sampleNTT_eq` (`Rind/MlKemSample.lean`)
shows, with no Rust, that those are `SampleNTT`'s, through the spec's
incremental sponge. `tail_case`'s proof and the inputs' layout are in
`Rind/X86_64/MlKemTail.lean`, which `admin/prove` also writes for aarch64, armv7, and portable,
since x86_64's eight-way sampling below runs them too.

`sample_ntt_fips` (`Rind/X86_64/MlKemSample8x.lean`): on x86_64 with AVX-512
F, BW, VL, VBMI, and VBMI2 (`RunsMlKem8x`) and with the SHA-3 entry guard and
dispatch hypotheses (`RunsSha3`), `sample_ntt` writes ML-KEM-1024's matrix or
its transpose. Polynomial `4i + j` is FIPS 203's `SampleNTT(ρ ‖ j ‖ i)`, or
`SampleNTT(ρ ‖ i ‖ j)` for the transpose, when `SampleNTT` finishes on every
input, and diverges without failing or panicking otherwise. The
proof uses s2n-bignum's Keccak-f axiom for the tails. It samples eight
polynomials at a time on
`low::x86_64::mlkem_sample_poly_ntt_8x`, which `sample_poly_ntt_8x_avx512_spec`
proves: it lays each padded input into the eight-way Keccak-f's vectors,
whose proof `Rind/X86_64/Keccak8Avx512.lean` gives, and of each of three
blocks keeps the 12-bit candidates below `q`, 32 at a time, through
`VPERMB`, `VPSRLVW`, `VPCMPUW`, and `VPCOMPRESSW` over `Rind/X86_64/Simd.lean`'s
models and `Rind/X86_64/MlKem/AssemblyExternal.lean`'s hand models of its load and
stores, then hands back each tail's state, from which `tail_case` fills the
rest. Without VBMI/VBMI2 it falls back to eight-way SHAKE128 squeezing on
AVX-512 F and VL and four at a time otherwise, over s2n-bignum's AVX2
rejection sampling, whose HOL Light theorem
`Rind/X86_64/MlKemRoutines.lean` restates, or without AVX2 the proved
portable Rust sampler, and `samples8x_any`
(`Rind/X86_64/MlKemSample.lean`) composes the two.

`kpke_keygen_fips` (`Rind/X86_64/MlKemKeygen.lean`): on all four targets,
`DecapKey::kpke_keygen` is FIPS 203's `K-PKE.KeyGen` (Algorithm 13) for
each parameter set, and the encapsulation key it returns holds its bytes,
their hash, and the decoded form `kpke_encrypt_fips` takes (`EkHolds`). It uses
the same sampling contracts, returning `K-PKE.KeyGen` when `SampleNTT` finishes
on every matrix input and diverging without failing or panicking otherwise. `mul_add_spec` and `transpose_spec` state
`Coeffs::mul_add` and `Coeffs::transpose`, and `keygen_eq` unrolls the spec's
loops to the same terms. On x86_64 and aarch64 it covers both of `kpke_keygen`'s bodies
for ML-KEM-768: a CPU with AVX2 but not AVX-512 VL (`HaveAvx512Vl`) on x86_64,
or with SHA3 instructions (`HaveSha3::check`) on aarch64, runs
`kpke_keygen_interleaved`, which squeezes each matrix row's three SHAKE128
lanes beside the noise's SHAKE256 and `H(ek)`'s SHA3-256. Apple runs the
four lanes as two SHA3 pairs. `kpke_keygen_interleaved_spec`
shows it returns what the plain body does, over
`Rind/X86_64/MlKemKeygenRow.lean`'s specs (copied to aarch64) for each row's
lanes.

`Rind/X86_64/MlKemKem.lean` composes them to FIPS 203's internal functions
for each parameter set on all four targets, where rind's arithmetic runs:
`encaps_rind_fips` and `decaps_rind_fips` state `EncapKey::encaps_rind` as
`ML-KEM.Encaps_internal` (Algorithm 17) and `DecapKey::decaps_rind` as
`ML-KEM.Decaps_internal` (Algorithm 18), the latter over the constant-time
compare's contracts (derived from generated axioms in `Rind/X86_64/CtEqual.lean`,
`Rind/Aarch64/CtEqualBindings.lean`, and `Rind/Armv7/CtEqual.lean`, and
`Rind/Portable/CtEqual.lean`'s proof over hand models) and
`ct_copy_spec`; and the
entry points each `Params` method calls reach them: `decaps_mitigated_fips`,
for a key that holds its decoded form, as every key rind's arithmetic makes
does, and, on every CPU whose VG check returns (`VgEncapsChecks`), where x86_64's
AVX2 check returns (`Simd`), `encaps_mitigated_fips` and `MlKemKem.parse_mitigated_fips`, which accepts a key exactly when FIPS
203's encapsulation key check (`Encaps.KeyCheck`, section 7.2) does. Where
VG's encapsulation runs, for ML-KEM-768 on every x86_64 CPU and on aarch64
CPUs with the SHA-3 instructions, the two compose VG's contracts in
`Rind/<Arch>/VgMlKem.lean` with `Rind/VgMlKemSpec.lean`, which proves VG's
FIPS 203 spec SymCrypt's at ML-KEM-768 (`ekCheck_eq`, `encapsInternal_eq`),
and encapsulation falls back to rind's arithmetic where VG's `SampleNTT`
reaches its bound; elsewhere they run rind's (`parse_rind_fips`). Over rind's
own arithmetic, `parse_mitigated` refuses a key failing the modulus check
before sampling, whether or not `SampleNTT` would finish, and returns a key
passing it exactly when `SampleNTT` finishes on every matrix input (diverging
without failing or panicking otherwise). VG's check samples nothing.
For encapsulation, `sampleNTT_halts` takes the bounded loop's iteration count
as a witness for `Halts`. `sampleMatrix_halts` lifts this to every matrix entry
and `encapsInternal_halts` to the transpose sampled from the key. If any
sample diverges, VG cannot return a ciphertext and rind's fallback diverges
without failing or panicking.

`Rind/X86_64/MlKemDecapKey.lean` covers a decapsulation key from outside
rind, FIPS 203's encoding `dk`: `MlKemDecapKey.parse_mitigated_fips` states
that `DecapKey::parse_mitigated`, which `Params::parse_decap_key` runs,
accepts it exactly when it passes the decapsulation input check
(`Decaps.KeyCheck`, section 7.3), the encapsulation key check on the `ek` it
holds, and the same modulus check on `dkPKE`, which FIPS 203 does not ask for
but Wycheproof holds such a key to (`Accepted`); `from_bytes_mitigated_fips`,
that `DecapKey::from_bytes_mitigated`, the input check alone that rind's
ACVP unit tests check, accepts it exactly when `Decaps.KeyCheck` does; and
`decaps_parsed_fips`, that `decaps_mitigated` of the key either returns is
FIPS 203's `ML-KEM.Decaps` (Algorithm 21) on `dk`. `from_bytes_mitigated` checks
`H(ek)` before sampling the matrix, returning `None` on a bad hash
unconditionally; `parse_mitigated` runs its two modulus checks first and then
calls `from_bytes_mitigated`, returning `Err(MismatchedPublicKey)` on a bad
hash before sampling. Both return the decoded key when `SampleNTT` finishes on
every matrix input, and diverge without failing or panicking otherwise.
`encode_spec` states that `DecapKey::encode`, which `as_bytes` runs, writes
`dkPKE ‖ ek ‖ H(ek) ‖ z`. Key generation and decapsulation, which
`DecapKey::decode` serves, are here too, on every CPU whose check for VG's
`KeyPair` returns: `MlKemDecapKey.keygen_mitigated_fips` states
`keygen_mitigated` as `ML-KEM.KeyGen_internal` (Algorithm 16, from the seed
`d ‖ z`), through VG's key generation where it runs, for ML-KEM-768 on x86_64
with AVX-512, whose key `decode … false` splits into fields with no decoded
form (`decode_any_spec`), and through rind's arithmetic elsewhere or where
VG's `SampleNTT` reaches its bound. `decaps_undecoded_fips` states
`decaps_mitigated` of a key without its decoded form as
`ML-KEM.Decaps_internal` on its encoding: through VG's decapsulation where it
runs, and otherwise through `decode … true` and rind's arithmetic, returning
`Decaps_internal` when `SampleNTT` finishes on every matrix input and diverging
without failing or panicking otherwise. Both compose VG's contracts with
`keyGenInternal_eq` and `decapsInternal_eq`. As for encapsulation,
`keyGenInternal_halts` and `decapsInternal_halts` show that VG can return a
result only if all nine samples finish, even for implicit rejection. `decaps_parsed_fips` covers
either kind of key that holds `dk` (`DkHolds`, whose encapsulation key holds
its decoded form or none, `EkHas`).

Aeneas does not translate the layer above those entry points: `high::kem`'s
`Algorithm` trait and generic keys, and `mid::mlkem`'s `FixedArray`, `Vector`,
and `Params` impls, whose `algorithms!` impls hold each set's constants and
the MXCSR mitigation, all require auto traits whose built-in impls it cannot
translate. `Rind/X86_64/KemModel.lean`, which `admin/prove` also writes for
aarch64, armv7, and portable, models that Rust by hand and quotes it, and `admin/prove` checks the
quote and that no translated function calls a `Params` method.
`Rind/X86_64/MlKemApi.lean` proves the API over it on all four targets,
for each set's impl (`params ps`):
`DecapsulationKey::from_seed`, `generate`, and `new` return a key that holds
the decapsulation key it encodes (`KeyHolds`), and `decapsulate` is
`ML-KEM.Decaps` on it (`decapsulate_fips`), where x86_64's AVX2 check returns, with AVX2 or without
(`Simd`), on
every CPU whose check for pyca/verified-garbage's key generation and
decapsulation returns (`VgKeyPairChecks`), through VG's routines where they
run. The API refuses invalid inputs before sampling. Whenever a matrix must
be sampled, including for decapsulation with no decoded form, it returns
FIPS 203's result exactly when every `SampleNTT` finishes and diverges without
failing or panicking otherwise. The public key a generated key holds
keeps its bytes and hash, and its decoded form only where VG's encapsulation
does not run: `DecapKey::encapsulation_key` drops it where VG encapsulates,
and decapsulation reads only the key's own. `EncapsulationKey::new`,
`encapsulate`, and `Message::encapsulate` are the encapsulation key check and
`ML-KEM.Encaps` on every CPU whose VG check returns (`VgEncapsChecks`), for
each parameter set; a key VG's check parsed holds neither its hash nor its
decoded form (`EkHas`).

`Rind/MlKemCoding.lean` states what they need of the spec, with no Rust:
`ByteEncode_bit`, `ByteDecode_get`, and `SamplePolyCBD_get` give each bit or
coefficient of FIPS 203's `ByteEncode`, `ByteDecode`, and `SamplePolyCBD`,
which the spec writes as loops, and `Compress_val` and `Decompress_val` give
`Compress` and `Decompress`, which it writes as rounded rationals, as
quotients of naturals. K-PKE calls them, and so do x86_64's routine specs.

X-Wing's construction on x86_64, aarch64 and the portable backend, against
draft-connolly-cfrg-xwing-kem as rind pins it, transliterated in
`Rind/XWing.lean` over SymCrypt's FIPS 202 and FIPS 203 specs, in
`Rind/X86_64/XWing.lean`, which `admin/prove` also writes for aarch64 and portable.
Aeneas cannot translate `mid::xwing`'s keys or `impl Algorithm for XWing`,
which are generic over `MlKem768: Params`, so
`Rind/X86_64/XWingModel.lean` models them over the translated combiner,
ciphertext split, SHAKE256 sponge, and X25519 wrappers
(`PrivateKey::from_array`, `PublicKey::from_array`, and
`diffie_hellman_unchecked`, which `Rind/X86_64/X25519.lean` states), and
takes ML-KEM-768's key type and methods as a structure `M`. The theorems take
ML-KEM-768 as contracts on `M`, hypotheses no axiom states, so they hold
whichever backend runs it: `KeygenHolds` (key generation from `d ‖ z` holds
FIPS 203's `ML-KEM.KeyGen_internal`), `PublicHolds` (its encapsulation key
and that key's bytes), `FromBytesHolds` (parsing accepts exactly the keys
`Encaps.KeyCheck` does), `EncapsHolds` (`ML-KEM.Encaps_internal`), and
`CiphertextHolds` and `DecapsHolds` (`ML-KEM.Decaps_internal` of every
1,088-byte ciphertext). All three proofs assume the entry guards in `Runs`
and `RunsSha3`. The assembly targets use `cpuX25519Base o` for key expansion
and encapsulation's `ct_X`, and `cpuX25519 o` for a peer share, under
`CurveIfma o` and `CurveIfmaLadder o` respectively. At both word widths, portable
uses dalek's `mul_base_clamped` for public shares (fixed-base Edwards
multiplication followed by conversion to Montgomery form) and
`mul_clamped` for peer shares (the Montgomery ladder). Both implement
RFC 7748 without a CPU probe.

- `xwing_generate` and `xwing_from_seed`: the key keeps its seed and is the
  draft's `expandDecapsulationKey` of it (`Expands`): ML-KEM-768's key from
  SHAKE256's first 64 bytes, and the X25519 scalar and public key from the
  next 32;
- `xwing_public_key` and `xwing_encapsulation_key_bytes`: its encapsulation
  key's 1,216 bytes are `GenerateKeyPairDerand`'s, `pk_M ‖ pk_X`;
- `xwing_parse_encapsulation_key`: a key of another length than 1,216 bytes
  is refused, and one of that length is accepted exactly when its ML-KEM-768
  half passes FIPS 203's modulus check, with any X25519 half;
- `xwing_encapsulate`: for the 64 bytes the random source drew, the secret
  and ciphertext are `EncapsulateDerand`'s, and a failed draw is refused;
- `xwing_parse_ciphertext`: exactly the 1,120-byte ciphertexts parse;
- `xwing_decapsulate`: every ciphertext decapsulates to the draft's
  `Decapsulate`, small-order X25519 shares included;
- `combiner_spec`: the combiner hashes exactly
  `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel`, with the transmitted `ct_X` and
  `pk_X` bytes.

`Rind/X86_64/XWingApi.lean`, which `admin/prove` also writes for aarch64 and portable,
discharges the ML-KEM-768 contracts with `MlKemApi`, `MlKemKem` and
`MlKemDecapKey`. All three axiom ledgers pin the five public operations.
The three timed in `rind-bench/benches/xwing.rs` use `rind::kem::XWing`.
TLS's `X25519MLKEM768` concatenates shares and secrets separately.

- `keygen` covers the random draw, SHAKE256 expansion, the X25519 base
  point and construction of the cached public key. A failed draw returns
  before sampling. `from_seed` checks the length and expands the same way,
  preserving even an all-zero seed. Both return the draft's key exactly
  when FIPS 203's nine matrix samples finish, and otherwise diverge without
  failing or panicking. A successful bounded VG key generation witnesses
  all nine finite prefixes. If VG reaches its bound, rind samples from the
  same seed.
- `encapsulate` exports the cached key and reparses the 1,216 bytes before
  drawing randomness. `parse_encapsulation_key` checks length and the ML-KEM
  modulus. VG leaves the key unhashed and undecoded. The other path samples
  the matrix after the checks and diverges if sampling never finishes.
  Encapsulation uses the base point for the ephemeral public key, the ladder
  for the peer share and SHA3-256 for the combiner.
- `decapsulate` exports and reparses the 1,120 ciphertext bytes, uses the
  loaded key and the peer-share ladder, and covers implicit rejection and
  small-order shares. It does not expand the seed again.

The cached key invariant `KeyAs` includes `DecapAs` and `EkAs`. Both carry
`ParseHalts` for the encoded ML-KEM key. Its last 32 bytes are key
generation's matrix seed, and transposing swaps the same nine indices.
Thus neither timed operation on a generated key assumes fresh samples
finish, even if the parser discards the decoded matrix or a bounded VG
call falls back to rind. The timed encapsulation proof is specific to keys
with this invariant. The parser theorem also covers arbitrary received keys.
On the non-VG path its sampling premise and the returned modulus check
supply `ParseHalts` for the parsed key. A VG parse alone establishes no
such fact.

`VgKeyPairChecks` and `VgEncapsChecks` ask that the two selectors return.
Both selectors are opaque on x86_64. The first selects VG with AVX, AVX2
and AVX-512 F, BW and VL.
A decoded key uses rind's arithmetic directly. An undecoded key first tries
VG where available. The second always returns a token for VG's modulus
check and encapsulation on x86_64. `Rind/Aarch64/XWingDispatch.lean`
shows that aarch64 never uses VG for key generation or decapsulation and
selects it for parsing and encapsulation exactly with SHA3. On portable, `MlKemApi.portable_dispatch .ML_KEM_768`
discharges both checks with `none`. The arithmetic,
Keccak, X25519 and VG contracts have the same object-code and model
boundaries as the individual proofs above.

Ed25519 on x86_64 and aarch64, from the signature API's `ed25519::KeyPair`
and `ed25519::PublicKey` to s2n-bignum's routines and the SHA-512 proof above, in
`Rind/X86_64/Ed25519.lean`, and for verification in
`Rind/X86_64/Ed25519Verify.lean`, which checks a multiple of RFC 8032's
equation with half-size scalars, both of which `admin/prove` also writes for
aarch64. On x86_64 these assume `NoCurveIfma`, that the CPU lacks AVX-512
IFMA, and `ed25519_public_key_new` also assumes `NoAvxIfma`, since a loaded
public key verifies on the re-encoded AVX-IFMA routines where the CPU has
them, which `ed25519_public_key_new_avx_ifma` below covers:

- `ed25519_generate`: the key pair's seed is the 32 drawn bytes, and a failed
  draw is refused;
- `ed25519_from_seed_and_public_key`: a seed that is not 32 bytes is refused,
  so is a public key that is not the seed's, and otherwise the key pair's
  seed is the seed;
- `ed25519_sign`: the signature's bytes are RFC 8032's PureEd25519 signature
  of the message under the seed;
- `ed25519_key_pair_public_key`: the public key's bytes are RFC 8032's public
  key of the seed;
- `ed25519_public_key_new`: a public key is refused unless it is 32 bytes,
  refused if its low 255 bits are one of libsodium's seven small-order
  y-coordinates, refused unless it encodes a point of the group, and
  otherwise its `verify` accepts exactly the signatures `ed25519Verifies`
  accepts with that point: 64 bytes, S below L, and R the encoding of SB - kA,
  for k the hash reduced mod L, rind's cofactorless check;
- `ed25519_key_pair_verify`: a key pair's public key verifies the same way,
  with its point the base point times its secret scalar.

The spec, in `Rind/Ed25519.lean`, is RFC 8032 over HOL Light's
`edwards25519_group`, whose multiplication and power transliterate HOL Light's
`edwards_add` and `group_pow`, with s2n-bignum's `ed25519_encode` and
`ed25519_decode` of its points. `Rind/Ed25519Group.lean` proves they are the
addition and multiples of the twisted Edwards group in `Rind/Edwards.lean`,
with no axiom. Each theorem assumes `Runs` and `RunsSha512`. Messages must
be shorter than 2^32 bytes on armv7 and 2^64 - 64 bytes elsewhere.
On x86_64 the two verification proofs use `Rind/X86_64/Ed25519Msm`'s
Straus loop over s2n-bignum's proven point routines on every CPU. `Rind/X86_64/Ed25519Msm.lean`
proves that multiplication, `low::generic::edwards25519_msm`, computes
`[b]B + [s0]P0 + [s1]P1` over the contracts of s2n-bignum's
`edwards25519_epadd`, `edwards25519_epdouble`, and `edwards25519_pdouble`,
given in each target's `S2nCurve25519.lean`: on x86_64 for them and their `_alt`
twins, and on aarch64 for the `_alt` twins it runs under the plain names, as
for `bignum_mul_p25519`, which turns a key into extended coordinates. Its static
tables of `B`'s and `[2^128]B`'s odd multiples checked in the kernel and its
recoding's sum from `Rind/X86_64/Naf.lean`. `Rind/Ed25519Group.lean` proves
the group's orders: every point times 8L, and the base point times L, is the
identity. From them its `half_size_iff` proves
that the half-size check accepts exactly what `ed25519Verifies` does, and
`Rind/X86_64/HalfSize.lean` proves that `mid::half_size::split` returns
`u ≡ v k (mod 8L)` with `v` odd and below 2^128.
`ed25519_key_pair_verify` takes the base point's multiples to be points of the
group from `Rind/Ed25519Group.lean`'s `edOnCurve_pow`. The `ed25519` module calls no function pointer, so these theorems are
about its translation, with no hand model.

Ed25519 on armv7, from the same API to curve25519-dalek's serial 32-bit
backend, in the same six theorems, in `Rind/Armv7/Ed25519.lean`, which
follows x86_64's above `mid::ed25519`, whose portable code calls dalek. It
hashes through `Rind/X86_64/Sha512Context.lean`'s proof of SHA-512's
context, which `admin/prove` writes for armv7. `RunsSha512` assumes the
entry checks pass and CPU feature detection returns. Each input slice must
fit in 32 bits, as the two generated axioms for `armv7/sha512_armv4.ml`
require. A context can hash more than that across multiple updates.
`Point::from_bytes`
decodes with dalek's lenient `decompress` after refusing a y at or above p
and an x of zero with the sign bit set, and the theorems prove those checks
make it `edDecode`. They use the theorems `Rind/Armv7/Dalek.lean` derives
for the dalek functions each calls, which
[curve25519-dalek's proofs](#curve25519-daleks-proofs) describes, and those
that hash on the generated axioms for the two SHA-512 theorems.

Portable Ed25519 uses those six theorems over the same signature API.
`admin/prove` translates its callers separately from the hash, leaving
dalek's point type and operations external. It instantiates that translation
with both serial backends in `Rind/Portable/Edwards` (64-bit) and
`Rind/Portable/Edwards32` (32-bit), over `Rind/Portable/Sha512Compress.lean`.
The 32-bit microcontroller translation in `Rind/Mcu/Edwards` uses the
32-bit backend and `Rind/Mcu/Sha512Rolled.lean`. Each target's `Axioms.lean`
checks that only Lean's own axioms and BAIF's `RustAx.subtle` are needed.
The entry guard and random source are explicit hypotheses.

Ed25519 on x86_64 CPUs with AVX-512 IFMA, from the same API to
pyca/verified-garbage's key-pair derivation, signing, and verification, in
`Rind/X86_64/Ed25519Ifma.lean`. `Rind/VgEd25519.lean` proves the routines'
specifications agree with Rind's RFC 8032 specification. It interprets
extended coordinates in the affine group, checks canonical decoding
including the sign of zero, and relates the reduced-challenge verification
equation to the encoding of the computed point. Each theorem
assumes `CurveIfma (some t)`, that the IFMA check returns a token:

- `ed25519_generate_ifma`: the key pair's seed is the 32 drawn bytes, and a
  failed draw is refused;
- `ed25519_from_seed_and_public_key_ifma`: a seed that is not 32 bytes is
  refused, so is a public key that is not `ed25519PublicKey` of the seed, and
  otherwise the key pair's seed is the seed;
- `ed25519_sign_ifma`: the signature's bytes are `ed25519Sign` of the message
  under the seed;
- `ed25519_key_pair_public_key_ifma`: the public key's bytes are
  `ed25519PublicKey` of the seed;
- `ed25519_public_key_new_ifma`: a public key is refused unless it is 32
  bytes, refused if its low 255 bits are one of libsodium's seven small-order
  y-coordinates, refused unless it encodes a point of the group, and
  otherwise its `verify` agrees with `ed25519Verifies` for the decoded point;
- `ed25519_key_pair_verify_ifma`: a key pair's public key verifies the same
  way.

Each rests on the axiom of the VG routine it calls, in
`Rind/X86_64/VgCurve25519.lean`, and proves rind's glue: that a key pair
keeps the digest and public key VG's key-pair derivation wrote, so signing's
precondition, that they are some seed's, holds, and key loading's checks,
which run rind's s2n-bignum decoding on every CPU. Each with a key pair
assumes it came from those two constructors (`VgKeyPairOf`); the
constructors and `ed25519_public_key_new_ifma` assume `Runs`, and
`ed25519_public_key_new_ifma` also that the entry guard holds, which
the theorems above take from `RunsSha512`. The IFMA theorems take messages of any length.

On x86_64 CPUs with AVX-IFMA and not AVX-512 IFMA, a key loaded from its
bytes verifies on rind's re-encoding of VG's verification, in
`Rind/X86_64/Ed25519AvxIfma.lean`: `ed25519_public_key_new_avx_ifma` states
what `ed25519_public_key_new_ifma` does, assuming `NoCurveIfma` and
`AvxIfma (some t)`, that the AVX-IFMA check returns a token, and rests on
`avx_ifma_ed25519_verify_spec` in `Rind/X86_64/AvxIfmaCurve25519.lean`. Key
pairs there sign and verify on rind's own arithmetic, as the theorems above
state.

AES-128, AES-192, and AES-256 on x86_64's AES-NI and SSE2 paths and on
both aarch64 paths, from `cipher::Aes` and the
header-protection API's `HeaderProtectionKey` to rind's key expansion and
block cipher in `Rind/X86_64/AesQuic.lean` and `Rind/X86_64/AesCipher.lean`, over each target's
`Rind/<Arch>/AesKey.lean`:

- `aes_new`: a `cipher::Aes` key that is not the algorithm's length is
  refused, and otherwise the key holds FIPS 197's round keys for its bytes,
  as Vale's `key_to_round_keys_LE` lays them out;
- `aes_encrypt_block`: the block becomes Vale's `aes_encrypt_LE` of it under
  the key;
- `aes_header_new`: the same for `aead::quic::AES_128` and `AES_256`, whose
  keys reach `Aes::new` through the dispatch `Rind/X86_64/QuicDispatch.lean`
  models;
- `aes_header_mask`: the mask is RFC 9001's, the first five bytes of that
  cipher of the sample.

Each `AesKey.lean` also proves the decryption key `AesDecKey`, which AES-KW
unwraps with, against FIPS 197's equivalent inverse cipher, which
`Rind/AesInverse.lean` transliterates since Vale's spec only encrypts:

- `dec_key_new_mode_spec` proves that a key of the algorithm's length
  holds the forward round keys on SSE2. On the AES instructions it holds
  `KeyExpansionEIC`'s round keys in reverse.
  On AArch64 without crypto, VPAES uses its own encoding of the reversed
  decryption schedule, as `Rind/Aarch64/VpaesSetKey.lean` proves.
- `aes_decrypt` proves that each backend computes `EqInvCipher`.

On AArch64 with the crypto extension, `Rind/Aarch64/AesBlock.lean`
proves the six single-block programs store the round fold used by
`AesKey.lean` and the three in-place inverse schedule programs write
`eqInvRoundKeys` in reverse. It proves that the three forward expansions
write all 11, 13 or 15 keys of Vale's `keyToRoundKeys`. Each program's branch and address
traces depend only on the pointers. The Aeneas bindings quote the macros,
the expansion kernels and their `MaybeUninit` wrappers and trust the argument layout. `admin/prove lean RindIsa.Rust` checks the programs
against the release ELF objects and `admin/prove bytes` compares the Apple
build. The proofs use the unaudited RindIsa model, whose AESD and AESIMC
instructions are refined through ArmPilot Sail in `AesBlockSail.lean`.

The CTR by-eight crypto-extension path uses three fixed-size assembly
programs, one for each key size, each looping over every 128-byte chunk.
`Rind/Aarch64/AesCtr8.lean` proves with a loop invariant over the chunks
that each program XORs every block of the chunks with the cipher of its
counter block, from the nonce and the 32-bit counter, and preserves x30 and
the registers outside its lists. `AesBlock.lean` proves its branch and
address traces depend only on the pointers and the chunk count.
`AesCtr8Sail.lean` lifts both to paired Sail runs through the RET. The
Aeneas bindings quote the macro and bind its safe wrappers, which pass the
slice's pointer and length, to exactly those stores. `AesModesLow.lean`
proves `generic::ctr::by8`'s single call and padded tail over them. The
proofs use the unaudited RindIsa model, which ArmPilot refines for these
instructions.

`Rind/Aarch64/AesCbc.lean` proves exact stores and register preservation
for all six CBC kernels. Encryption keeps the chain without the last key
XOR in v31 and cancels it against the adjusted first key. Decryption
reloads the preceding ciphertext before overwriting it and passes the
last ciphertext to the next eight-block group or scalar tail. The same
recurrence defines the Aeneas bindings. Given the argument layout,
`cbcApply_asm` in `AesModesLow.lean` proves that every returned block
matches the corresponding memory read. The bindings quote the macros and their invocations.
`AesCbcDecSail.lean` lifts the three decryption kernels through RET with
paired Sail runs, including their AESD and AESIMC instructions.

On x86_64 CPUs with SSSE3 but missing AES-NI, PCLMULQDQ or SSE4.1,
`Rind/X86_64/VpaesSetup.lean` proves the three key expansions in both
directions. A common cursor advances through the FIPS 197 words even
when decryption stores them backward. `VpaesSetKey.lean` proves both
entry points write the schedule and middle-round count and return zero.
Aeneas translates both key constructors, block calls, CTR32 and CBC.
`VpaesFfi.lean` proves that the constructors pass the correct bit count and
accept the return code. `VpaesModesFfi.lean` proves the CBC byte count and
the mode results. `VpaesBinding.lean` quotes the two key layouts and six assembly adapters.
`VpaesBlock.lean`, `VpaesCtr.lean` and `VpaesCbc.lean` prove both block
ciphers, wrapping CTR32 with its paired loop, and CBC in both directions.
`VpaesCt.lean` checks the assembly's branch and address traces with
public lengths, directions, pointers and round count. The Linux and
Mach-O byte checks bind the instructions, calls and constant tables.

`GhashSsse3Table.lean` proves that the translated Rust constructor
transposes the multiples of H into the rows `GhashSsse3.lean` uses to
prove the shuffle, reduction and block loop. `aes_gcm_new_ssse3` links
that table to vpaes encryption of zero. The two software tiers share
the proofs of GCM composition, including arbitrary IVs and truncated
tags, and of the higher-level AES operations.

On x86_64 CPUs without SSSE3,
`Rind/X86_64/AesNohwBatch.lean` proves that the three masked
swaps transpose eight blocks into bit planes and back. `AesNohw.lean` and
`AesNohwRound.lean` prove SubBytes, ShiftRows and MixColumns in both
directions and AddRoundKey on every block. `AesNohwCipher.lean` proves
the round loops, including the reverse traversal of the encryption keys
against FIPS 197's equivalent inverse cipher. `AesNohwBlock.lean` and
`AesNohwSchedule.lean` prove block encryption and decryption given the
compact FIPS 197 round keys, including replication into each batch lane.
`AesNohwKey.lean` proves that the translated key expansions produce those
keys at all three sizes. `AesNohwCbc.lean` proves CBC in both directions
over the quoted iterators, and `AesNohwCtr.lean` and `AesModesLow.lean`
prove wrapping CTR down to the final byte over the translation.

`Rind/X86_64/AesGcmClmul.lean` proves the GHASH callback's padding, byte
order and length block given a correct whole-block hash.
`AesGcmComposed.lean` uses that contract to prove GCTR and the tag from
any initial counter, including ciphertext hashing on both paths, groups
of up to 24 × 128 bytes, and the final remainder. `GhashWide.lean` proves
that each masked integer product has at most 15 contributions per nibble,
so no carry reaches a retained bit. It restores the four low bits separately.
`GhashNohw.lean` proves the translated multiply against that polynomial
product. `GhashFold.lean` proves the reduction, key shift and whole-block
fold shared with Armv7. `aes_gcm_new_sse2` establishes both the compact
schedule and the whole-block contract from the key bytes. The correspondence
of the quoted CBC and GCM iterators and SSE2 register models to Rust remains
trusted. The proofs establish functional correctness. The SSE2 AES and
integer GHASH paths have constant-time checks but no constant-time proof.
The x86_64 theorems that cover both hardware and SSE2 also rely on
`bv_decide`'s compiled certificate checker through the bitsliced cipher.

`aesBlock`, `aesHeaderMask`, and `aesBlockDecrypt` are those specs on bytes,
which `#guard`s check against FIPS 197's and RFC 9001's vectors. The theorems
assume `RunsAes`, or for a key already made only its entry guard.
On x86_64 the CPU checks select AES-NI, SSSE3 or SSE2.
On aarch64 either result selects a proven path. Both the hardware
and VPAES schedules represent the same key bytes.
The checks are opaque and independent of the input.

AES-CTR and AES-CBC on aarch64, from
`cipher::AesCtr`, `AesCbcEncryptingKey`, and `AesCbcDecryptingKey` down to
VPAES or rind's NEON CTR by 8 and CBC on the AES instructions, in
`Rind/Aarch64/AesModesApi.lean` over `Rind/Aarch64/AesModesLow.lean`, against
`Rind/AesModes.lean`'s SP 800-38A modes:

- `aes_ctr_new_spec`: a key that is not the algorithm's length, or a counter
  of no bits or more than 128, is refused, and otherwise the key holds the
  round keys of its bytes and counts over that many low bits;
- `aes_ctr_apply_keystream_spec`: a buffer with more blocks than the
  counter's bits can count is refused unchanged, and otherwise becomes
  SP 800-38A's CTR mode of it from the counter block, incrementing its low
  bits;
- `aes_cbc_encrypting_key_new_spec` and `aes_cbc_decrypting_key_new_spec`:
  the same refusal, and otherwise the cipher's or the inverse cipher's round
  keys;
- `aes_cbc_encrypt_blocks_spec` and `aes_cbc_decrypt_blocks_spec`: a buffer
  that is not whole blocks is refused, and otherwise becomes SP 800-38A's CBC
  encryption or decryption of it. Both assume the buffer is at most
  `isize::MAX` bytes, Rust's object-size bound, so that the assembly's
  buffers fit in the address space.
- `aes_cbc_encrypt_vec_spec` proves that a `Vec` with room for its PKCS#7
  padding becomes the CBC encryption of the padded message.
- `aes_cbc_decrypting_key_decrypt_spec`: with the same bound, whole blocks
  decrypt, and the message is returned if the PKCS#7 padding is good;
  otherwise decryption fails with the buffer zeroed, and a buffer of no or
  partial blocks fails unchanged.

On x86_64, `Rind/X86_64/AesModesApi.lean` proves the same over
`Rind/X86_64/AesModesLow.lean`, whose theorems `hw_ctr32_spec`,
`hw_cbc_encrypt_spec`, and `hw_cbc_decrypt_spec` restate rind's HOL Light
theorems of aws-lc's `aes_hw_ctr32_encrypt_blocks` and `aes_hw_cbc_encrypt`,
in `hol-light/x86_64/aes_hw_ctr32_encrypt_blocks.ml` and
`hol-light/x86_64/aes_hw_cbc_encrypt.ml`. `admin/apple-bytes` checks the
Apple build against the Linux objects. With AVX2 and VAES, CTR from
four blocks runs pyca/verified-garbage's `vg_aes_ctr_vaes`, whose theorem
`Rind/X86_64/VgAesCtr.lean`'s `vg_aes_ctr_vaes_spec` restates, splitting each
call where the 32-bit counter wraps; and CBC decryption from sixteen runs
rind's `aes_cbc_decrypt_vaes`, which `Rind/X86_64/AesCbcVaesCorrect.lean`
proves meets `Rind.Spec.Cbc.aesDecryptInvContract` and
`Rind/X86_64/AesCbcVaesFfi.lean` binds to its Rust call. The CPU checks that
pick either path are opaque in `Rind/X86_64/AesModesCpu.lean`, so the theorems
cover either choice on the AES-NI path. On the SSE2 path the same API
proofs use the bitsliced mode proofs above.

AES key wrap on both targets, from `key_wrap::AesKek` to the block cipher and
its inverse, in `Rind/<Arch>/AesKw.lean`, against `Rind/AesKw.lean`'s SP 800-38F
transliteration, whose `#guard`s check RFC 3394's and RFC 5649's vectors:

- `kek_new_spec`: a key that is not the algorithm's length is refused, and
  otherwise the KEK holds it;
- `kek_wrap_spec` and `kek_unwrap_spec`: KW-AE and KW-AD. A wrap refuses keys
  under two semiblocks, not whole semiblocks, or an output of the wrong
  length; an unwrap refuses input under three semiblocks or not whole
  semiblocks with `DecryptFailed`, and a key buffer of the wrong length with
  `WrongLength`, both leaving the buffer as it was, and returns
  `DecryptFailed` with the buffer zeroed when KW-AD's integrity check fails;
- `kek_wrap_padded_spec` and `kek_unwrap_padded_spec`: KWP-AE and KWP-AD. A
  wrap takes any key of 1 to 2^32 - 1 bytes, aligned or not, into an output of
  the key padded to whole semiblocks plus one, and refuses anything else; an
  unwrap refuses as KW's does from two semiblocks of input, and zeroes the
  buffer when KWP-AD's integrity check fails;
- `kek_wrap_key_spec` and `kek_unwrap_key_spec`: the public `wrap_key` and
  `unwrap_key` run KW's for `Mode::Kw` and KWP's for `Mode::Kwp`, as the
  four above state, and `unwrap_key` returns the unwrapped key.

The unwraps' integrity check rests on the constant-time compares' contracts
(`Rind/X86_64/CtEqual.lean` and `Rind/Aarch64/CtEqualBindings.lean`).
On x86_64, KW and KWP also rely on `bv_decide`'s compiled certificate
checker through SSE2 AES.

On x86_64, `Rind/X86_64/AesGcmAead.lean` and `Rind/X86_64/AesGcmApi.lean`
prove AES-128-GCM, AES-192-GCM and AES-256-GCM from the AEAD API's `Key`
down to the SSSE3 and SSE2 paths above. With AES-NI,
PCLMULQDQ, SSSE3 and SSE4.1, the proof covers HACL*'s Vale routines on
CPUs with AVX and MOVBE but no VAES, and rind's own SSE AES-CTR and GHASH
on CPUs without AVX and for what Vale's routines do not take. On VAES it
covers rind's copies of BoringSSL's update kernels, the short and by-8
paths, by-16 on AVX-512, Vale's routines for short opens without AVX-512,
and verified-garbage's on Zen 5 for the lengths the selector leaves them
(`Rind/X86_64/AesGcmVaes.lean`). `admin/prove` copies the API proofs
to armv7 without the `Vec<u8>` specialization.

- `aes_gcm_new`: a key that is not the algorithm's length is refused, and
  otherwise the key holds FIPS 197's round keys for its bytes, as Vale's
  `key_to_round_keys_LE` lays them out, and the GHASH key powers Vale's
  `hkeys_reqs_pub` requires of `E_K(0)`, or by-8's table of its first eight
  powers, the VAES kernel's table and by-8's, or the integer table for `E_K(0)`;
- `aes_gcm_seal`: AAD of 2^61 bytes or more, or a message past 2^36 - 32
  bytes, is refused with `WrongLength`, the message left as it is; for the
  lengths rind takes, the ciphertext in place and the tag are Vale's
  `gcm_encrypt_LE` of the key, nonce, message, and AAD;
- `aes_gcm_seal_append_tag`: the same, refusal included, for a seal that
  appends the tag to any buffer: the ciphertext lands in the view its `as_mut` gives, and the call
  returns what its `extend` makes of that, handed the tag; and
  `aes_gcm_seal_append_tag_vec`: a `Vec<u8>` with room for the tag becomes
  the ciphertext followed by the tag, through `Rind/Core.lean`'s models of
  std's impls, which view the whole vector and append the tag as
  `extend_from_slice` does;
- `aes_gcm_open_separate_tag` and `aes_gcm_open`: refused past the same
  lengths, the message left as it is, and for the lengths rind takes the
  call succeeds exactly when Vale's `gcm_decrypt_LE` accepts the tag, leaving
  its plaintext in place, and otherwise fails, leaving zeros.

The armv7 copy keeps the generic `aes_gcm_seal_append_tag` theorem, which
requires the caller to prove that the buffer's `extend` succeeds. The
`Vec<u8>` specialization is omitted because the model bounds the resulting
length by `Usize.max` and does not track capacity or the 32-bit
`isize::MAX` limit on allocation size.

Vale's `gcm_encrypt_LE` and `gcm_decrypt_LE` bound the AAD and message under
2^32 bytes, so `Rind/Vale.lean` transliterates them without it. Vale's
routines run seals of 129 bytes and more and AAD and messages under 2^32
bytes (`aes_gcm_encrypt_vale`, `aes_gcm_decrypt_vale` in
`Rind/X86_64/AesGcm.lean`), and the SSE paths the rest. `aes_gcm_encrypt_spec` and `aes_gcm_decrypt_spec` state
the refusal of AAD of 2^61 bytes or more and messages past 2^36 - 32 bytes
(`WrongLength`, the buffer and tag left as they were) for every tier; Vale's
lengths are under 2^32, so its own two theorems never meet it. `Rind/X86_64/AesGcmBy8.lean`
proves by-8, as `Rind/X86_64/AesGcmModel.lean` models it by hand, is Vale's `gctr_encrypt_LE` and `ghash_LE` without their bound:
its counter is the block's 64-bit halves swapped, which `PADDD` steps as
`inc32` does, its rounds FIPS 197's, and its GHASH the Horner rule on the
padded blocks, with the eight-block loop's sum of descending powers of the
key `Rind/X86_64/GhashClmul.lean` proves equal to it.
For up to four message blocks and eight blocks in all,
`Rind/X86_64/AesGcmClmul.lean` proves `short_spec` from the hand model:
the independent counters compute GCTR, the byte comparison removes unused
keystream from a partial ciphertext block, and a single `add_tail` hashes
the padded AAD, padded ciphertext and length block in order. The translated
`tagged_from` checks both bounds and uses the same table on either path.
The file proves `tagged` is `gcm_encrypt_LE` and
`gcm_decrypt_LE` for a 96-bit nonce: the counter block is
`compute_iv_BE`'s, the length block `gcm_hash`'s, and the tag GCTR on the
hash under it, which the SSE `open` compares through `ct_equal`, so the opens
rest on `Rind/X86_64/CtEqual.lean`'s contracts too. AES-192 keys run SSE on
both tiers, since Vale's routines take only AES-128 and AES-256
(`vale_192_none`). The key
setup is rind's: its AES-NI key expansion and block cipher, which
`Rind/X86_64/AesKey.lean` proves for AES header protection too, and its
PCLMULQDQ GHASH key powers, whose Karatsuba product and reduction
`Rind/Gf128.lean` proves to be Vale's `gf128_mul_rev` of the shifted keys
(`mul_shiftKey1`). Around Vale's routines, the Rust zero-pads the partial
blocks and picks the six-block loop's share, as EverCrypt's proven Low*
wrapper does. It pads them with GHASH's `load_partial` and `store_partial`,
whose overlapping loads and stores `Rind/X86_64/PartialBlock.lean` proves are
the bytes at every length. The theorems assume `RunsAesGcm`: rind's
entry guard passes and the CPU-feature checks pick the SSE2 fallback
(`AesSse2Checks`), Vale's tier (`RunsValeAesGcm`), the PCLMULQDQ tier
(`RunsClmulAesGcm`), or a VAES tier (`RunsVaesAesGcm`), which also holds that
the AVX-512 tier's Zen 5 test and lazy verified-garbage key, opaque functions,
succeed, and the opens that `ct_equal`'s entry guard passes.
`Rind/X86_64/AesGcmVaes.lean` proves `AesGcm::new` on a VAES tier makes the
kernel's table from the hash key, with the PCLMULQDQ powers and Vale's, and
states `encrypt`, `decrypt`, and `tagged_from` there from
`Rind/X86_64/VaesUpdate.lean`'s bulk contracts, so `AesGcmAny` covers every
tier too.
`Rind/X86_64/AeadDispatch.lean` models the AEAD API's function pointers
(`Algorithm`'s `expand` and `Expanded`'s `Ops`), and `seal_in_place_append_tag`,
which is generic over its buffer.

On aarch64, AES-GCM is proven from the AEAD API down for either result
of the crypto extension check, for the AAD below 2^61 bytes and the message lengths the
API takes (up to 2^36 - 32 bytes), with AES-128, AES-192, and AES-256 keys.
`tagged_from` and `tagged` below it are proven at every length below 2^61
bytes with the same keys. Its GHASH key setup and hashing are proven at every
length. `Rind/Aarch64/GhashPmull.lean` proves
that `GhashTable::new` builds the PMULL table of H to H^8, each shifted as
Vale's `shift_key_1` does (`ghash_table_new_spec`), and that `Ghash::add` on
it is the Horner rule on the padded blocks, Vale's `ghash_LE`
(`ghash_add_spec`): its `mul!` is the x86 Karatsuba step with the key's
halves stored swapped, its `reduce!` the same reduction, and its eight-block
loop the same sum of descending powers, the target-independent lemmas shared
in `Rind/GhashSpec.lean`. Aeneas translates `Ghash::add`'s PMULL loops and
multiplications; `Rind/Aarch64/AesGcmModel.lean` models by hand what it
cannot translate, the NEON transmutes and the one-pass short path with its
`Aggregate`, quoting the Rust. Aeneas translates `neon_add` around aws-lc's
NEON table, which `Rind/Aarch64/GhashDispatch.lean` proves through its
AAPCS64 binding. `Rind/Aarch64/AesGcmShort.lean` proves that `short` is Vale's
`gctr_encrypt_LE` from the block after the counter block, and its tag GCTR
from the counter block on `gcm_hash` of the AAD and the ciphertext
(`short_spec`): its counter blocks are `inc32` of the counter block, its
rounds FIPS 197's, `load` and `store` move a partial block's bytes, `KEEP`
masks the keystream past a short ciphertext chunk before it is hashed, and
`Aggregate` is the Horner rule, each group of up to eight blocks multiplied by
descending powers of H and reduced once. `Rind/Aarch64/AesGcm.lean` proves
that the counter block of a 96-bit nonce and of any other IV under 2^61 bytes is
`compute_iv_BE`'s (`counter_block_eq`, `initial_counter_spec`), and that
`tagged_from`, when the AAD's and the message's blocks, each rounded up,
number at most the 15 sealing or 31 opening that `short` takes, is GCTR and
the tag on `gcm_hash` from the counter block it is given
(`tagged_from_short_spec`), so `tagged` with a 96-bit nonce is
`gcm_encrypt_LE` and `gcm_decrypt_LE` (`tagged_seal_short_spec`,
`tagged_open_short_spec`). The lemmas both targets' AES-GCM proofs use are in
`Rind/GcmSpec.lean`. Longer messages run `cipher`, which hands the whole
blocks to one of s2n-bignum's eight stitched AES-GCM kernels, for AES-128 or
AES-256, sealing or opening, on cores with or without SHA3, whose theorems
`Rind/Aarch64/S2nAesGcm.lean` derives from generated axioms over `Rind/S2nGcm.lean`'s
transliteration of their HOL Light specs. `Rind/S2nGcm.lean` proves those
specs are Vale's: FIPS 197's rounds as s2n-bignum writes them are
`eval_cipher` (`aes128Cipher_eq`, `aes256Cipher_eq`), each counter block's
keystream is `gctr_encrypt_block`'s (`aesCtrBlock_eq`), the bit-reflected
GHASH is `ghash_LE` (`toPoly_nistGhash`), and the POLYVAL table the kernels
read is the PMULL table's (`toPoly_hPower`). `Rind/Aarch64/AesGcmLong.lean`
proves that `stitched` is GCTR and GHASH over the blocks (`stitched_spec`),
that `partial` is `short`'s last chunk (`partial_spec`), so `cipher` is GCTR
from the block after the counter block and GHASH over the AAD and the
ciphertext (`cipher_spec`), and `tagged_from` and `tagged` at every length
below 2^61 bytes are GCTR and the tag on `gcm_hash` (`tagged_from_spec`) and `gcm_encrypt_LE` and
`gcm_decrypt_LE` (`tagged_seal_spec`, `tagged_open_spec`). On the cores
with SHA3, `stitched` runs the `_alt` kernels only after comparing the
blocks' address plus their length with 2^63, as their theorems require, which
the hand model leaves opaque as `KernelBuffersLow`; a pointer tag that sets
bit 63, as Android's heap tags do, runs the four-way kernels, so the proofs
cover either branch. With an AES-192 key, `stitched` runs rind's copies of
aws-lc's eight-way kernels on cores with SHA3, whose tables have
`eight_way`, and `Rind/Aarch64/AesGcm192.lean` applies `aapcs64_call.aesgcm` to
`Rind/Aarch64/AesGcm8x192Kernel.lean`'s `kernel_ok`, obtaining the
wrapper contracts in the same
vocabulary, AES-192 stated as s2n-bignum states the others
(`aes192Cipher_eq`). AES-192 past the short path on cores without SHA3 runs
pyca/verified-garbage's (VG's)
`vg_aes_gcm_{seal_contiguous,open}_prepared_aes` behind `seal` and `open`, whose
contracts `Rind/Aarch64/VgAesGcm.lean` uses through three generated bindings over VG's
own spec (`seal_spec`, `open_spec` in `Rind/Aarch64/AesGcmAead.lean` compose
them with `tagged`'s short path for the messages `vg` leaves to it).
`Rind/VgGcm.lean` proves VG's `Spec.Gcm.encryptWith` and `decryptWith` with
any AES key, a 96-bit IV, and a 16-byte tag are Vale's `gcm_encrypt_LE` and
`gcm_decrypt_LE`: FIPS 197's cipher and key schedule as each states them
(`Rind/VgAes.lean`, which x86_64's AES-CTR and AES-CBC proofs share), SP 800-38D's bit-by-bit product (Algorithm 1) as Vale's polynomial one, and
the counter, length, and padding blocks. `VgKey::new`, which Aeneas cannot
translate, is modelled by hand (`VgCtxOf`, quoting the Rust), and that its
context is VG's `KeyRepr` is proven from the FIPS 197 round keys `HwKeyIs`
holds. The cache model proves that `LazyVgKey::get` returns `VgKey::new`'s
context for the key it is asked about, on a cell that is empty or already
holds that key's context (`VgCellFor`). VG prepares the context in place,
appending eight powers of H and their count. Seal reads and writes the same
message buffer, passing its address for both source and destination.
The quote-checked `LazyVgKey` model in `Rind/Aarch64/Aes/TypesExternal.lean`
keeps the opaque CPU token and represents a null context by `none`.
`Aes/FunsExternal.lean` constructs that empty cell, so `GcmReady`
holds at setup with only the entry and CPU checks in `RunsAesGcm`.
`aes_gcm_clone_spec` still assumes that cloning preserves the invariant
(`VgCellClones`). The model cannot observe `get` filling the cell through
a shared reference.
`Rind/Aarch64/VgAesGcmCt.lean` proves Rind's constant-time contracts for the
three routines, which no theorem about rind's wrappers uses yet;
`admin/ctgrind`'s suppression for VG's open hides every secret-dependent branch report inside it, and
`ct_binsec_aes_gcm_prepared` checks the wrapper using the three contracts.
Without the crypto extension all three key sizes
run `composed` at every length, alternating CTR and GHASH over 128-byte
chunks and a final remainder. `Rind/Aarch64/AesGcmComposed.lean` proves it
GCTR and GHASH (`composed_spec`) from `AesModesLow.lean`'s CTR proof and
`GhashDispatch.lean`'s `add_dispatch`, which covers empty input, whole
blocks and zero-padded tails. `PairFor` ties the table and cipher to the
same CPU check and key. `cipher_dispatch` combines both paths. `Rind/Aarch64/AesGcmAead.lean` and
`Rind/Aarch64/AesGcmAny.lean` state `AesGcm`'s key setup, `encrypt`,
`decrypt`, `encrypt_any`, and `decrypt_any`, with refusals included. Both targets
use the same `AesGcmApi` proof above these results. On aarch64,
`RunsAesGcm` says the entry guard
passes and the crypto extension check returns. Only the hardware path
needs the SHA3 check to return and the lazy VG cell to start empty.

`aes_gcm_sealer` in `Rind/X86_64/GcmSealer.lean` and its aarch64 copy
proves `aead::Key::new` and `aead::Sealer::{new, update, finish}` against
Vale's one-shot `gcmEncrypt` for AES-128, AES-192 and AES-256 under the
same `RunsAesGcm` hypotheses. The underlying `sealer_of_key` also accepts
any expanded key with the matching schedule and GHASH table. The proof covers
every partition, including empty pieces and splits inside a block. Wrong key
lengths and AAD of 2^61 bytes or more are refused. A piece that would take
the message past 2^36 - 32 bytes leaves the sealer and buffer unchanged,
and the proof continues through subsequent calls. Only individual slices
must fit in `usize`.

`AeadDispatch` models the public dispatch and `GcmSealer`'s key borrow,
quoting the Rust. Aeneas translates the rest: `GcmSealer`'s `State` and
its `new`, `update` and `finish`, which take the key as an argument.
`GcmStreamProof` tracks the counter, GHASH after padded AAD and complete
ciphertext blocks, and the pending ciphertext prefix and unused keystream.
It proves final padding, big-endian bit lengths and masking at counter one.
`Rind/X86_64/GcmState.lean` and its aarch64 copy prove the translated steps
keep this invariant for any key whose CTR and GHASH meet `Correct`.
`GcmMethods` and each target's `GcmBackend` prove the translated
`AesGcm::ctr` and `AesGcm::ghash` meet it from any accumulator. The constructor establishes both
the GHASH table and the AES schedule, including the round count CTR
reads. These paths use separate CTR and GHASH proofs on every tier,
including VAES CTR on x86_64 and vpaes with NEON GHASH on aarch64.

`aead::gcm::Key`, which takes an IV of any length and tags of any
`TagLength`, is proven on the same tiers, in `Rind/X86_64/GcmKey.lean`, a
hand model over `AeadDispatch` that quotes `rind/src/aead/gcm.rs`, and on
aarch64 in the copy `admin/prove` makes of it. Its `new`
for AES-128, AES-192, or AES-256 holds the `aead::Key` for the algorithm,
which refuses a key of another length (`gcm_key_new`). For an IV of 1 to
2^61 - 1 bytes, its `seal_in_place_separate_tag` refuses AAD and messages
past the same lengths, leaving the buffer as it was, and otherwise leaves AES-GCM's ciphertext and returns the
first `tag_len` bytes of its tag (`gcm_key_seal`), and
`seal_in_place_append_tag` returns what its `extend` makes of that, handed
the tag (`gcm_key_seal_append_tag`), and `open_in_place` and
`open_in_place_separate_tag` succeed exactly when the tag is those bytes,
leaving the plaintext, and otherwise fail (`gcm_key_open`,
`gcm_key_open_separate_tag`). Only an authentication failure clears the
ciphertext to zeros; a refusal, of an input shorter than the tag, a
separate tag that is not the key's length, or AAD or a message past GCM's
bounds, leaves the buffer unchanged. SP 800-38D's MSB_t truncation is the first bytes of Vale's tag, which
`gcmDecryptTrunc` compares. A seal under a 12-byte IV runs `aead::Key`'s path
and truncates its tag, and an open runs that path only under a 12-byte IV
with a 16-byte tag; the model's other arms run `AesGcm::encrypt_any` and `decrypt_any`, which
`Rind/X86_64/AesGcmAny.lean` proves: `initial_counter` is `compute_iv_BE`: the
96-bit counter block for a 12-byte IV, and otherwise the GHASH branch,
through by-8's table and the IV's length block, and the
tag's prefix is compared through `ct_equal`. They refuse an empty IV, one of
2^61 bytes or more, and AAD and messages past GCM's bounds with
`WrongLength`, leaving the buffer as it was (`check_gcm_iv_spec`,
`check_gcm_lengths_eq`), and the 96-bit path's theorems and the `gcm::Key`
theorems above both state the same refusal of AAD and messages.
The AVX-512 tier's by-16 AES-CTR and GHASH and its by-8 path are proven in
`Rind/X86_64/AesGcmAvx512.lean`, over `Rind/X86_64/AesGcmModel.lean`'s hand
model of `_cipher_avx512`, `Counter512`, `GhashTableAvx512::add`, `_mul16`,
and `_mul_tail`:

- `cipher_avx512_spec`: `_cipher_avx512` is Vale's `gctr_encrypt_LE` of the
  message from the counter after J0, and folds the padded AAD and ciphertext
  into the hash by the Horner rule, as by-8 does. Each lane of its 512-bit
  counters, round keys, and blocks runs by-8's 128-bit steps, and its last
  chunk of up to 255 bytes runs masked 64-byte loads and stores and
  `_mul_tail`'s sum of descending key powers;
- `avx512_add_spec` (`Rind/X86_64/GhashAvx512.lean`):
  `GhashTableAvx512::add` is the same Horner rule, 16 blocks a step;
- `cipher_avx512_tier`: when dispatch selects either of these paths, `cipher`
  gives the same result, using by-16 from 256 bytes and by-8 below
  (`by8_spec_of`, by-8 over any table whose `Ghash::add` is the Horner rule, `GhashOf`);
- `tagged_from_avx512_spec`: on those paths, `tagged_from` gives
  `tagged_from_spec`'s ciphertext and tag;
- `cipher_avx512_dispatch`: the generated Zen 5 selector composes the
  by-8, by-16, and BoringSSL VAES branches given the VAES wrapper contract.

They take the tier's key powers as hypotheses: `Avx512Powers`, that
`VaesKernel::powers` gives the key's first 16 powers, and `TableFor` of the
`Clmul` view `VaesKernel::low_powers` reads from the last eight. `Rind/X86_64/VaesKey.lean`
proves both at construction. On the AVX2 tier,
`Rind/X86_64/AesGcmClmul.lean` proves the by-8 dispatch and tag below 256
bytes (`tagged_from_avx2_short_spec`). `aes_gcm_encrypt_avx2` and
`aes_gcm_decrypt_avx2` compose the mid-level methods with the BoringSSL
wrapper contract, including the short open branch where `vale_avx2_select`
selects Vale.
`Rind/X86_64/VgAesGcm.lean` composes the prepared verified-garbage
contracts on the Zen 5 VG branch of `encrypt` and `decrypt`
(`aes_gcm_encrypt_vg`, `aes_gcm_decrypt_vg`). `LazyVgKey::get` is opaque, and
the cache model proves what it returns only on a cell `VgCellFor` its key,
empty or holding that key's context (`Rind/X86_64/VgAesGcmModel.lean`, which
quotes the Rust); `VaesReady` carries that invariant from `AesGcm::new`,
taking that `LazyVgKey::with` makes an empty cell (`RunsVaesAesGcm`). The
context `VgKey::new` makes satisfies VG's key contract (`vg_get_key_rounds`),
and VG's AES and GCM specs agree with Vale's (`Rind/VgGcm.lean`'s
`vg.gcm_aes_eq`, `vg.encryptWith_eq`, `vg.decryptWith_eq`).
`Rind/X86_64/VaesCipher.lean` proves the Rust wrapper's continuation from
whole blocks into the AVX2 partial block, and from the empty input case.
`Rind/X86_64/VaesApi.lean`'s separate-tag seal and open theorems on AVX2 and AVX-512 take the
BoringSSL updates' GCTR, GHASH, and counter preservation as hypotheses, which
`Rind/X86_64/VaesUpdate.lean` discharges.
`Rind/X86_64/AesGcmAvx2Reduce.lean` proves `hash_last_bulk_ghash`, the
encrypting kernel's final eight-block GHASH step from the supplied
accumulator. `first_bulk_gctr` in `Rind/X86_64/AesGcmAvx2Cipher.lean` proves
the eight-block GCTR store of the initial encrypting batch, and
`first_bulk_advance` proves its pointer and remaining-length updates.
`Rind/X86_64/AesGcmAvx2Rounds.lean` and `AesGcmAvx512Rounds.lean` prove
both widths' counter and key setup after the stack save, their bulk counter
batches, and the initial and tail AES schedule loops for all three key sizes.
`AesGcmAvx512Rounds.tail_rounds` composes counter preparation and the middle
AES rounds for the four lanes of either AVX-512 tail path.
`AesGcmAvx2Rounds` also proves the conditional AES-192 and AES-256 bulk
round prefixes and tail counter setup. `AesGcmAvx2Tail` proves the stores
and final GHASH for one, two, or three remaining blocks. It also proves
the four-block tail's stores, pending GHASH products, and pointer advances.
`Rind/X86_64/AesGcmAvx512Tail.lean` proves the partial-vector masks and
ciphertext store, the masked ciphertext and power loads for GHASH, and the
vector products and reduction shared by the two tails. `partial_vector`
composes those loads with the store and the pending GHASH products.
`Rind/X86_64/AesGcmAvx512Full.lean` proves one whole full tail vector of
either kernel (`full_vector`): the four lanes' last round XORed with the
input and stored, the ciphertext's products with the powers at `r8` added to
the unreduced accumulators, the accumulator in `xmm10` folded into the first
lane and cleared, and the pointer advances and comparison, and one pass of
the full-vector loop from its counter lanes and middle rounds (`full_step`).
`full_passes` runs that loop over every whole vector left: each vector's
AES-CTR output written in place, and each vector's ciphertext products with
its powers summed into the accumulators (`FullPass`).
`Rind/X86_64/AesGcmAvx512Rest.lean` composes either kernel's whole
remainder after the main loop (`rest`): from fewer than 256 bytes, the power
pointer for their blocks, the full-vector loop, the masked last vector
(`partial_run`), and the reduction leave the bytes' AES-CTR output in place
(`cipherMem`) and in `xmm10` GHASH from the accumulator over their blocks,
the last zero-padded (`padBlock`), with the four lanes' products regrouped
by block (`grid`) and each block's power for the blocks left (`tail_ghash`).
`Rind/X86_64/AesGcmAvx512Bulk.lean` splits the interleaved part of both
AVX-512 main loop bodies into its AES rounds and its GHASH, which touch
disjoint registers (`zrun_split`), and proves both (`interleaved_run`): nine
AES rounds on the four counter vectors, and the sixteen-block GHASH from the
supplied accumulator into the first lane of `xmm10`, the steps the encrypting
kernel also runs alone on its last ciphertext (`ghash_last`).
`Rind/X86_64/AesGcmAvx512Loop.lean` composes one whole pass of either main
loop for all three key sizes (`main_body`): the counter vectors, the
key-length round prefix, the interleaved part, and the last round, which
writes the sixteen GCTR blocks over the input, advances both pointers, and
compares the remaining length with 256.
`Rind/X86_64/AesGcmAvx512Passes.lean` runs that pass until fewer than 256
bytes remain (`main_passes`): after `t` passes the first `4 t` vectors hold
their GCTR output, and GHASH has absorbed every vector but, when
encrypting, the last pass's four, which wait in `xmm4` to `xmm7`.
`Rind/X86_64/AesGcmAvx512Main.lean` composes either kernel's bulk phase
from the entry block's result (`dec_bulk`, `enc_bulk`): the loads of the
powers and round keys, the encrypting kernel's first batch and its GHASH of
the last ciphertext (`enc_last`), and the main loop.
`Rind/X86_64/AesGcmAvx512Update.lean` proves both whole AVX-512 kernels from
the call (`update`): the entry block, the bulk phase, the remainder
(`rest`), and the epilogue leave each of the buffer's bytes XORed with GCTR's
keystream from the counter block at `r8`, the accumulator after it GHASH
over the buffer's blocks, the last zero-padded, from its old value, the rest
of memory but the stack slot unchanged, and the registers the System V ABI
makes the callee keep.
`Rind/X86_64/VaesUpdateAbi.lean` proves the common stack save and each
epilogue's accumulator store and stack restore.
`Rind/X86_64/AesGcmAvx2Bulk.lean` proves the interleaved part of both AVX2
kernels' main loop body (`interleaved_ghash`): nine AES rounds on the eight
counter lanes and the GHASH of the four data pairs at `rsi` (encrypting) or
`rdi` (decrypting) from the supplied accumulator, keeping the other registers.
`Rind/X86_64/AesGcmAvx2Loop.lean` composes one whole pass of either main loop
(`loop_body`) for all three key sizes: the counter batch, the key-length
round prefix, the interleaved part, and the last round, which writes the
eight GCTR blocks over the input, advances both pointers, and compares the
remaining length with 128. `Rind/X86_64/AesGcmAvx2Passes.lean` runs that
pass until fewer than 128 bytes remain (`passes`): after `t` passes the
first `t` batches of the buffer hold their GCTR output, the rest their
input, and GHASH has absorbed every batch but, when encrypting, the last.
`first_batch` proves the encrypting kernel's first batch reaches the first
pass's state, GHASH not yet begun. `Rind/X86_64/AesGcmAvx2Main.lean`
composes either kernel's bulk phase from the entry block's result (`bulk`),
and `Rind/X86_64/AesGcmAvx2Rest.lean` the remainder after it (`rest`): four
blocks if at least four remain, then the last one to three, and the
reduction of the products held back. `Rind/X86_64/AesGcmAvx2Update.lean`
proves both whole AVX2 kernels from the call (`update`): the buffer's blocks
become their GCTR output from the counter block at `r8`, the accumulator
after it GHASH over every block from its old value, the rest of memory but
the stack slot is unchanged, and so are the registers the System V ABI makes
the callee keep. `Rind/X86_64/VaesUpdate.lean` restates that theorem and
the AVX-512 one about the Rust model's opaque `VaesKernel.update`
(`avx2_update_spec`, `avx512_update_spec`), proves the wrapper's contract
from each (`avx2_bulk`, `avx512_bulk`). `Rind/X86_64/VaesApi.lean` uses these
to prove both tiers' seal and open with
no hypothesis about the kernels (`aes_gcm_seal_avx2`,
`aes_gcm_open_separate_tag_avx2`, `aes_gcm_seal_avx512`,
`aes_gcm_open_separate_tag_avx512`).
`Rind/S2nGcmAe.lean` proves s2n-bignum's SP 800-38D, `common/gcm.ml`, Vale's:
GCTR from any counter block is `gctr_encrypt_LE`'s blocks (`gctr_eq`), and
`gcm_ae` and `gcm_ad` with a 96-bit IV and whole blocks are `gcm_encrypt_LE`
and `gcm_decrypt_LE` (`gcmAe_eq`, `gcmAd_eq`) for any cipher that is Vale's
AES under the key, as FIPS 197's AES-128 and AES-256 are under s2n-bignum's
key schedules, which are `key_to_round_keys_LE` (`aes128KeyExpansion_eq`,
`aes256KeyExpansion_eq`).

ChaCha20-Poly1305 and XChaCha20-Poly1305, from the AEAD API's `Key` and
`RandomizedNonceKey` down to the target's dispatch,
`low::<arch>::chacha20poly1305`'s `seal` and `open`, in
`Rind/X86_64/ChaCha20Poly1305Api.lean` and `Rind/X86_64/ChaCha20Poly1305Core.lean`, which `admin/prove` copies to
aarch64:

- `chacha20_poly1305_new`: a key that is not 32 bytes is refused, and
  otherwise the key holds its bytes;
- `chacha20_poly1305_seal`, `chacha20_poly1305_seal_append_tag`, and
  `chacha20_poly1305_seal_append_tag_vec`: a message past 2^38 - 64 bytes, as
  many as the 32-bit block counter covers from block 1, is refused and left as
  it is, and otherwise the ciphertext and the tag are RFC 8439 section 2.8's;
- `chacha20_poly1305_open_separate_tag` and `chacha20_poly1305_open`: past
  2^38 - 64 bytes the same refusal, and otherwise the call succeeds exactly
  when RFC 8439's tag is the one given, leaving the plaintext in place, and
  otherwise fails, leaving zeros;
- `randomized_nonce_key_new`, `randomized_nonce_key_seal_append_tag_vec`,
  and `randomized_nonce_key_open`: the same for draft-irtf-cfrg-xchacha-03's
  XChaCha20-Poly1305, under the nonce the system's random source fills, whose
  failure the seal returns as `RngFailed`.

HChaCha20, which derives XChaCha20's subkey, runs HACL*'s rounds, which
`hchacha20_spec` proves. The [32-bit portable proof](#32-bit-microcontrollers)
covers the rolled loop and its separate output loop. The x86_64 and
aarch64 theorems assume `Seals` or `Opens` of the message's
length: that the target's `seal` or `open` dispatch computes RFC 8439's AEAD
for a message that long. Each target's `ChaCha20Poly1305.lean` proves those
where a proof covers the one pass, and
`Rind/X86_64/ChaCha20Poly1305Separate.lean` proves them where x86_64 runs the
separate ChaCha20 and Poly1305 passes.

For incremental sealing, `chacha20_poly1305_sealer` in x86_64's
`ChaCha20Audit.lean` (from `chacha20_poly1305_sealer_of_runs` in
`Rind/X86_64/ChaChaSealer.lean`) proves the public API
from key expansion through any list of updates and finish against RFC 8439.
A piece that would exceed 2^38 − 64 bytes leaves the state and input unchanged.
Later pieces can still succeed. `ChaChaCursor` proves how the unused suffix of
a keystream block joins the next piece. The quoted model in `ChaChaSealerModel`
uses the translated `apply_keystream` at the corresponding counter for each
cipher call, including block zero. It models the counter advance between calls
from the quoted backend code. The proof uses the same `RunsCipher` assumptions
as ChaCha20, including the Linux build for the SSSE3-only dispatch. Reachable
ChaCha20 routines depend on unaudited VG models and proofs, so the ledger
marks the composition assumed.

`poly_simd.Unbounded.mac_spec` in `Rind/X86_64/Poly1305Unbounded.lean`
covers x86_64's arbitrary splits and short final block. Aeneas translates the
scalar code and its length-dispatched VG streaming updates. `Poly1305Blocks`
relates the scalar accumulator to VG's AVX2 and IFMA wrappers. The proof does
not lift the binary or establish constant time. BINSEC checks a concrete
Poly1305-sized call with symbolic secrets on x86_64. The AArch64 sealer uses
generic 64-bit Poly1305, whose arbitrary-split proof reuses `Poly1305Scalar`.

On x86_64, `Rind/X86_64/ChaCha20Poly1305Audit.lean`'s `seals` and `opens`
prove them for the supplied AAD shorter than 2^63 bytes and messages
within the counter limit, assuming `RunsSeal` or `RunsOpen` for that length.
`check_seal` and `check_open` select VG's IFMA routines by CPU features and
[message length](../ALGORITHMS.md#symmetric-cryptography). When the IFMA check
declines VG and the SSE4.1 check passes, `one_pass` proves `OnePass` from
`seal_sse_correct`, `open_sse_correct`, `seal_avx2_correct` and
`open_avx2_correct`. The theorem `one_pass_abi` applies the shared
`sysv_x86_64_call.chacha20poly1305` rule to the selected program. The four generated
`AssemblyLinked` calls use `OnePassBinding.lean`. The generator checks Rust's
dispatch and argument block. Lean checks the in-place pointers, key, zero
counter, nonce, AAD, returned slice and little-endian tag against the execution layout.
The AAD must fit a Rust object and the message must fit the counter.
When the IFMA check selects VG for the message length,
`Rind/X86_64/VgChaCha20Poly1305.lean` derives the IFMA results from
the two execution premises. `Rind/X86_64/ChaCha20Poly1305Audit.lean`
discharges them in `seal_ifma_spec` and `open_ifma_spec`. Both proofs
retain the unaudited mark. VG's open leaves zeros where the
tag is wrong and aws-lc's the plaintext; the `mid` glue zeroes it either way.
CPUs that fail the check and lack SSE4.1 run the separate ChaCha20 and
Poly1305 passes. `Rind/X86_64/ChaCha20Poly1305Separate.lean` proves that glue:
the 32-byte Poly1305 key through `cipher_short_spec` (the counter
`cipher_all_spec` drops), the message through `cipher_all_spec`, and the
Poly1305 calls through `mac_spec`. `Rind/X86_64/Poly1305Scalar.lean` proves
Graviola's scalar Poly1305 against RFC 8439: `add` and `mul` (its debug
checks included) keep three 64-bit limbs below `5 · 2^128` as a step of
`padBlocks` modulo `p`, the buffered `add_bytes` hashes whole blocks at any
split of the input, and `finish`, with the whole blocks the glue always
feeds, reduces and adds `s`, its carries and borrows from the top bits as
`Rind/Poly1305Limbs.lean` proves without `bv_decide`.
`seals_separate` and `opens_separate` (closed in
`Rind/X86_64/ChaCha20Audit.lean` from their `_of_runs` forms) are `Seals` and `Opens`, and the AEAD
API, XChaCha included, follows, so those CPUs earn their mark, the ones with SSSE3
on `x86_64-unknown-linux-gnu` only, whose SSSE3 ChaCha20 object the Lean
proof covers. `AeadDispatch` models
`RandomizedNonceKey`, which reaches the system's random source, and
`Rind/ChaCha20Poly1305Test.lean` checks `Rind/Spec.lean`'s transliterations
against RFC 8439's and draft-irtf-cfrg-xchacha-03's test vectors.

ChaCha20-Poly1305's one pass on aarch64, from
`low::aarch64::chacha20poly1305`'s `seal` and `open` down to
pyca/verified-garbage's SVE2 routines, on CPUs with SVE2, and its NEON
routines, on CPUs without it at the lengths `seal_runs_vg` and
`open_runs_vg` name (`SealsNeon`: 577 to 768 bytes and from 897;
`OpensNeon`: 129 to 256, 449 to 576, 641 to 831, and from 961), in
`Rind/Aarch64/ChaCha20Poly1305Audit.lean`:

- `chacha20_poly1305_seal_sve2_spec` and `chacha20_poly1305_seal_neon_spec`:
  the data becomes RFC 8439 section 2.8's ciphertext, and the tag is its tag
  over the AAD and it;
- `chacha20_poly1305_open_sve2_spec` and `chacha20_poly1305_open_neon_spec`:
  the result is whether RFC 8439's tag over the AAD and the ciphertext is the
  one given, leaving the plaintext in place if it is and zeros if not.

They rest on the theorems `vg_chacha20_poly1305_seal_sve2_spec`,
`vg_chacha20_poly1305_open_sve2_spec`, `vg_chacha20_poly1305_seal_neon_spec`,
and `vg_chacha20_poly1305_open_neon_spec`, which project VG's checked contracts, and
assume the CPU-feature check finds SVE2, or finds none, as the routine needs.
The caller proves the AAD fits a Rust object and the message fits the
32-bit block counter. Together those bounds leave room for a disjoint
layout of the buffers and stack.
`Rind/Aarch64/ChaCha20Poly1305.lean` carries them to the AEAD API. CPUs
without SVE2 run rind's structured copy of aws-lc's `chacha20_poly1305_armv8`
at the other lengths, which `Rind/Aarch64/ChaCha20Poly1305Seal.lean` and
`ChaCha20Poly1305Open.lean` prove computes the AEAD, and
`Rind/Aarch64/ChaCha20Poly1305Asm.lean` constant-time. The generated wrapper proofs
use `ChaCha20Poly1305Binding` and `aapcs64_call.chacha20poly1305` to transfer
those executions to Rust. The open compares the tag in constant time.
`seals` and `opens` establish `Seals` and `Opens` for a Rust-sized AAD
and messages within the counter limit, assuming `RunsChaCha20Poly1305`.
The entry guard admits the call and the SVE2 check returns. The programs
are the ones `admin/prove lean` checks in the Linux build, which `admin/apple-bytes`
checks Apple's build holds in any layout: each `.apple.s` body starts a Mach-O
section of its own, whose alignment keeps its entry 64-byte aligned as on
Linux.

ChaCha20 on x86_64, at every length, from `cipher::ChaCha20` down to
pyca/verified-garbage's AVX2 and AVX-512 VL routines, aws-lc's SSSE3 routine,
and HACL*'s rounds, in `Rind/X86_64/ChaCha20Cipher.lean`, closed in
`Rind/X86_64/ChaCha20Audit.lean`:

- `chacha20_apply_keystream`, on any CPU (where `new` picks no VG routine and
  finds SSSE3 it assumes `LinuxBuild`, rind's `x86_64-unknown-linux-gnu` build;
  an x86_64 Mac's SSSE3 routine is Apple's copy, which no proof covers): a
  buffer that needs more blocks than remain before the 32-bit block counter
  wraps is refused with `WrongLength` and left as it is, and otherwise it
  becomes RFC 8439's encryption of it under the key, the block counter, and
  the nonce.

It rests on `vg_chacha20_init_spec`, `vg_chacha20_apply_avx2_spec`,
`vg_chacha20_apply_avx512vl_spec`, and `chacha20_ctr32_ssse3_4x_spec`, which
carry the checked executions (`StreamRuns`) through `sysv_x86_64_call.vgchacha20` and
the SSSE3 binding through `sysv_x86_64_call.chacha20`, and composes them as `cipher` does.
`chacha20_apply_keystream` assumes `RunsCipher`: the entry guard admits the
call, constructing the VG state succeeds, the CPU-feature checks return, and,
where `new` picks no VG routine and finds SSSE3, rind's build assembles the
`x86_64-unknown-linux-gnu` object the Lean proof covers (`LinuxBuild`, which
no axiom states). A CPU where either VG feature check returns a token needs no
such premise.

ChaCha20 on aarch64, at every length, from `cipher::ChaCha20` down to
pyca/verified-garbage's NEON and SVE2 routines and cifra's scalar loop,
closed in `Rind/Aarch64/ChaCha20Audit.lean`:

- `chacha20_apply_keystream`, on any CPU: a buffer that needs more blocks
  than remain before the 32-bit block counter wraps is refused with
  `WrongLength` and left as it is, and otherwise it becomes RFC 8439's
  encryption of it under the key, the block counter, and the nonce.

It rests on the theorems `vg_chacha20_init_spec`,
`vg_chacha20_apply_neon_spec`, and `vg_chacha20_apply_sve2_spec` in
`Rind/Aarch64/VgChaCha20.lean`, which carry VG's checked executions (`StreamRuns`)
through `aapcs64_call.vgchacha20`. VG runs the whole request from 192 bytes with SVE2
or 256 bytes with NEON alone. For shorter requests,
`Rind/Aarch64/ChaCha20Scalar.lean` proves through Aeneas that cifra's
one-block `core` computes the RFC 8439 keystream and `cipher_scalar` XORs
it into the buffer, including the final partial block.
`chacha20_apply_keystream` assumes `RunsCipher`: the entry guard admits the
call, constructing the VG state succeeds, and the SVE2 check returns.

RSASSA-PKCS1-v1_5 and RSASSA-PSS verification on x86_64, from
the signature API's `rsa::PublicKey` to the Montgomery products, in
`Rind/X86_64/RsaDispatch.lean`, against RFC 8017 as `Rind/Rsa.lean`
transliterates it:

- `rsa_signature_from_pkcs1_load_spec`, `rsa_signature_from_spki_load_spec`:
  `PublicKey::from_pkcs1` and `PublicKey::from_spki` in full, as `rsaLoadDer`
  states: refused unless `pkcs1Components` or `spkiComponents` decodes the
  DER, then refused only if the modulus N and exponent E it holds fail
  `KeyOk` or E takes more than eight bytes, and otherwise the key (N, E), of
  1017 to 8192 bits, which meets `KeyOk` with E in at most eight bytes, as
  `ecLoadDer` states EC keys' loading above;
  `rsa_signature_from_pkcs1_spec` and `rsa_signature_from_spki_spec` state the key
  alone;
- `rsa_signature_from_components_spec`: the same for a key
  `PublicKey::from_components` returns, with N and E its components read
  big-endian;
- `rsa_pkcs1_sha256_verify_spec`, `rsa_pss_sha256_verify_spec` and the
  corresponding SHA-384 and SHA-512 theorems cover the six SHA-2 statics.
  `verify` refuses a modulus under 2048 bits. Above that floor it accepts
  exactly the signatures RSASSA-PKCS1-V1_5-VERIFY accepts under (N, E) with
  the selected hash's `DigestInfo`, or RSASSA-PSS-VERIFY with the same hash
  for MGF1 and a 32-, 48- or 64-byte salt matching the digest length.
- `rsa_pss_sha256_any_salt_verify_spec` and its SHA-384 and SHA-512 siblings:
  the same for `verify::PSS_SHA256_ANY_SALT` and theirs, with a salt of any
  length;
- `rsa_pkcs1_sha1_verify_spec`, `rsa_pkcs1_1024_sha256_verify_spec`,
  `rsa_pkcs1_1024_sha512_verify_spec`, `rsa_pkcs1_3072_sha384_verify_spec`:
  the same for the `verify::legacy` algorithms, each with its own hash and
  smallest modulus. `RsaScheme::min_bits` returns the supplied floor unchanged
  for PKCS#1 v1.5. The proofs use `Sha1Blocks` for SHA-1 and `RunsSha512` for SHA-384
  and SHA-512;
- `rsa2048_mont_products`: on a CPU with BMI2 and ADX, a 2048-bit modulus's
  Montgomery products, s2n-bignum's Karatsuba routines and Montgomery
  reduction, return their results.

Below the API, `Rind/X86_64/RsaKey.lean` proves key loading
(`from_components_spec`): components with no leading zero byte, an odd
modulus of 1017 to 8192 bits, and an odd exponent from 3 to below 2^33 load,
and a loaded key holds them, with an odd modulus of 1017 to 8192 bits, an
odd exponent from 3 to below 2^33 in at most eight bytes, R^2 mod N, and
s2n-bignum's `bignum_negmodinv`'s -N^-1 mod 2^64. R^2 mod N is
`pub_montifier`'s, or, for a modulus of a multiple of four words whose top
bit is set on a CPU with BMI2 and ADX,
pyca/verified-garbage's `vg_rsa_public_precompute_adx`'s, through the generated bridge
`Rind/X86_64/VgRsa.lean` uses for the checked contract.
`Rind/X86_64/RsaPublic.lean` proves the public operation's square-and-multiply,
`Rind/X86_64/RsaIfma.lean` the public operation (`public_op_spec`), which
runs pyca/verified-garbage's AVX-512 IFMA routine for the exponent 65537 and
2048-, 3072-, and 4096-bit moduli on a CPU with it, through the generated bridge
`Rind/X86_64/VgRsa.lean` uses for the checked contract, and its
form on bytes that verification calls (`public_op_bytes_spec`),
`Rind/X86_64/RsaBytes.lean` the conversions between
bytes and words, and `Rind/X86_64/{RsaVerify,RsaPss}.lean`
EMSA-PKCS1-v1_5's encoding check and EMSA-PSS-VERIFY. A signature key encodes its
PKCS#1 DER on first use. OAEP keys encode at load, as described below. The loaders assume
that the entry guard holds and `Runs`, and each `verify`
theorem `Runs`, the selected hash's block assumption (`Sha1Blocks` for
SHA-1, `Sha256Blocks` for SHA-256, `RunsSha512` for SHA-384 and SHA-512),
messages of at most `maxInput` bytes, and
`MontProducts k`, that `low::x86_64::mont`'s products
return their results at the modulus's width of k words, and
`IfmaCheckReturns`, that the CPU check for AVX-512 IFMA returns.
`Rind/X86_64/RsaMont.lean`'s `karatsuba_products` proves it at 16 and 32
words with BMI2 and ADX from s2n-bignum's theorems. Given the result of
`HaveBmi2Adx.check`, `mont_products` covers every width under `MontArgs`,
assuming `LinuxBuild` only when that check finds both features. The scalar
fallback `bn_mul_mont_nohw` handles every width from two words to below
`2^32` for a reduced first operand and the low-word Montgomery inverse.
`MontNohwProof.lean` proves its product, the probed `8k + 1088` byte frame
and register restoration. Its leakage trace depends only on the five
pointers, width and stack pointer. The scalar, four- and eight-way specs
apply `sysv_x86_64_call.rsamont` to the execution theorems in
`MontNohwProof.lean`, `Mul4xProof.lean`, `Mulx4xProof.lean`, `Sqrx8xInternal.lean`,
and `Sqr8xInternal.lean`. `admin/apple-bytes` verifies all these routines
except `bn_mulx4x_mont`, whose Apple object carries an attribution string
after the return that the Linux object lacks.
`MontArgs` bounds all widths below `2^29` words, the most
`bn_mulx4x_mont` and `bn_sqrx8x_mont` take.
Because `mont_products` holds with or without BMI2 and ADX, and
`RsaIfma.public_op_spec` selects VG's IFMA public operation only when its CPU
check returns a token and otherwise proves the square-and-multiply loop directly
over `MontProducts`, public RSA verification never calls `bn_power5` or
`bn_powerx5`. For private exponentiation, `power5_spec` in `RsaExp.lean` covers the
Rust dispatcher and both assembly leaves through `sysv_x86_64_call`.
`mont_exp_by_spec` covers both loops for widths from two words below
`2^29`, with multiples of eight below `2^27` and scratch sizes fitting
`usize`. The translated `power5_table` copies each active row prefix
into one column of the interleaved table. Each fused window preserves
the Montgomery residue. Multiplying with reduced Montgomery one as the
first operand then gives a reduced result, since the second operand fits
the radix and the product is below the modulus times the radix.
The other loop gathers whole padded rows and multiplies their active
prefixes, including at widths indivisible by four.
`Power5Binding.lean` locates the index at the first stack argument. The
trace is independent of the index. For the separate AVX2 RSAZ path,
`RsazMulProof.lean` proves the 36-limb product, including in-place calls,
and `RsazSqrProof.lean`'s `rsaz_1024_sqr_avx2_correct` the square,
repeated `count` times: the destination holds the input squared `count`
times, each an almost Montgomery square below twice the modulus with
every limb within `2^29 + 63`; memory outside the destination and the
frame, the callee-saved registers and the regions are unchanged; and
`constant_time_count` shows its trace depends only on the pointers, the
stack pointer and the count's 32 bits. `RsazSqrSteps.lean`'s `squares`
runs `grande` and the four passes (`RsazSqrBlocks.lean`'s identity),
each of the stack's 72 columns within the bound `colBound` tabulates, so
no lane sum wraps. `RsazSqrReduceRun.lean`'s `reduce_run` runs the
reduction: `reduceHead`, the nine `reduceBody` iterations
(`RsazSqrNine.lean`), the high half's adds (`RsazSqrTailRun.lean`) and
the two carry passes, whose arithmetic `RsazSqrReduce.lean` and
`RsazSqrNormalize.lean` prove. `RsazSqrOuter.lean` runs the counted
loop. `admin/gen-rsaz-sqr` generates the block lemmas, each pass's
identity and the steps between them from the instruction text.

`RsazBinding.lean` links all six RSAZ routines through the System V
`rsamont` rule. `RsazProducts.lean` and `RsazTable.lean` derive their Rust
contracts from the machine proofs. `RsazPowers.lean` follows the odd powers
and their repeated squares to fill all 32 entries. `RsazWindow.lean` tracks
the exponent prefix through five-bit windows. `RsazExp.lean` proves the
translated `mod_exp`, including the change of Montgomery radix, the last
four bits and the final subtraction. The quote-checked page test can return
either Boolean because it only permutes three initially zero buffers.

`PublicKey::verify` reaches each algorithm's verification through a function
pointer, and a key keeps its encoding in a `WaitOnce`, which
`Rind/X86_64/RsaDispatch.lean` models for these algorithms and for key
loading, a load leaving the cell empty. On aarch64 Linux and macOS,
`Rind/Aarch64/RsaMont.lean`'s `mont_products` proves the Montgomery
products for `MontArgs`'s inputs from the axiom restating
`BN_MUL_MONT_SUBROUTINE_CORRECT`. `admin/prove` writes the shared verification,
key loading, private operation, signing and OAEP proofs for aarch64 from the
x86_64 files, omitting x86_64 sections and keeping those
marked `rsa_vg`: every aarch64 CPU loads `R² mod n` with
pyca/verified-garbage's `vg_rsa_public_precompute`. `Rind/Aarch64/VgRsaAudit.lean`
checks the printed program and contract, then supplies execution evidence to
`Rind/Aarch64/VgRsa.lean` through the closed `aapcs64_call.vgrsa` rule.
The loader computes `-n⁻¹ mod 2⁶⁴` with s2n-bignum's
`bignum_negmodinv`, whose HOL Light theorem `Rind/Aarch64/S2nRsa.lean`
restates. `Rind/Aarch64/Rsa.lean` composes them with `mont_products` into
the signature API's PKCS#1 v1.5 and PSS SHA-256 verification theorems and
panic freedom of public and private key loading, verification and signing.

On x86_64 and aarch64, `RsaPadding.lean` proves that `encode_pss_sig`
implements RFC 8017's EMSA-PSS-ENCODE for the salt drawn by the random
source. It covers a short output buffer and a failed draw. Both targets
pin SHA-256 witnesses for PSS encoding and OAEP encoding and decoding
in `Axioms.lean`. The encoders use a 32-byte system draw in these witnesses.

On aarch64, `RsaPrivKey.lean` proves which components `RsaPrivateKey::new`
accepts and the CRT relations and Montgomery constants of the returned key.
The constructor requires neither primality nor equal prime widths.
The constructor also uses generated s2n-bignum contracts for `word_recip`,
`bignum_optsub`, `bignum_montifier`, `bignum_montredc`, `bignum_mul` and
`bignum_bitsize`.

`RsaLoad.lean` proves the aarch64 `SigningKey` loaders over the shared
`Rind.Der.Keys` decoders and the constructor above. Given `Runs` and the
entry guard, PKCS#1 and PKCS#8 load exactly when decoding succeeds and
the integers meet `CanLoad`. Raw components also require that neither
public integer starts with a zero byte. `PrivKeyIs` ties every stored
integer to its input. `RsaPrivKey.lean` proves that `public_key` returns
that key's public part and `modulus_len_bytes` gives RFC 8017's octet
length for a key satisfying the public invariant.

On aarch64, `RsaExp.lean` proves the translated `PosInt::mont_exp` over
`MontProducts` and all four s2n-bignum table gathers. `RsaWindow.lean`
shares the bit extraction, table and power lemmas with x86_64. The proof
covers an empty exponent and the initial partial window. Each subsequent
five-bit window runs two pairs of squarings, squares once more and
multiplies by the selected power. The quote-checked model of `zeroise`
returns a zeroed table. The result does not depend on its contents.

`RsaPrivate.lean` proves checked CRT exponentiation for keys satisfying
`PrivKeyInv` with 16- or 32-word factors, covering balanced RSA-2048 and
RSA-4096. It proves the `WrongLength` and `Fault` cases as well as success.
`RsaSign.lean` composes it with PKCS#1 v1.5 and PSS for SHA-256, SHA-384
and SHA-512 under the entry, hash, input and output bounds, and for PSS
the salt draw contract. The SHA-256 witnesses use a 2048-bit key.
The shared `RsaLoad.lean` and `RsaDispatch.lean` proofs cover the signature
API's three `KeyPair` loaders and six signing algorithms. The quote-checked
dispatch uses Aeneas's translation of `Signature::as_ref`. Signing assumes
`RsaKeyPairOf`, 16- or 32-word factors, the entry and hash contracts and
messages of at most `maxInput` bytes. PSS also assumes that `getrandom`
returns on the digest-length salt buffer, including an error return.
`Rind/Aarch64/Rsa.lean` derives panic freedom under the same hypotheses.

RSA's private operation on x86_64, in `Rind/X86_64/RsaPrivate.lean`:
`private_op_spec` proves that `RsaPrivateKey::private_op` refuses with
`WrongLength` a c not below N, and otherwise returns RSASP1 of c in its CRT
form, `rsasp1Crt` in `Rind/Rsa.lean`, which raised to E modulo N is c, or
refuses with `Fault` where it is not. It holds for a key meeting `PrivKeyInv`,
the values `RsaPrivateKey::new` computes, given the CPU check results and
`MontProducts` at the modulus's width. Where the key set
pyca/verified-garbage's AVX-512 IFMA CRT up, the CRT is VG's, through the
theorem `ifma_crt_spec`, which `Rind/X86_64/VgRsa.lean` derives from that
project's Lean proof. Otherwise `CrtProducts` supplies the products and the
selected exponentiation rules at the common factor width, two to 64 words.
`private_op_rsa3072_spec` and `private_op_fallback_spec` cover the 24-word
path with and without BMI2 and ADX. `private_op_padded_spec` covers 17-word
factors at a stride of 20 words.
`private_op_rsa2048_spec` discharges the products using
s2n-bignum's Karatsuba routines at 16 and 32 words. `private_op_rsa4096_spec` does the same for RSA-4096 on Linux
with BMI2 and ADX. The fault check uses `mont_products` at 64 words.
On AVX2 without BMI2 and ADX, `private_op_rsaz_spec` proves the same
checked operation for 16-word factors. `RsazPosInt.lean` connects the
fixed arrays to `PosInt`. Key loading proves that reading either exponent
at the common factor width preserves its value.
For 32-word primes and a 64-word modulus, the constructor proves that a
key without VG precomputation has no IFMA token. `Rind/X86_64/RsaExp.lean` proves
`mont_exp`'s fixed-window exponentiation across the CPU tiers, and
`Rind/X86_64/RsaGather.lean` its table gather on both paths `HaveAvx2::check`
picks, using the same AVX2 and scalar routines as the point selects.
`Rind/X86_64/RsaPrivKey.lean`'s `rsa_private_key_new_spec` proves that
`RsaPrivateKey::new` accepts exactly `PrivKeyOk` and returns a key meeting
`PrivKeyInv` that holds the supplied components (`PrivKeyLoaded`).
The public key must meet `KeyOk`, with the modulus at least 2047 bits.
Both primes must be odd, p of 1017 to 4096 bits (128 to 512 bytes), q of
2 to 4096 bits, and d of at most 8192 bits. The components must meet
RFC 8017's `CrtRelations`, which imply the reduced exponents and inverse
fit their primes. Primality is unchecked. Unequal widths work because the
exponent checks use each prime's own width and the CRT uses the wider one.
The Montgomery table set by `IfmaCrt::new` satisfies `CrtTable`, which
`CrtTable.toVg` relates to VG's precomputation. `IfmaCrtInv` holds given that
`HaveAvx512ForRsa`'s CPU check returns, for AVX-512 IFMA
(`IfmaCheckReturns`), and `MontProducts` at the wider prime's
width. Below it, the file proves
`exponents_agree` and the `PosInt` routines key loading runs, among them
`fit` and `reduce_even`.

RSA key pairs loaded on x86_64, in `Rind/X86_64/RsaLoad.lean`:
`rsa_key_pair_from_pkcs8_spec` and `rsa_key_pair_from_pkcs1_spec` prove
that `KeyPair::from_pkcs8` and `from_pkcs1`, as `RsaDispatch.lean` models
them over the translated `SigningKey::from_pkcs8_der`, `from_pkcs1_der`, and
`SigningKey::public_key`, return and load exactly when `pkcs8PrivateComponents` or `privateComponents`
respectively decodes the DER and the decoded integers meet `CanLoad`
(`KeyPairLoad`). The exponent must occupy at most eight bytes, and the
big-endian values must meet `PrivKeyOk`. The returned key pair holds those
integers, with its own public key (N, E) (`RsaKeyPairOfV`).
`rsa_key_pair_from_components_spec` also identifies the key pair when
`KeyPair::from_components` succeeds. Below them, `signing_key_from_unsigned_spec`,
`signing_key_from_components_spec`, `signing_key_from_pkcs8_der_spec`, and
`signing_key_from_pkcs1_der_spec` prove `SigningKey`'s loaders, over
`from_secret_bytes_any_spec` and `posint_from_bytes_any_spec`, which read
integers of any length, given `MontProducts` at the wider prime's width.
They assume `Runs`, the entry guard, and `IfmaCheckReturns`; the DER key
pairs' theorems assume `LinuxBuild` for `bn_mulx4x_mont` when the CPU has
BMI2 and ADX. This and `Runs` give `MontProducts` at every width through
`mont_products`.
`rsa2048_key_pair_from_pkcs1_spec` and `rsa2048_key_pair_from_pkcs8_spec`
drop `LinuxBuild` for DER whose decoded primes have 1024 bits, on a CPU
with BMI2 and ADX, whose products at their 16 words are s2n-bignum's Karatsuba routines.

On x86_64, `Rind/X86_64/RsaDispatch.lean` and `Rind/X86_64/RsaSign.lean`
prove the signature API against RFC 8017 for all six SHA-2 signing statics.
`RsaHash` selects SHA-256, SHA-384 or SHA-512, its `DigestInfo`, digest
length, and translated signing methods. For a pair meeting `RsaKeyPairOf`:

- `rsa_pkcs1_sign_spec` returns RSASSA-PKCS1-V1_5-SIGN.
- `rsa_pss_sign_spec` returns RSASSA-PSS-SIGN with the same hash for MGF1
  and the digest-length salt drawn by the system source, or `RngFailed` if
  that draw fails. The stored bit length equals the reconstructed modulus's
  bit length. The private loader's 2047-bit minimum leaves room even for
  SHA-512 and its 64-byte salt.
- Both use RSASP1 by the CRT and return `Fault` if the result raised to
  the public exponent fails the check against the encoded representative.
  The `rsa2048_` and `rsa4096_` variants discharge the products and
  half-width primes on BMI2 and ADX, with `LinuxBuild`
  for RSA-4096. The general theorems take the same product and dispatch
  premises as `private_op_spec`.

The shared lemmas take `RsaHash.Spec`, which supplies a `HashSpec` and
connects it to the translated methods without hash-specific axioms.
Each per-hash theorem assumes `Runs`, `IfmaCheckReturns`, messages of at
most `maxInput` bytes and the selected hash's dispatch conditions.
For example, `rsa4096_pkcs1_sha256_sign_spec` takes `Sha256Blocks` and
depends only on SHA-256 compression axioms for its hash. The SHA-384 and
SHA-512 variants take `RunsSha512`. PSS also assumes that the system
draw returns on the zeroed salt buffer. The proof tracks the salt through
the padding and separator writes and the signature through `Buffer::write`.

`Rind/X86_64/RsaGenerate.lean` proves what a successful `KeyPair::generate`
or `DecryptingKey::generate` returns for every supported size. The key
meets `RsaKeyPairOf`, including RFC 8017's CRT relations, at the requested
bit length with e = 65537 and each prime fitting half that width.
The proof that d < lcm(p − 1, q − 1) connects the translated word loops to
the arithmetic lemmas in `RsaExponents.lean`. It covers binary GCD, both
exact divisions and inversion modulo 65537. The last-iteration model
supplies two arbitrary draws of the requested width. Aeneas translates
bit forcing, parsing, the masked swap, derivation of d, dp and dq, and
the product and constructor. Only the coefficient words from `mod_inverse`
are arbitrary. The constructor validates their CRT relation. The claims
exclude randomness, probabilistic primality, retry behavior and termination.

OAEP's encoding and decoding on x86_64 and aarch64, in `RsaOaep.lean`,
against `Rind/Rsa.lean`'s `emeOaepEncode` and `emeOaepDecode`, RFC 8017's
EME-OAEP (section 7.1.1 step 2 and section 7.1.2 step 3), over any hash
meeting `HashSpec`, for buffers of at most 1024 bytes:

- `encode_oaep_spec`: `pkcs1::encode_oaep` writes the encoding of the
  message under the label for the seed returned by the length-preserving
  draw on the original seed region. It returns `WrongLength` before the draw
  exactly where the spec refuses, and `RngFailed` when the draw fails.
- `decode_oaep_spec`: `pkcs1::decode_oaep` writes the decoded message to the
  front of its output without resizing it and returns the message, or refuses with `DecryptFailed`
  exactly where the spec refuses. It scans the padding to its end, choosing
  by masks, which the functional spec does not state; it assumes the entry
  guard is held, as `Digest::ct_equal`'s proof does.

On x86_64 and aarch64, `RsaOaepApi.lean` models the OAEP API's algorithm pointers
and calls through `Buffer::write` on live keys. Aeneas translates the
operations from `high::rsa` down and the returned buffers' `AsRef`.
`RsaOaepLoad.lean` proves the PKCS#1, SPKI and component public loaders
and the PKCS#1 and PKCS#8 private loaders. A key must meet the corresponding
signature loader's conditions and the 2048-bit OAEP minimum. The returned
key binds the supplied algorithm and, for decryption, its own public key.
`RsaDer.lean` proves `to_pkcs1_der_spec` over the translated encoder.
The canonical PKCS#1 public DER fits the 1088-byte buffer even at the
maximum width. Drop is outside the model.

- `rsa_oaep_encrypt_spec` proves that `oaep::EncryptingKey::encrypt` on a
  key meeting `KeyLoaded` returns `rsaesOaepEncrypt` for the seed the system
  source drew. The leading zero octet puts the encoded message below the
  modulus. The length and randomness errors are the encoder's.
- `rsa_oaep_decrypt_spec` proves that `oaep::DecryptingKey::decrypt` on a
  key meeting `RsaKeyPairOf` returns `rsaesOaepDecrypt` by the CRT. It
  reports `Fault` if an in-range ciphertext of the right length fails
  the private operation's check, and `DecryptFailed` for every other
  refusal, including a wrong length or an out-of-range representative.

Both operations assume `Runs`, `HashSpec`, the hash initializers' contracts
and the hash's input bound for the label. Encryption assumes the system
draw returns on a zeroed seed buffer. Decryption assumes the entry guard.
On aarch64, `mont_products` supplies the Montgomery products and decryption
requires 16- or 32-word factors, covering balanced RSA-2048 and RSA-4096.
On x86_64, both operations assume `IfmaCheckReturns` and `MontProducts` at
the modulus width. Without IFMA, decryption takes the same `CrtProducts`
premise as signing at the larger factor's width. The model binds SHA-1, SHA-256, SHA-384 and
SHA-512. The witnesses instantiate the hash hypotheses with SHA-256.

`admin/prove` fails if a hand model's quote no longer matches the source, if
the source names `Ops`, builds a `Masker`, or writes its `mask` outside the
dispatch models' quotes, if it builds a digest `Algorithm` outside
`DigestAlgorithm.lean`'s, or if `signature/ecdsa.rs` mentions `Key::` or
`EcdsaKey::`, clones a `Key`, builds a `VerifyOps`, `EcdsaOps`, or
`EcdsaPair`, or reads an `ops` outside `EcdsaDispatch.lean`'s. The modeled RSA
signature and OAEP statics are built wholly by quoted code.

### Panic freedom

`Rind/PanicFree.lean` defines `PanicFree m`, that `m` ends in no Aeneas
failure, `∀ e, m ≠ .fail e`: Aeneas translates every Rust panic, an
`unwrap`, an out-of-bounds index, an overflow, a division by zero, as one,
so `PanicFree` allows only a return (`Ok` or `Err`) or a divergence.
`PanicFree.of_spec` and `PanicFree.of_dspec` derive it from a total or
partial correctness theorem, so each entry point below takes it from the
theorem this section states for it, under that theorem's hypotheses: the
outside facts (`Runs`, `Held`, a CPU check's return), the hand models of
untranslated dispatch, the invariant its key type's constructors establish,
and for a message hashed in one call `maxInput`, past which `mid::sha2`
panics by design. A verifier reachable only through its key's constructor is
stated within that constructor's post, for every key it returns.

- every target: the DER readers in `Rind/Der/PanicFree.lean`, SEC 1,
  PKCS#8, SPKI, PKCS#1's public and private keys, and DER ECDSA signatures;
- x86_64, aarch64 and armv7 share `EcdsaPanicFree.lean` for P-256,
  P-384 and P-521. It covers agreement keys from scalars, PKCS#8 and
  SEC 1 and agreement with any peer encoding. Direct ECDSA key-pair
  loading from a scalar and public key, PKCS#8 or SEC 1 covers
  `P256_SHA256_FIXED`, `P384_SHA384_FIXED` and `P521_SHA512_FIXED`.
  ECDSA verification under a key returned by `PublicKey::new` covers
  fixed and DER signatures with SHA-256, SHA-384 or SHA-512 on every
  curve. The armv7 P-384 agreement uses the scalar
  bound established by key loading. Its SHA-2 messages also fit a
  32-bit slice, as do the other armv7 curves' and RSA's;
- x86_64, armv7 and portable cover RSA public keys from PKCS#1, SPKI and
  components, PKCS#1 v1.5 and PSS verification with SHA-256, SHA-384 or
  SHA-512, PSS with any salt length and each `verify::legacy` algorithm.
  The verification theorems take a loaded key. On x86_64 and portable,
  the SHA-256 theorems also start at the PKCS#1 and SPKI parsers;
- x86_64, in `Rind/X86_64/PanicFree.lean` and its imports, also covers
  Ed25519 public keys and verification under them on every CPU tier,
  X25519 agreement, RSA key pairs from PKCS#8 and PKCS#1, AES-GCM, GCM
  (including its custom-IV separate-tag open), ChaCha20-Poly1305, and
  XChaCha20-Poly1305 opening, and AES-KW and KWP unwrapping; ML-KEM
  ciphertexts, encapsulation and decapsulation keys, and decapsulation;
  X-Wing ciphertexts, encapsulation keys, and decapsulation, over
  `XWingModel`'s abstract ML-KEM-768, whose `from_bytes` and decapsulation
  returning are hypotheses until
  `quest/m2/verified/aeneas-fn-pointers.md` lands; ML-DSA public
  keys, alone and from SPKI, one-shot verification, streaming verification
  with no limit on the combined length of the chunks, expanded secret keys
  and PKCS#8 key pairs; and SLH-DSA verification;
  `Rind/X86_64/XWingApi.lean` adds X-Wing's seed import, encapsulation keys,
  and decapsulation over the concrete ML-KEM-768 on every CPU tier;
- aarch64: `admin/prove` writes x86_64's file without its RSA and AVX-512
  IFMA sections, and its copy of `XWingApi.lean` gives X-Wing's with and
  without SHA-3. `Rind/Aarch64/Rsa.lean` covers RSA public keys from PKCS#1,
  SPKI and components and private keys from PKCS#1, PKCS#8 and components.
  It covers verification with every signature algorithm and any signature,
  SHA-2 signing under the key, hash and message bounds above, and RSA-OAEP
  loading, encryption and decryption;
- the portable backend also covers SLH-DSA verification in
  `Rind/Portable/PanicFree.lean`.
  `Rind/Portable/MlKem.lean` covers ML-KEM
  ciphertexts, encapsulation and decapsulation keys, and decapsulation
  without CPU assumptions. Its copy of `XWingApi.lean` covers seed import,
  encapsulation key parsing and decapsulation over portable ML-KEM-768;
- armv7, in `Rind/Armv7/PanicFree.lean`: X25519 agreement, Ed25519 public
  keys and verification, and AES-GCM, GCM, ChaCha20-Poly1305, and
  XChaCha20-Poly1305 opening. Its RSA corollaries are in `Rind/Armv7/Rsa.lean`
  and the shared `RsaDispatch.lean`;
- ESP32-S3, in `Rind/Mcu/PanicFree.lean`, covers ChaCha20-Poly1305 and
  XChaCha20-Poly1305 opening with the split 26-bit Poly1305 implementation.

The following proofs also cover the outer key encodings and dispatch.

- `Ed25519Keys.lean` covers SPKI and PKCS#8 on x86_64 (including IFMA),
  aarch64, armv7, both portable limb widths and ESP32-S3. On the last
  three, `Ed25519.lean` also covers public key parsing and verification.
  `X25519Agreement.lean` covers scalar and PKCS#8 loading on all but ESP32-S3.
  Portable also covers X25519 agreement and X-Wing ciphertext parsing.
- `X448.lean` covers scalar and PKCS#8 loading and agreement on x86_64
  and aarch64. The translated PKCS#8 loader also checks a supplied
  public key.
- On x86_64 and aarch64, `Ed448Keys.lean` covers the Ed448-specific
  PKCS#8 loader, raw public keys, SPKI and verification with any message
  and signature under a key returned by `PublicKey::new`. Only x86_64
  assumes the point proof's IFMA dispatch contract. On both targets,
  `ed448_verify_wrong_length` proves that every signature length other
  than 114 bytes returns `BadSignature` for any key, without a point
  invariant or dispatch assumption.
- On x86_64 and aarch64, `RsaOaepLoad.lean` covers all five RSA-OAEP
  loaders, encryption and decryption. The operations inherit the hypotheses
  of `RsaOaepApi.lean` above. The message and ciphertext are arbitrary.
- `SlhDsaKeys.lean` covers raw public keys, SPKI and PKCS#8 on x86_64,
  aarch64 and 64-bit portable.
  `EcdsaPublicKey.lean` and `EcdsaPanicFree.lean` cover ECDSA SPKI for
  every curve and digest pairing on x86_64, aarch64 and armv7.
  `HpkeSetup.lean` covers agreement SPKI on x86_64 and aarch64.
  Both wrappers model the descriptor projection and call the translated
  SPKI reader. The ledger lists the files with their Rust quotes,
  `EcdsaDispatch.lean` and `Setup/FunsExternal.lean`, respectively.
- On x86_64, `AnyKey.lean` models `rind::KeyPair::from_pkcs8` through
  the selected loader, including Ed448 (`Ed448Keys.lean`). It discards
  returned values after each loader and preserves failure and divergence.
  The ECDSA signing statics use the same point parsers for ASN.1 and fixed
  signatures. The typed post-quantum table allows any selection of the
  ML-DSA and SLH-DSA parameter sets. The dispatcher and static projections
  are quote-checked until Aeneas translates function pointers.
- `HpkePanicFree.lean` on x86_64 and aarch64 covers HPKE public and
  private key parsing for the DH, ML-KEM and X-Wing table entries.
  `RecipientSafe` covers decapsulation of arbitrary wire bytes and
  both recipient and exporter setup under the key invariant. It derives
  success, rejection or divergence from the concrete decapsulator.
  The key schedule takes its existing hash bound of 2^56 bytes on
  `info`. Recipient opening takes the selected cipher's contract.


Kani's harnesses (`#[kani::proof]` in `kani_harness.rs` beside the ASN.1
reader, PKCS#1, RSA, ECDSA's DER signatures, and `high`'s selected key
documents and loaders, run by `sh/kani.sh`) are a supplemental bounded check,
not part of these proofs. They cover selected entry points and shared parsing
helpers, with inputs only up to each comment's bound, on the portable backend's
MIR. They reach some loaders before curve or RSA arithmetic, while a harness
never stands in for a `PanicFree` theorem, which every entry point still needs,
unbounded.

## The portable backend

The separate `Portable.SlhDsa` translation covers all twelve FIPS 205
parameter sets over this backend's SHA-256, SHA-512 and Keccak-f proofs.
Its coverage is limited to 64-bit portable builds. The MCU translation
does not include SLH-DSA.

`admin/prove` translates the portable backend too, under `--cfg
rind_portable`, the cfg CI's portable jobs build with, on x86_64, into
`Rind/Portable/`: the hash, HMAC, KDF, and header-protection paths, down to
the SHA-2 block functions, RSA verification, down to `low::generic`'s word
routines and Montgomery products, X25519 down to dalek, and X-Wing over ML-KEM and
the SHA-3 sponge down to the Keccak-f above. None of that Rust picks by CPU, and Aeneas's `usize` is either width, so the
theorems hold on every target the backend builds for, but RSA's on 32-bit
limbs, which most 32-bit targets run and the translation, on x86_64, leaves
out, and the rolled SHA-384/512 32-bit microcontrollers run instead, which
[the next section](#32-bit-microcontrollers) proves. The
x86_64 proofs of SHA-256's padding, the SHA-512 family, HMAC's keyed states,
the digest, HMAC, HKDF, and PBKDF2 APIs, ChaCha20 header protection, the
SHA-3 sponge, ML-KEM, and RSA verification are written for it with the target
renamed, as for aarch64, over what differs. RSA's lose the sections marked as x86_64's
alone, its AVX-512 IFMA public operation and pyca/verified-garbage's
`R² mod n`, which this backend never runs, and gain the lines marked as the
portable backend's in their place:

- `Rind/Portable/Sha256Compress.lean` and `Rind/Portable/Sha512Compress.lean`:
  SHA-256's and SHA-512's block functions, `low::generic::sha256` and
  `low::generic::sha512`, aws-lc's C in Rust, compute FIPS 180-4's
  compression of each whole block in turn. Each round and schedule step is a
  function the unrolled passes call with the working variables renamed, so
  one lemma covers every round, and `Window` says which pass's word each slot
  of the sixteen-word schedule window holds.
- `Rind/Portable/Sha1Compress.lean`: SHA-1's block function,
  `low::generic::sha1`, computes FIPS 180-4's compression of each whole block
  in turn, through `Rind/HolSha1.lean`'s round-by-round fold. Each round is a
  function the four twenty-round loops call five times an iteration with the
  working variables renamed, and `Window` says which schedule word each slot
  of the sixteen-word window holds.
- `Rind/Portable/Sha512Entry.lean`: `RunsSha512`, which assumes only the
  entry checks, as no dispatch picks a routine, and states SHA-512's block
  function's theorem in the form the SHA-512 proof takes it.
- `Rind/Portable/ShaBlocks.lean`: `Sha256Blocks` and `Sha1Blocks`, the entry
  checks alone.
- `Rind/Portable/Compare.lean` and `Rind/Portable/CtEqual.lean`: the
  constant-time compares behind ML-KEM implicit rejection, `hmac::verify`,
  and `pbkdf2::Secret::verify`,
  Rust here, read through raw pointers and `black_box`, so modelled by hand
  and proven in Lean. On x86_64 and AArch64 the contracts come from Lean
  proofs of the emitted assembly.
- `Rind/Portable/Mont.lean`: `low::generic::mont`'s routines on 64-bit
  limbs, each against `Nat` arithmetic: CIOS's interleaved loop, the
  schoolbook passes and Karatsuba's split of products and squares, with
  their scratch bounds as recursive functions checked at 128 limbs, and
  `redc`'s reduction with its final conditional subtraction. Its carry
  lemmas are `Rind/RsaLemmas.lean`'s, stated for a limb of any width, which
  the 32-bit microcontrollers' copy shares.
- `Rind/Portable/RsaMont.lean`: `mont_mul` and `mont_sqr` return
  `MontResult` at every width to 128 words, so `mont_products` discharges
  the `MontProducts` hypothesis RSA's theorems take.
- `Rind/Portable/Entry.lean` gives RSA, X25519, Ed25519, ML-KEM and X-Wing their entry checks (`Runs`).
- `Rind/Portable/MlKemLayout.lean` connects the portable translation of
  `low::generic::{mlkem, mlkem_poly}` to the shared construction. Its
  NTTs keep FIPS 203 order and its sampler runs four lanes at every rank.
  `Rind/Portable/MlKem.lean` proves both translated VG probes return no
  token even at rank three. This discharges `MlKemApi`'s CPU checks and
  the condition encapsulation key parsing still places on VG's dispatch,
  the only one its statements keep. Key generation,
  key parsing, encapsulation and decapsulation therefore need no assumption
  that `SampleNTT` terminates. Invalid encodings fail before sampling.
- `Rind/Portable/Bignum.lean`: `low::generic::bignum`'s comparison, bit
  length, and `-n⁻¹ mod 2^64` by Newton's iteration, proven in the shapes of
  x86_64's s2n-bignum axioms.

`Rind/Portable/HashAxioms.lean` and `Rind/Portable/Axioms.lean` check
each theorem's axioms. X25519 and Ed25519 use BAIF's `RustAx.subtle`
contract and X25519 agreement also uses `RustAx.zeroize`. X-Wing inherits
both [dalek contracts](#curve25519-daleks-proofs) through X25519. The other
portable proofs use only Lean's own axioms.

The [32-bit microcontroller proofs](#32-bit-microcontrollers) cover the
ESP32-S3 AEADs separately. The remaining portable operations share
some code with other targets.

- [AES and AES-GCM](/quest/m3/verified/aes-portable.md) still need the portable backend's translation and glue.
  `Rind/X86_64/` proves SSE2 AES and 64-bit integer GHASH.
  `Rind/Armv7/` proves the 32-bit AES key schedule, encryption, CTR and GHASH.
- P-256, P-384 and P-521 still need proofs for the 64-bit portable
  implementation. [The armv7 proofs](Rind/Armv7/Nist/) cover the 32-bit
  limbs. For P-521, `low/generic/limb64.rs` uses the same point and
  scalar code in `p521.rs` with a different fiat-crypto field. P-256
  and P-384 also use different scalar arithmetic on 64-bit limbs.
- RSA: signing over the products used by verification.

[The re-audit](/quest/m2/verified/re-audit.md) plans whatever still lacks a
proof after those.

## 32-bit microcontrollers

On 32-bit microcontrollers, ESP-IDF or no OS, the portable backend runs
SHA-384/512 as a rolled loop for their small instruction caches,
`low::generic::sha512_rolled`. `admin/prove` translates it into `Rind/Mcu/`
from a second portable build, for `armv7a-none-eabi`, a 32-bit no-OS target,
so the cfgs pick the rolled SHA-512 as they do on every such target. Charon
cannot build an Xtensa target without Espressif's toolchain, so that build
also forces `rind_poly1305_32` and `rind_poly1305_split` to translate the
ESP32-S3 path. Xtensa splits each Poly1305 column into two 32-bit sums and
loads aligned blocks as words. Other targets use 64-bit sums when they force
`rind_poly1305_32`. The shared portable proofs run on this translation with
their namespace renamed, SHA-256's block function among them.

- `Rind/Mcu/ChaCha20Cipher.lean` proves the portable cipher for any slice
  length, including the counter update after a partial block. It uses the
  same single-block loop proof as scalar x86_64.
- `Rind/Mcu/HChaCha20.lean` proves the ten rolled double rounds, output
  words and XChaCha20 subkey and nonce.
- Aeneas translates the aligned word load's check. `Rind/Mcu/WordCast.lean`
  models the borrow's address as unknown and the raw pointer cast as
  little-endian loads. Aeneas identifies slices by value. The block proof
  handles both results of the alignment check independently for each call,
  so it also applies when identical inputs have different addresses.
  `admin/prove` checks the two helpers' Rust excerpt against the source,
  and the spec tests run the cast's model against a Rust re-implementation
  of the little-endian load.
  `Rind/Mcu/FunsExternal.lean` takes `Rind/Hide.lean`'s model of the empty
  assembly barrier, the identity.
- `Poly1305Radix` proves the split-product bounds and carry chain modulo
  2^130 − 5. `Poly1305Split` and `Poly1305Block` connect the translated
  multiplications, carries, and debug checks to that arithmetic.
  `Poly1305Words` and `Poly1305Tag` cover the key masks, reduction,
  packing, and addition of the pad modulo 2^128.
- `Poly1305Blocks` proves that the byte and word loops process the same
  blocks. `Poly1305Stream` tracks a prefix of whole blocks and a suffix
  of fewer than sixteen bytes across arbitrary updates. The sum of the
  lengths need not fit in a machine word. A short final block holds its
  own one byte. A full block gets the extra bit from the high limb.
- `ChaCha20Poly1305` connects the six calls on the AAD, ciphertext, their
  padding and their lengths to RFC 8439's MAC input. The one-time key
  comes from block zero and the message starts at block one.
- `ChaCha20Poly1305Api` covers key setup, seal and open for both AEADs,
  including rejection and wiping on a bad tag. It uses the same models
  of dispatch and buffer extension as armv7. A message fits in a 32-bit
  slice. For `RandomizedNonceKey`, the generic seal theorem assumes the
  buffer can append the tag. The `Vec<u8>` theorem bounds the final length
  by 2^30 so even doubling its old capacity fits in `isize`. The random
  source can also fail, leaving the buffer untouched.
- `Rind/Mcu/Sha512Rolled.lean`: the rolled block function computes
  FIPS 180-4's compression of each whole block in turn. `Last16` says the
  sixteen-word window holds the sixteen schedule words before the round,
  wherever the loop is.
- `Rind/Mcu/Sha256Compress.lean`: the portable backend's proof of
  `low::generic::sha256`, which `admin/prove` copies with the namespace
  renamed, on the 32-bit translation.
- `Rind/Mcu/ShaBlocks.lean` and `Rind/Mcu/Sha512Entry.lean`: the portable
  files of those names over these theorems.
- RSA verification and public key loading on 32-bit limbs, which wasm32
  without wide arithmetic runs too. The same build translates
  `low::generic::limb32`, its Montgomery products over 32-bit limbs, and
  `limbs` and `join`, which split `PosInt`'s 64-bit words into them and
  back. `admin/prove` writes `Rind/Mcu/Mont.lean` from
  `Rind/Portable/Mont.lean` with `admin/limb32-proof`, which renames the
  widths and takes the lines its markers give, and copies the shared RSA
  proofs as it does for the portable backend. `Rind/Mcu/Limbs.lean` holds
  the 32-bit limbs' lemmas and `mont::sub_borrow`'s top-bit borrow, and
  `Rind/Mcu/RsaMont.lean` `limbs`, `join` and `mont_products`. The build
  sets no `rind_lazy_der`, so `PublicKey::from_key` encodes the key's
  PKCS#1 DER at once; the shared `RsaDer.lean` proof establishes that eager
  encoding fits and succeeds for every loaded key. `Rind/Mcu/RsaPanicFree.lean`
  states their panic freedom. The SHA-256 these proofs run is this build's, so they do
  not reach wasm32's.

`Rind/Sha2Rounds.lean` holds the round, schedule, and compression lemmas
these proofs share with the portable backend's. `Rind/Mcu/HashAxioms.lean`
and `Rind/Mcu/Axioms.lean` check each theorem's axioms. The hashes,
ChaCha20 and RSA verification use Lean's own. The RSA loading and DER
verification theorems each have a compiled witness, including the eager
PKCS#1 encoder, so their axioms and entry facts are pinned. Ed25519 also uses
BAIF's `RustAx.subtle`.
Poly1305 and the AEADs also use `bv_decide`'s
compiled LRAT checker. Only the ESP32-S3 selects this Poly1305 in a
shipping 32-bit build. The other targets' test-only 64-bit sums and
16-bit multiplies are outside this translation. The portable benchmark
tier covers other Poly1305 implementations, so it cannot carry this proof.

## Layout

- [Foundations/Isa/](Foundations/Isa/README.md) holds the unaudited x86_64
  leakage observer and the Linux x86_64 encoding check.
- [Rind/X86_64/Kraken/](Rind/X86_64/Kraken/) holds the refinement proofs,
  including SIMD steps, RIP-relative static loads and both inline comparisons.
- `hol-light/<arch>/`: rind's HOL Light proofs, one file per routine, on
  rind's fork of s2n-bignum in `thirdparty/s2n-bignum`. Shared specs and
  tactics that supplement the fork's `common/` live in `hol-light/common/`.
- `verified-garbage/VerifiedGarbage/` holds VG's ISA models, specs, implementations
  and proofs. Its `Artifacts/` directory and `verified-garbage/VgOwned/` hold
  rind's registrations and shared proofs, with the axiom pins in `Rind/VgAudit/`.
  See also `verified-garbage/RindIsa/`, rind's extension of them and its programs,
  with `rind-asm`; and `verified-garbage/Cosim/`, the cosimulation of both,
  which [verified-garbage's models](#verified-garbages-models) describes.
- `curve25519-dalek/`: BAIF's translation, specs and proofs, which
  [curve25519-dalek's proofs](#curve25519-daleks-proofs) describes.
- `Rind/<Arch>/{Types,Funs}.lean`: Aeneas's translation, which `admin/prove`
  writes and git ignores, and `Rind/<Arch>/<Family>/{Types,Funs}.lean`, the
  families it translates on their own (`Kdf`, `MlKem`, `MlDsa`, `SlhDsa`,
  `Rsa`, `Aes`, `ChaCha20`, `Symmetric` above both cipher families,
  `Curve25519`, `Nist`, and `Curves` above both curve families), so an
  edit to one rebuilds only the proofs importing it. On x86_64 `AesOps`
  supplies AES block operations, CTR and software GHASH
  to the CBC and GCM models that the AES translation itself imports.
  The shared System V ABI imports the six raw vpaes calls from
  `VpaesModel` and the raw VAES-CBC and SSSE3 GHASH calls from
  `Aes.AssemblyExternal`. Importing the loop models here would make
  curve and ChaCha20 proofs rebuild on AES function edits.
- `Rind/<Arch>/{Types,Funs}External.lean`, `Rind/Core.lean`, and
  `Rind/CoreLittleEndian.lean`: what the translation leaves opaque and the
  models of standard-library items Aeneas's library lacks.
- `Rind/Der/`: the translation of DER signatures' and key containers'
  decoding, which every target's links, what it leaves opaque, and its
  proofs, `EcdsaSig.lean`, `Oid.lean`, and `Keys.lean`.
- `Rind/Argon2/`: the shared x86_64 and aarch64 translation in the generated
  `{Types,Funs}.lean`, the models of the memory wrapper, kernel, CPU guards,
  allocator and standard library in `{Types,Funs}External.lean`, and the
  scalar destination dispatch in `Block.lean`. `Wipe.lean` models the scratch
  wipe. `Backend.lean` ties the API to the target implementations in
  `Rind/<Arch>/Argon2.lean`. The trusted specifications
  are `Spec.lean` for the reference area, `MixingSpec.lean` and `BlockSpec.lean`
  for compression, `HashSpec.lean` and `HaclBlake2.lean`, HACL\*'s BLAKE2b, for
  the hashes, and `TraversalSpec.lean` for the matrix and tag. `Axioms.lean`
  checks the proofs' axiom dependencies.
- `Rind/Argon2Avx2/` proves the register rounds against the scalar
  permutation. `Rind/X86_64/Argon2Avx2*.lean` proves the complete program,
  its leakage contract and its SysV frame. `Argon2Avx2/Axioms.lean`
  checks the dependencies through dispatch.
- `Rind/Argon2Avx512/`: the register rounds and block layout, with axiom
  checks for the complete `Rind/X86_64/Argon2Avx512*.lean` program.
- `Rind/Argon2Ssse3/`: the register round and block layout, with axiom
  checks for the complete `Rind/X86_64/Argon2Ssse3*.lean` program.
- `Rind/Argon2Neon/`: the extracted constructor, CPU feature token
  and axiom checks for the `Rind/Aarch64/Argon2*.lean` assembly proofs.
- `Rind/<Arch>/S2nBignum.lean` and its family modules (`S2nCurve25519`,
  `S2nNist`, `S2nRsa`, `S2nSha3`, ...), `Rind/<Arch>/AwsLc.lean`, and
  `Rind/X86_64/ValeAesGcm.lean`: s2n-bignum's, aws-lc-verification's, and
  Vale's theorems, restated as axioms about the routines' Rust wrappers.
  The AWS and Vale docstrings quote [pinned upstream excerpts](upstream-statements/README.md).
- `Rind/X86_64/Simd.lean`: models of the x86_64 intrinsics rind's AES,
  AES-GCM setup, partial blocks, by-8 and by-16 kernels,
  multi-way Keccak kernels, eight-way ML-KEM
  sampler, and Ed25519 AVX2 multiplication call;
  `Rind/X86_64/AesGcmModel.lean`: a hand model, over those intrinsics, of its
  PCLMULQDQ GHASH, by-8 AES-GCM, and AVX-512 by-16 AES-GCM, whose raw
  pointers, `transmute` constants, `as_chunks`, and zipped iterators Aeneas
  cannot translate. Aeneas translates `HwKey::round_keys`, `Clmul::power`,
  `ghash::byte_reverse` and `Clmul::mul_h`. The round proofs use `readKeys_eq` to expose the
  translated slice as a list for all three key sizes.
  Its composed GCM loop groups up to 24 whole 128-byte
  chunks and calls the translated CTR driver, including on the remainder.
  `Rind/X86_64/AesNohwCbcModel.lean` models CBC iteration and chaining
  over the translated packing, rounds and unpacking.
  `Rind/X86_64/Avx512Vectors.lean`, the vectors
  `admin/avx512-vectors.rs` tests the AVX-512, VAES, and VPCLMULQDQ models
  with; `Rind/X86_64/Lanes512.lean`, those intrinsics lane by lane;
  `Rind/X86_64/CopyRowBinding.lean`, which binds the AVX2 row copy's
  quote-checked Rust wrapper to its proven program;
  `Rind/Aarch64/Neon.lean`, of the aarch64 intrinsics rind calls,
  `Rind/Aarch64/NeonVectors.lean`, the vectors
  `admin/neon-vectors.rs` tests them with; `Rind/Lanes.lean`, both targets'
  vector lanes and bytes, and
  `Rind/RowSelect.lean`, what both targets' select proofs share.
- `Rind/Spec.lean` and `Rind/Bytes.lean`: the elliptic-curve, ChaCha20,
  Poly1305, and ChaCha20-Poly1305 specs and byte-conversion lemmas, and
  `Rind/ChaCha20Poly1305Test.lean`, the AEAD specs' known-answer tests; `Rind/Sha2.lean` and
  `Rind/Sha2Lemmas.lean`: SHA-512's, and `Rind/Sha2Test.lean`, its
  known-answer tests; `Rind/Exec/S2nSha512.lean`, s2n-bignum's SHA-512 spec,
  transliterated, with its equivalence proof in `Rind/S2nSha512.lean`;
  `Rind/Ed25519.lean`: Ed25519's affine group and API policy, and `Rind/HaclEd25519.lean`: HACL* `Spec.Ed25519.fst` at commit `f557259007db9933442dde10aa995c1b00bd3446`;
  `Rind/HaclHashSpec.lean`: HACL*'s SHA-1, SHA-256 and MD5 padding, blocking and output, and its SHA-1 and MD5 updates, proven equal to `Exec.HashSpec` at the pinned commit; `Rind/Exec/HashSpec.lean`: HMAC's, HKDF's, and PBKDF2's, and
  `Rind/HashSpecTest.lean`, their known-answer tests; `Rind/HpkeSpec.lean`: RFC
  9180's labeled key schedule, and `Rind/HpkeSpecTest.lean`, its known-answer
  tests; `Rind/Vale.lean`,
  `Rind/ValeBytes.lean`, and `Rind/Gf128.lean`: Vale's AES and GF(2^128) specs
  and their lemmas, `Rind/AesInverse.lean`, FIPS 197's equivalent inverse
  cipher, and `Rind/AesInvMix.lean`, its `InvMixColumns` as the 32-bit
  bitsliced AES builds it.
- `Rind/SpecTest/`: the spec tests' executable twins proven equal to their
  specs, the executable Ed25519 group operations in `Upstream.lean`, and
  `Server.lean`, the executable `admin/spec-tests` drives. See
  [the spec tests](#the-spec-tests).
- `Rind/X86_64/{Dispatch,QuicDispatch,DigestDispatch,DigestAlgorithm,AeadDispatch,HmacDispatch,GcmKey}.lean`:
  the hand models of the agreement, header-protection, digest, AEAD, and HMAC
  APIs' dispatch, `Rind/X86_64/SignatureBuffer.lean`, of the signature
  modules' `Buffer::write`, and of `aead::gcm::Key` over the AEAD model; `Rind/X86_64/HkdfExpand.lean` and
  `Rind/X86_64/Kdf/{TypesExternal,FunsExternal}.lean`, of what the HKDF and
  PBKDF2 pass leaves opaque, and `Rind/Aarch64/Kdf/VgExternal.lean`, of what
  aarch64's alone does; `Rind/<Arch>/MlKem/{TypesExternal,FunsExternal}.lean`,
  of what the ML-KEM pass leaves opaque, including portable's drop-time wipes,
  and `Rind/<Arch>/MlKem/AssemblyExternal.lean`, the assembly targets' opaque
  polynomial routines and their modelled wrappers.
- `Rind/Armv7/Curve25519.lean`: armv7's X25519 dispatch, with
  `ladder_neon_spec`, proven from the generated axiom for `armv7/x25519_neon.ml`'s theorem,
  over `Rind/Armv7/Dalek.lean`, the step rules proved from BAIF's theorems, and
  `Rind/Dalek.lean`, BAIF's X25519 and byte encodings as those proofs read
  them; `Rind/Armv7/Ed25519.lean`, armv7's Ed25519, over the same step rules and
  `Rind/DalekEdwards.lean`, BAIF's Edwards points and encodings in
  `Rind/Ed25519.lean`'s terms, with `Rind/Armv7/Sha512Entry.lean`, armv7's
  `RunsSha512` and the contracts derived from the generated axioms for
  `armv7/sha512_armv4.ml`, and `Rind/Armv7/Sha512Context.lean`, which `admin/prove`
  writes from x86_64's `Rind/X86_64/Sha512Context.lean`.
- `Rind/X86_64/{X25519,Sha512,ChaCha20,Ed25519}.lean`: the X25519, SHA-512,
  ChaCha20, and Ed25519 proofs, with `Rind/X86_64/Sha512Context.lean`,
  SHA-512's context, which armv7's Ed25519 hashes through too,
  `Rind/X86_64/X25519Bytes.lean`, X25519's byte and limb conversions, `Rind/X86_64/Ed25519Ifma.lean`, Ed25519's on
  pyca/verified-garbage's IFMA routines, `Rind/X86_64/VgCurve25519.lean`, the
  axioms restating those routines' theorems, `Rind/X86_64/Ed25519AvxIfma.lean`
  and `Rind/X86_64/AvxIfmaCurve25519.lean`, the same for rind's AVX-IFMA
  re-encoding of them, and `Rind/VgCurve25519.lean`,
  VG's X25519 and byte encodings as those proofs read them, `Rind/X86_64/{Blockwise,Sha,Hmac}.lean`,
  SHA-1's, SHA-256's, and HMAC's, and
  `Rind/X86_64/{DigestApi,HmacApi,Hkdf,Pbkdf2}.lean`, the digest, HMAC, HKDF,
  and PBKDF2 APIs'; `Rind/X86_64/Hpke.lean`, HPKE's key schedule and contexts;
  `Rind/X86_64/HkdfAead.lean`, HKDF's expansion to AES-GCM
  and ChaCha20-Poly1305 keys, and `Rind/X86_64/HkdfAes.lean`, to AES
  header-protection keys; `Rind/Aes.lean`, FIPS 197's AES on bytes and its
  key schedule word by word; `Rind/<Arch>/AesKey.lean`, each target's key
  expansion and block cipher on the AES instructions;
  `Rind/X86_64/{CipherConstants,AesCipher}.lean`, the AES statics and `cipher::Aes`,
  and `Rind/X86_64/{AesQuic,ChaChaQuic}.lean`, QUIC header protection.
  `Rind/X86_64/CipherBytes.lean` holds the shared byte conversions and
  `Rind/GcmSlices.lean` the slice-to-array lemmas for GCM.
  `Rind/X86_64/VaesApi.lean` proves separate-tag seal and open on VAES.
  `Rind/AesModes.lean`, `Rind/AesModesBytes.lean`, and `Rind/AesKw.lean`,
  SP 800-38A's CTR and CBC and SP 800-38F's key wrap on bytes, and
  `Rind/<Arch>/{AesModesLow,AesModesApi,AesKw}.lean`, their proofs;
  `Rind/HaclAes.lean`, HACL*'s `Spec.AES` and `Spec.Agile.CTR` for AES-128 and
  AES-256, transliterated, and `Rind/HaclAesEq.lean`, which proves them Vale's
  AES and `Rind/AesModes.lean`'s 128-bit-counter `aesCtr128`;
  `hol-light/x86_64/aes_hw_spec.ml`, AES on the AES-NI instructions and CTR32's
  counter blocks, for the x86_64 routines' HOL Light proofs; and
  `Rind/GhashSpec.lean` and
  `Rind/X86_64/{Ghash,PartialBlock,AesGcmGlue,AesGcm,GhashClmul,AesGcmBy8,AesGcmClmul,AesGcmAead,AesGcmAny,GhashAvx512,AesGcmAvx512,AesGcmVaes}.lean`:
  the AES-GCM proof, on x86_64 alone; `Rind/Aarch64/{AesGcmModel,GhashPmull,AesGcmShort,AesGcm,AesGcmComposed,AesGcmLong,AesGcmAead,AesGcmAny}.lean`,
  aarch64's hand model and its GHASH and AES-GCM proofs with
  `Rind/Aarch64/{VpaesBinding,VpaesFfi,GhashDispatch}.lean`;
  `Rind/S2nGcm.lean`, s2n-bignum's AES and GHASH specs, transliterated, and
  their proofs that they are Vale's; `Rind/S2nGcmAe.lean`, its GCM-AE,
  GCM-AD, and AES key schedules, likewise; `Rind/X86_64/GcmKey.lean`, the hand model
  of `aead::gcm::Key` and its proofs. `Rind/{GcmCounter,GcmStreamProof,GcmMethods}.lean`,
  both targets' `GcmBackend.lean` and `Rind/X86_64/{GcmState,GcmSealer}.lean` cover incremental
  AES-GCM. `Rind/X86_64/AesGcmApi.lean`, the shared
  AES-GCM API proofs; `Rind/X86_64/AeadVec.lean`, the AEAD
  API's `Vec` buffers; `Rind/X86_64/{ChaCha20Poly1305Core,ChaCha20Poly1305Api}.lean`, the
  ChaCha20-Poly1305 and XChaCha20-Poly1305 proof down to the one pass, both
  shared with aarch64; `Rind/X86_64/ChaCha20Poly1305.lean`, the x86_64 one
  pass above aws-lc's and pyca/verified-garbage's routines, and
  `Rind/Aarch64/ChaCha20Poly1305.lean`, aarch64's; and
  `Rind/X86_64/VgChaCha20Poly1305.lean`, the x86_64 one pass over VG's IFMA
  routines;
  `Rind/VgChaCha20Poly1305.lean`, the proof that pyca/verified-garbage's
  ChaCha20-Poly1305 spec is `Rind/Spec.lean`'s, and
  `Rind/Aarch64/VgChaCha20Poly1305.lean`, the aarch64 one pass over its SVE2
  and NEON routines, and `Rind/<Arch>/Vg*Ct.lean`, the theorems that
  state the leakage of every VG routine rind calls over
  `verified-garbage/Cosim/ProgsAArch64.lean` and
  `verified-garbage/Cosim/ProgsX86_64Roots.lean`
  (`Cosim/PrintMain.lean`'s `vg-print` prints them for `admin/vg-bytes`);
  `Rind/X86_64/VgMlKem768Scrub.lean`, the ten scrubbing theorems for ML-KEM-768;
  `Rind/VgChaCha20.lean`, the proof that
  pyca/verified-garbage's ChaCha20 spec is `Rind/Spec.lean`'s,
  `Rind/VgSha3.lean`, the proof that its SHAKE128 and SHAKE256, which its
  FIPS 204 spec hashes with, are `Rind/Sha3.lean`'s sponge,
  `Rind/VgChaCha20Glue.lean`, what both targets' `cipher::ChaCha20` proofs
  share, and `Rind/{X86_64,Aarch64}/VgChaCha20.lean`, each target's glue over
  VG's routines; `Rind/VgOutcome.lean` and `Rind/<Arch>/VgMlKem.lean`, the theorems
  deriving what VG's ML-KEM-768 routines return; `Rind/VgMlKemSpec.lean`, the
  proof that VG's FIPS 203 spec is SymCrypt's at ML-KEM-768.
- `Rind/Rsa.lean` and `Rind/RsaLemmas.lean`: RFC 8017's signing,
  verification, and RSAES-OAEP, transliterated, and its lemmas;
  `Rind/Hacl/RsaPss.lean`: HACL*'s `Spec.RSAPSS`, transliterated, and
  `Rind/RsaPssHacl.lean`: the proof that RFC 8017's RSASSA-PSS equals it; `Rind/X86_64/{RsaBytes,RsaPublic,RsaKey,RsaVerify,RsaPss}.lean`:
  the RSA verification proof shared with armv7, the portable backend, and
  32-bit microcontrollers.
  Each uses its own Montgomery products from
  `Rind/{X86_64,Armv7,Portable,Mcu}/RsaMont.lean`.
  `Rind/X86_64/RsaDispatch.lean` gives the hand model of the signature API's RSA
  public keys and key pairs and its theorems. `Rind/X86_64/{RsaGather,RsaExp,RsaPrivate}.lean`:
  the private operation's proof, and `Rind/X86_64/{RsaPrivKey,RsaLoad,RsaSign}.lean`:
  private key loading's and signing's. `Rind/X86_64/RsaGenerate.lean` and
  `RsaPipeline.lean` prove generation's result, using `RsaCandidates.lean` and
  `RsaDerive.lean`. `Rind/X86_64/{RsaDer,RsaOaepLoad,RsaOaep,RsaOaepApi}.lean`
  prove OAEP key loading, encoding and decoding and the API operations over them.
- `Rind/Aarch64/RsaMont.lean`: the Montgomery product proofs derived from
  `Rind/Aarch64/Generated/RsaMont.lean`; `Rind/Aarch64/Rsa.lean`: the
  signature API's RSA verification, key loading and SHA-2 signing theorems.
  `admin/prove` generates the aarch64 OAEP proofs from the shared x86_64 files.
- `Rind/SymCrypt/{Defs,Sha3}.lean`: SymCrypt's Lean FIPS 202 spec, vendored;
  `Rind/Exec/Keccak.lean` and `Rind/Keccak.lean` hold s2n-bignum's Keccak spec and its proof
  that it is SymCrypt's; `Rind/Sha3.lean`: the sponge over bytes, and its
  proof that it is SymCrypt's; `Rind/KeccakStates.lean`: Keccak-f states as
  lanes, shared by `Rind/<Arch>/KeccakDispatch.lean`: rind's Keccak-f dispatch
  on each target, and `Rind/Portable/Keccak.lean`: the portable backend's
  Keccak-f; `Rind/X86_64/Sha3.lean`: the SHA-3 and
  SHAKE proofs, which `admin/prove` writes for aarch64, armv7, and the portable backend.
- `Rind/SlhDsa.lean`: FIPS 205's SLH-DSA, transliterated over the SHA-2,
  SHAKE256, HMAC, and MGF1 specs above, which `admin/spec-tests` runs on
  ACVP's vectors and against rind, and which the `SlhDsa*.lean` proofs state
  rind's against; `Rind/SlhDsaTree.lean`, `Rind/SlhDsaChainOrder.lean`, and
  `Rind/SlhDsaWots.lean`: their target-independent lemmas.
- `Rind/SymCrypt/{NatBit,Round,Xof,MlKem,MlKemPolynomials,MlKemNtt}.lean`:
  SymCrypt's Lean FIPS 203 spec and its NTT lemmas, vendored;
  `Rind/MlKem.lean`: FIPS 203's NTT and inverse NTT in closed form;
  `Rind/S2nMlKem.lean`: s2n-bignum's ML-KEM specs, transliterated, and their
  proofs that they are FIPS 203's; `Rind/MlKemCoding.lean`: FIPS 203's byte
  coding, compression, and CBD sampling bit by bit and coefficient by
  coefficient; `Rind/X86_64/MlKemCoding.lean`, on all three targets: that rind's
  decompression, message coding, and CBD sampling are FIPS 203's;
  `Rind/X86_64/MlKemGeneric.lean`: that Rust ciphertext compression is
  FIPS 203's on the generic path;
  `Rind/Aarch64/MlKemGeneric.lean`: that aarch64's Rust 12-bit
  unpacking is; `Rind/MlKemPacking.lean`: packed words as FIPS 203's
  `ByteEncode`; `Rind/<Arch>/MlKemRoutines.lean`: the contracts for the
  x86_64 and aarch64 ML-KEM routines and their specs in FIPS 203's terms, just
  sampling and addition on portable;
  `Rind/<Arch>/MlKemLayout.lean`: all three targets' routines under one set of
  names; and, on all three targets, `Rind/X86_64/MlKemPoly.lean`: `mid::mlkem`'s
  vector operations over them; `Rind/X86_64/MlKemCbd.lean`: rind's noise
  sampling; `Rind/X86_64/MlKemPke.lean`: ML-KEM's K-PKE decryption;
  `Rind/X86_64/MlKemEncrypt.lean`: its encryption; `Rind/MlKemSample.lean`:
  FIPS 203's `SampleNTT` as SHAKE128's first 256 candidates below `q`;
  `Rind/X86_64/MlKemTail.lean`, on all three targets: `tail_case` and the
  sampling inputs' layout; `Rind/X86_64/MlKemSample.lean`: rind's matrix
  sampling and `Decoded::new`; `Rind/X86_64/MlKemSample8x.lean`:
  ML-KEM-1024's eight-way AVX-512 matrix sampling;
  `Rind/X86_64/MlKemKeygen.lean`: K-PKE key generation;
  `Rind/X86_64/MlKemKeygenRow.lean`: the lanes of x86_64's and aarch64's
  interleaved key generation;
  `Rind/X86_64/MlKemKem.lean`: its encapsulation, the encapsulation key
  check, and decapsulation of a key with its decoded form, as FIPS 203's;
  `Rind/X86_64/MlKemDecapKey.lean`: its decapsulation key parsing, as FIPS
  203's input checks, key generation, and decapsulation of any key, VG's
  routines included where they run; `Rind/X86_64/KemModel.lean`: the hand
  model of `high::kem` and the parameter sets' impls;
  `Rind/X86_64/MlKemApi.lean`: the KEM API for ML-KEM-512, ML-KEM-768, and
  ML-KEM-1024.
- `Rind/XWing.lean`: draft-connolly-cfrg-xwing-kem, transliterated;
  `Rind/X86_64/XWingModel.lean`: the hand model of X-Wing's keys and
  `impl Algorithm for XWing`; `Rind/X86_64/XWing.lean`, on all three targets:
  X-Wing's construction and public KEM wrappers, given ML-KEM-768's
  contracts. `Rind/X86_64/XWingApi.lean` instantiates them on all three targets.
  `Rind/Aarch64/XWingDispatch.lean` proves the SHA3 dispatch.
- `Rind/<Arch>/ShaBlocks.lean`: SHA-1 and SHA-256's block
  functions, SHA-1's padded last blocks, and SHA-256's padded last blocks and
  finish; `Rind/Aarch64/Sha256Hw.lean`, the wrapper theorems for both
  AArch64 routines, and `Rind/Aarch64/Sha256HwAsm.lean` and
  `Rind/Aarch64/Sha256ScalarAsm.lean`, their Lean proofs; `Rind/X86_64/Sha256Shaext.lean`, the theorems for
  x86_64's routines for the SHA extensions and the proof of the finish's
  padding; and `Rind/Exec/S2nSha256.lean`, s2n-bignum's SHA-256
  spec, with its equivalence proof in `Rind/S2nSha256.lean`;
  `Rind/HolSha1.lean`, the same of rind's HOL Light SHA-1 spec,
  `sha1_spec.ml`, which armv7's SHA-1 proofs state;
  `Rind/S2nChaCha20Poly1305.lean`, rind's HOL Light ChaCha20-Poly1305 spec,
  transliterated, and its proof that it is `Rind/Spec.lean`'s.
- `admin/prove` copies the other `Rind/X86_64/` models and proofs to
  `Rind/Aarch64/` with the target renamed, and the hash, KDF,
  header-protection, SHA-3 and SHAKE, and RSA verification ones to
  `Rind/Portable/`.
- `Rind/Portable/{TypesExternal,FunsExternal,Compare,Sha256Compress,Sha512Compress,Sha512Entry,ShaBlocks,CtEqual,Mont,RsaMont,Bignum}.lean`:
  the portable backend's opaque items, its compares' hand model, and its own
  proofs, which [the portable backend](#the-portable-backend) describes.
- `admin/prove` copies the portable backend's SHA-256 block, hash, HMAC, and
  header-protection files to `Rind/Mcu/` with the namespace renamed. It
  also shares x86_64's single-block ChaCha20 proof, AEAD dispatch (with
  AES keys excluded) and `Vec` model. The `ChaCha20*`, `HChaCha20` and
  `Poly1305*` files cover the ESP32-S3 AEADs.
  `Rind/Mcu/{TypesExternal,FunsExternal,Sha512Rolled,Sha512Entry,ShaBlocks,HashAxioms,Axioms}.lean`:
  the microcontroller build's opaque items and its own proofs, which
  [32-bit microcontrollers](#32-bit-microcontrollers) describes, over `Rind/Sha2Rounds.lean`'s lemmas.
- `Rind/NistGroup.lean`: that the NIST curves' `nist.add` is the addition of
  Mathlib's group of points on the curve; `Rind/NistOrder.lean`: that every
  finite point has order n, by counting the curve's points;
  `Rind/P256Group.lean`: that `p256` is prime, by a Pratt certificate;
  `Rind/N256Prime.lean`: that `n256` is prime; `Rind/P256Multiples.lean`: the
  group laws and multiples ECDSA's twin multiplication relies on;
  `Rind/P384Multiples.lean`: the same for P-384; `Rind/P521Group.lean`: that
  `p521` is prime, by Lucas–Lehmer, `n521` is prime, by a Pratt certificate,
  and G and its multiples by [1, n) are finite points of order n.
- `Rind/Edwards.lean`: the twisted Edwards group law, from the Beneficial AI
  Foundation's curve25519-dalek simulation under the MIT license;
  `Rind/Ed25519Group.lean`: that `d` is a non-square, so `edMul` and `edPow`
  are that group's addition and multiples, that `L` is prime, by a Pratt
  certificate, the group's orders, and `half_size_iff`, the half-size check's
  argument;
  `Rind/X86_64/HalfSize.lean`, on both targets: `mid::half_size::split`;
  `Rind/Ed25519Points.lean`: extended and cached coordinates with
  curve25519-dalek's doubling and addition;
- `Rind/X86_64/Naf.lean`, on both targets: that `low::generic::naf::public_naf`
  writes a scalar's width-2, width-4, width-5, width-6, or width-8 non-adjacent
  form, for any number of words, which P-256's and P-384's ECDSA verification
  and Ed25519's multi-scalar multiplication read;
  `Rind/X86_64/Ed25519Msm.lean`: that multiplication, its static tables
  included.
- `Rind/X86_64/P521Msm.lean`, on both targets: P-521's point operations over
  s2n-bignum's routines, and `Field.as_affine_spec`, that
  `JacobianPoint::as_affine` returns the reduced affine coordinates of a
  finite point and `(0, 0)` at infinity. `Rind/X86_64/P256Mont.lean` covers Montgomery
  representatives in `P256.Field` on x86_64, aarch64 and armv7.
  `Rind/X86_64/NistField.lean` covers Montgomery representatives in
  `P384.Field` and reduced values in `P521.Field` on x86_64 and aarch64.
  `Rind/X86_64/NistBytes.lean`: P-521's big-endian reads.
- `Rind/X86_64/P256Dispatch.lean`, `Rind/X86_64/P256Agree.lean`, and
  `Rind/X86_64/P256.lean`: the hand model of P-256's key generation, and the
  P-256 curve proofs on both targets. `Rind/X86_64/P256Agreement.lean`
  applies them to the agreement API.
- `Rind/VgNist.lean`: that pyca/verified-garbage's NIST curve specs are
  rind's for any curve that matches; `Rind/VgP256.lean` and
  `Rind/VgP384.lean`: that VG's P-256 and P-384 match, and
  `Rind/<Arch>/VgP256.lean` and `Rind/<Arch>/VgP384.lean`, one per target,
  the proofs using VG's checked P-256 and P-384 contracts.
- `Rind/P256Booth.lean`: the arithmetic of x86_64's Booth-recoded generator
  multiplication.
- `Rind/<Arch>/P256Table.lean` and `Rind/<Arch>/P256Base.lean`, one per
  target: its generator table's proof, and what the shared proofs take of its
  generator multiplication and table, `base_multiply_spec` and `first_row`,
  with x86_64's `jac_base_multiply_spec` for its key check.
- `Rind/X86_64/EcdsaDispatch.lean`, `Rind/X86_64/P256Ecdsa.lean`, and
  `Rind/X86_64/P256Signature.lean`, on both targets, over
  `Rind/<Arch>/P256KeyCheck.lean`, one per target: the hand model of ECDSA's
  dispatch and key generation, the proof of `high::ecdsa` and `mid::p256`'s
  ECDSA at P-256, the signature API's theorems, and each target's check of a
  key pair's public key.
- `Rind/X86_64/P384Ecdsa.lean` and `Rind/X86_64/P384Signature.lean`, on both
  targets, over `Rind/<Arch>/P384KeyCheck.lean`, one per target: the same for
  P-384 with a digest of any length, SHA-384 among them.
- `Rind/X86_64/P521Ecdsa.lean` and `Rind/X86_64/P521Signature.lean`, on both
  targets, over `Rind/<Arch>/P521KeyCheck.lean`, one per target: the same for
  P-521 with SHA-512.
- `Rind/X86_64/KeyLoad.lean`, on both targets: P-256 and P-384 PKCS#8 and
  SEC 1 key loading for signatures over `Rind/Der/Keys.lean`'s decoders.
  `P256AgreementKeyLoad.lean` and `P384AgreementKeyLoad.lean` apply the
  same decoders to the agreement API.
- `Rind/X86_64/EcdsaPublicKey.lean`, on both targets: the signature API's
  P-256, P-384, and P-521 `ecdsa::PublicKey::new` of every SEC 1 point form, over
  `sec1::hybrid` and each curve's `PublicKey::decompress`, with each curve's own
  hash and, as `public_key_new_fixed` and `public_key_new_asn1`, any other;
  `Rind/X86_64/EcdsaPanicFree.lean`, on both targets and armv7: that
  key loading, agreement, SPKI parsing and verification with any of
  the three hashes never panic under their entry-point hypotheses;
  `Rind/X86_64/P256Decompress.lean` and `Rind/X86_64/P384Decompress.lean`, on
  both targets: that `from_x962_compressed` returns the point SEC 1's
  decompression names, or an error when there is none.

## Trust base

Beyond Lean's kernel, the items below. Those that trust a Rind-authored spec
to transliterate a standard, rather than an audited upstream spec, are
unaudited until a proof shows the spec equal to an audited one, as
[`admin/lean_foundations.py`](../admin/lean_foundations.py) records:
`admin/bench-report` marks a theorem stated in one ? at best, however many
vectors the spec passes.

- Charon and Aeneas's translation, and Aeneas's models of `core`, with
  the models in `Rind/Core.lean` and `Rind/CoreLittleEndian.lean`.
- That each hand model computes what the Rust it quotes does. They add no
  axiom.
- For the theorems that rest on `bv_decide`, the bitsliced AES's among them,
  Lean's compiler: each call adds an axiom that the compiled LRAT checker
  accepted a SAT solver's certificate. cake_lpr rechecks each certificate
  against the regenerated CNF, so the compiled bit-blaster and CNF generator
  stay trusted but Lean's LRAT checker does not, as
  [`bv_decide` certificates](#bv_decide-certificates) describes.
- That [HaclHashSpec](Rind/HaclHashSpec.lean) faithfully transcribes the
  pinned HACL* padding, block processing and output for SHA-1, SHA-256 and
  MD5, using Cryptol for SHA-256 compression. Lean proves the three hashes
  equal to `Exec.HashSpec` and connects the HOL Light SHA-1 block via `block_words`.
- That `Rind/Exec/HashSpec.lean` transliterates RFC 8018;
  its HMAC and HKDF rest instead on
  [HACL*'s agile specs](#hacl-agile-hmac-and-hkdf).
- That `Rind/HaclHpke.lean` transliterates HACL*'s `Spec.Agile.HPKE.fst` and `.fsti` at commit
  `f557259007db9933442dde10aa995c1b00bd3446` and proves Rind's RFC 9180 key schedule, nonces and export equal to it. Its
  ExtractAndExpand correspondence is limited to DHKEM(P-256, HKDF-SHA256) and DHKEM(X25519, HKDF-SHA256),
  while suite-ID encodings, DHKEM scalar derivations and draft-ietf-hpke-pq labeled SHAKE256 seed derivation
  remain awaiting grounding.
- **HOL Light X25519 definition equivalence.** The s2n-bignum X25519 and
  X25519-base routine contracts on x86_64 and aarch64 and
  `X25519_NEON_SUBROUTINE_CORRECT` on armv7 state HOL Light's
  [`rfcx25519(k,q)`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L608), which their axioms read as
  Lean's `rind.spec.rfcx25519 k q`, which runs HOL Light's ladder and
  divides in `ZMod`, where HOL Light's `inverse_mod` makes a choice.
  `rind.spec.hol.rfcx25519_eq` in
  [`Rind/X25519Ladder.lean`](Rind/X25519Ladder.lean) proves the two equal
  for all numbers, so what stays trusted is that
  [`Rind/HolX25519.lean`](Rind/HolX25519.lean) transliterates `rfcx25519`,
  the definition of the `purex25519` it applies,
  [`purex25519_def`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L349), and the
  [`montgomery_xzdouble` and `montgomery_xzdiffadd`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/xzprojective.ml#L29)
  that defines its ladder with, over `integer_mod_ring p_25519` with the
  operations
  [`INTEGER_MOD_RING_CLAUSES`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/Library/ringtheory.ml#L16974) states.
  HOL Light proves, as its theorem `purex25519`, that this is the
  x-coordinate of the scalar multiple over the field's extension by the
  square root of 2, whose points cover curve25519 and its twist.
  `rind.spec.rfcx25519_eq_ladder` proves the spec RFC 7748's ladder with
  conditional swaps, as Beneficial AI Foundation states it, through which
  `vgX25519_eq_rfcx25519` and `dalekX25519_eq_rfcx25519` hold for all
  numeric inputs.
- The restatement of each s2n-bignum, mlkem-native, and aws-lc-verification
  theorem, and of each of rind's own HOL Light theorems, as an axiom, under the composition rule in the
  [verification epic](/quest/m2/verified/README.md#composition-rule), and on aarch64 the
  caveats aws-lc-verification lists for its NSym proof. It lets a
  group-membership fact a proof must decide be its defining equation, so
  `group_carrier p256_group` is the curve equation that HOL Light's
  [`P256_GROUP`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/nistp256.ml#L82)
  proves it is, and `group_carrier edwards25519_group` the one
  [`EDWARDS25519_GROUP`](https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/edwards25519.ml#L92)
  does. A function a proof must compute, such as `group_pow p256_group`, is
  its HOL Light definition, transliterated, rather than opaque, so `nist.add`,
  `nist.pow`, and `nist.inv` in `Rind/Spec.lean` are trusted to be
  `weierstrass_add`, `group_pow`, and `ring_inv` on each NIST curve's group,
  and `edMul` and `edPow` in `Rind/Ed25519.lean` `edwards_add` and
  `group_pow` on `edwards25519_group`.
- That `Rind/SymCrypt/Sha3.lean` is FIPS 202, as SymCrypt's authors state,
  and that `Rind/Exec/Keccak.lean` transliterates s2n-bignum's `keccak_spec.ml`,
  in which the Keccak-f axioms state their results.
- That `Rind/SymCrypt/MlKem.lean` is FIPS 203, as SymCrypt's authors state,
  and that `Rind/S2nMlKem.lean` transliterates the s2n-bignum ML-KEM specs it
  names.
- That `Rind/XWing.lean` transliterates draft-connolly-cfrg-xwing-kem at the
  commit it cites.
- That `Rind/MlKemPacking.lean`'s `numOfWords` and `wordsOfNum`
  transliterate s2n-bignum's `num_of_wordlist` and `wordlist_of_num`, and its
  `compressD` mlkem-native's `compress_d`, in which the ML-KEM routines'
  axioms state their results.
- That `admin/prove`'s text comparison of aarch64's rejection-sampling table
  with s2n-bignum's reads both correctly.
- That `Rind/S2nGcm.lean` and `Rind/S2nGcmAe.lean` transliterate the
  s2n-bignum AES, GHASH, GCM, and key-schedule specs they name, and
  `Rind/Armv7/AesSpec.lean` rind's `armv7/aesv8_spec.ml`,
  `armv7/aes_ctr32_spec.ml`, `armv7/aes_hw_cbc_encrypt.ml`'s CBC chaining,
  `armv7/aes_cipher_spec.ml`, `common/fips197_192.ml`,
  `armv7/bsaes_schedule.ml`, `vpaes_encrypt.ml`'s `vpaes_schedule`,
  `armv7/vpaes_set_decrypt_key.ml`'s `aes_fips_dec_keys`,
  `vpaes_decrypt_key_to_bsaes.ml`'s `vpaes_dec_schedule`,
  `bsaes_cbc_encrypt.ml`'s `bsaes_cbc_prev`, `bsaes_ctr32.ml`'s
  `bsaes_ctr32_stream`, and s2n-bignum's `aese`, `aesmc`,
  `aes_shift_rows`, and `aes_mix_columns`, and `Rind/Armv7/AesInverseTables.lean`
  s2n-bignum's `aesd`, `aesimc`, `aes_inv_shift_rows`, and the inverse
  `MixColumns` word.
- That `Rind/Exec/Fips256.lean` and `Rind/Exec/Fips512.lean` restate
  cryptol-specs' `processBlock_Common` for SHA-256 and SHA-512 respectively,
  `Rind/Sha2.lean` restates its SHA-512, `Rind/Exec/S2nSha256.lean` and
  `Rind/Exec/S2nSha512.lean` transliterate s2n-bignum's SHA-256 and SHA-512 specs,
  `Rind/HolSha1.lean` rind's HOL Light SHA-1 spec, `sha1_spec.ml`, and
  `Rind/S2nChaCha20Poly1305.lean` rind's HOL Light ChaCha20-Poly1305 spec.
- That `Rind/Rsa.lean` transliterates RFC 8017's RSASSA-PKCS1-v1_5 signing
  and verification, RSAES-OAEP encryption and decryption, and RSASP1 and RSADP
  by the CRT. `Rind/RsaPssHacl.lean` proves its RSASSA-PSS equal to
  `Rind/Hacl/RsaPss.lean`'s, signing for keys whose CRT operation computes
  `m^d mod n` and whose `e` inverts it.
- That `Rind/HaclAes.lean` transliterates HACL*'s AES-128 and AES-256
  encryption and CTR from `Spec.AES`, `Spec.GaloisField`, `Spec.Agile.Cipher`
  and `Spec.Agile.CTR`, including the loops and byte conversions from
  `Lib.LoopCombinators`, `Lib.Sequence` and `Lib.ByteSequence` at
  [f557259007db](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446).
- That `Rind/Hacl/RsaPss.lean` transliterates HACL*'s `specs/Spec.RSAPSS.fst`
  and the library definitions it uses, at the commit it cites.
- That `Rind/HaclRfc8439.lean` transliterates HACL*'s
  `Spec.Chacha20.fst`, `Spec.Poly1305.fst`, and `Spec.Chacha20Poly1305.fst`
  at commit [f557259007db9933442dde10aa995c1b00bd3446](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446),
  including its `Lib.ByteSequence` little-endian conversions; that
  `Rind/Spec.lean`'s remaining ChaCha20 header-protection mask, HChaCha20 and
  XChaCha20-Poly1305 transliterate RFC 9001 and draft-irtf-cfrg-xchacha-03,
  its ECDSA FIPS 186-5, and
  `Rind/Ed25519.lean` transliterates the HOL Light group and s2n-bignum's
  encoding and decoding of edwards25519 points, whose `ed25519_decode` picks
  by Hilbert's choice as Lean's `Classical.epsilon` does. `Rind/HaclEd25519.lean`
  transliterates HACL*'s `Spec.Ed25519.fst` at the same commit. HACL*'s
  cofactorless verifier accepts small-order points; rind's key API applies its
  own `edSmallOrderY` rejection, which `smallOrderY_iff` characterizes beside
  that spec.
- That `Rind/Vale.lean` transliterates Vale's AES and GF(2^128) specs and
  `hkeys_reqs_pub`, with the round functions Vale's AES spec assumes read as
  FIPS 197's, the S-box and `MixColumns` irreducible; that
  `Rind/AesInverse.lean` transliterates FIPS 197's equivalent inverse cipher,
  its inverse S-box and `InvMixColumns` irreducible; and that `Rind/Aes.lean`'s header
  mask is RFC 9001's, `Rind/AesModes.lean`'s CTR and CBC SP 800-38A's with
  RFC 5652's PKCS#7 padding, and `Rind/AesKw.lean`'s KW and KWP SP 800-38F's.
- That `Rind/X86_64/Simd.lean`'s and `Rind/Aarch64/Neon.lean`'s intrinsics
  compute what their instructions do beyond the inputs they are tested on.
  For the carry-less product, `Rind/X86_64/Ghash.lean` proves the packed
  PCLMULQDQ result for every immediate against SymCrypt's `clmul64` at
  `c2e575ac`. Only the pure definition is imported. The lane selectors
  agree with upstream [x86_PCLMULQDQ](https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/x86.ml#L1333-L1342)
  by inspection. `Rind/Aarch64/GhashPmull.lean` proves agreement with
  ArmPilot's `PolynomialMult`. This still trusts `admin/import-sail`'s
  replacement of the ASL loop by a fold and leaves decoding unchecked.
  The vector and fuzz drivers compare PSHUFB at all three widths and Arm
  TBL against Rust byte indexing. They also observe the SSE2 AES register
  load, mask packing and store separately so two reversed operations cannot
  cancel. These comparisons check memory order, not instruction decoding.
  `admin/simd-vectors.rs` runs each x86_64 instruction on the checking
  machine's CPU, on every immediate it reads, zero and all-ones lanes, and
  random inputs from a fixed seed, and Lean checks each model gives the
  same. `admin/neon-vectors.rs` does the same for the aarch64 ones; its
  output is committed as `Rind/Aarch64/NeonVectors.lean`, which Lean checks
  on any host, and the `prove` workflow reruns it on an aarch64 CPU and fails
  if the output changed. `admin/avx512-vectors.rs` does the same for the
  AVX-512, VAES, and VPCLMULQDQ ones, committed as
  `Rind/X86_64/Avx512Vectors.lean`; `admin/prove` reruns it only on a CPU
  with those features, and fails if the output changed. The eight-way ML-KEM
  sampler's come last, after a marker line, and also need VBMI and VBMI2;
  without those, `admin/prove` compares through the marker. The AES models
  run the S-box and `MixColumns` as FIPS 197 computes them, bodies Lean
  evaluates while proofs keep the two opaque. All are tested on hardware,
  none under an emulator; `admin/prove` fails on a `core.core_arch` model it
  does not test.
- For `Rind/X86_64/Generated/S2n*.lean` and their AArch64 counterparts,
  the [generator's rules](#generated-axioms). These trust that loading an
  upstream proof file with `prove` admitting each goal prints the statement
  upstream proves. For rind's own proofs, the real proof run checks the
  printed statements. Both rely on the TOML vocabulary, the conjuncts
  `DROPPED` lists, the Rust binding and the frame check.
- For the axioms in `Rind/Armv7/Generated/{HolLight,Aes,RsaMont}.lean`, the AArch32
  binding, `DROPPED` and frame rules and the vocabulary of
  `admin/hol-axioms-armv7`, over the statements `admin/prove hol-light armv7`
  checks it proved against the emitted code.
- For the Lean proofs of rind's assembly, VG's models, which
  `admin/prove vg` checks against the CPU, and rind's extension of them in
  `verified-garbage/RindIsa/`, its semantics and its encoder, which `admin/prove
  vg` checks the same way and `admin/prove lean` against the bytes rind's
  Linux build emits.
- For the wrapper axioms under `Generated/`, that the quoted Rust call runs
  the byte-checked program with the binding's ABI and argument and result
  layout. `Rind/AssemblyAxiom.lean` reads the checked theorem's entry and exit
  conditions and matches them against the binding before substituting the
  arguments and result for the typed memory observations. The binding
  assumes Rust's borrow and ABI give the required separation, stack, and
  regions at entry. `admin/prove lean` checks the Rust quotes and the
  calls' ABI and symbols against the callees' signatures.
  `admin/assembly-wrapper-bindings` resolves each Rust operand and supplies
  its ABI register and wrapper argument to the Lean generator. For x86_64 aws-lc P-256
  it checks that both RDI and RSI receive the mutable Jacobian pointer
  and RDX receives the affine pointer. The statements
  for `bn_mulx4x_mont` and `chacha20_ctr32_ssse3_4x` take `LinuxBuild`.
  For the remaining
  wrappers, `admin/apple-bytes` checks the Apple assembly against the
  GNU/Linux build where present. Apple omits scalar SHA-256.
  On other non-Apple AArch64 targets, the contract relies
  on the shared Linux assembly and AAPCS64 convention. The proof run
  compares both generated directories against the committed files owned by
  the Lean assembly generator, including when Lake reused the proof.
- That rind's inline assembly is s2n-bignum's, aws-lc's, and Vale's object
  code, as for `benchmarks/verified.toml`'s other entries, except where a
  proof in `hol-light/` or a Lean proof above covers the bytes rind's build
  emits. For those, HOL
  Light's kernel and s2n-bignum's instruction models, as for s2n-bignum's
  own theorems, with the fork's additions to the x86 model, from
  awslabs/s2n-bignum#450 and rind's own, which
  `admin/prove cosim` checks against the CPU as s2n-bignum checks its own.
- For X25519 and Ed25519 on armv7 and the portable backend
  (including microcontrollers), BAIF's `RustAx.subtle` contract and the
  translation and patches `admin/prove dalek` checks against the crates.io
  release. For the 64-bit backend this includes folding `SIXTEEN_P` to literal
  limbs and trusting rustc's compile-time equality check. The ordinary
  portable Ed25519 caller translation is shared across limb widths and assumes
  the Rust above dalek is width-independent. The microcontroller callers
  are translated separately. X25519 agreement, including its use in portable X-Wing, also relies on BAIF's
  `RustAx.zeroize`. For X25519's NEON
  ladder, the fork's AArch32 model in `aarch32/`, which `admin/prove cosim`
  checks against qemu-arm.
- The translation ignores drops, which here wipe keys and keyed state and
  restore CPU state, and computes nothing an output
  depends on.

### Generated axioms

`admin/hol-axioms` generates the axioms its TOML manifests list from
the statements of the HOL Light theorems they cite, so a restatement cannot
say more than its theorem. `admin/prove bytes` runs it, in the `hol-light`
dev shell, and fails if a committed file under `Rind/<Arch>/Generated/` with
its header differs from its output. The hand-written statement each replaces
stays a theorem, under its old name and `@[step]`, proven from the generated
axiom, so a hand-written statement stronger than its theorem fails to build,
as `admin/test-hol-axioms.lean` checks.

armv7's cited theorems are all rind's own, on the fork's AArch32 model, which
`Axiom`'s readers do not cover, so `admin/hol-axioms-armv7` translates them,
from the statements `admin/prove hol-light armv7` checks are the proven ones
in `proofs/hol-light/armv7/statements.json`. It reads each Rust wrapper's one
`asm_call!` structurally against the routine's `extern "C"` declaration,
through any `unsafe fn` helper it delegates to, and binds each argument
register or stack word, in the AAPCS order, to what the Rust passes: a
borrowed slice, array, or struct, a local it reads back or discards (the crypto
extension's CBC IV copy), a literal, a length, or a table of a key's length such as
`key_bits`. Struct layouts and alignments are C's, read from the Rust
`repr(C)` types, so an `AES_KEY` is its 244 bytes with `repr(align(16))`. It
checks the routine's bytes against the object the proof asserts, its entry
offset against the proof's symbol check, and the code alignment against the
source's `.align`, which `admin/prove hol-light armv7` checks rind's object
keeps; every memory access against the borrowed objects, the
code, and the callee's frame below sp, whatever size the theorem gives it;
and the register frame against the AAPCS. `DROPPED` lists each premise a
rule discharges, among them that a slice's byte length fits below 2^31, as
Rust keeps every object below `isize::MAX` bytes; a premise no rule meets,
such as bsaes's minimum of eight blocks or CBC's allowed remainders, stays
a hypothesis. For two mutable borrows the generated result uses Aeneas's
parameter order. In `cbc_decrypt_bsaes` the first projection is the updated
IV and the second is the decrypted slice. When a wrapper
narrows the return word, the theorem must bound the word before the
narrowing. The prefix comparison's axiom keeps the premise that the length
fits the 32-bit argument register, since Lean's `usize` is 64 bits wide;
`Rind/Armv7/CtEqual.lean` states it as a hypothesis of
`ct_compare_bytes_spec`, `ct_equal_word_spec`, and `ct_equal_spec`, which
each caller discharges from its tag's length of at most 16 bytes, or HMAC's
`verify` from its digest's of at most 64. A variable the theorem leaves free,
such as AES's round keys `ks`, becomes the axiom's argument with its
preconditions as hypotheses; `Rind/Armv7/AesHw.lean` and `AesNeon.lean`
instantiate it with the round keys the key's `AES_KEY` fields hold.

The SHA-1, SHA-256 and SHA-512 wrappers pass the routine `blocks.len() / 64`
(or `/ 128`) blocks. Each generated axiom requires a nonempty slice of whole
blocks shorter than 2^32 bytes. The dispatch theorems take the byte bound
per slice from their callers. This lets a streaming context process a larger
total across updates. The axioms bind the message
blocks by the theorems' quantified big-endian word reads, and state what the
routine writes to the state array once Lean proves the spec's output has the
same length.

The x86_64 and AArch64 rules rely on the following.

- **Reading the statement.** HOL Light loads s2n-bignum's base and then each
  cited proof file, with the printing program's `prove` admitting each goal,
  so it parses and type-checks every statement as the real proof does,
  without the proof's run time, and prints each cited theorem's conclusion as
  JSON, fully parenthesized and typed, with the frame's ABI abbreviations
  rewritten to their definitions. Whether the statement is proven stays with
  upstream's published proof. Each object a proof file asserts its bytes
  against is assembled from the fork's source, so `define_assert_from_elf`
  checks the bytes as in s2n-bignum's own build. A cited file must be the one
  `admin/prove-bytes` checks the wrapper's block against, unchanged from
  upstream at the fork's base, as `admin/prove bytes` checks of the whole
  fork before it runs, comparing it with upstream's tree, or one the fork's
  `RIND.md` lists as changed, with its routine source or not. The axiom then
  cites the fork's file, whose proof `admin/prove hol-light` checks, since
  upstream's CI checks only upstream's. A `RIND.md` bullet that names no file
  in backticks on its first line fails the run, since that is all
  `fork_unchanged` reads of it. The definitions and
  decoder the statements load are the fork's: its `x86/proofs/x86.ml`,
  `decode.ml`, and `instruction.ml`, which `RIND.md` lists as changed only
  to add instructions, so the ABI frame lists the frame check expands and the
  decoding of each prologue and epilogue instruction are trusted as theirs. The statements are cached under a key that hashes
  the printing program with every file it loads, the fork, and the dev shell;
  the comparison runs on a cache hit too.
  For rind's own proofs, each HOL Light worker prints the cited statements
  after proving them. `admin/prove hol-light` compares successful workers'
  statements with the committed `proofs/hol-light/<arch>/statements.json`,
  which `admin/prove bytes` reads. Each cited unit's cache key includes that
  snapshot. To refresh it, run `admin/prove hol-light <arch>` for all cited
  units, then copy `.tmp/prove/hol-light/<arch>-statements.json` to the
  committed path. Only real proof runs write these statements.
  Separate print sessions isolate the Edwards base multiplication definitions
  that clash with the other x86_64 proofs, and the compression theorems
  from the mlkem-native revision pinned by `admin/import-mlkem-native`.
- **Dropped machine conjuncts.** `DROPPED` in `admin/hol-axioms` lists each
  with its reason: the entry and return address, the stack pointer, the
  return address's slot, `C_ARGUMENTS`, the routine's bytes and its constant
  table's (which `admin/prove bytes` checks in the Linux build and
  `admin/apple-bytes` in Apple's; the axiom takes `LinuxBuild` for a routine
  `admin/apple-bytes` lists as unchecked), and a table's RIP-relative reach,
  which the linker guarantees. For s2n-bignum a table drops only for a
  block with one `sym` operand whose bytes `admin/prove bytes` checks are
  the routine's `_constant`. For rind's own naked functions the generator
  reads the table layout from Rust and checks the relocation offsets in
  the object the HOL Light proof asserts.
- **`nonoverlapping`.** Each range resolves to an allocation, an offset, and
  a length; a range naming an argument must lie inside it, and the code's,
  a number or its own `LENGTH` (`_mc` in the main theorem, `_tmc` in the
  core), measured from wherever it starts, must end within the bytes the proof asserts
  or the wrapper's restores after the block, at least 2 bytes for each
  callee-saved register the block writes (upstream's
  `curve25519_x25519base_alt` theorems state 4 bytes more than the code).
  No range may
  reach 2^63 bytes from its allocation's base, so no two offsets name one
  address by wrapping around the 64-bit address space. A conjunct drops
  only between distinct allocations one of which is a `&mut` argument, the
  routine's code, or its stack, or the constant table against anything but a
  `&` argument, or between disjoint parts of one allocation. Two `&`
  arguments may alias. For aligned x86_64 word arrays a sufficient hypothesis
  is that the arrays have no word in common, since an overlap must include
  a whole word. Overlapping ranges of the same pointer require `False`,
  including parameters bound to the same Rust argument. Other unresolved
  overlaps fail generation.
  `nonoverlapping_modulo (2 EXP 64) (val p,n) (val q,m)`, which defines
  `nonoverlapping (p,n) (q,m)`, reads alike, with the code's address `pc`,
  a number there, standing for `word pc`. `p = q \/ nonoverlapping ...`, in
  the subroutine theorem or its core, drops where its second disjunct would.
- **AArch64 inline blocks.** `aligned_bytes_loaded` requires the bytes
  checked by the Linux and Apple builds and the instruction alignment
  AArch64 guarantees. The generator binds `PC` to the block entry and
  `C_ARGUMENTS` to the wrapper's operands in `X0` through `X7`. The direct
  theorem must end at the routine's return instruction, which the byte
  check matches to the block exit. For a block that calls local subroutines,
  this is the first return instruction. A subroutine theorem gets its arbitrary
  return address from `X30` and its stack from `SP`, aligned to 16 bytes by
  the Rust inline assembly contract and AAPCS64. Its core frame can
  exclude caller-saved registers if the instructions outside its range
  are matched stack saves and restores, and every core precondition holds
  at that entry. Those are pushes of callee-saved pairs and frame
  allocations, undone in reverse, then stores of callee-saved pairs into
  the allocated frame, loaded back in any order before it is freed. A core
  whose local subroutines push below its entry names that stack's base, a
  multiple of 16 bytes further down, which the block's stack then includes.
  The stack ranges the generator drops must fit in the space those
  instructions allocate. Any slice bounds needed by the core frame also
  become hypotheses.
  For wider ABI frames the generator also decodes the proven bytes with
  GNU objdump. It accepts only known instructions, counts every named
  register as potentially written, expands SIMD ranges and includes the link
  register for `BL`. Leaf routines allocate their frame with a single
  aligned `SUB SP, SP, #n`. The reader also accepts eight-way GCM
  decryption's `STP D8, D9, [SP, #-80]!`. The naked compression and Montgomery
  calls bind their C signatures and use the AAPCS64 frame. The latter keeps
  the wrapper's length checks and assumes Linux and macOS user addresses
  leave room to add 32 to the input and modulus pointers.
- **AArch64 specializations.** P-256's fixed window of six selects 43 rows
  of 32 affine points from the table argument. The GCM reader checks the
  in-place pointers and bit length, preserves the eight-way address premise,
  and matches the GHASH source, round keys, counter and tag. The sampler
  reader checks packed digit widths, input lengths, tables and returned
  prefixes. Separate HOL sessions load the ML-KEM and ML-DSA uniform
  samplers because their constants clash. The ML-DSA eta samplers use
  ML-KEM's table, checked by `admin/prove lean`.
- **Values and results.** `bignum_from_memory (p,k) s = v` binds `v` to the
  `k` words at its offset in the argument `p` names, which they must lie
  inside; in the postcondition, of the result for the `&mut` argument.
  `bignum_pair_from_memory`, `bignum_triple_from_memory`, and
  `bignum_quadruple_from_memory` read two, three, or four such numbers one
  after another, as a tuple; `wordlist_from_memory` reads words as a list,
  of `u8`, `i16`, `i32`, or `u64` as its words are 8, 16, 32, or 64 bits
  wide, and `read (memory :> bytes (p,k))` the number `k` bytes of a `u8`
  array encode, or of a wider array its words, least significant first. A read of a slice must be of all of it, its length the variable
  the block passes the slice's `len()` in, or another slice's: a read of
  `p` at `q`'s length reads all of `p` under the hypothesis
  `p.val.length = q.val.length`, and a range `(p,c * val k)`, `k` `q`'s
  length, lies inside `p` under `c * q.val.length ≤ p.val.length`, only in
  a checking wrapper's `<name>_unchecked` routine, below, whose wrapper
  asserts those lengths. Fixed reads also require the slice to have the
  stated length. Scratch space only needs to cover the range the frame
  writes. These hypotheses precede the theorem's own. Any other wrapper's
  block reads each slice at its own length. `C_RETURN s = w`, or `read RAX s = w`, which defines it, states the
  wrapper's result, which must return the block's `rax` output `ret`
  through one of `RESULTS`' expressions (`ret`, `ret as usize`, `ret == 0`,
  `ret > 0`): `w` is `word n`, `word (bitval b)`, or a `COND` of them, and
  the axiom states the result as that value, opening `Classical` for an
  `if` on a proposition. A `&mut` slice's result keeps its length, which no
  code can change. `read (memory :> bytesN p) s` reads one element of an
  argument's array, its integers `N` bits wide, at a constant offset or at
  `p` plus a constant and multiples of `N/8` times terms, such as `N/8 *
  (32 * j + i)`, every value of each of which a quantifier `!i. i < k ==>
  ...` keeps inside the array, or inside one row of an array of rows. A
  word, read or passed by value, is its `BitVec`. `!i. i < k ==> !j. j < l
  ==> read ... = f i j` binds `f` to the function reading those elements,
  anywhere it is used, applied or not: the theorem holds of every `f` its
  antecedent allows, and that function, whatever it reads past the bounds,
  is one. A row of an array of arrays reads as that row. A theorem
  variable bound in no role, such as `l` in `read (memory :> bytes (a,384))
  s = num_of_wordlist l ==> LENGTH l = 256 ==> ...`, stays a variable: the
  result quantifies it over the hypotheses and conjuncts that mention it,
  which then state nothing of a run for an `l` no run has. Every
  other antecedent and precondition conjunct becomes a hypothesis, and every
  other postcondition conjunct the result. AArch64 signed word results
  (`ival`) use `BitVec.toInt`, and a `u8` result equals the low byte of
  an existentially quantified return word. A quantifier inside one becomes
  Lean's, its variable renamed away from every other name the axiom uses,
  and a `let` its body with the bound term in place of its variable. The postcondition must set RIP to
  the return address and pop it, or leave RSP unstated for a block whose
  core theorem's frame keeps RSP and which runs nothing outside its range
  but the stripped `ret`, so returns with RSP where it found it.
- **Vocabulary.** `admin/hol-axioms.toml` maps each HOL Light constant, at its
  type, or term shape to Lean, each with why the two mean the same; a shape
  may take subterms, which it translates in turn, as
  `if p_256 divides n then 0 else inverse_mod p_256 n` takes `n`. A
  constant defined as a numeral, such as `p_256`, is checked equal in Lean,
  and `inverse_mod p_256 (2 EXP 256)` is checked to be the inverse of
  `2 ^ 256` below `p256`. A shape's `?n` holes match any term, the same
  one at each use, so a term whose meaning depends on its context, such as
  `ed25519_decode n` under `ed25519_validencode n`, translates only in that
  context. An unlisted constant or term shape fails the run.
- **Binding.** The generator reads the wrapper from the Rust: an
  `#[inline(never)]` function, `pub(crate)`, or for a routine whose slices'
  lengths are related the private `unsafe fn <name>_unchecked` its checking
  wrapper calls, whose body is one `asm!` block, and for a
  result, `let ret: u64;` before it and one of `RESULTS` after it, passing
  each `C_ARGUMENTS` position's argument by `as_ptr` or `as_mut_ptr` of an
  array or slice, or of the field `.0` of a struct around an array, a
  slice's `len()`, or a `u64` by value. An array holds
  `u8`, `i16`, `i32`, or `u64`, directly, in rows (an array of arrays, or of
  structs Rust does not pad), or in a `#[repr(C, align(a))]` struct around
  it, whose alignment drops an `aligned n p` antecedent where `n` divides
  it and `p`'s offset. Each argument goes in its System V register, every
  output operand's destination `_` but the result's `ret`.
  AArch64 uses the AAPCS64 registers and reads the output from the register
  assigned to the result. It recognizes conversions to `u8` or `usize`
  and comparisons of the word to zero. It also recognizes the compare
  wrappers' minimum length and the two little-endian limbs of a
  `u128::from_ne_bytes` operand.
  A variable bound in two roles (entry, stack pointer, return address,
  argument, table, or value) fails, as does a second read of RIP or RSP, and
  anything else.
  A checking wrapper, which `admin/parse-asm` emits around every routine
  whose Rust asserts its slices' lengths, holds only those assertions and
  the call; `admin/prove` `--include`s it, so Aeneas translates the
  assertions, and leaves `<name>_unchecked` opaque. Each generated axiom about
  such a routine is about `<name>_unchecked`, and the theorem about the
  wrapper, under its old name, is proven from it through the assertions;
  `bignum_modadd_short` on each target checks a too-short slice fails the
  translated wrapper, as `wrappers_refuse_mismatched_slices` checks it
  panics in Rust.
- **Frame.** Each memory range the frame lets change must be the `&mut`
  argument's or below the stack pointer, where `asm!` without `nostack` may
  write. Each register it lets change must be one the block declares as an
  output, or one the block is shown to keep: `RSP`, which the stripped
  `ret`'s pop would have moved back, flags unless the block says it preserves
  them, and any register neither the core theorem's frame nor the prologue
  and epilogues around its range write. HOL Light decodes those, and each
  must be a `push` of a register, a `pop` in an epilogue, `sub` or `add` of
  a constant to `rsp`, or the `ret` ending each epilogue, which the block
  strips or `admin/prove bytes` checks branches to the block's end, so the
  core starts with the arguments the block passed. A core theorem that
  exits at several offsets, `read RIP s = word (pc + n1) \/ ...`, has an
  epilogue at each, the code after a `ret` before the last one being its
  own. Local subroutines may follow the last `ret`, where `admin/prove
  bytes` checks the block branches past them instead of returning, for a
  block holding their `ret`s and a core theorem: none of those forms
  branches, so only a call inside the core range, whose frame covers what
  they write, reaches them. A core theorem may set RSP to
  `word_add sp (word k)`, placing `sp` `k` bytes lower. The core theorem's own
  antecedents must hold of every run, as above, its stack range lying inside
  the block's own, placed by the prologue's depth, whose `sub` and `add`
  immediates are signed, and its precondition may only bind its variables,
  each in one role (an array's elements under a bounding quantifier, as
  above, or a list of words whose `num_of_wordlist` is a read of bytes,
  which every number is, of any width), and name its arguments, stack pointer, entry, and bytes,
  reading RSP at most once and loading its `_tmc` exactly once. An
  antecedent `LENGTH l = n` of such a list holds of a list whose `n` words
  hold as many bits as the read, so of one in every run. Its entry and exits must be
  `word pc` or `word (pc + n)` of the code's address, `n` a number or the
  length of its `_tmc`, or of all of it but its final `ret`, at the offsets
  HOL Light split the prologue and epilogues at. A subroutine theorem's frame lets every vector register
  change. A bound-free safety theorem may also bind the initial events
  and existentially quantify a trace function used only in its postcondition.
  A core theorem with a value bound cannot supply the frame.
- **Decoded register effects.** Without such a core theorem, HOL Light
  prints the complete decoded x86_64 block. The generator checks every
  instruction boundary against the byte check, including the bodies of
  local routines after the main return. It rejects unknown effects and
  indirect or out-of-block branches. It counts partial writes at full
  register width, both destinations of a multiply or exchange, and implicit
  string and vector writes. Only registers absent from those writes may
  be removed from the subroutine theorem's ABI frame by this check.
- **x86_64 bindings.** The generator reads the register operands and
  results of inline assembly and the System V argument order of naked
  function calls, including CPU tokens in the Lean call. SHA-256
  finalization reads both digest registers.
  System V calls start with an aligned stack and room for the callee's
  frame. Linux and macOS reserve page zero and the upper canonical half
  of the address space, so the SHA address bounds hold on both.

`admin/test-hol-axioms` checks the generator fails on a theorem citing the
wrong routine, a constant missing from the vocabulary, a core theorem assuming
`nonoverlapping` between two `&` inputs, a frame writing an input or a register the block does
not declare, one variable for two arguments or for the return address and
the result pointer, a core theorem whose precondition fixes its code's address or whose range is not where the
prologue and epilogues were split, an exit whose epilogue ends in no `ret`, a postcondition leaving RSP
unstated whose core theorem may move it, a list length whose words hold
fewer bits than the read binding the list, one variable for two slices' lengths, a
slice read for another's length, a postcondition dropping the wrapper's
result, code after the epilogue's `ret` without local subroutines, local
subroutines without frame evidence, a result through an expression outside
`RESULTS`, another register, or another type, and a hand-edited generated
file. It also checks that a subroutine's separation premise on shared word
arrays survives as a hypothesis and that a repeated pointer cannot silently
satisfy it on one P-256 dispatch target.

### The spec tests

From `proofs/`, `lake -d spec build` checks every module under
`Rind/Exec/` with only the Lean toolchain. The server build runs this check
before fetching proof dependencies. Both workspaces compile the same source
files. Keep equivalence proofs requiring Mathlib or Aeneas outside this
directory. The rest of the server still needs the proof workspace.

`admin/spec-tests` tests the transliterations above against what they
transliterate. `admin/prove spec-tests` builds the specs into an executable,
`Rind/SpecTest/Server.lean`'s `spec-server`, and the driver runs each on its
algorithm's published vectors in `thirdparty/vectors/` (CAVP's, Wycheproof's,
CCTV's, aws-lc's, and the RFCs' own), the ACVP vectors in `thirdparty/acvp/`,
and rind-ring's NIST RSA-PSS signing vectors. It also runs on random inputs from a fixed seed
compared with rind's output, and fails on any disagreement. The seed
reproduces every random input but those rind draws itself, having no seeded
API for them (RSA and ML-KEM keys, ML-KEM and X-Wing encapsulations, ML-DSA signatures,
ECDSA nonces, RSA-PSS salts, XChaCha20-Poly1305 nonces, and SLH-DSA keys and
signatures), which the module
documentation of `admin/spec-tests/src/lib.rs` lists. RFC 6979's nonce,
which rind computes only hedged with randomness of its own, is compared
instead with RustCrypto's `rfc6979` on every curve under SHA-256, SHA-384,
and SHA-512, so a P-521 candidate spans two or three HMAC outputs. By default
`admin/prove spec-tests` runs a sample: a vector file
of more than 400 cases runs every k-th, the specs too slow for that fewer (PBKDF2's 4096-iteration vectors, SymCrypt's
ML-KEM, and rind's ML-DSA, as `admin/spec-tests/src/cases.rs` says of each), and a budget of 8 random cases a test from seed 1. The
`prove` workflow's weekly `spec-tests` job samples nothing: it runs every
vector the filters in `cases.rs` admit, and a budget of 64 random cases a
test from the run's own seed, each of the driver's groups of sections on a
runner of its own (`SPEC_TESTS_GROUP`), all against one `spec-server` that
the workflow's `spec-server-build` job links with `admin/prove spec-server`
and hands each row as `SPEC_TESTS_SERVER`. Most filters keep a spec to the domain its
theorems pass it; one is a runtime limit, PBKDF2's vectors past 100,000
iterations (RFC 6070's 2^24), which would take hours. A case may send more than one request, ML-KEM's and ML-DSA's sampled runs
spend a quarter of the budget, SLH-DSA's specs, which hash 1,000 to 2,000 times a
second, run a handful of each set's ACVP vectors, and a few random cases
whatever the budget, as `slhdsa` in `cases.rs` lists, and the specs `NO_RANDOM` in
`admin/spec-tests/src/lib.rs` lists run on no random inputs; the driver's
table prints what each ran.

The separate weekly `model-check` job runs `admin/prove model-check`.
It translates the Rust dependencies of `Rind.SpecTest.ModelCheck`, links
`model-check` and runs the same driver with `SPEC_TESTS_GROUP=models`.
Both executables use `Rind.SpecTest.Framing` for line and binary requests.
The core models stay with the specs and need no Rust translation.

The `clmul` section compares the executable PCLMULQDQ and PMULL models
with a Rust polynomial product. It covers every immediate byte on distinct
lanes, zero and random inputs. `admin/spec-fuzz` drives the same comparison
through the binary server.

The `layout` and `shuffle` sections test the AES register
layouts and byte selectors. The `gcm-kernels` section seals with rind's
`Sealer` in two updates, including a split inside a block and input spanning
the 192-block loop, and checks AES-NI and bitsliced seal and open with a
PCLMUL table against the result. The `nohw-cbc`
section tests chaining in both directions across partial and full batches.

The `argon-block` section compares scalar and SIMD compression with a Rust
implementation of RFC 9106 §3.5. The `mcu` section checks SHA-256 instruction
RAM accessors and aligned Poly1305 word casts against Rust slice operations.
These oracles use independent Rust references. GCM and CBC call rind
directly. Linking the server translates the imported Rust families.
Running a supplied server needs no translator.

The `core` section, in the `rest` group, tests the standard-library models
the translations call, `Rind/Core.lean`'s and `Rind/CoreLittleEndian.lean`'s,
against a Rust oracle in `admin/spec-tests/src/core_models.rs`, which the
release profile builds with `overflow-checks = true` so that a model's panic
must match Rust's, on fixed and random inputs.
`admin/spec-tests/check-core-models` reads the models from the `.olean` files
the build wrote, so no Lean syntax hides one. Its `coverage` check, which
`admin/prove spec-server` runs, fails unless the oracle registers every
executable model, and exempts by name those with no behaviour to compare
(`NON_EXECUTABLE`), such as type aliases and the `Clone` of
`NonZeroU32Inner`, an alias of `Std.U32`. `admin/prove lean` runs the other two.
`imports`, before the build, keeps
`Rind.CoreLittleEndian` out of the Portable and MCU targets' imports.
`placement`, after it, keeps the native-endian models (`_ne_bytes`, `to_be`,
and the like) in `Rind.CoreLittleEndian` and every other standard-library
model in `Rind.Core`, refusing one in any other hand-written module but the
intrinsic models and the target-local `opaque`s `TARGET_LOCAL` lists. Neither
check reads names under `Aeneas.Std`, so `placement` does not classify such a
model: one in any hand-written module other than `Rind.Core` and
`Rind.CoreLittleEndian` is trusted, not checked, while one in those two still
needs an oracle registration to pass `coverage`.

A spec Lean cannot run fast enough, or at all, runs through an executable
twin in `Rind/SpecTest/`, proven equal to it on the inputs the proofs pass
it:

- `nist.inv`, `nist.add`, and `nist.pow`, which `Classical.choose` and a
  recursion once per unit of the scalar define, through `invC`, `addC`, and
  the double-and-add `powC` on points of the curve, and ECDSA's signing and
  verification over them (`Nist.lean`);
- `edDecode`, a choice, through `decodeC`, RFC 8032's square root, which
  `decodeC_spec` proves picks the point a valid encoding names and refuses
  every encoding that names none (`Ed25519.lean`);
- `rsavp1` and `rsasp1Crt`, which raise before they reduce, by
  square-and-multiply mod `n` and mod each prime, RSASSA-PKCS1-v1_5's and
  RSASSA-PSS's verifications, propositions with existential witnesses,
  decided, PSS's computing MGF1's mask once, and their signings over
  `rsasp1Crt`'s twin. RSAES-OAEP encryption and decryption use the same
  twins in `oaepEncryptC` and `oaepDecryptC` (`Rsa.lean`);
- Vale's `gf128MulLE`, a product of Mathlib polynomials, through
  `Rind/Gf128.lean`'s bitwise multiplication, and GHASH and AES-GCM over it
  (`Gcm.lean`);
- Vale's and FIPS 197's S-boxes, opaque to proofs, which run as tables that
  `sboxFast_eq` and `invSboxFast_eq` prove are the bodies they evaluate;
- SymCrypt's `K_PKE.KeyGen` and `K_PKE.Encrypt`, whose loops update `Â`, a
  function, which Lean's compiler eta-expands so that each read of an entry
  samples the matrix again, through twins that sample it once into a table,
  which `sampleMatrix_eq` proves is the loop's, and ML-KEM's key generation,
  encapsulation, and decapsulation over them (`MlKem.lean`);
- X-Wing's functions, compiled calling SymCrypt's ML-KEM and SHA-3 before
  the permutation's compiled twin, through twins over the ones above
  (`XWing.lean`);
- s2n-bignum's SHA-512 `hashBlocks`, whose transliterated message schedule
  recurses without sharing, through `hashBlocksC`, which reads FIPS 180-4's
  schedule list, which `schedule_getElem` proves holds the same words, and
  keeps s2n-bignum's rounds (`Rind/Exec/S2nSha512Test.lean`, proven in `Rind/SpecTest/S2nSha512.lean`);
- SHA-256, SHA-384, and SHA-512 through compression on arrays of machine
  words. The spec server uses these twins for HMAC, HKDF, PBKDF2, and RSA
  signing and verification. The equalities hold for every message (`Sha2.lean`).

`rfcx25519` runs directly on the RFC 7748, Wycheproof, and ACVP
Curve25519 vectors and against rind on random scalars and coordinates.
The tests exercise both settings of bit 255 of every non-canonical
coordinate in the masked range, small-order inputs, and scalar clamping.
X-Wing's spec tests call the same ladder.

`rfcx448` runs directly on Wycheproof's 56-byte inputs and against rind
on random scalars and coordinates. For KEM 0x0021, the RFC 9180 vectors
check the unclamped private bytes (erratum 7121) and the HKDF-SHA512
shared secret from the ladder output and the transmitted public keys.

The Ed25519 tests use the executable group operations in
`Rind/SpecTest/Upstream.lean` to exercise hashing, clamping, and encodings.
Those group operations compute `edwards_add` and double-and-add scalar
multiplication, since `edPow`'s transliteration of HOL Light's `group_pow`
adds the point once per unit of the scalar.

Run through a spec proven equal to them rather than themselves:
`Rind/Exec/S2nSha256.lean`'s SHA-256 runs on short messages only, as HOL Light's
message schedule, transliterated, recurses without sharing, while FIPS
180-4's, which it is proven equal to, runs on every vector; `Rind/S2nMlKem.lean`'s specs, which its bridges prove are FIPS
203's NTT, NTT⁻¹, and products, with no executable whole; `Rind/S2nGcm.lean`'s
AES and GHASH and `Rind/S2nGcmAe.lean`'s GCM and key schedules, which their
bridges prove are Vale's; and VG's specs,
which the bridges in `Rind/Vg*.lean` relate to rind's. Not run: `hkeysReqsPub`
and the P-256 and P-384 representation predicates, preconditions on a
routine's state rather than functions of inputs that vectors exercise.
