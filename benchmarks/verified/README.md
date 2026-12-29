# Verified code inventory

The shards in `benchmarks/verified/*.toml` record the code each library runs
that a published formal proof covers, which [docs/benchmarks.md](../../docs/benchmarks.md)
marks with `✓`, `?`, or `◐` by each entry's status. `admin/bench-report render`
reads them and refuses an entry that names no library, operation, or CPU feature
it knows, or one short of a `✓` for no reason that its theorems' evidence or a
note gives.

## Proof marks and foundation rules

The marks hold for every library alike (maintainer, 2026-12-05 and 2026-12-06,
[kixel-ai/rind#1571](https://github.com/kixel-ai/rind/issues/1571)):

| Status | Mark | Meaning |
| --- | :---: | --- |
| `full` | ✓ | Meets the rule below, with no hypothesis left open and only audited/signed foundations. |
| `assumed` | ? | Unaudited: a proof the rule below would accept, but resting on an unaudited foundation, an undischarged assumption (such as an imported theorem precondition not proven at every call), or a source the audited-foundation rule below refuses. |
| `partial` | ◐ | A proof of a whole part of the code and not the rest, such as a verified routine under unverified glue, or verified glue over an unverified routine. |

### Audited foundations and signatures

A `✓` requires every foundation it trusts to be audited and publicly maintained
with named human reviewers (maintainer, 2026-12-16 and 2026-12-22):
`AUDITED_FOUNDATIONS` in `admin/lean_foundations.py` lists them, and
[upstream foundations](../../proofs/docs/trust-base.md#upstream-foundations)
lists the revisions rind pins. A HOL Light theorem whose proof or routine rind's
s2n-bignum fork changes is not upstream's.

Everything else a `✓` theorem's statement or axioms rest on is Lean of rind's
own, and needs the maintainer's signature in `admin/lean_foundations.py`'s
`HUMAN_REVIEWED_FOUNDATIONS`, pinned to a SHA-256 of all it rests on
(maintainer, 2026-12-22, [signed foundations](../../CONTRIBUTING.md#signed-foundations)).
Only an `opaque` stand-in of exactly the type Aeneas gives it needs none. A
signed entry is a foundation. `AWAITING_HUMAN_REVIEW` lists the theorems whose
`✓`s predate that rule and keep their marks until signed.

`verified-garbage` is not a foundation on its own unless its instruction models
are refined against an audited ISA and its specs are proven equivalent to
Rind/audited specs. Unaudited foundations—ungrounded VG or `RindIsa` models and
specs, Rind-authored HOL Light ISA extensions (such as AArch32) or specs, and
non-trivial LLM-written Rust hand-models (`NON_TRIVIAL_HAND_MODELS`)—make an
entry `assumed` (`?`) at best, with a note saying so. So does a Rind-authored
spec that is neither audited upstream nor proven equal to an audited spec,
however many vectors it passes (maintainer, 2026-12-20,
[kixel-ai/rind#2375](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)):
`Rind.Sha3` and `Rind.MlKem` count, being proven equal to SymCrypt's Lean specs,
as do transliterations of s2n-bignum's, mlkem-native's, Vale's and
aws-lc-verification's specs, but not Rind's own transcriptions of RFCs and FIPS
publications, which `admin/lean_foundations.py` lists until each is grounded.

A hand model of Rust that computes on data—such as an XOR, a wipe, a memory, a
vector store, or a cipher loop—always holds an entry at `?`, and
`COMPUTING_HAND_MODELS` lists those that share a module with others. A routine
contract, or a wrapper that never touches the data (one that only picks a
function, passes arguments, maps errors, or retries with fresh randomness), is
not one: under a `✓` it needs a signature, as a `routine-contract` or
`core-or-shim`, and `TRUSTED_API_POLICIES`'s limits on what an API accepts need
one as an `api-policy` (maintainer, 2026-12-22,
[kixel-ai/rind#2527](https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276)).

`admin/bench-report` refuses a `full` rind entry if any pinned Lean theorem uses
an unaudited axiom, states its claim over an unaudited definition, or assumes
what no theorem pinned beside it proves (maintainer, 2026-12-21,
[kixel-ai/rind#2494](https://github.com/kixel-ai/rind/pull/2494)).
`admin/prove lean` checks `benchmarks/lean-proofs.json` against kernel replay.
See [CONTRIBUTING.md](../../CONTRIBUTING.md#benchmark-proof-marks) for the rules
and refresh procedure.

### End-to-end scope and composites

An entry earns its `✓` when a machine-checked proof shows that all the code
computing the operation gives the specified result for every input, in the
version that library ships, on that architecture and CPU: the cipher and its
mode, the hash over every block with its padding, the whole scalar
multiplication or modular exponentiation, and the glue around them, such as
clamping, byte conversion, and point encoding. Randomness and the message hash a
signature takes (its own row) are left out; a hash inside the scheme, as in
Ed25519, is not, nor is parsing a DER key container (SPKI, PKCS#8, PKCS#1,
SEC 1) or decoding the DER signature a `-der` row verifies.

Pieces smaller than that—such as field arithmetic under unverified point
formulas—and proofs of memory safety, panic freedom, or secret independence
alone earn no mark. Trusting a CPU check's result or a compiler is documented on
`/rigor#foundations` and in [proofs/docs/trust-base.md](../../proofs/docs/trust-base.md).
Where entries of different status cover the same operation on a host, the report
shows the strongest. A composite lists exact operation names in `needs`: its
mark is the weakest of its own and those operations' marks for the same library
on the same host, and a missing component leaves it unmarked.

s2n-bignum's proofs check its own object code and HACL\*'s its C, so code copied
from s2n-bignum or compiled from HACL\* counts, as [ALGORITHMS.md](../../ALGORITHMS.md#sources)
states.

No entry covers Windows, not even one without an `os`. `admin/prove-bytes` reads
rind's object code in Linux ELF builds, `admin/apple-bytes` in Mach-O ones, and
the drop-glue proofs in Linux ELF alone. Nothing compares a PE/COFF build with
the proofs, and its AVX2 SHA-256 and SHA-512 are OpenSSL's Win64 flavor rather
than the one proven.

## Entry schema

Each `[[verified]]` entry accepts:

- `library`: `rind`, `aws-lc-rs`, `ring`, `rustcrypto`, `graviola`, `libcrux`,
  `openssl`, or `verified-garbage`.
- `status` (optional): `full` (default), `assumed`, or `partial`.
- `note`: why the entry falls short of a `✓`, for a partial one or where its
  theorems' evidence (which otherwise writes it) does not say.
- `operations`: report rows from `OPERATIONS` or weekly-only rows, without the
  library; `*` matches any message size.
- `arch` (optional): `x86_64`, `aarch64`, `armv7`, or `portable` (the portable
  backend), unless the code is the same on all. An `arch` of `portable` names
  rind's portable backend (the report's portable tier): it takes no `cpu`, and
  no host's row shows it.
- `cpu` (optional): features the host has, or lacks with a leading `!`, as
  `rind-cpuid` names them; requires `arch`.
- `os` (optional): `linux` or `macos`, where the code differs by OS, or `linux`
  where `admin/apple-bytes` cannot show that the macOS build holds the bytes the
  proof is of. For rind's x86_64 rows it checks the Linux routines against the
  Apple build, including their relocations and the constants they read.
- `since` (optional): the commit on `main` the proven code first ran at; a
  result whose `main` (the newest commit on `main` its timed commit contains)
  does not descend from it gets no `✓`. When the proof changes the code,
  `{ added = "path" }` names the commit that adds a proof file in the same
  squash.
- `proof`: whose proof, of which routines, and any restriction.
- `revision` (optional): the library revision the proof was audited at, as
  `benchmarks/data` records it (such as a git SHA prefix); a host whose data
  records another shows no mark from it.
- `link`: the proof itself.
- `copy`: required when the linked proof is a template for another target. Name
  the module generated by `admin/lean-copies`, or a sorted list of modules when
  the entry covers several copies.
- `theorems`: required for `rind` only, fully qualified Lean roots for this
  claim.
- `id`: required only for Rind and forbidden elsewhere. This permanent coverage
  anchor uses lowercase kebab case (`^[a-z0-9]+(?:-[a-z0-9]+)*$`). Keep it
  when moving or renaming a row or changing its mark. Never renumber or reuse
  an ID, even after removing its row.
- `_order`: private migration order preserving the former monolithic file's
  proof numbers and first-entry tie-breaks; new rows may use an unused integer
  to insert before an existing overlap, or omit it to append by shard order.

## External libraries

- **ring, RustCrypto + dalek, and OpenSSL** have no entries: for ring and
  OpenSSL at most their field arithmetic is verified, under unverified point
  formulas or ladders; Beneficial AI Foundation proves `curve25519-dalek`'s
  serial 32-bit and 64-bit point formulas and ladders, but the benchmarked
  RustCrypto + dalek rows are not proven end to end on the builds and backends
  they run.
- **graviola** has no `✓`. Its X25519 and Ed25519 run only s2n-bignum's verified
  routines, but convert between bytes and limbs in unverified Rust (`◐`).
- **verified-garbage** has no `✓`. Every operation the benchmarks time against
  it, on every CPU tier they dispatch, runs whole routines its Lean proofs show
  compute the operation, but its Rust API around them is unproven (`◐`).

## Rind coverage notes

These notes summarize the main design points behind rind's entries; they are not
exhaustive, and the `benchmarks/verified/*.toml` shards are authoritative for
every operation, architecture, CPU tier, OS, and status mark. The
audited-foundation rule above leaves a `✓` only to proofs with no unaudited
dependency; where a note below describes a proof as covering an operation, the
shard entry's `status` gives its actual mark.

- **Hashes, MACs, and KDFs:** SHA-1 and HMAC-SHA1 on aarch64 Linux, armv7, and
  portable; SHA-256, HMAC-SHA256, and HKDF-SHA256 on aarch64, armv7, portable,
  and every x86_64 tier; SHA-512 (plus HMAC and HKDF over SHA-384 and SHA-512
  wherever SHA-512 is covered) on aarch64, armv7, portable, and all x86_64 CPUs
  (CPUs with the SHA512 instructions run the proven AVX2 routine when they have
  its whole feature set); SHA3-256 and SHA3-512 via SymCrypt's Lean FIPS 202
  spec and s2n-bignum's Keccak-f theorems; and MD5 on every architecture via
  rind's portable Rust proven against RFC 1321.
- **AES and ChaCha:** AES header protection and AES-GCM on x86_64, aarch64,
  armv7, and portable:
  - on x86_64: bitsliced AES and integer GHASH without SSSE3 (functional proofs,
    with no constant-time proof), VPAES and SSSE3 GHASH with leakage contracts,
    and AES-NI/AVX/MOVBE against Vale's specs and theorems;
  - on aarch64: VPAES + NEON GHASH and the crypto extension;
  - on armv7 (all tiers, with no constant-time proof of the Rust fallback
    without NEON) and portable (64-bit and 32-bit targets over bitsliced AES and
    integer GHASH, with no constant-time proof): `aes.toml` also registers
    AES-CTR and AES-CBC on armv7 and portable, and AES key wrap (AES-KW and
    AES-KWP) on portable.
  - ChaCha20 header protection on all four architectures via RFC 8439 (HACL\*
    rounds included). ChaCha20-Poly1305 and XChaCha20-Poly1305 cover x86_64
    (VG's one-pass proofs with AVX-512 IFMA at dispatcher-selected lengths,
    rind's proven copies of aws-lc's routines with SSE4.1, and HACL\* + Graviola
    without SSE4.1), aarch64 (VG's SVE2/NEON one-pass proofs alongside rind's
    proven copy of aws-lc's NEON routine, checked on macOS by
    `admin/apple-bytes`), and armv7 (aws-lc's HOL Light routines or HACL\*
    Poly1305). `Rind/Mcu/ChaCha20Poly1305Api.lean` proves both AEADs over the
    26-bit Poly1305 on 32-bit targets, where one-shot AEADs run HACL\*'s
    instead, so no portable entry cites it.
- **Elliptic curves:** X25519 and Ed25519 on x86_64, aarch64, armv7, and
  portable (Ed25519 over both fiat-crypto limb widths); P-256, P-384, and P-521
  ECDH and ECDSA on x86_64, aarch64, and armv7 only (`nist.toml` has no portable
  entries). On x86_64 with AVX-512 IFMA, X25519 and Ed25519 run VG's whole
  operations (from the VG pin in #1253). A CPU with AVX-IFMA but not AVX-512
  IFMA runs X25519's ladder on VG's routine re-encoded by `admin/avx-ifma`
  (#1597), proven in Lean to meet VG's contract from VG's proof. Ed25519
  verification on x86_64 CPUs with AVX2 and without AVX-512 IFMA uses the
  generic Straus loop over s2n-bignum's proven point routines.
- **Post-quantum (ML-KEM, X-Wing, ML-DSA):** ML-KEM-768's VG routines and
  rind's fallback earn coverage together: a bounded success witnesses
  termination of all nine samples, and if a sample diverges VG reports its bound
  and the fallback diverges without failing or panicking. ML-KEM-512 and
  ML-KEM-1024 encapsulation, and aarch64 `!sha3` ML-KEM-768 and X-Wing
  encapsulation, stay at `?` on results timed before #1740 checked the modulus
  before sampling. Portable ML-KEM keygen, encaps, and decaps (and X-Wing) are
  proven over the portable polynomial routines and sponge. ML-DSA keygen,
  signing, public key loading, and verification on aarch64, every x86_64 CPU,
  armv7, and portable are proven against rind's FIPS 204 spec where FIPS 204's
  loops finish—with signing's loop bounded at 65535/ℓ attempts per FIPS 204
  Appendix C and invalid signature length or out-of-range `z` refused before
  sampling; otherwise rind runs forever too.
- **RSA:** `rsa.toml` covers x86_64, aarch64 (including RSA-2048 OAEP on Linux),
  armv7, and portable (RSA-2048 verification and SPKI loading). ARMv7 RSA
  verification and SPKI loading start at the 32-bit bignum implementation
  (RSA-2048 has no partial top limb); signing and private key loading start at
  the index loops their proofs cover. RSA-2048 verification on x86_64 includes
  loading the PKCS#1 key and is proven on every x86_64 CPU (s2n-bignum's
  Karatsuba products and VG's precompute with BMI2 and ADX, and rind's proven
  Montgomery routines and Rust precompute without them). The `since` commits
  exclude measurements before lazy public-key encoding for verification and
  before the proven signing code landed for signing. PSS includes the SHA-256
  route (except the salt draw for signing). Loading from SPKI is proven on every
  x86_64 CPU. PKCS#8 loading and signing use the benchmark key's two 1024-bit
  primes, whose 16-word Montgomery products are proven on BMI2 and ADX.
- **VG registrations:** rind registers selected VG proofs individually, replays
  them in Lean's kernel, audits their compiled axioms, and generates FFI
  contracts for its spec bridges. Hardware, SDE, and QEMU cosimulation check the
  instruction models.
