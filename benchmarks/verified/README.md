# The code each library runs that a published formal proof covers, which
# docs/benchmarks.md marks with a ✓, a ?, or a ◐, by each entry's status.
# `admin/bench-report render` reads it and refuses an entry that names no
# library, operation, or CPU feature it knows, or one short of a ✓ for no
# reason that its theorems' evidence or a note gives.
#
# The marks hold for every library alike (maintainer, 2026-12-05 and
# 2026-12-06, https://github.com/kixel-ai/rind/issues/1571):
#   full     ✓  the rule below, with no hypothesis left open
#   assumed  ?  unaudited: a proof the rule below would accept, but resting
#               on an unaudited foundation or an assumption no proof
#               discharges, such as a precondition of an imported theorem that
#               no proof shows every call meets, or on a source the
#               audited-foundation rule below refuses
#   partial  ◐  a proof of a whole part of the code and not the rest, such as
#               a verified routine under unverified glue, or verified glue
#               over an unverified routine
# A ✓ also needs every foundation it trusts to be audited and publicly
# maintained with named human reviewers (maintainer, 2026-12-16 and
# 2026-12-22): AUDITED_FOUNDATIONS in admin/lean_foundations.py lists them, and
# proofs/docs/trust-base.md#upstream-foundations the revisions rind pins. A HOL
# Light theorem whose proof or routine rind's s2n-bignum fork changes is not
# upstream's.
# Everything else a ✓ theorem's statement or axioms rest on is Lean of rind's
# own, and needs the maintainer's signature in admin/lean_foundations.py's
# HUMAN_REVIEWED_FOUNDATIONS, pinned to a SHA-256 of all it rests on
# (maintainer, 2026-12-22, CONTRIBUTING.md#signed-foundations). Only an `opaque`
# stand-in of exactly the type Aeneas gives it needs none. A signed entry is a
# foundation. AWAITING_HUMAN_REVIEW there lists the theorems whose ✓s
# predate that rule and keep their marks until they are signed.
# verified-garbage is not a foundation on its own unless its instruction models
# are refined against an audited ISA and its specs are proven equivalent to
# Rind/audited specs. Unaudited foundations—ungrounded VG or RindIsa models and
# specs, Rind-authored HOL Light ISA extensions (such as AArch32) or specs,
# and non-trivial LLM-written Rust hand-models (NON_TRIVIAL_HAND_MODELS
# there)—make an entry assumed (?) at best, with a note saying so. So does a Rind-authored
# spec that is neither audited upstream nor proven equal to an audited spec,
# however many vectors it passes (maintainer, 2026-12-20,
# https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314):
# `Rind.Sha3` and `Rind.MlKem` count, being proven equal to SymCrypt's Lean
# specs, as do transliterations of s2n-bignum's, mlkem-native's, Vale's and
# aws-lc-verification's specs, but not Rind's own transcriptions of RFCs and
# FIPS publications, which admin/lean_foundations.py lists until each is
# grounded. A hand model of Rust that computes on data, such as an XOR, a wipe,
# a memory, a vector store or a cipher loop, always holds an entry at ?, and
# COMPUTING_HAND_MODELS there lists those that share a module with others. A
# routine contract, or a wrapper that never touches the data (one that only
# picks a function, passes arguments, maps errors, or retries with fresh
# randomness), is not one: under a ✓ it needs a signature, as a
# `routine-contract` or `core-or-shim`, and TRUSTED_API_POLICIES' limits on what
# an API accepts need one as an `api-policy` (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276).
# `admin/bench-report` refuses a full rind entry if any pinned Lean
# theorem uses an unaudited axiom, states its claim over an unaudited
# definition, or assumes what no theorem pinned beside it proves (maintainer,
# 2026-12-21, https://github.com/kixel-ai/rind/pull/2494). `admin/prove lean`
# checks `benchmarks/lean-proofs.json` against kernel replay. See
# CONTRIBUTING.md for the rules and the refresh procedure.
#
# Pieces smaller than that, such as field arithmetic under unverified point
# formulas, and proofs of memory safety, panic freedom, or secret
# independence alone earn no mark. Trusting a CPU check's result or a compiler
# is documented on /rigor#foundations and in proofs/docs/trust-base.md.
# Where entries of different status cover the same operation on a host, the
# report shows the strongest. A composite lists exact operation names in
# needs. Its mark is the weakest of its own and those operations' marks for
# the same library on the same host. A missing component leaves it unmarked.
#
# An entry earns its ✓ when a machine-checked proof shows that all the code
# computing the operation gives the specified result for every input, in the
# version that library ships, on that architecture and CPU: the cipher and its
# mode, the hash over every block with its padding, the whole scalar
# multiplication or modular exponentiation, and the glue around them, such as
# clamping, byte conversion, and point encoding. Randomness and the message
# hash a signature takes (its own row) are left out; a hash inside the scheme,
# as in Ed25519, is not, nor is parsing a DER key container (SPKI, PKCS#8,
# PKCS#1, SEC 1) or decoding the DER signature a `-der` row verifies. A proof of memory safety, panic freedom, or secret
# independence alone earns no ✓, nor one covering only some of the code, such
# as field operations under unverified point formulas, or a verified routine
# under unverified glue (a ◐ above). s2n-bignum's proofs check its own object code and
# HACL*'s its C, so code copied from s2n-bignum or compiled from HACL* counts,
# as ALGORITHMS.md's Sources table says.
#
# No entry covers Windows, not even one without an `os`. admin/prove-bytes
# reads rind's object code in Linux ELF builds, admin/apple-bytes in Mach-O
# ones, and the drop-glue proofs in Linux ELF alone. Nothing compares a PE/COFF
# build with the proofs, and its AVX2 SHA-256 and SHA-512 are OpenSSL's Win64
# flavor rather than the one proven.
#
# Each entry:
#   library     rind, aws-lc-rs, ring, rustcrypto, graviola, libcrux, openssl,
#               or verified-garbage
#   status      optional: full (the default), assumed, or partial
#   note        why the entry falls short of a ✓, for a partial one or where
#               its theorems' evidence, which otherwise writes it, does not say
#   operations  report rows from OPERATIONS or weekly-only rows, without
#               the library; `*` matches any message size
#   arch        optional: x86_64, aarch64, armv7, or portable (the portable
#               backend), unless the code is the same on all
#   cpu         optional: features the host has, or lacks with a leading `!`,
#               as rind-cpuid names them; needs an arch
#   os          optional: linux or macos, where the code differs by OS, or
#               linux where admin/apple-bytes cannot show that the macOS
#               build holds the bytes the proof is of. For rind's x86_64
#               rows it checks the Linux routines against the Apple build,
#               including their relocations and the constants they read.
#   since       optional: the commit on main the proven code first ran at; a
#               result whose `main`, the newest commit on main its timed
#               commit contains, does not descend from it gets no ✓. When the
#               proof changes the code, { added = "path" } names the commit
#               that adds a proof file in the same squash.
#   proof       whose proof, of which routines, and any restriction
#   revision    optional: the library revision the proof was audited at, as
#               benchmarks/data records it, such as a git SHA's prefix;
#               a host whose data records another shows no mark from it
#   link        the proof itself
#   copy        required when the linked proof is a template for another target
#               Name the module generated by admin/lean-copies, or a sorted
#               list of modules when the entry covers several copies.
#   theorems    required for rind only, fully qualified Lean roots for this claim
#   _order      private migration order preserving the former file's proof numbers and
#               first-entry tie-breaks; new rows may use an unused integer to insert
#               before an existing overlap, or omit it to append by shard order
#
# An arch of portable names rind's portable backend, the report's portable
# tier: it takes no cpu, and no host's row shows it.
#
# ring, RustCrypto + dalek, and OpenSSL have none: for ring and OpenSSL at most
# their field arithmetic is verified, under unverified point formulas or
# ladders; Beneficial AI Foundation proves curve25519-dalek's serial 32-bit and
# 64-bit point formulas and ladders, but the benchmarked RustCrypto + dalek rows
# are not proven end to end on the builds and backends they run.
#
# graviola has no ✓. Its X25519 and Ed25519 run only s2n-bignum's verified
# routines, but convert between bytes and limbs in unverified Rust, a ◐.
#
# verified-garbage has no ✓. Every operation the benchmarks time against it,
# on every CPU tier they dispatch, runs whole routines its Lean proofs show
# compute the operation, but its Rust API around them is unproven, a ◐.
#
# What each rind proof covers follows. The audited-source rule above
# leaves a ✓ only to proofs with no LLM-generated dependency, such as the
# portable backend's Rust proofs; where the text below says an operation
# earns a ✓, it means the proof covers it, and the entry's status gives its
# mark.
#
# rind: X25519, P-256, P-384 and P-521 ECDH and ECDSA,
# SHA-1, SHA-256, SHA-512, HMAC over them and SHA-384, HKDF over the SHA-2
# hashes, Ed25519, RSA verification, signing and key loading on armv7, SHA-1
# and HMAC-SHA1 on aarch64 Linux, SHA-256, HMAC-SHA256, and HKDF-SHA256 on
# aarch64 and on every x86_64 tier, SHA3-256

# and SHA3-512, whose Rust sponge `proofs/` proves against SymCrypt's Lean
# FIPS 202 spec and s2n-bignum's Keccak-f theorems, SHA-512 and Ed25519 on
# aarch64, SHA-512 on all x86_64 CPUs and Ed25519 on the paths below, and HMAC and
# HKDF over SHA-384 and SHA-512 wherever SHA-512 has the
# ✓, whose Rust `proofs/` proves with rind's, s2n-bignum's and
# aws-lc-verification's theorems, ChaCha20 header protection, whose Rust
# `proofs/` proves against RFC 8439, HACL*'s rounds included, AES header
# protection on x86_64 and aarch64,
# whose Rust `proofs/` proves against Vale's FIPS 197 spec, AES-CTR, AES-CBC
# and AES header protection on armv7 on every tier, whose Rust `proofs/`
# proves against that spec, SP 800-38A and RFC 9001 and rind's HOL Light
# theorems for its crypto-extension and NEON routines, with no constant-time
# proof of the Rust AES it runs without NEON, and AES-GCM on
# x86_64 without SSSE3, where the bitsliced AES and integer GHASH
# have functional proofs but no constant-time proof, on SSSE3 with any
# of AES-NI, PCLMULQDQ or SSE4.1 missing, where Lean proves vpaes and
# SSSE3 GHASH and the assembly's leakage contracts, on x86_64 with
# AES-NI but no VAES, whose Rust, key setup and by-8 kernels
# included, `proofs/` proves against Vale's specs, and with AVX and MOVBE
# against Vale's theorems for its routines, and on aarch64 with VPAES and NEON GHASH or the
# crypto extension, whose Rust `proofs/` proves against Vale's specs and s2n-bignum's
# theorems for its kernels, and on armv7 on every tier, whose Rust `proofs/`
# proves against Vale's specs and rind's HOL Light theorems for its
# crypto-extension and NEON routines, with no constant-time proof of the
# Rust AES and GHASH it runs without NEON, and ML-DSA's key generation,
# signing, public key loading, and verification on aarch64 and on every x86_64
# CPU, whose Rust `proofs/` proves against rind's FIPS 204 spec, s2n-bignum's
# theorems for its NEON and AVX2 routines, and without AVX2 rind's proof of
# the portable arithmetic, below. On the portable backend, ML-DSA over that
# arithmetic, SHA-256 and the SHA-512 family, with HMAC and HKDF over them,
# whose Rust `proofs/` proves against FIPS 180-4, block functions included,
# SHA-3, Ed25519 over both of fiat-crypto's limb widths, ChaCha20 header protection,
# AES-GCM, AES-CTR, AES-CBC, AES header protection and AES key wrap over the
# bitsliced AES and integer GHASH, on 64-bit and 32-bit targets, with no
# constant-time proof of either, and ML-KEM key generation, encapsulation and
# decapsulation over the portable polynomial routines and sponge. CPUs with the
# SHA512 instructions run the proven AVX2 routine when they have its whole
# feature set, below. Ed25519 verification on x86_64 CPUs with AVX2 and
# without AVX-512 IFMA uses the generic Straus loop over s2n-bignum's proven
# point routines.
# rind registers the selected VG proofs individually, replays them in Lean's
# kernel, audits their compiled axioms and generates the FFI contracts for its
# spec bridges. Hardware,
# SDE and QEMU cosimulation check the instruction models.
# With AVX-512 IFMA, X25519 and Ed25519 run
# pyca/verified-garbage's whole operations, SHA-512 included, whose Lean
# proofs `proofs/` imports, under glue it proves. On x86_64 with AVX-512
# IFMA at the lengths the dispatch selects, and on aarch64 with SVE2,
# ChaCha20-Poly1305 and XChaCha20-Poly1305 run pyca/verified-garbage's one
# pass, whose Lean proofs `proofs/` imports, under glue it proves. Without
# SVE2, VG's NEON one pass runs at the lengths where it outruns aws-lc's,
# 1350 bytes and 16 KiB among them, and rind's copy of aws-lc's at the rest,
# which `proofs/` proves in Lean, so every row earns the ✓, on macOS too,
# where `admin/apple-bytes` checks Apple's build holds that copy's proven
# bytes. On armv7, ChaCha20-Poly1305 and
# XChaCha20-Poly1305 run aws-lc's ChaCha20 and, with NEON, its Poly1305
# routines, which rind's HOL Light proofs cover, or HACL*'s streaming
# Poly1305 without it, under glue `proofs/` proves. Rind/Mcu/ChaCha20Poly1305Api.lean
# proves both AEADs over the 26-bit Poly1305 on 32-bit targets, where the
# one-shot AEADs run HACL*'s instead, so no portable entry cites it.
# MD5 on every architecture, whose portable Rust, the only code that
# computes it, `proofs/` proves against RFC 1321.
# Apart from RSA-2048, below, every other rind
# operation runs unverified code, such as
# ChaCha20-Poly1305's one-pass routines, rind's copies of aws-lc's, on x86_64
# CPUs without AVX-512 IFMA or on the short-message AVX2 path, under glue
# `proofs/` proves.
#
# ML-KEM-768's VG routines and rind's fallback earn ✓ together. A bounded
# success witnesses termination of all nine samples. If a sample diverges,
# VG reports its bound and the fallback diverges without failing or panicking.
# ML-KEM-512 and ML-KEM-1024 encapsulation, and aarch64 !sha3 ML-KEM-768
# and X-Wing encapsulation, stay at ? on results timed before #1740 checked
# the modulus before sampling, and earn ✓ from `since` on.
# ML-DSA's proofs need no such assumption about FIPS
# 204's loops: they show rind gives FIPS 204's result where FIPS 204 finishes,
# with signing's loop at rind's limit of 65535/ℓ attempts, which FIPS 204
# Appendix C allows, refuses before sampling a signature of the wrong length
# or with z out of range, and otherwise runs forever.
#
# ARMv7 RSA verification and SPKI loading start at the 32-bit bignum
# implementation the proofs cover. RSA-2048 has no partial top limb. ARMv7 RSA
# signing and private key loading start at the index loops their proofs cover.
# RSA-2048 verification on x86_64 includes loading the PKCS#1 key and is
# proven on every x86_64 CPU (using s2n-bignum's Karatsuba products and VG's
# precompute with BMI2 and ADX, and rind's proven Montgomery routines and Rust
# precompute without them). The `since` commits exclude measurements before
# lazy public-key encoding for verification and before the proven signing
# code landed for signing. PSS includes the SHA-256 route (proven on every
# x86_64 SHA-256 path), except the salt draw for signing. Loading from SPKI is
# proven on every x86_64 CPU. PKCS#8 loading and signing use the benchmark
# key's two 1024-bit primes, whose 16-word Montgomery products are proven on
# BMI2 and ADX.
#
# A CPU with AVX-IFMA but not AVX-512 IFMA runs X25519's ladder on
# verified-garbage's routine re-encoded by `admin/avx-ifma`, which rind's Lean
# proof shows meets VG's contract from VG's proof. The re-encoded ladder
# dates from #1597. The AVX-512 IFMA routine dates from the VG pin in #1253.
