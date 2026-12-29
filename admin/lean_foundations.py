"""Shared classification of Lean proof foundations.

Both `admin/lean_dependencies.py` (which enforces ✓ vs ? marks) and `admin/ledger`
(which validates and publishes the TCB & Axiom Ledger) import this module so
the list of unaudited proof trees, non-trivial LLM-written Rust hand-models,
Rind-authored specs awaiting external grounding, and what the maintainer has
signed lives in one place. See CONTRIBUTING.md#signed-foundations.

A definition that a pinned theorem's statement rests on, in a module
admin/lean-reviewed lists, is one of four kinds:

1. It transcribes a standard, down to one check, step or field layout, so that
   a slip in it would have a theorem claim something false of the standard:
   SPECS_AWAITING_GROUNDING lists it, and it blocks a ✓, until a proof shows it
   equal to an audited spec.
2. It says which inputs an API accepts: TRUSTED_API_POLICIES lists it with the
   source of each clause.
3. It models Rust and computes on data, as an XOR, a wipe, a memory, a vector
   store or a cipher loop does: COMPUTING_HAND_MODELS lists it, and it always
   blocks a ✓.
4. It is a routine contract (an invariant, a buffer or limb predicate, how
   rind holds a value, which what makes one and what reads it share, or a
   restatement of a definition classified elsewhere), or a hand-modelled
   wrapper that never touches the data: one that only picks a function, passes
   arguments, maps errors, or retries with fresh randomness. No list here holds
   it.

A ✓ needs the maintainer's signature on every one of these it reaches, in
HUMAN_REVIEWED_FOUNDATIONS: an `api-policy` for the second kind, and a
`routine-contract` or `core-or-shim` for the fourth. The first two lists and
the third name a definition once, in the committed module that holds it, and
cover each copy admin/prove makes of that module.
"""

import datetime
import functools
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Callable, NamedTuple

import lean_copies
from lean_axioms import load_allowed

ROOT = Path(__file__).resolve().parents[1]

SHA = r"([0-9a-f]{40})"


class Foundation(NamedTuple):
    """An external project a ✓ may rest on, publicly maintained with named human reviewers."""

    name: str
    owner: str
    repo: str
    # The file rind pins it in, or a glob of files that must all name one revision.
    pin: str
    # Matches the revision there. None takes admin/audit's pattern for that file.
    pattern: str | None = None
    # What of it counts, or how the pin is held, as Markdown.
    note: str = ""
    # The path below its repository to link at the revision, for one accepted in part.
    path: str = ""
    # Another file and pattern whose match must be a prefix of the revision.
    agrees: tuple[str, str] | None = None
    # The only revision the maintainer accepted, where a bump needs a new decision.
    only: str | None = None
    # For a bundled tool, the release's source commit and the tool commit it pins.
    bundled: tuple[str, str] | None = None


# The external foundations a ✓ may rest on (maintainer, 2026-12-16, 2026-12-22 and
# 2026-12-24). `admin/ledger fix` renders them, at the revisions their pin files
# hold, as the table in proofs/docs/trust-base.md. An entry here says who audits
# the project, not that rind's use of it is right: the lists below hold rind's own.
AUDITED_FOUNDATIONS = (
    Foundation("Lean", "Lean FRO", "https://github.com/leanprover/lean4",
               "proofs/lean-toolchain", r"^leanprover/lean4:(v\S+)$"),
    Foundation("Mathlib", "Lean community", "https://github.com/leanprover-community/mathlib4",
               "proofs/lake-manifest.json", rf'/mathlib4\.git",[^}}]*?"rev": "{SHA}"',
               "The revision Aeneas requires"),
    Foundation("Aeneas", "AeneasVerif", "https://github.com/AeneasVerif/aeneas",
               "proofs/lakefile.toml", rf'^git = "https://github\.com/AeneasVerif/aeneas"\n(?:#.*\n)*rev = "{SHA}"$',
               "`flake.nix` takes the same revision's release",
               agrees=("flake.nix", r'aeneas-release = "nightly-[0-9.]+-([0-9a-f]{7,})";')),
    # The release ships both. Keep Charon's pin beside the Aeneas release pin so
    # ledger checks remain offline and still render Charon's own revision.
    Foundation("Charon", "AeneasVerif", "https://github.com/AeneasVerif/charon",
               "proofs/lakefile.toml", rf'^git = "https://github\.com/AeneasVerif/aeneas"\n(?:#.*\n)*rev = "{SHA}"$',
               "The release bundles Charon at the revision in Aeneas's `charon-pin`",
               bundled=("b434e6e83413c88a359dd15a2068885ccc4744c2", "d8d7ce8db0d39b017f79d139ecf838134e22c14e")),
    Foundation("Kraken", "AeneasVerif", "https://github.com/AeneasVerif/kraken",
               "proofs/lakefile.toml", rf'^git = "https://github\.com/AeneasVerif/kraken"\nrev = "{SHA}"$',
               agrees=("proofs/lake-manifest.json", rf'"rev": "{SHA}"(?=[^{{}}]*"name": "Kraken")')),
    Foundation("Arm ASL via Sail", "REMS, from Arm's published ASL", "https://github.com/rems-project/sail-arm",
               "admin/import-sail",
               note="Source for unaudited `ArmPilot`. No ✓ may rely on it until [all three conditions](aarch64-sail.md#the-aarch64-sail-pilot) hold."),
    Foundation("HOL Light", "John Harrison", "https://github.com/jrh13/hol-light",
               "flake.nix", rf'rev = "{SHA}";\s*in\s*pkgs\.fetchFromGitHub \{{\s*owner = "jrh13";\s*repo = "hol-light";',
               note="Over unmodified upstream audited models, such as s2n-bignum's and mlkem-native's"),
    Foundation("s2n-bignum", "AWS", "https://github.com/awslabs/s2n-bignum",
               "thirdparty/s2n-bignum/RIND.md",
               note="Not a theorem whose proof or routine rind's fork changes, which the pin's file lists"),
    Foundation("mlkem-native", "Post-Quantum Cryptography Alliance", "https://github.com/pq-code-package/mlkem-native",
               "admin/import-mlkem-native"),
    Foundation("HACL* and Vale", "Project Everest", "https://github.com/hacl-star/hacl-star", "admin/import-hacl"),
    Foundation("fiat-crypto", "MIT", "https://github.com/mit-plv/fiat-crypto", "admin/import-fiat"),
    Foundation("aws-lc-verification", "AWS", "https://github.com/awslabs/aws-lc-verification", "admin/import-proof-quotes"),
    Foundation("SymCrypt", "Microsoft", "https://github.com/microsoft/SymCrypt",
               "proofs/Rind/SymCrypt/*.lean", rf"microsoft/SymCrypt\), `[^`]+` at\n-- {SHA}\.",
               "Its Lean specs, each file held to its digest in `admin/lean_foundations.py`"),
    Foundation("Archive of Formal Proofs", "Its editors", "https://github.com/isabelle-prover/mirror-afp-devel",
               "proofs/Rind/AfpSec1.lean", rf"isabelle-prover/mirror-afp-devel/blob/{SHA}/",
               "Only `Crypto_Standards` and `Elliptic_Curves_Group_Law`, and only at this commit", "thys",
               only="0e7ecfb4006aeae4b694816c1d291a710c4367ab"),
    # Haobin Ni wrote `src/ASN1`, peer-reviewed at CPP 2023, and Tahina
    # Ramananandro merged it (everparse#66). Nikhil Swamy checked and merged
    # Chengyu Li's later repair (everparse#147). Neither PR has a GitHub review
    # approval. Commits from 2026 on are LLM-assisted, so a bump needs a new look.
    Foundation("EverParse", "Project Everest", "https://github.com/project-everest/everparse",
               "proofs/Rind/EverParseDer.lean", rf"project-everest/everparse/tree/{SHA}/",
               "Only `src/ASN1`, over `src/lowparse`, and only at this commit", "src/ASN1",
               only="de81a0f33893b61309ee78c583f47bf35b7648e8"),
)

# Proof trees that do not count as audited foundations on their own:
# - verified-garbage: LLM-generated ISA models, specs, and proofs; only rests on
#   foundations once refined against an audited ISA (such as Arm ASL via Sail or
#   s2n-bignum's x86.ml) and proven equivalent to Rind/audited specs.
UNAUDITED_TREES = (
    ("proofs/verified-garbage/", "vendored verified-garbage code"),
)

# The leakage policy needs its own audit even when Kraken proves the step.
X86_OBSERVER = "proofs/Foundations/Isa/Observer.lean"

# Non-trivial LLM-written Rust hand-models and SIMD intrinsic models that force
# ? until thinned/eliminated or audited: each computes something itself, as a
# loop does. A quote-checked wrapper that never touches the data does not block
# here: one that only picks a function, passes arguments, maps errors, or retries
# with fresh randomness, as the curve key redraws do (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276). It needs a
# signature below instead, as every other foundation of rind's own does.
# Lists each committed source, whose generated copy for another target counts too.
# COMPUTING_HAND_MODELS lists the ones that share a reviewed module with others.
NON_TRIVIAL_HAND_MODELS = frozenset(
    {
        "proofs/Rind/X86_64/AesGcmModel.lean",
        "proofs/Rind/X86_64/GhashModel.lean",
        "proofs/Rind/X86_64/Simd.lean",
        "proofs/Rind/X86_64/SimdTypes.lean",
        "proofs/Rind/X86_64/VaesInitBinding.lean",
        "proofs/Rind/X86_64/VgAesGcmModel.lean",
    }
)


# Rind-authored specs awaiting external grounding. A Rind-authored spec is a
# foundation only when it is audited upstream or proven equal to one, as
# `Rind.Sha3` and `Rind.MlKem` are to SymCrypt's Lean specs, `Rind.Vale` and
# `Rind.S2n*` transliterate Vale's and s2n-bignum's, and `Rind.Spec.X25519`
# is to `Rind.HolX25519`'s transliteration of HOL Light's; one tested only against
# vectors leaves a row ? at best (maintainer, 2026-12-20,
# https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314). Each entry
# maps a module of `admin/lean-reviewed` to the standard it transcribes and the
# definitions, by name or namespace, that state it, or None for all of its
# definitions. The module's other declarations, such as lemmas and helpers that
# grounded specs share, stay reviewed. Each is grounded by, or waits there on, a quest under
# quest/m2/tcb/spec-grounding/, or on a GitHub issue while no audited spec covers it
# (rind#2446 for the AES modes). An API's outcome that also names rind's errors
# is listed where it says which encodings or keys the standard admits.
SPECS_AWAITING_GROUNDING = {
    # Rind.HaclRfc8439 proves Rind.Exec.Rfc8439 equal to HACL*'s, and states
    # each of these over HACL*'s functions. No accepted source defines them.
    "Rind.Exec.ChaCha": (
        "RFC 9001's ChaCha20 header protection, and draft-irtf-cfrg-xchacha's HChaCha20 and AEAD",
        (
            "rind.spec.chacha20.hchacha20",
            "rind.spec.chacha20.headerProtectionMask",
            "rind.spec.chacha20poly1305.xchacha",
        ),
    ),
    "Rind.Exec.HashSpec": ("RFC 8018's PBKDF2", ("rind.spec.pbkdf2",)),
    # Rind.HaclHpke proves these, at the identifiers of DHKEM(P-256, HKDF-SHA256)
    # and DHKEM(X25519, HKDF-SHA256), equal to its transliteration of HACL*'s
    # specs/Spec.Agile.HPKE.fst at f557259007db9933442dde10aa995c1b00bd3446. That
    # slice is `rind.spec.hpke.Dhkem256`, whose type admits no other KEM, and it
    # awaits nothing. The definitions below take any identifier, so also P-384's,
    # P-521's and draft-ietf-hpke-pq's, which HACL* does not specify.
    "Rind.Exec.HpkeSpec": (
        "RFC 9180's HPKE suite-ID encodings, ExtractAndExpand and export-only key schedule, its DHKEM scalar derivation, "
        "and draft-ietf-hpke-pq's labeled SHAKE256 seed derivation",
        (
            "rind.spec.hpke.deriveSeedInput",
            "rind.spec.hpke.extractAndExpand",
            "rind.spec.hpke.candidate",
            "rind.spec.hpke.deriveNist",
            "rind.spec.hpke.kemSuiteId",
            "rind.spec.hpke.hpkeSuiteId",
            "rind.spec.hpke.exportOnlySuiteId",
            "rind.spec.hpke.exportOnlySecret",
        ),
    ),
    # Rind.RsaPssHacl proves RSASSA-PSS, with EMSA-PSS, MGF1, OS2IP, I2OSP and
    # RSAVP1, equal to Rind.Hacl.RsaPss, which transliterates HACL*'s
    # specs/Spec.RSAPSS.fst at f557259007db9933442dde10aa995c1b00bd3446, for
    # SHA-256, SHA-384 and SHA-512 with their output length as hLen, the only
    # hashes rind's PSS takes. HACL* signs with d, and Rind.RsaCrt proves the CRT
    # private operation, `rsasp1Crt`, equal to that for prime factors meeting
    # RFC 8017's relations. HACL* specifies neither RSASSA-PKCS1-v1_5 nor
    # RSAES-OAEP, which no quest grounds yet.
    "Rind.Rsa": (
        "RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP",
        (
            "rind.spec.rsa.rsassaPkcs1v15Verify",
            "rind.spec.rsa.rsassaPkcs1v15Sign",
            "rind.spec.rsa.rsaesOaepDecrypt",
            "rind.spec.rsa.rsaesOaepEncrypt",
        ),
    ),
    "Rind.Exec.Rsa": (
        "RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP",
        (
            "rind.spec.rsa.emsaPkcs1v15Encode",
            "rind.spec.rsa.digestInfoSha1",
            "rind.spec.rsa.digestInfoSha256",
            "rind.spec.rsa.digestInfoSha384",
            "rind.spec.rsa.digestInfoSha512",
            "rind.spec.rsa.emeOaepEncode",
            "rind.spec.rsa.emeOaepDecode",
        ),
    ),
    "Rind.XWing": ("draft-connolly-cfrg-xwing-kem", ("rind.spec.xwing",)),
    "Rind.Exec.Aes": ("RFC 9001's AES header protection", ("rind.vale.aesHeaderMask",)),
    # `aesCtr128`, CTR's 128-bit-counter AES-128 and AES-256 slice below 2^32
    # bytes, is grounded in HACL*'s `Spec.Agile.CTR` (`Rind.HaclAesEq`).
    "Rind.Exec.AesModes": (
        "SP 800-38A's CTR mode at every counter width, its CBC mode, and RFC 5652's PKCS#7 padding",
        tuple(f"rind.vale.{name}" for name in (
            "ctrBlock", "aesCtr", "cbcEncrypt", "cbcDecrypt", "pkcs7Pad", "pkcs7Unpad",
        )),
    ),
    # `kwAE256`, `kwAD256`, `kwpAE256` and `kwpAD256`, which take only the inputs
    # they are proven on, are grounded in the cryptol-specs aws-lc-verification
    # proves aws-lc's AES-256 key wrap against (`Rind.CryptolAesKwEq`).
    "Rind.Exec.AesKw": (
        "SP 800-38F's KW and KWP at every AES key size and length",
        tuple(f"rind.vale.{name}" for name in (
            "wStep", "kwW", "uStep", "kwWInv", "kwAE", "kwAD", "kwpAE", "kwpAD",
        )),
    ),
    "Rind.GcmSpec": ("SP 800-38D's truncated GCM tags", ("rind.vale.gcmDecryptTrunc",)),
    # Rind.Der.X690 proves `decodeSpki` and `decodeCurve`, for the OIDs of
    # Ed25519 and X25519, equal to Rind.EverParseDer, which transliterates
    # EverParse's src/ASN1 at de81a0f33893b61309ee78c583f47bf35b7648e8. These
    # modules' other readers, SEC 1's, RSA's, ML-DSA's and ECDSA signatures',
    # await the same.
    "Rind.Der.EcdsaSig": ("X.690's DER of ECDSA signatures", None),
    "Rind.Der.Keys": ("X.690's DER of RFC 5280, 5915, 5958, 8017 and 9881 key containers", None),
    "Rind.Der.Oid": ("X.690's DER of object identifiers", None),
    # The limits on a private key's sizes are rind's, in `PrivKeyOk` below.
    "Rind.RsaCrt": ("RFC 8017 section 3.2's relations between an RSA private key's numbers", ("rind.spec.rsa.CrtRelations",)),
    # Rind.X86_64.P256Hacl proves P-256's uncompressed and compressed encodings,
    # public keys, ECDH and SHA-256 digest conversion equal to Rind.HaclP256,
    # which transliterates HACL*'s specs/Spec.P256.fst at
    # f557259007db9933442dde10aa995c1b00bd3446. Rind.X86_64.NistAfp proves
    # P-384's and P-521's, and their digest conversions, equal to Rind.AfpSec1,
    # which transliterates the Archive of Formal Proofs' SEC 1 at
    # 0e7ecfb4006aeae4b694816c1d291a710c4367ab and proves both curves' ECDSA in
    # Rind.Nist equal to it. Neither has X9.62's hybrid form.
    "Rind.X86_64.P256Signature": ("X9.62's hybrid point encoding", ("rind.x86_64.x962Hybrid",)),
    # Rind.X86_64.HpkeHacl proves DHKEM on P-256 and X25519, and export-only setup
    # under those KEMs, equal to HACL*'s. These two take every KEM.
    "Rind.X86_64.HpkeConstructors": (
        "RFC 9180 section 4.1's DHKEM shared secret over its KEM context",
        ("rind.x86_64.constructors.transcript",),
    ),
}


class Clause(NamedTuple):
    """One limit an API policy sets, and where it comes from."""

    limit: str
    # What sets it, down to the file or section. Name rind where the limit is
    # its own, and never credit aws-lc-rs with a limit of rind's or ring's.
    source: str
    # The release or edition of `source` that was read.
    version: str


class Policy(NamedTuple):
    """Which inputs one of rind's APIs accepts, by its own choice."""

    what: str
    clauses: tuple[Clause, ...]
    # Why it is a choice of the API's, not a transcription of a standard.
    rationale: str


AWS_LC_RSA = "aws-lc, `is_public_component_of_rsa_key_good` in crypto/fipsmodule/rsa/rsa.c"

# Which inputs an API accepts, where rind chooses and no standard says, by the
# `module:declaration` that states it (maintainer, 2026-12-21,
# https://github.com/kixel-ai/rind/issues/2383). A policy grounds nothing: a
# definition it reaches that another list holds still blocks a ✓, and a ✓ that
# reaches the policy itself needs an `api-policy` signature below. Read each
# clause's source again when its pin moves in Cargo.lock.
TRUSTED_API_POLICIES = {
    "Rind.X86_64.RsaKey:rind.x86_64.KeyOk": Policy(
        "The RSA public keys that load, by modulus and exponent",
        (
            Clause("The modulus is odd", AWS_LC_RSA, "aws-lc-sys 0.47.0"),
            Clause("The modulus has at most 8192 bits", "aws-lc-rs, `validate_rsa_key` in src/rsa/key.rs", "aws-lc-rs 1.19.0"),
            Clause(
                "The modulus has at least 1017 bits",
                "rind's own floor for ring compatibility, `MIN_PUBLIC_MODULUS_BITS` in rind/src/mid/rsa_pub.rs: ring "
                "rounds a modulus up to whole bytes before holding it to 1024 bits, in src/rsa/public_modulus.rs. "
                "Each `VerificationAlgorithm` then sets its own floor",
                "ring 0.17.14",
            ),
            Clause("The exponent is odd, is not one, and is below 2^33", AWS_LC_RSA, "aws-lc-sys 0.47.0"),
        ),
        "RFC 8017 section 3.1 sets no size for a modulus and lets an exponent be as long. These limits bound what a "
        "hostile key costs, and load what callers of aws-lc-rs and ring can.",
    ),
    "Rind.X86_64.RsaPrivKey:rind.x86_64.PrivKeyOk": Policy(
        "The RSA private keys that load, by their eight numbers",
        (
            Clause("The public half meets `KeyOk`", "rind, `RsaPrivateKey::new` in rind/src/mid/rsa_priv.rs", "rind 0.6.0"),
            Clause(
                "The modulus has at least 2047 bits",
                "rind's own floor for ring compatibility, `MIN_MODULUS_BITS` in rind/src/mid/rsa_priv.rs: ring takes "
                "2047 bits, in src/rsa/keypair.rs, where aws-lc-rs takes no fewer than 2048",
                "ring 0.17.14",
            ),
            Clause(
                "Both factors are odd, p fills at least 128 bytes and q exceeds one",
                "rind, `RsaPrivateKey::new` in rind/src/mid/rsa_priv.rs, which tests no factor for primality. ring asks "
                "more, equal widths in multiples of 512 bits",
                "rind 0.6.0",
            ),
            Clause(
                "Each factor has at most 4096 bits, and the private exponent at most 8192",
                "rind's storage, `MAX_PRIVATE_MODULUS_BITS` in rind/src/mid/rsa_priv.rs",
                "rind 0.6.0",
            ),
        ),
        "The sizes are rind's choice. The relations between the numbers are RFC 8017's, which its last field takes from "
        "`rind.spec.rsa.CrtRelations`, listed as a spec awaiting grounding.",
    ),
    "Rind.X86_64.RsaLoad:rind.x86_64.CanLoad": Policy(
        "The decoded RSAPrivateKey structures that load",
        (
            Clause(
                "The public exponent's encoding has at most eight bytes, whatever its value",
                "rind, `public_exponent` in rind/src/high/rsa.rs",
                "rind 0.6.0",
            ),
            Clause("The numbers meet `PrivKeyOk`", "rind, `RsaPrivateKey::new` in rind/src/mid/rsa_priv.rs", "rind 0.6.0"),
        ),
        "RFC 8017 and X.690 let an INTEGER be any length. Decoding the structure is `Rind.Der`'s, listed as a spec "
        "awaiting grounding.",
    ),
    "Rind.X86_64.MlKemDecapKey:rind.x86_64.MlKemDecapKey.Accepted": Policy(
        "The encoded ML-KEM decapsulation keys that load",
        (
            Clause(
                "The key passes the hash check of its encapsulation key",
                "FIPS 203 section 7.3, as `Rind.SymCrypt.MlKem` states it",
                "FIPS 203 (August 2024)",
            ),
            Clause(
                "Every coefficient of its encapsulation key and of its secret vector is below q",
                "rind, `DecapKey::parse` in rind/src/mid/mlkem.rs, which runs FIPS 203 section 7.2's check on both, "
                "since Wycheproof's vectors refuse such a key",
                "rind 0.6.0",
            ),
        ),
        "FIPS 203 checks a decapsulation key's length and hash alone, so running the modulus checks is the API's choice. "
        "Both are `Rind.SymCrypt.MlKem`'s `Encaps.KeyCheck`, the secret vector's on the key's first `384 k + 32` bytes, "
        "of which it reads only the vector.",
    ),
}


# Hand models that compute on data, by the `module:declaration` that holds each,
# in a reviewed module whose other declarations do not (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276). Each
# always blocks a ✓, whatever is signed, until Aeneas translates it, a proven
# routine is bound to it, or an audit replaces it. A wrapper that never touches
# the data belongs here never.
COMPUTING_HAND_MODELS = {
    "Rind.X86_64.Aes.FunsExternal:rind.x86_64.aes.low.x86_64.aes_gcm_vg.VgKey.make": "a GCM key's round keys and hash key, laid out for the routine",
}


# What rind asks of the machine and the system it runs on, by name past the
# target's namespace: the entry and data-independent timing guards, each
# dispatch's choice by CPU (and, for ChaCha20-Poly1305, message length), the
# build's target, and the system's random source. Each is opaque to Lean, reads
# no secret and computes no part of a result, so a theorem may assume one
# returns and what: an entry's `cpu` and `os` say where its rows run, and no
# mark covers randomness.
ENVIRONMENT = frozenset({
    "low.entry.Entry.new_secret",
    "low.entry.Entry.new_public",
    "low.entry.Entry.assert_held",
    "low.entry.Entry.assert_secret_held",
    "low.mcdt.Mcdt.enter",
    "build.isLinuxGnu",
    "low.aarch64.cpu.HaveCryptoExt.check",
    "low.aarch64.cpu.HaveSha3.check",
    "low.aarch64.cpu.HaveSha3.check_fast",
    "low.aarch64.cpu.HaveSve2.check",
    "low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check",
    "low.aarch64.curve25519_ifma.Curve25519Ifma.check",
    "low.aarch64.p256_vg.P256.check",
    "low.aarch64.p256_vg.P256.check_public_key",
    "low.aarch64.p384_vg.MulBase.check",
    "low.aarch64.p384_vg.Verify.check",
    "low.arm.cpu.HaveCryptoExt.check",
    "low.arm.cpu.HaveNeon.check",
    "low.x86_64.cpu.HaveAesHardware.check",
    "low.x86_64.cpu.HaveAvx2.check",
    "low.x86_64.cpu.HaveAvx2.check_ed25519_verify",
    "low.x86_64.cpu.HaveAvx2.check_edwards25519",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.check",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere",
    "low.x86_64.cpu.HaveAvx512ForRsa.check",
    "low.x86_64.cpu.HaveAvx512Vl.check",
    "low.x86_64.cpu.HaveAvxMovbeForAesGcm.check",
    "low.x86_64.cpu.HaveBmi2Adx.check",
    "low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open",
    "low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal",
    "low.x86_64.cpu.HaveIfmaForVgPoly1305.check",
    "low.x86_64.cpu.HaveSha256.check",
    "low.x86_64.cpu.HaveSse41.check",
    "low.x86_64.cpu.HaveSsse3.check",
    "low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check",
    "low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check",
    "low.x86_64.curve25519_ifma.Curve25519Ifma.check",
    "low.x86_64.mlkem768_vg.Encaps.check",
    "low.x86_64.mlkem768_vg.KeyPair.check",
    "low.x86_64.p256_vg.P256.check",
    "low.x86_64.p256_vg.P256.check_public_key",
    "low.x86_64.p384_vg.MulBase.check",
    "low.x86_64.p384_vg.Verify.check",
    "low.x86_64.sha1_mux.path",
    "low.x86_64.sha256_mux.path",
    "low.x86_64.sha512.path",
    "getrandom.fill",
    "getrandom.fillBorrowed",
})

# Predicates of rind's own that only restrict a theorem's inputs, by name past
# the target's namespace, and the caller limit each documents. A caller must
# meet it, so no pinned theorem has to prove it. Never list a claim about code:
# that needs a proof, and admin/lean_dependencies.py refuses it here anyway.
INPUT_PRECONDITIONS: dict[str, str] = {
    "chacha20poly1305.JointInputs":
        "the AAD, the message, and Poly1305's state of at least 200 bytes are live at once in armv7's 32-bit "
        "address space, so the two inputs hold at most 2^32 - 200 bytes together, as `jointInputs_iff` proves",
}


class Category(NamedTuple):
    """One kind of foundation the maintainer signs."""

    # Whether it is an axiom, which no other category covers, or a definition.
    axiom: bool
    # The most lines of hand-written Lean, without comments, its closure may
    # hold, so that what is signed stays short enough to read.
    lines: int
    # Whether an entry must say what upstream text, at which commit or
    # version, it restates.
    upstream: bool
    # Whether an axiom's review may name a `module:declaration` key.
    scope: Callable[[str], object] | None
    what: str


@functools.cache
def quoted_axioms() -> dict[tuple[tuple, tuple], str]:
    """The Rust file each axiom, as its (module, name), speaks for where it
    restates a theorem of fiat-crypto, Vale, SAW or NSym: `admin/proof-quotes`
    lists it and checks its quote of the upstream text, and
    proofs/allowed-axioms.jsonl pins its name. A copy that admin/lean-copies
    makes is the same quote of the same Rust, by its own target's name. Each
    still needs its own signature."""
    allowed = load_allowed(ROOT / "proofs/allowed-axioms.jsonl")
    quotes = {}
    for line in subprocess.check_output([sys.executable, ROOT / "admin/proof-quotes", "list"], text=True).splitlines():
        source, file, leaf, rust = line.split()
        if source not in {"fiat-crypto", "vale", "saw", "nsym"}:
            raise ValueError(f"unknown quote source {source}")
        quotes[(("Rind", *file.removesuffix(".lean").split("/")), leaf)] = rust
    declared = {}
    for name in allowed:
        declared.setdefault((name[:2], name[-1]), set()).add(name)
    made = {}
    for source, copy in copies():
        module = tuple(source.split("."))
        for leaf in (leaf for quoted, leaf in quotes if quoted == module):
            for name in declared[("rind", module[1].lower()), leaf]:
                target = tuple(copied(".".join(name), (source, copy)).split("."))
                if target not in allowed:
                    raise ValueError(f"proofs/allowed-axioms.jsonl does not list {'.'.join(target)}, which {copy} copies from {source}")
                made[tuple(copy.split(".")), target] = quotes[module, leaf]
    axioms = dict(made)
    for (module, leaf), rust in quotes.items():
        # The ledger requires a unique declaration in that file. Refuse
        # ambiguous short names even across files in the same translation,
        # other than the copies made there.
        name, = declared[("rind", module[1].lower()), leaf] - {name for _, name in made}
        axioms[module, name] = rust
    return axioms


# Each limit fits the largest closure of its kind, as measured on 2026-12-23,
# and no more (maintainer, 2026-12-22): 171 lines for aarch64's AES-256-GCM
# axiom, 125 for an ABI rule over the generic call descriptor, 216 for HACL*'s
# AES, 95 for CBC, 103 for an X25519 shim, 178 for SHA-3's streaming state and
# 221 for a quote of Vale's AES-GCM.
# So rind's ML-DSA spec, at 353, needs an audited source.
CATEGORIES = {
    "generated-hol-axiom": Category(
        True, 200, True, re.compile(r"Rind\.(X86_64|Aarch64)\.Generated\.\w+:rind\.(x86_64|aarch64)\.\w+").fullmatch,
        "a HOL Light theorem admin/hol-axioms restates"),
    # Rind restated each by hand, so the signature covers that it says no more
    # than the quote (maintainer, 2026-12-23). It must link the theorem.
    "quoted-upstream-axiom": Category(
        True, 250, True, lambda key: tuple(tuple(part.split(".")) for part in key.split(":")) in quoted_axioms(),
        "a fiat-crypto, Vale, SAW or NSym theorem rind restates beside a quote admin/proof-quotes checks"),
    "minimal-abi-axiom": Category(
        True, 150, False, re.compile(r"Rind\.(X86_64|Aarch64)\.Abi\.\w+:rind\.(x86_64\.sysv_x86_64_call|aarch64\.aapcs64_call)\.\w+").fullmatch,
        "one family of Rust calls into proven assembly"),
    "transliterated-spec": Category(False, 250, True, None, "an upstream spec rewritten in Lean"),
    "tiny-spec": Category(False, 100, True, None, "a standard's short definition, read against its text"),
    "core-or-shim": Category(False, 150, False, None, "a model of Rust's core or a dispatch Aeneas cannot translate"),
    "api-policy": Category(False, 100, True, None, "which inputs an API accepts"),
    "routine-contract": Category(False, 200, False, None, "what a routine promises its caller"),
}


class Review(NamedTuple):
    """The maintainer's signature on one declaration and everything under it."""

    # The declaration and its module. A definition's covers every target's
    # copy with the same digest. An axiom's covers only the one it names.
    module: str
    declaration: str
    category: str
    reviewer: str
    # The day of the review, as YYYY-MM-DD.
    date: str
    # What `admin/lean_dependencies.py --foundations` prints for it.
    sha256: str
    # Why it says what it should.
    justification: str
    # What it restates and at which commit or version. An API policy names the
    # source and version behind each clause.
    upstream: str = ""

    @property
    def key(self):
        return f"{self.module}:{self.declaration}"


# Everything the maintainer has signed (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2593). A ✓ needs an entry here for each
# declaration of rind's own that its theorems' statements, or the axioms under
# their proofs, rest on, but none for a `Graph.stand_in`. The digest covers the declaration, all it leads to, and
# for an upstream theorem's axiom the Rust it speaks for and any quote beside
# it, so changing any of that voids the entry. An entry may precede the ✓ that
# needs it (maintainer, 2026-12-24), but its digest must be the one a committed
# kernel replay found. Only a pull request @kixelated approves may add one
# (CONTRIBUTING.md#signed-foundations). Never add, edit or re-hash an entry on
# an agent's own judgment.
HUMAN_REVIEWED_FOUNDATIONS: tuple[Review, ...] = (
    # --- Generated HOL Light axioms (6) ---
    Review(
        'Rind.Aarch64.Generated.S2nBignum',
        'rind.aarch64.bignum_eq_spec_generated',
        'generated-hol-axiom',
        '@kixelated',
        '2026-12-29',
        '11d1a39116849c7bb7f6f2654072631182289707498204ff8ff6f3b8424e2630',
        "Generated from s2n-bignum's BIGNUM_EQ_CORRECT on AArch64; matches the constant-time 64-bit limb-slice equality postcondition over wordsNat.",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_eq.ml#L49',
    ),
    Review(
        'Rind.Aarch64.Generated.S2nCurve25519',
        'rind.aarch64.curve25519_x25519_spec_generated',
        'generated-hol-axiom',
        '@kixelated',
        '2026-12-29',
        '72f73c0c2abd2a72b088a05d994e67e92f8b5408344de4421720593e80286f74',
        "Generated from s2n-bignum's CURVE25519_X25519_BYTE_ALT_CORRECT on AArch64; binds the 4-limb output to rfcx25519 of the little-endian scalar and u-coordinate.",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/curve25519_x25519_byte_alt.ml#L5089',
    ),
    Review(
        'Rind.Aarch64.Generated.S2nCurve25519',
        'rind.aarch64.curve25519_x25519base_spec_generated',
        'generated-hol-axiom',
        '@kixelated',
        '2026-12-29',
        '9fe6851923bda4a14a5e79d45d3c904c8646a5fa4abfdb12a0433cc82c4d8d63',
        "Generated from s2n-bignum's CURVE25519_X25519BASE_BYTE_ALT_SUBROUTINE_CORRECT on AArch64; binds the 4-limb output to rfcx25519(scalar, 9).",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/curve25519_x25519base_byte_alt.ml#L3876; https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/curve25519_x25519base_byte_alt.ml#L3085',
    ),
    Review(
        'Rind.Aarch64.Generated.S2nSha3',
        'rind.aarch64.sha3_keccak_f1600_alt_spec_generated',
        'generated-hol-axiom',
        '@kixelated',
        '2026-12-29',
        '2e4c29c57ed81322ca730553aced148757233df99322092745857a7b0bbb75e8',
        "Generated from s2n-bignum's SHA3_KECCAK_F1600_ALT_SUBROUTINE_CORRECT on AArch64; requires the 24 round constants and yields 24-round Keccak-f[1600].",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/sha3_keccak_f1600_alt.ml#L245',
    ),
    Review(
        'Rind.Aarch64.Generated.S2nSha3',
        'rind.aarch64.sha3_keccak_f1600_spec_generated',
        'generated-hol-axiom',
        '@kixelated',
        '2026-12-29',
        '6bdaae8932797bde49196ffab354eb91ac555a8cdbfa43e169bda6633825afed',
        "Generated from s2n-bignum's SHA3_KECCAK_F1600_SUBROUTINE_CORRECT on AArch64; requires the 24 round constants and yields 24-round Keccak-f[1600].",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/sha3_keccak_f1600.ml#L460',
    ),
    Review(
        'Rind.X86_64.Generated.S2nSha3',
        'rind.x86_64.sha3_keccak_f1600_spec_generated',
        'generated-hol-axiom',
        '@kixelated',
        '2026-12-29',
        'e4960e77748dbb258f80edad29c37ece44654bea80054c89c24e7313c610af64',
        "Generated from s2n-bignum's SHA3_KECCAK_F1600_SUBROUTINE_CORRECT on x86_64; requires the 24 round constants and yields 24-round Keccak-f[1600].",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/sha3_keccak_f1600.ml#L736',
    ),

    # --- Transliterated specifications (25) ---
    Review(
        'Rind.Exec.Keccak',
        'rind.spec.keccak',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        'eb18d6380c249812273b098a99f666e6e0f631e95202b33a285343126953f2f1',
        "Transliterates s2n-bignum's keccak recursion over 24 rounds applying keccakRound with successive round constants.",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/utils/keccak_spec.ml#L169-L171',
    ),
    Review(
        'Rind.Exec.Keccak',
        'rind.spec.keccakRound',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        'a23ebf73ed86495cc29e59d059d27f31e05a876e6a64517935cbff78cc338feb',
        "Transliterates s2n-bignum's Keccak round function (theta, rho, pi, chi, iota) parameterized by round constant RCi via keccakRoundWith.",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/utils/keccak_spec.ml#L54-L165',
    ),
    Review(
        'Rind.Exec.Keccak',
        'rind.spec.keccakRoundConstants',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '4fa93b01cf94015b53982b1f95cba7ec7e3cbd165499fd744467f04e22983467',
        "Transliterates the 24 64-bit Keccak-f[1600] iota round constants from s2n-bignum's keccak_spec.ml and FIPS 202.",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/utils/keccak_spec.ml#L25-L50',
    ),
    Review(
        'Rind.Exec.Keccak',
        'rind.spec.keccakRoundWith',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '2d767db2c71a3cecaafa71b942a93952536380291f1bbab25745b71631c61339',
        'Transliterates one parameterized Keccak-f[1600] round (theta, rho, pi, chi, iota with an explicit round constant) from s2n-bignum.',
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/utils/keccak_spec.ml#L54-L165',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.absorb',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '409affeac292a06bafa3b5016e4f57bbc022c1d41e95d86b786223bfdcd62fd3',
        'Implements FIPS 202 Algorithm 8 absorption loop: XORs each rate-sized padded block into the state and applies keccakF.',
        'FIPS 202, section 4, Algorithm 8 steps 2 to 6',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.keccakF',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        'b4aea03e79ca956851dcbeb1df3dc88c04e48a9dfbf37259c45000d2b99e7c91',
        'Applies 24-round Keccak-f[1600] to a 200-byte state by converting via stateLanes, running keccak 24, and serializing via stateBytes.',
        'FIPS 202, section 3.4',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.sha3_256',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        'c199c531f8290d08626874bceaf9184dbe939f828a69ce713d595922180a60e6',
        'Instantiates FIPS 202 SHA3-256 as sponge with rate 136 bytes, SHA-3 domain-separation padding sha3Pad, and 32-byte output.',
        'FIPS 202, section 6.1',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.sha3_384',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '485f4dcc11ab33ecbfdfb1bdd7c478983678b434be9a2423f0369d1d2db439a0',
        'Instantiates FIPS 202 SHA3-384 as sponge with rate 104 bytes, SHA-3 domain-separation padding sha3Pad, and 48-byte output.',
        'FIPS 202, section 6.1',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.sha3_512',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '7f7ade8b6465e36121200368fdc32ab48f4edfadea96d3ee19d7091bcb5e6b71',
        'Instantiates FIPS 202 SHA3-512 as sponge with rate 72 bytes, SHA-3 domain-separation padding sha3Pad, and 64-byte output.',
        'FIPS 202, section 6.1',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.sponge',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '0e873f33c1b3a66ad914abbc03d5897486886c528f8a86be8c5ad95b3e285d9f',
        'Implements FIPS 202 Algorithm 8 sponge construction: pads input, absorbs blocks into a 200-byte zero state, and squeezes outputLen bytes.',
        'FIPS 202, section 4, Algorithm 8',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.squeeze',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '027d5e6831b87e37ca567cb2bf71a1c07d4d229bc3e00d1dc23479efe440b4d9',
        'Implements FIPS 202 Algorithm 8 squeezing steps 7-10: concatenates rate-sized prefixes of iterated keccakF states and truncates to outputLen.',
        'FIPS 202, section 4, Algorithm 8 steps 7 to 10',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.A_25519',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '09b833e548073ef8591e4e4fe8f1949d560bf43293bba0ad10948c602b571e32',
        "Transliterates HOL Light's Curve25519 Montgomery constant A = 486662.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/curve25519.ml#L22',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.montgomery_xzdiffadd',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        'a167990bb7d6c27f7e3e76a5e91ed2095ea27189d5bb7310db66e8adc64bb3ad',
        "Transliterates HOL Light's projective Montgomery differential addition formula over F_p.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/xzprojective.ml#L37-L44',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.montgomery_xzdouble',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '34677bdf49a89d200947eef2917a63e116b91436d680d2cba7595518cb555070',
        "Transliterates HOL Light's projective Montgomery point doubling formula over F_p with (A+2)/4 = 121666.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/xzprojective.ml#L29-L35',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.p_25519',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '6b5e9310949ca2941f52eaabef7e6eb8ca1d6789d79b01e6c7ef4e9a4c36caf0',
        "Transliterates HOL Light's Curve25519 field prime p = 2^255 - 19.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/curve25519.ml#L20',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.ring_add',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '791121ef380581be3bee5b0974511e945e720597a1e7bac2474e1d4c16a7d4c1',
        "Transliterates HOL Light's modular addition (x + y) mod p over Z/pZ.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/Library/ringtheory.ml#L22145-L22153',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.ring_mul',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '5ac82d57a7fbadb8e1e39150a41663c9217b3d0b5610ee553af7631d608caff1',
        "Transliterates HOL Light's modular multiplication (x * y) mod p over Z/pZ.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/Library/ringtheory.ml#L22145-L22153',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.ring_of_num',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '6d759e418371c43d4fc1579f0348056f390d2237ceecb475f0d90a649e21e704',
        "Transliterates HOL Light's canonical embedding n mod p into Z/pZ.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/Library/ringtheory.ml#L22215-L22216',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.ring_pow',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        'effbe8dd1378c749ba700972b4a9b6b027eb4c7ef37903bc49827c322c184b9c',
        "Transliterates HOL Light's modular exponentiation x^n mod p over Z/pZ.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/Library/ringtheory.ml#L22209-L22210',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.ring_sub',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '4ada61258fc16585257e8f4fa6804e82effe83c33381ba5dffaea1ff189e4b4c',
        "Transliterates HOL Light's modular subtraction (a - b) % p_25519 over Z/pZ.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/Library/ringtheory.ml#L22204-L22205',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.x25519_ladder',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '512602cd54250c6eca1b89de4ffb71f165f43febe5cb5238e9ee0943ee3a1b6a',
        "Transliterates HOL Light's recursive n-step X25519 Montgomery ladder over scalar bits.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L344-L347',
    ),
    Review(
        'Rind.HolX25519',
        'rind.spec.hol.x25519_ladderstep',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '910021f8ee8b90066d686d28f3b5cbb7a7ad4126c4e0928e3822ad8fcab569b1',
        "Transliterates one step of HOL Light's X25519 Montgomery ladder selecting swap/double/diffadd by bit k.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L337-L342',
    ),
    Review(
        'Rind.Sha3',
        'rind.spec.toB',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '50e8b701898e0e9ac803b5351fcb43c396d61133d9490d854d83fec78e5e755a',
        'Converts a List Byte into a SymCrypt ByteList (Vector UInt8) element-for-element.',
        'https://github.com/microsoft/SymCrypt/blob/c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be/SymCRust/lean/Spec/Defs.lean#L53',
    ),
    Review(
        'Rind.Spec.Bytes',
        'rind.spec.wordsNat',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '64f05d42fafa6c37f25af20515cf7586cc6df042fbb1ae6ebbf572992cdc8888',
        "Transliterates s2n-bignum's bignum_of_wordlist little-endian base-2^64 natural number decoding over U64 words.",
        'https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/common/bignum.ml#L391-L395; https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/common/bignum.ml#L228-L231',
    ),
    Review(
        'Rind.Spec.X25519',
        'rind.spec.rfcx25519',
        'transliterated-spec',
        '@kixelated',
        '2026-12-29',
        '7680af50840bae434b5fca5fab07323cf4d12e8e56e4a15339e710c6405dd07b',
        "Transliterates HOL Light's curve25519_x25519 (RFC 7748 section 5): clamps scalar, clears bit 255 of u, runs the ladder, and projects X * Z^(p-2) mod p.",
        'https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L608-L611; https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L349-L356; RFC 7748, section 5',
    ),

    # --- Tiny specifications (26) ---
    Review(
        'Rind.Aarch64.S2nCurve25519',
        'rind.aarch64.cpuX25519',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'a4ea72a9eda2c0f06b41e6681302679957b543b0b3cada86a2ebc9a08b16c95f',
        'Constant function returning rfcx25519(k, u) regardless of the CPU-check option o, matching RFC 7748 section 5.',
        'RFC 7748, section 5, the X25519 function; https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L608-L611',
    ),
    Review(
        'Rind.Aarch64.S2nCurve25519',
        'rind.aarch64.cpuX25519Base',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'e20fcedce5e0269d92549c852877888586a92623be7f3cfa0590bb5d3efd264f',
        'Constant function returning rfcx25519(k, 9) regardless of the CPU-check option o, matching RFC 7748 section 6.1.',
        'RFC 7748, section 6.1, X25519(a, 9); https://github.com/jrh13/hol-light/blob/a4e3638841f84c246c7fd58f092f1f2734a0514d/EC/x25519.ml#L608-L611',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.blocks',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '1713189fef9272b0137c9e8e2f8feeb7cabd0c79ebb19a1b94731ca554b5e2d1',
        'Splits a byte list into contiguous fixed-size blocks of length blockLen, matching FIPS 180-4 and RFC 1321 block iteration.',
        'FIPS 180-4, section 5.2; RFC 1321, section 3.4, `for i = 0 to N/16-1`',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.F',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '2d49a6f475854d98a10f09dfb3acc630f014b46cfb52febfdb7c06d6c3853427',
        'Defines MD5 auxiliary function F(X, Y, Z) = (X & Y) | (~X & Z) per RFC 1321 section 3.4.',
        'RFC 1321, section 3.4, F(X,Y,Z)',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.G',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '05abe2f87dd9380724e4d4eb967579cd8166e03d9aa93155cf5875fe28b39bae',
        'Defines MD5 auxiliary function G(X, Y, Z) = (X & Z) | (Y & ~Z) per RFC 1321 section 3.4.',
        'RFC 1321, section 3.4, G(X,Y,Z)',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.H',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '817698e93565e1888d1bed6f3ae99701f226f5f487c79467d5c56b42d86b1a33',
        'Defines MD5 auxiliary function H(X, Y, Z) = X ^ Y ^ Z per RFC 1321 section 3.4.',
        'RFC 1321, section 3.4, H(X,Y,Z)',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.H0',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '343a2964a5bbf8133c8072ada293ca535853b6730e119b41ef55c554ff0cd7ec',
        'Defines the four RFC 1321 section 3.3 MD5 initial chaining words (0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476).',
        'RFC 1321, section 3.3',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.I',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '3b78f4be10846151f8d2f3af08fd99de87afa49c131cb1390a7cd7f8f21f3152',
        'Defines MD5 auxiliary function I(X, Y, Z) = Y ^ (X | ~Z) per RFC 1321 section 3.4.',
        'RFC 1321, section 3.4, I(X,Y,Z)',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.T',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '2dc431be1f2f16c2c90a991e5d13ebb9f95a63a293fd7a98db84cdd8c6b9d127',
        'Lists the 64 MD5 sine-table constants T[1..64] matching RFC 1321 section 3.4 and appendix A.3.',
        'RFC 1321, section 3.4, the table T[1 ... 64]; RFC 1321, appendix A.3, the constants of its FF, GG, HH and II lines',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.compress',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '0422918eed003fee3c55b2222f8246cc386a6731a68c9da9f75c76191a857885',
        'Defines MD5 64-step single-block compression adding the final state back into (a, b, c, d) mod 2^32 per RFC 1321 section 3.4.',
        'RFC 1321, section 3.4',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.fn',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'eb33e3fdd1c9a4d0d527cc982588d5f62428984a4b1580a3e6c99094dfb3bb78',
        'Selects MD5 round function F, G, H, or I for step index i in 0..63 per RFC 1321 section 3.4.',
        'RFC 1321, section 3.4, rounds 1 to 4',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.hash',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '5ac13cf4822f37331b4704ed139aac1973cff65106eb6b93adb62bb280fc9ed8',
        'Defines full MD5 digest: pads message, folds compress over 64-byte blocks from H0, and serializes the 4 words little-endian per RFC 1321 sections 3-3.5.',
        'RFC 1321, section 3; RFC 1321, section 3.5',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.op',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '46cc5e3449aeee13a0bee3e530343fef162a45fe46c3ad01be1f6ca950d1ea49',
        "Defines one MD5 step a' = b + rotl(a + fn(i,b,c,d) + M[k] + T[i], s) per RFC 1321 section 3.4.",
        'RFC 1321, section 3.4, the operation [abcd k s i]',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.ops',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'f672294566f6130b8761dd22680d3c6ff9ec609e5359eaed1d4f554f1b87457f',
        'Encodes the 64 MD5 step schedules (message word index k and rotation shift s) matching RFC 1321 section 3.4.',
        'RFC 1321, section 3.4, the 64 operations [ABCD k s i]',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.pad',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '216cf36f47be59e36757640c4983b3ea3739f8abe35cbe566388e387b949dc5b',
        'Implements RFC 1321 sections 3.1-3.2 MD5 padding: appends 0x80, zero bytes to 56 mod 64, and 64-bit little-endian bit length.',
        'RFC 1321, section 3.1; RFC 1321, section 3.2',
    ),
    Review(
        'Rind.Exec.HashSpec',
        'rind.spec.md5.words',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '3fad5e578179055055c836824d60975acb8e11be1d8a2f27860544969987664c',
        'Parses a 64-byte MD5 block into 16 little-endian 32-bit words per RFC 1321 section 2.',
        "RFC 1321, section 2, a word's low-order byte first",
    ),
    Review(
        'Rind.Exec.Prelude',
        'BitVec.bytesLE',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '31e666b5867d172141cc6cf254720e063852bf1fc0099be494ad31cb707d0b41',
        'Serializes an n-byte bitvector into little-endian bytes, low-order byte first.',
        "RFC 1321, section 2, a word's low-order byte first",
    ),
    Review(
        'Rind.Exec.Prelude',
        'BitVec.packLE',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'a82207470ef9891d4e34265fe87f56485d2521914276351dc5a86e8466ca2241',
        'Packs a list of little-endian bytes into a fixed-width bitvector, low-order byte first.',
        "RFC 1321, section 2, a word's low-order byte first",
    ),
    Review(
        'Rind.Exec.Prelude',
        'rind.exec.Byte',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'a08d5469e7a129198042098274bc5fcf5bb69f30b771b1897abe4561479a867d',
        'Aliases Byte to BitVec 8 (an 8-bit quantity).',
        'RFC 1321, section 2, a byte is an eight-bit quantity',
    ),
    Review(
        'Rind.Exec.Prelude',
        'rind.exec.iterate',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '07872b2c803070557e70bed07232a0dba55266d505ec7ec129fa3e5772196abe',
        'Iterates a function n times starting from an initial value (used by FIPS 202 sponge squeezing).',
        'FIPS 202, section 4, Algorithm 8 steps 8 to 10, which squeeze after each further f',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.keccakPad',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'ebad679af65d6b3577a1621d8b833de5172285e34019a34a0cbc33350c0881a7',
        'Implements FIPS 202 pad10*1 domain-separated padding for rate r with domain byte d and final bit 0x80.',
        'FIPS 202, appendix B.2; FIPS 202, section 5.1',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.sha3Pad',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'a0f261332b062fb0be2f1c61ba15e91e6bdf2bf2d7ab66e2b27bad5917325342',
        'Defines the SHA-3 domain-separation byte 0x06 (bits 01 || 1) per FIPS 202 appendix B.2 Table 6.',
        'FIPS 202, appendix B.2, Table 6',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.stateBytes',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'c95d24a738e3789feb764ff56b9b8a393c15ca31ad8822abba4374a31b4b3309',
        'Serializes 25 64-bit Keccak lanes to 200 little-endian bytes per FIPS 202 section 3.1.3 and appendix B.1.',
        'FIPS 202, section 3.1.3; FIPS 202, appendix B.1',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.stateLanes',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        '0667cbd22790e1a082199ba46ee8c06ba77652a25bc4447cfbe34e0b4a8c76de',
        'Deserializes a 200-byte Keccak state into 25 64-bit little-endian lanes per FIPS 202 section 3.1.2 and appendix B.1.',
        'FIPS 202, section 3.1.2; FIPS 202, appendix B.1',
    ),
    Review(
        'Rind.Exec.Sha3',
        'rind.spec.xorAt',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'a57879c289edf5ee691deff2192b12995830f657785665d2dd5e1e01afb6e228',
        'XORs byte list B into byte list S starting at offset off (used for FIPS 202 Algorithm 8 step 6).',
        'FIPS 202, section 4, Algorithm 8 step 6',
    ),
    Review(
        'Rind.Spec.Bytes',
        'rind.spec.leNat',
        'tiny-spec',
        '@kixelated',
        '2026-12-29',
        'a6131066c89c0d3a17f6ff368896f7dcd18479b06c14efc6c0a56e2e95d076f1',
        'Decodes a list of bytes as a little-endian natural number (RFC 7748 section 5 decodeLittleEndian).',
        'RFC 7748, section 5, decodeLittleEndian',
    ),

    # --- Routine contracts (19) ---
    Review(
        'Rind.Aarch64.KeccakDispatch',
        'rind.aarch64.RunsSha3',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '2aba177d6abc4caf4234e28fae4aa3f2ad66581755a2942b3bb3b069dc6df099',
        "Assumes only that AArch64's secret Entry guard, assert_held check, and HaveSha3 checks return ok without reading inputs.",
        'rind/src/low/entry.rs::Entry::new_secret; rind/src/low/entry.rs::Entry::assert_held; rind/src/low/aarch64/cpu.rs::HaveSha3::check; rind/src/low/aarch64/cpu.rs::HaveSha3::check_fast',
    ),
    Review(
        'Rind.Aarch64.S2nBignum',
        'rind.aarch64.Runs',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '11f270ddc5c9abdd016c6285bbb6d5b4114ceb833b7e8ffaecc8d007751caa88',
        "Assumes only that Rind's secret and public Entry guards return ok without inspecting inputs.",
        'rind/src/low/entry.rs::Entry::new_secret; rind/src/low/entry.rs::Entry::new_public',
    ),
    Review(
        'Rind.Aarch64.S2nCurve25519',
        'rind.aarch64.CurveIfma',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'b6118e1ff0b3c935308c6c44fefab7596a78904a08252a40128262b0a64302a6',
        'Relates the AArch64 Curve25519Ifma CPU-check result to the option parameter o without inspecting secrets.',
        'rind/src/low/aarch64/curve25519_ifma.rs::Curve25519Ifma::check',
    ),
    Review(
        'Rind.Aarch64.S2nCurve25519',
        'rind.aarch64.CurveIfmaLadder',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '295a3287021b45089d46816d1aa1fd7edc66eed9a37a16f48b6d86b297a52cb9',
        'Alias for CurveIfma shared across target X25519 theorem statements.',
        'rind/src/low/aarch64/curve25519_ifma.rs::Curve25519Ifma::check',
    ),
    Review(
        'Rind.Aarch64.X25519Agreement',
        'rind.aarch64.x25519Key',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '10c136c76bd82df58b5d206d362f626b0c66916b68032e97a14593d48d13ab41',
        "Key-representation invariant tying PrivateKey's stored scalar and cached public key to cpuX25519Base.",
        'rind/src/high/agreement.rs::PrivateKey; RFC 7748, section 6.1, K_A = X25519(a, 9)',
    ),
    Review(
        'Rind.Mcu.Md5',
        'rind.mcu.RunsMd5',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'b35569a73f1b7ded48f4faf2f31586702d38e2d5ba840ebfd3393a016afd8b2b',
        "Assumes only that Rind's secret Entry guard and assert_held check return ok without inspecting inputs (Mcu, Portable).",
        'rind/src/low/entry.rs::Entry::new_secret; rind/src/low/entry.rs::Entry::assert_held',
    ),
    Review(
        'Rind.Portable.KeccakDispatch',
        'rind.portable.RunsSha3',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '0e62e175e08866e2531653631e620d875bfda2e7d6eeeb556eee85ef81c413a1',
        "Assumes only that Portable's secret Entry guard and assert_held check return ok without reading inputs.",
        'rind/src/low/entry.rs::Entry::new_secret; rind/src/low/entry.rs::Entry::assert_held',
    ),
    Review(
        'Rind.X86_64.Blockwise',
        'rind.x86_64.bv',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '0d35de8b67f7e754ff67e22d9e342b53479a13245dcb58f78745d9578bc5aa63',
        "Maps Aeneas's List Std.U8 byte slice directly to List Byte via each element's .bv field.",
    ),
    Review(
        'Rind.X86_64.KeccakDispatch',
        'rind.x86_64.RunsSha3',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'c89cb9f6b59fa5a5131c645026dd3f81309f96951ac82049ba7779bc605948b2',
        "Assumes only that x86_64's secret Entry guard, assert_held check, and AVX2/AVX-512 feature checks return ok without reading inputs.",
        'rind/src/low/entry.rs::Entry::new_secret; rind/src/low/entry.rs::Entry::assert_held; rind/src/low/x86_64/cpu.rs::HaveAvx2::check; rind/src/low/x86_64/cpu.rs::HaveAvx512Vl::check',
    ),
    Review(
        'Rind.X86_64.Md5',
        'rind.x86_64.RunsMd5',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'a70c894511797ced8c4458254a3bb864de525e73fa87510b2793461f823d12f2',
        "Assumes only that Rind's secret Entry guard and assert_held check return ok without inspecting inputs (Aarch64, Armv7, X86_64).",
        'rind/src/low/entry.rs::Entry::new_secret; rind/src/low/entry.rs::Entry::assert_held',
    ),
    Review(
        'Rind.X86_64.Sha',
        'rind.x86_64.digestBytes',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'd850debdb50c799754b4eee7857cd2443b5fae484666c2de2e5762c60078a676',
        'Extracts the active output prefix of a Digest value matching <Digest as AsRef<[u8]>>::as_ref.',
        'rind/src/high/digest.rs::<Digest as AsRef>::as_ref',
    ),
    Review(
        'Rind.X86_64.Sha',
        'rind.x86_64.outLen',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'd1cacd7cd1e879c8388f8d2c1f5432150632861d27a3efa7778df9d92039c55e',
        'Maps each high::digest::Id variant to its fixed output byte length matching rind/src/mid/* OUTPUT_SZ.',
        'rind/src/mid/md5.rs::Md5Context::OUTPUT_SZ; rind/src/mid/sha1.rs::Sha1Context::OUTPUT_SZ; rind/src/mid/sha2.rs::Sha256Context::OUTPUT_SZ; rind/src/mid/sha2.rs::Sha384Context::OUTPUT_SZ; rind/src/mid/sha2.rs::Sha512Context::OUTPUT_SZ; rind/src/mid/sha2.rs::Sha512_256Context::OUTPUT_SZ; rind/src/mid/sha3.rs::Sha3_256Context; rind/src/mid/sha3.rs::Sha3_384Context; rind/src/mid/sha3.rs::Sha3_512Context',
    ),
    Review(
        'Rind.X86_64.Sha3',
        'rind.x86_64.Sha3ContextHashed',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '1d432233ed54ff27703922aa3fa63dc57005dbf3adc416550193eb55f9787197',
        'Streaming invariant lifting Sha3StateHashed to high::digest::Context.',
        'rind/src/high/digest.rs::Context; rind/src/high/digest.rs::Computation',
    ),
    Review(
        'Rind.X86_64.Sha3',
        'rind.x86_64.Sha3Hashed',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '1116c8ecd740c05930b89953620fd05494367cb764a19b1cf322d6d372c110b8',
        'Streaming invariant lifting SpongeAbsorbed to mid::sha3::Sha3Context for SHA3-256/384/512.',
        'rind/src/mid/sha3.rs::Sha3Context',
    ),
    Review(
        'Rind.X86_64.Sha3',
        'rind.x86_64.Sha3StateHashed',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'b70600cc43e73306f3a6ecec76089af891a29d3a21256eb1a7427ef34641fe75',
        'Streaming invariant lifting Sha3Hashed to high::digest::State for SHA-3 variants.',
        'rind/src/high/digest.rs::State; rind/src/high/digest.rs::Active',
    ),
    Review(
        'Rind.X86_64.Sha3',
        'rind.x86_64.SpongeAbsorbed',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        'ae64aaa974aee30cce736a95b21cbc977ef2fff71f83556e26d78130409a4482',
        'Streaming sponge invariant relating buffered bytes, rate, and lane state to FIPS 202 absorption of the prefix.',
        'rind/src/mid/sha3.rs::Sponge; FIPS 202, section 4, Algorithm 8 steps 5 and 6',
    ),
    Review(
        'Rind.X86_64.Sha3',
        'rind.x86_64.sbl',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '4355d99d5e913f6032db31605192c8130a212a5914b13d2c3cafcd6d4202b782',
        'Serializes a List U64 of Keccak lanes into little-endian bytes via stateBytes (L.map (·.bv)), per FIPS 202 section 3.1.3.',
        'FIPS 202, section 3.1.3',
    ),
    Review(
        'Rind.X86_64.Sha3',
        'rind.x86_64.sha3Family',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '6cd8be2cc90b072d080cbddbb390b4f0a946c0b60b0b0eea039dbb87c993c5d6',
        'Maps SHA3_256, SHA3_384, and SHA3_512 Algorithm values to their corresponding FIPS 202 spec functions.',
        'FIPS 202, section 6.1; rind/src/high/digest.rs::SHA3_256; rind/src/high/digest.rs::SHA3_384; rind/src/high/digest.rs::SHA3_512',
    ),
    Review(
        'Rind.X86_64.Sha3',
        'rind.x86_64.zeros',
        'routine-contract',
        '@kixelated',
        '2026-12-29',
        '475ddc1f3b28f521a34d6ae0db18be64d6303db45459dc2c69fc5646ed4231eb',
        'Defines the 200 zero-byte initial Keccak state per FIPS 202 Algorithm 8 step 5.',
        'FIPS 202, section 4, Algorithm 8 step 5',
    ),

    # --- Core models and shims (46) ---
    Review(
        'Rind.Aarch64.DerLink',
        'rind.aarch64.high.asn1.oid.id_X25519',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '2b68181ee4d1953792092a32d19e68f76bcef7c26e6fc88b9d82ec1833ff3905',
        'Bridges high::asn1::oid::id_X25519 to the shared Rind.Der translation via oidOfDer.',
        'rind/src/high/asn1/oid.rs::id_X25519',
    ),
    Review(
        'Rind.Aarch64.DerLink',
        'rind.aarch64.high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '79e098c53fa14b52cb98285b043505d16fa403f8f7b37d68383a1f5971bca9bf',
        'Bridges <P256 as Curve>::oid to the shared Rind.Der translation via oidOfDer.',
        'rind/src/high/curve.rs::<P256 as Curve>::oid; rind/src/high/asn1/oid.rs::id_prime256v1',
    ),
    Review(
        'Rind.Aarch64.DerLink',
        'rind.aarch64.high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'a315df21b28a651cfbffe7286f933e9880021c4d8de73b217fc434b8afd21ed3',
        'Bridges <P384 as Curve>::oid to the shared Rind.Der translation via oidOfDer.',
        'rind/src/high/curve.rs::<P384 as Curve>::oid; rind/src/high/asn1/oid.rs::secp384r1',
    ),
    Review(
        'Rind.Aarch64.DerLink',
        'rind.aarch64.high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'afd7804aba7a97dfc15ef807cea54e130dcdea6d00f31d1295ad4120403d70c2',
        'Bridges <P521 as Curve>::oid to the shared Rind.Der translation via oidOfDer.',
        'rind/src/high/curve.rs::<P521 as Curve>::oid; rind/src/high/asn1/oid.rs::secp521r1',
    ),
    Review(
        'Rind.Aarch64.DerLink',
        'rind.aarch64.high.pkcs8.decode_curve',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'e2d0f857b29bc51b878ce83f404f4a7c241145790bc9eb0be062952a45b13e7d',
        'Forwards high::pkcs8::decode_curve to the shared Rind.Der translation, converting OID and Result types.',
        'rind/src/high/pkcs8.rs::decode_curve',
    ),
    Review(
        'Rind.Aarch64.DerLink',
        'rind.aarch64.high.sec1.decode',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '5784e1a1c9b65a7bc8da2417e757457121e17fd7d24301bc3cb613a7aac3959a',
        'Forwards high::sec1::decode to the shared Rind.Der translation, converting Decoded and Result types.',
        'rind/src/high/sec1.rs::decode',
    ),
    Review(
        'Rind.Aarch64.DerLink',
        'rind.aarch64.high.sec1.decode_pkcs8',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '2b3bf331d675d9f941e5f94472873c77a1ac778a1ea01d3d58884cbf60cadda6',
        'Forwards high::sec1::decode_pkcs8 to the shared Rind.Der translation, converting OID, Decoded, and Result types.',
        'rind/src/high/sec1.rs::decode_pkcs8',
    ),
    Review(
        'Rind.Aarch64.FunsExternal',
        'rind.aarch64.low.ct.opaque_u32',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'bb08ba171a81691c778ee196828d6b9160654e64a9ffd03daae80020e08b5f73',
        'Identity model of low::ct::opaque_u32 (optimization barrier returning its U32 argument unchanged).',
        'rind/src/low/ct.rs::opaque_u32',
    ),
    Review(
        'Rind.Aarch64.FunsExternal',
        'rind.aarch64.low.ct.opaque_u64',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'a0815f929679360c39d1260c935fba2a8f252b13a1188508183732e441919b85',
        'Identity model of low::ct::opaque_u64 (optimization barrier returning its U64 argument unchanged).',
        'rind/src/low/ct.rs::opaque_u64',
    ),
    Review(
        'Rind.Aarch64.FunsExternal',
        'rind.aarch64.low.generic.zeroise.ZeroableRef.new',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '353d0f3f6fedc9caad1745611649eb3a56891a3f53f6052907d8e9a229e76f1c',
        'Models ZeroableRef::new returning its value unchanged as ZeroableRef T (functional proofs exclude Drop wiping).',
        'rind/src/low/generic/zeroise.rs::ZeroableRef::new',
    ),
    Review(
        'Rind.Aarch64.Hash.FunsExternal',
        'rind.aarch64.low.aarch64.sha512.aligned.is_aligned',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '326f94880fecfdfae1506415bb5192b436eec722d847db881758a5d30a4d307a',
        'Models AArch64 SHA-512 pointer alignment check via opaque addressAligned predicate.',
        'rind/src/low/aarch64/sha512.rs::aligned::is_aligned',
    ),
    Review(
        'Rind.Aarch64.Hash.FunsExternal',
        'rind.aarch64.sha512.addressAligned',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '7c9855798a16f3f839237bdae443547eea00b1557c6b7d5df4742bee8f4dda48',
        'Opaque predicate representing slice pointer alignment on AArch64 SHA-512; proofs quantify over both boolean outcomes.',
        'rind/src/low/aarch64/sha512.rs::aligned::is_aligned',
    ),
    Review(
        'Rind.Aarch64.TypesExternal',
        'rind.aarch64.low.generic.zeroise.ZeroableRef',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '8205d1aa811592d4a1fc0e627095912fa62ba36c29b8c2d60147d49d6df797b8',
        "Models ZeroableRef<T> (Rust Option<&'static T> wiped on Drop) as T, since functional proofs exclude Drop.",
        'rind/src/low/generic/zeroise.rs::ZeroableRef',
    ),
    Review(
        'Rind.Core.Basic',
        'core.option.Option.Insts.CoreCmpPartialEqOption.eq',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '894ec3dd628b9df310011ce255974f23fdbe2c2fe029847b9106758b5931914f',
        'Models Rust core PartialEq for Option<T> delegating element equality on Some/Some and returning true on None/None.',
        'https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/library/core/src/option.rs#L2441-L2450',
    ),
    Review(
        'Rind.Core.Basic',
        'core.slice.Slice.as_chunks',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '948ff03da790dd0edfed5acf656cfdebe7f9af4fb132445edd775d2ec009387b',
        'Models Rust core <[T]>::as_chunks: fails if N = 0, otherwise splits slice into N-element chunks and remainder.',
        'https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/library/core/src/slice/mod.rs#L1419-L1429',
    ),
    Review(
        'Rind.Core.Basic',
        'core.slice.Slice.as_chunks_mut',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '85fc1ba4517866d0d55edd25c165a68ed648cd46b209f3a55e63cc0745218caf',
        'Models Rust core <[T]>::as_chunks_mut with back-propagation reconstructing the mutated slice from chunks and remainder.',
        'https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/library/core/src/slice/mod.rs#L1577-L1589',
    ),
    Review(
        'Rind.Core.Basic',
        'core.slice.Slice.first',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '0710f3c8267f886bb2c3470cf3003cc27d72f7291974ab52b83026e3da317995',
        'Models Rust core <[T]>::first returning Some of element 0 when non-empty, else None.',
        'https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/library/core/src/slice/mod.rs#L157-L159',
    ),
    Review(
        'Rind.Core.Basic',
        'core.slice.Slice.split_first',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '4c1116916b707a226c68187ff5123feada0c55cc684ac2013ba468d640b724aa',
        'Models Rust core <[T]>::split_first returning Some (head, tail) when non-empty, else None.',
        'https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/library/core/src/slice/mod.rs#L202-L204',
    ),
    Review(
        'Rind.Core.Basic',
        'core.slice.SliceArray.as_flattened_mut',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '03425c2be876704e8e4f98210f08f74dd7818a5a0827ab3cbe7f3e57ead469f9',
        'Models Rust core <[[T; N]]>::as_flattened_mut with back-propagation rebuilding N-element chunks from the mutated flat slice.',
        'https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/library/core/src/slice/mod.rs#L5550-L5560',
    ),
    Review(
        'Rind.Core.Random',
        'getrandom.fill',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'cecc453e512b9238a0cbbcbd41c9867f4c5582ac85e9d8110503e20b4c7b5ce4',
        'Models getrandom::fill delegating to opaque getrandom.fillBorrowed without assuming randomness quality.',
        'https://github.com/rust-random/getrandom/blob/c825e843b9fc1dd4b9b678241faeb4114efc0bf3/src/lib.rs#L88',
    ),
    Review(
        'Rind.Der.FunsExternal',
        'rind.der.low.ct.into_public',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'a9e007b8eaebcdf6eb62d1d976aae8f90e707be1d40337b8687e3abe1679041a',
        'Identity model of low::ct::into_public at u64, returning its Std.U64 argument unchanged.',
        'rind/src/low/ct.rs::into_public',
    ),
    Review(
        'Rind.Der.FunsExternal',
        'rind.der.low.ct.is_zero',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '3f4b62e4752b82b659b1a8008703127cc55d645a10f2bae9c1c35db5a756cf1e',
        'Models low::ct::is_zero returning 1#u64 if its Std.U64 argument equals 0, else 0#u64.',
        'rind/src/low/ct.rs::is_zero',
    ),
    Review(
        'Rind.FunsExternal',
        'getrandom.Draw',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'ca6b9084ac9eeaf75e0c9f90f8280273e6ae151d40e8a5011d2ebce0a66b4eea',
        'Models getrandom::fill return type as (Result Unit getrandom::Error × length-preserving output slice { out // out.length = n }).',
        'https://github.com/rust-random/getrandom/blob/c825e843b9fc1dd4b9b678241faeb4114efc0bf3/src/lib.rs#L88',
    ),
    Review(
        'Rind.FunsExternal',
        'getrandom.fillBorrowed',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'ff669ff93ff70d1ab6961254c7dd9c64bdb9e14231fe0599d1855cc09974896a',
        'Opaque stand-in for OS entropy fill used by getrandom::fill; proofs quantify universally over its result.',
        'https://github.com/rust-random/getrandom/blob/c825e843b9fc1dd4b9b678241faeb4114efc0bf3/src/lib.rs#L88',
    ),
    Review(
        'Rind.Hide',
        'rind.hide',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '20becc6e8c6abd4a639ba22f27b1ce39c733d888699c1eab82c948ce7adcb076',
        'Identity model of low::generic::hide::hide (black_box optimization barrier returning its argument unchanged).',
        'rind/src/low/generic/hide.rs::hide',
    ),
    Review(
        'Rind.Mcu.DigestDispatch',
        'rind.mcu.high.digest.Context.finish',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'e586e155fc3cd8c1e14aa4023aa873e5e139007f3444fd2563b39b9b1faaa1a2',
        'Models Context::finish acquiring Entry::new_secret and forwarding to State::finish (Mcu, Portable).',
        'rind/src/high/digest.rs::Context::finish',
    ),
    Review(
        'Rind.Mcu.DigestDispatch',
        'rind.mcu.high.digest.digest',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '8429ed385cc0d7578af712b94aa746d7c64b6333eb611f78b93d7674ac82d1cd',
        'Models high::digest::digest acquiring Entry::new_secret and invoking Algorithm::hash (Mcu, Portable).',
        'rind/src/high/digest.rs::digest',
    ),
    Review(
        'Rind.Mcu.FunsExternal',
        'rind.mcu.low.entry.Entry.new_secret',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '00845cf36582c01fa927d2de02726bfd5953ddbafebf3f8755b45edb2f3266a1',
        'Opaque stand-in for Entry::new_secret on Mcu/Portable returning Result low.entry.Entry.',
        'rind/src/low/entry.rs::Entry::new_secret',
    ),
    Review(
        'Rind.Mcu.TypesExternal',
        'rind.mcu.low.entry.Entry',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'c734fbcdaeb9e9e4a09cad067e4a205134e0e6a35dcf947e4b50e3bd09332100',
        'Models low::entry::Entry on Mcu/Portable as a zero-field marker structure (proofs do not inspect Entry fields).',
        'rind/src/low/entry.rs::Entry',
    ),
    Review(
        'Rind.Portable.DigestDispatch',
        'rind.portable.high.digest.Context.finish_reset',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '9cfb4f3258daf6c16c2b8670c45105f49da3202ff917317d6db2eb49cd7c273f',
        'Models Context::finish_reset acquiring Entry::new_secret, calling State::finish, and resetting state to Fresh (Portable).',
        'rind/src/high/digest.rs::Context::finish_reset',
    ),
    Review(
        'Rind.X86_64.DigestAlgorithm',
        'rind.x86_64.high.digest.Algorithm',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'ca969c1a9a740a887cd623815036e82f69eb1e1288961ddab6bdf3430cbd0480',
        "Inductive enum modeling high::digest::Algorithm variants matching Rust's static Algorithm table.",
        'rind/src/high/digest.rs::Algorithm',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Algorithm.hash',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '502af395897e256d8c24fc183c752872561268da9fa11642683b14dbf0591015',
        "Dispatches Algorithm::hash to each concrete algorithm's one-shot implementation matching rind/src/high/digest.rs.",
        'rind/src/high/digest.rs::MD5; rind/src/high/digest.rs::SHA1; rind/src/high/digest.rs::SHA256; rind/src/high/digest.rs::SHA384; rind/src/high/digest.rs::SHA512; rind/src/high/digest.rs::SHA512_256; rind/src/high/digest.rs::SHA3_256; rind/src/high/digest.rs::SHA3_384; rind/src/high/digest.rs::SHA3_512; rind/src/high/hash.rs::Hash::hash',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Algorithm.start',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'b53f00411bd87706fdef119ae5cc221e034cd976e5a61345c55b452223bf3f36',
        "Dispatches Algorithm::start to each concrete algorithm's streaming constructor matching rind/src/high/digest.rs.",
        'rind/src/high/digest.rs::MD5; rind/src/high/digest.rs::SHA1; rind/src/high/digest.rs::SHA256; rind/src/high/digest.rs::SHA384; rind/src/high/digest.rs::SHA512; rind/src/high/digest.rs::SHA512_256; rind/src/high/digest.rs::SHA3_256; rind/src/high/digest.rs::SHA3_384; rind/src/high/digest.rs::SHA3_512',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Context.finish',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'a518bbc82a4971a6401b59c247df6009a005d399f9c7b128c6e83e69146ca31c',
        'Models Context::finish acquiring Entry::new_secret and forwarding to State::finish (Aarch64, Armv7, X86_64).',
        'rind/src/high/digest.rs::Context::finish',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Context.finish_reset',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '2e171aa16816ede01d79e5c4326893e4cd272543a2df2588da5bf81aeac05481',
        'Models Context::finish_reset acquiring Entry::new_secret, calling State::finish, and resetting state to Fresh (Aarch64, X86_64).',
        'rind/src/high/digest.rs::Context::finish_reset',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Context.new',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '57573391deedd100d231e1aaace061b0e7edbf0af8e24a6e5a261bd60cd81d8d',
        'Models Context::new constructing a Fresh Context for the given algorithm.',
        'rind/src/high/digest.rs::Context::new',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Context.update',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '0fdba0a6596c39e4d6ab1a9f37f0015413e6c2202f1e062a9243c0387993f637',
        'Models Context::update forwarding data to State::update.',
        'rind/src/high/digest.rs::Context::update',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Hashing.finish',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '4233d113d44eddfd656ba00442b701cdd369516f975cc8ff9186906ed41a7737',
        "Models Hashing::finish forwarding to the active algorithm's finish method.",
        'rind/src/high/digest.rs::Hashing::finish',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Hashing.start',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'bcb04fd6ee1d3b8bbc51c1b5d251cfcfd9eac5d459ac9414f424988601768158',
        'Models Hashing::<C>::start creating a new concrete context via Variant::NEW, updating it with data, and wrapping it in Active with ops := ().',
        'rind/src/high/digest.rs::Hashing::start',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.Hashing.update',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'd0c24f47553d43148ddd1904d0d99b8e3ca89d7cd400db0ea0b383cd7ba487e2',
        "Models Hashing::update forwarding to the active algorithm's update method.",
        'rind/src/high/digest.rs::Hashing::update',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.State.finish',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '752dbcb15ebf4348ada96b4fdb1291adc9337a417a55eb15fb21626d09520ea0',
        'Models State::finish dispatching across concrete digest states to produce a Digest.',
        'rind/src/high/digest.rs::State::finish',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.State.update',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'af5e0fe968edf4409f2f08dac2dc1658b76ec2200145a4f49079357c6a375ec5',
        'Models State::update dispatching across concrete digest states to absorb input bytes.',
        'rind/src/high/digest.rs::State::update',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.digest',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '624bf4105fde238eddd3afea6f10194094ef529caa4991a7ca3c149284fe8a9d',
        'Models high::digest::digest acquiring Entry::new_secret and invoking Algorithm::hash (Aarch64, Armv7, X86_64).',
        'rind/src/high/digest.rs::digest',
    ),
    Review(
        'Rind.X86_64.DigestDispatch',
        'rind.x86_64.high.digest.one_shot',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '77009068d39e5bba873ee8ba67d895fbd47fc77bc518d2ee41af309f9a71e205',
        'Models one_shot::<C> calling Variant::NEW, update, and finish.',
        'rind/src/high/digest.rs::one_shot',
    ),
    Review(
        'Rind.X86_64.FunsExternal',
        'rind.x86_64.low.generic.hide.hide',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        'd9d7b640fae993af19e45f91971d1ebffc34b65bb9e87a18c10839a4c7372806',
        'Forwards target low::generic::hide::hide to shared Rind.Hide.rind.hide.',
        'rind/src/low/generic/hide.rs::hide',
    ),
    Review(
        'Rind.X86_64.TypesExternal',
        'rind.x86_64.high.digest.Ops',
        'core-or-shim',
        '@kixelated',
        '2026-12-29',
        '3669289dea3e5f61916615833af849013fdeb1b0f3c376d017f8f10c01aa1ca9',
        'Models high::digest::Ops<C> as Unit since DigestDispatch dispatches concrete Variant operations directly.',
        'rind/src/high/digest.rs::Ops',
    ),
)

# Only this account's recorded GitHub approval of the bot's PR counts as a signature.
REVIEWERS = frozenset({"@kixelated"})

# The theorems behind the ✓ entries that predate the signatures, which keep
# their marks until the maintainer signs what they rest on. Only remove from
# this list: every other ✓ needs its signatures first. It empties with
# quest/m1/foundations/maintainer-review-current-checkmarks.md.
AWAITING_HUMAN_REVIEW = frozenset()

# Lean vendored from upstream, by module, with the digest of the file reviewed
# against upstream's. Each file's header names its source, commit and changes.
# These need no signature, and any edit needs a new digest here.
VENDORED_UPSTREAM = {
    "Rind.SymCrypt.Clmul": "8080f9231f21479380de0f4e1250bd32e38d9f8eac3187e9e6eb5b9c2349d7c6",
    "Rind.SymCrypt.Defs": "3911fb20682663e0340ec35519c74939e8c40d4e9ec5ba9c9815eb7db9e9f0e9",
    "Rind.SymCrypt.MlKem": "4c648e93ad3cef40ad97dd617a2a9cdade6ccae545ae9df6370eb7c7d786e716",
    "Rind.SymCrypt.MlKemNtt": "e437b3659116718a6f2f41104e94db454f9cb6794c26f4696d176bc8c379e3d3",
    "Rind.SymCrypt.MlKemPolynomials": "025651461343039a6650053a26909cf27ed22f0b0b3a799984a6d0994abf516c",
    "Rind.SymCrypt.NatBit": "630c013fe76f9a935afe54526f74477fc93b0ef1f7acf7bca139344be403f362",
    "Rind.SymCrypt.Round": "cced1458225ed87cfb5d18c8f5a3e7d988a1dfbe0b41da018e54405622029c41",
    "Rind.SymCrypt.Sha3": "ca702fd40a370357133b4df35f0df1fa15dd207e61127052e7ffe6f9dc2a8e01",
    "Rind.SymCrypt.Xof": "1441c3d9e1e192530512d793976c3406f1b0950cecec641c0067c947fb36cee2",
}

# Packages whose definitions count as audited only at the commit the maintainer
# approved (2026-12-24, https://github.com/kixel-ai/rind/pull/2682#issuecomment-8035697876).
# Moving Lake's pin needs a new approval.
PINNED_UPSTREAM = {"Kraken": "2d43729d743c5c28a1f66ccb71de275c95ddcc2e"}

# What no signature can stand in for: these need a proof against an audited
# source (maintainer, 2026-12-21). Module prefixes, with why. `unsignable` makes
# the one exception, below.
UNSIGNABLE = (
    ("Rind.Der", "DER specs must be proven equal to an audited one"),
    ("Foundations.Isa", "ISA models must be refined against an audited one"),
    ("RindIsa", "ISA models must be refined against an audited one"),
    ("ArmPilot", "ISA models must be refined against an audited one"),
    ("AvxIfma", "vendored LLM-generated code"),
    ("Cosim", "vendored LLM-generated code"),
    ("VerifiedGarbage", "vendored LLM-generated code"),
    ("VgOwned", "vendored LLM-generated code"),
)


# The one part of `Rind.Der` a signature can cover, as a `core-or-shim`, since
# it states no DER rule (maintainer, 2026-12-23): in this module, two shims, and
# the `opaque` stand-ins for the encoders, encoded lengths and `Debug` impls that
# no decoding calls. A stand-in claims nothing only while it names no more than
# DER_STAND_IN_USES, the data its type takes and returns and the default value
# Lean gives it, besides Aeneas's translation. So a type that states a rule, a
# body, an axiom, or a declaration by any other name stays refused.
DER_EXTERNAL = "Rind.Der.FunsExternal"
DER_SHIMS = ("rind.der.low.ct.into_public", "rind.der.low.ct.is_zero")
DER_STAND_IN = re.compile(
    r"rind\.der\.(core\.option\.Option|high\.asn1\.(pkix\.)?\w+)\.Insts\."
    r"(CoreFmtDebug\.fmt|RindHighAsn1Type\.(encoded_len|encode_with_tag))")
DER_STAND_IN_USES = frozenset({
    *(f"Aeneas.Std.{name}" for name in (
        "Result", "Result_Inhabited", "Slice", "U8", "Usize", "core.fmt.Debug", "core.fmt.Error", "core.fmt.Formatter",
        "core.result.Result")),
    "Bool", "Option", "Prod", "Unit", "Inhabited.default", "Pi.instInhabited",
})


def unsignable(module: str, name: str, kind: str | None = None, uses=()) -> str | None:
    """Why no signature can cover the declaration `name` of `module`, or None.
    The kernel replay also gives its `kind` and what it `uses` beyond Aeneas's
    translation. Without those, only its names are judged."""
    if module == DER_EXTERNAL:
        if name in DER_SHIMS and kind in (None, "definition"):
            return None
        if DER_STAND_IN.fullmatch(name) and (kind is None or kind == "opaque" and DER_STAND_IN_USES.issuperset(uses)):
            return None
    return next((why for prefix, why in UNSIGNABLE if module == prefix or module.startswith(prefix + ".")), None)


def translated(module: tuple) -> bool:
    """Whether Aeneas wrote `module` from rind's Rust. It is the code a theorem
    is about, not something it trusts, so it needs no signature. `admin/ledger`
    checks that no such file is hand-written."""
    return module[0] == "Rind" and module[-1] in ("Funs", "Types")


def check_reviews(reviews=None):
    """Refuse a malformed or forbidden signature."""
    reviews = HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews
    seen = set()
    for r in reviews:
        def fail(why):
            raise ValueError(f"admin/lean_foundations.py: the review of {r.key} {why}")

        if r.category not in CATEGORIES:
            fail(f"has unknown category {r.category!r}")
        if why := unsignable(r.module, r.declaration):
            fail(f"is not allowed: {why}")
        if r.module == DER_EXTERNAL and r.category != "core-or-shim":
            fail("must be a core-or-shim, all that Rind.Der's exception allows")
        # Else a call's signature could clear an axiom no audited proof backs.
        if (scope := CATEGORIES[r.category].scope) and not scope(r.key):
            fail(f"cannot be a {r.category}, which is {CATEGORIES[r.category].what}")
        if translated(tuple(r.module.split("."))) or r.module in VENDORED_UPSTREAM:
            fail("is of a translation or vendored file, which needs none")
        if r.reviewer not in REVIEWERS:
            fail(f"is by {r.reviewer!r}, not {' or '.join(sorted(REVIEWERS))}")
        try:
            if datetime.date.fromisoformat(r.date).isoformat() != r.date:
                raise ValueError
        except ValueError:
            fail(f"has no YYYY-MM-DD date but {r.date!r}")
        if not re.fullmatch(r"[0-9a-f]{64}", r.sha256):
            fail("has no SHA-256 digest")
        if not r.justification.strip():
            fail("gives no justification")
        if CATEGORIES[r.category].upstream and not r.upstream.strip():
            fail(f"names no upstream source, which a {r.category} needs")
        if r.category == "quoted-upstream-axiom" and not re.search(r"https://github\.com/[\w.-]+/[\w.-]+/blob/[0-9a-f]{40}/\S", r.upstream):
            fail("does not link the upstream theorem at a full commit")
        at = tuple(r.module.split(".")), tuple(r.declaration.split("."))
        if model := computing_hand_model(*at):
            fail(f"cannot stand in for {model}, a hand model that computes on data")
        if bool(listing("API policy", *at)) != (r.category == "api-policy"):
            fail("is an api-policy exactly where TRUSTED_API_POLICIES gives its sources")
        if (r.key, r.sha256) in seen:
            fail("is listed twice")
        seen.add((r.key, r.sha256))


def any_target(key):
    """A `module:declaration` key with its target, if any, left open."""
    return re.sub(rf"\b(Rind|rind)\.(?:{_TARGET})(?=\.)", r"\1.*", key)


def concerns(review, key, record):
    """Whether a review is of the declaration `key` or of another target's copy.
    An axiom speaks for one target's assembly, so no copy shares its review."""
    return review.key == key if record["axiom"] else any_target(review.key) == any_target(key)


def signature(key, record, reviews=None):
    """The review that covers a foundation's `record`, or None and why not. A
    changed declaration, or a change to anything under it, has another digest."""
    if "refused" in record:
        return None, f"rests on {record['refused']}"
    why = "has no review"
    for r in HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews:
        category = CATEGORIES[r.category]
        if not concerns(r, key, record):
            continue
        if r.sha256 != record["sha256"]:
            why = f"changed since its review of {r.date}"
        elif category.axiom != record["axiom"]:
            return None, f"is {'an axiom' if record['axiom'] else 'no axiom'}, so it cannot be a {r.category}"
        elif record["lines"] > category.lines:
            return None, f"rests on {record['lines']} lines, more than the {category.lines} a {r.category} may"
        else:
            return r, None
    return None, why


def exempt(record) -> bool:
    """Whether a foundation record needs no maintainer signature: an
    Aeneas-matched opaque stand-in (`Graph.stand_in`) or a kernel-verified
    simple alias / same-Rust-path translation bridge (`Graph.alias`)."""
    return "stand_in" in record or "alias" in record


def unsigned(foundations, reviews=None):
    """Why no review covers each of a theorem's `foundations` that needs one and
    has none. A stand-in that `Graph.stand_in` finds or a simple alias that
    `Graph.alias` verifies says nothing of its own."""
    return {key: why for key, record in sorted(foundations.items())
            if not exempt(record) and (why := signature(key, record, reviews)[1])}


def full_theorems(entries):
    """The theorems of every Rind entry that claims a ✓."""
    return {t for e in entries if e["library"] == "rind" and e.get("status", "full") == "full" for t in e["theorems"]}


def check_used(foundations, reviews=None):
    """Refuse a review of what the last kernel replay did not find, or found to
    have another digest, as it does once anything under that changes. It records
    in `foundations` all that a ✓ rests on, and all that a signature covers,
    since one may precede its ✓."""
    for r in HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews:
        why = [signature(key, record, [r])[1] for key, record in foundations.items() if any_target(key) == any_target(r.key)]
        if all(why):
            raise ValueError(f"admin/lean_foundations.py: {r.key}, reviewed {r.date}, " + (why[0] if why else "is in no committed kernel replay, so run `just prove lean --changed`"))


def check_awaiting(entries, awaiting=None):
    """Refuse a theorem spared a signature that no ✓ needs, which would spare
    whatever later takes its name."""
    awaiting = AWAITING_HUMAN_REVIEW if awaiting is None else awaiting
    if stale := sorted(awaiting - full_theorems(entries)):
        raise ValueError(f"admin/lean_foundations.py's AWAITING_HUMAN_REVIEW names theorems behind no ✓, so remove them: {', '.join(stale)}")


def check_vendored(root: Path):
    """Refuse a vendored upstream file whose content is not the one reviewed."""
    for module, digest in VENDORED_UPSTREAM.items():
        path = root / "proofs" / f"{module.replace('.', '/')}.lean"
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{path} is not the vendored file admin/lean_foundations.py reviewed against upstream")


@functools.cache
def pinned_upstream(root: Path = ROOT):
    """PINNED_UPSTREAM's packages, refusing one that Lake fetches at another commit."""
    fetched = {p["name"]: p.get("rev") for p in json.loads((root / "proofs/lake-manifest.json").read_text())["packages"]}
    for name, approved in PINNED_UPSTREAM.items():
        if fetched.get(name) != approved:
            raise ValueError(f"proofs/lake-manifest.json pins {name} at {fetched.get(name)}, but the maintainer "
                             f"approved only {approved} (admin/lean_foundations.py's PINNED_UPSTREAM)")
    return frozenset(PINNED_UPSTREAM)


# The directories under proofs/Rind/ that hold one target's proofs each.
TARGETS = ("X86_64", "Aarch64", "Armv7", "Portable", "Mcu")
_TARGET = "|".join((*TARGETS, *map(str.lower, TARGETS)))


def untargeted(name) -> str:
    """A declaration's name without its target's namespace, `rind.<arch>`, since
    every target's copy of a definition is reviewed once."""
    parts = [str(p) for p in name]
    if parts[0] == "rind" and len(parts) > 2 and parts[1] in ("x86_64", "aarch64", "armv7", "portable", "mcu"):
        parts = parts[2:]
    return ".".join(parts)


def copies() -> tuple[tuple[str, str], ...]:
    """Each module that proofs/copies.toml makes from another, after that one."""
    return lean_copies.manifest().copies()


@functools.cache
def committed() -> frozenset[str]:
    """The proof files this checkout holds as sources, apart from what
    admin/prove generates, which Git ignores."""
    return frozenset(subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "proofs"], cwd=ROOT, text=True).splitlines())


def reviewed_modules():
    """The modules admin/lean-reviewed lists."""
    modules = set()
    for line in (ROOT / "admin/lean-reviewed").read_text().splitlines():
        if fields := line.partition("#")[0].split():
            modules.update(tuple(fields[0].split(".")) + (leaf,) for leaf in fields[1:])
    return modules


def lean_path(module: str) -> str:
    """The repo-relative file of a module of rind's."""
    return lean_copies.manifest().path(module)


def lineages(module: str, tracked) -> list[tuple[str, ...]]:
    """The modules admin/lean-copies makes `module` through, from each `tracked`
    one it starts at. A tracked module is no copy, and one that Aeneas writes from
    Rust starts at none."""
    if lean_path(module) in tracked:
        return [(module,)]
    return [(*chain, module) for source, copy in copies() if copy == module for chain in lineages(source, tracked)]


# The listed definitions a copy leaves out with the section that holds them, by
# the copy, and why each is no loss. Every other one must be there, under its own
# name but for the target's, or the full replay fails.
OMITTED_FROM_COPIES: dict[str, dict[str, str]] = {}


def copied(name: str, chain, renames=None) -> str:
    """What the last module of a chain `lineages` gives calls the declaration
    that the first calls `name`, by the manifest's renames unless given others."""
    renames = lean_copies.manifest().declarations if renames is None else renames
    for source, copy in zip(chain, chain[1:]):
        old, new = source.split(".")[1], copy.split(".")[1]
        name = name.replace(old, new).replace(old.lower(), new.lower())
        for modules, pattern, to in renames:
            if modules.fullmatch(copy):
                name = pattern.sub(to, name)
    return name


def spec_keys(specs=None) -> list[str]:
    """Each entry of `SPECS_AWAITING_GROUNDING`, as `module:name`, or as
    `module` where it lists every definition."""
    specs = SPECS_AWAITING_GROUNDING if specs is None else specs
    return [module if name is None else f"{module}:{name}" for module, (_, names) in specs.items() for name in (names or [None])]


def inventory() -> list[tuple[str, str]]:
    """The kind and key of each definition the three lists name."""
    return [
        *(("spec awaiting grounding", key) for key in spec_keys()),
        *(("computing hand model", key) for key in COMPUTING_HAND_MODELS),
        *(("API policy", key) for key in TRUSTED_API_POLICIES),
    ]


@functools.cache
def listed_in(module: str) -> tuple[tuple[str, str, str], ...]:
    """What the lists name in `module`, as itself or as a copy: each entry's
    kind and key, and its declaration's name here, none for them all. No rename in
    proofs/copies.toml applies: it could point an entry at another declaration,
    and anyone may edit that file."""
    entries = [(kind, key, *key.partition(":")[::2]) for kind, key in inventory()]
    # Every listed module is a committed one (`check_inventory`).
    chains = [(module,)] if any(source == module for *_, source, _ in entries) else lineages(module, committed())
    return tuple((kind, key, copied(name, chain, renames=())) for chain in chains for kind, key, source, name in entries if source == chain[0])


def within(name: str, listed: str) -> bool:
    """Whether `name` is the `listed` declaration or lies in its namespace."""
    return not listed or name == listed or name.startswith(listed + ".")


def shown(name: tuple) -> str:
    """A declaration's dotted name. A private one's is `_private.<module>.<n>.<name>`."""
    parts = [str(p) for p in name]
    return ".".join(parts[next(i for i, p in enumerate(parts) if p.isdigit()) + 1:] if parts[0] == "_private" else parts)


def listing(kind: str, module: tuple, name: tuple) -> str | None:
    """The key of the entry of that kind which covers the definition `name`
    declared in `module`, or None."""
    entries = [(key, listed) for of, key, listed in listed_in(".".join(map(str, module))) if of == kind]
    return next((key for key, listed in entries if within(shown(name), listed)), None) if entries else None


def ungrounded_spec(module: tuple, name: tuple) -> str | None:
    """The entry of `SPECS_AWAITING_GROUNDING`, as `module` or `module:name`,
    that a definition `name` declared in `module` states, or None."""
    return listing("spec awaiting grounding", module, name)


def computing_hand_model(module: tuple, name: tuple) -> str | None:
    """The entry of `COMPUTING_HAND_MODELS` that a definition `name` declared
    in `module` is, or None."""
    return listing("computing hand model", module, name)


def check_inventory(reviewed):
    """Refuse a malformed entry of the three lists, or a misplaced one.
    `reviewed` is the modules admin/lean-reviewed lists. No generated copy need
    exist."""
    def fail(key, why):
        raise ValueError(f"admin/lean_foundations.py: {key} {why}")

    for key, policy in TRUSTED_API_POLICIES.items():
        texts = [policy.what, policy.rationale, *(text for clause in policy.clauses for text in clause)]
        if not policy.clauses or not all(text.strip() for text in texts):
            fail(key, "lacks its text, its rationale, or a clause's limit, source or version")
    for key, what in COMPUTING_HAND_MODELS.items():
        if not what.strip():
            fail(key, "does not say what it computes")
    entries = [(kind, key, *key.partition(":")[::2]) for kind, key in inventory()]
    for kind, key, module, name in entries:
        if not name and kind != "spec awaiting grounding":
            fail(key, f"names no declaration, as each {kind} must")
        # Every definition of an unreviewed module blocks a ✓ already. A spec
        # the targets share may be listed before its module is reviewed.
        per_target = module.split(".")[1] in TARGETS
        if (per_target or kind != "spec awaiting grounding") and tuple(module.split(".")) not in reviewed:
            fail(key, "is in a module that admin/lean-reviewed does not list")
    for (kind, key, module, name), (other, taken, held, inner) in itertools.combinations(entries, 2):
        if module == held and (within(name, inner) or within(inner, name)):
            fail(taken, f"is listed as {other} and, by {key}, as {kind}")
    for copy, omitted in OMITTED_FROM_COPIES.items():
        sources = {chain[0] for chain in lineages(copy, committed())}
        for key, why in omitted.items():
            if not why.strip() or key.partition(":")[0] not in sources or all(key != listed for _, listed in inventory()):
                fail(key, f"cannot be left out of {copy}, unless it is listed, {copy} copies its module, and the entry says why")


def check_declared(declared):
    """Refuse an entry of the three lists that a full replay contradicts, given
    each (module, name) it `declared`. Each must name a definition of every
    replayed copy of its module, except where `OMITTED_FROM_COPIES` says
    otherwise, since a copy that renamed it would pass as reviewed."""
    replayed = {}
    for module, name in declared:
        replayed.setdefault(".".join(map(str, module)), set()).add(shown(name))
    found, wrong = set(), []
    for module, names in sorted(replayed.items()):
        for _, key, listed in listed_in(module):
            here = any(within(name, listed) for name in names)
            if here:
                found.add(key)
            if here == (key in OMITTED_FROM_COPIES.get(module, {})):
                wrong.append(f"{module} {'declares' if here else 'does not declare'} {listed}, for {key}")
    wrong += [f"no module declares {key}" for _, key in inventory() if key not in found]
    if wrong:
        raise ValueError(f"admin/lean_foundations.py does not match the kernel replay: {'; '.join(wrong)}")


def of_environment(name) -> bool:
    """Whether `name` is one of `ENVIRONMENT`, in a target's own translation or
    in a family's, `rind.<arch>.<family>`, which translates the same Rust again."""
    name = untargeted(name)
    return name in ENVIRONMENT or name.partition(".")[2] in ENVIRONMENT


def unaudited_reason(relpath: str) -> str | None:
    """Return why a repo-relative Lean path is an unaudited foundation, or None."""
    norm = relpath.replace("\\", "/")
    if norm == X86_OBSERVER:
        return f"unaudited x86_64 leakage observer ({norm})"
    for prefix, label in UNAUDITED_TREES:
        if norm.startswith(prefix):
            return f"{label} ({norm})"
    prefix, _, rest = norm.partition("proofs/Rind/")[2].partition("/")
    alike = {f"proofs/Rind/{target}/{rest}" for target in TARGETS} if prefix in TARGETS else set()
    if not NON_TRIVIAL_HAND_MODELS.isdisjoint(alike | {norm}):
        return f"non-trivial LLM-written Rust or SIMD hand-model ({norm})"
    return None


class SecondSource(NamedTuple):
    """A second source Rind's models are matched against, and its matches."""

    name: str
    url: str
    rev: str
    importer: str
    imported: str
    limits: str
    # (theorem, instruction forms of the x86_64 inventory, "copied" or "adapted")
    matches: tuple


# Matches between Rind's models and a second source. A match is evidence for
# the ledger, not a badge: `?²` needs what CONTRIBUTING.md's "`?²`: a second
# source" lists, and no row has it. `admin/ledger check` refuses a match whose
# theorem is gone or whose forms the x86_64 inventory lacks.
SECOND_SOURCES = (
    SecondSource(
        name="Rattle",
        url="https://github.com/anthropics/rattle",
        rev="3237c1496bb7566637d2bacf51c67d8c984d4e56",
        importer="admin/import-proof-quotes rattle",
        imported="proofs/Rind/X86_64/Rattle.lean",
        limits=(
            "Rattle's two instruction arms sit in its machine monad, so the module restates "
            "the function each applies per lane: Rind's adaptation, which `admin/proof-quotes` "
            "checks applies the exact function Rattle's quoted arms do. Left out are masking "
            "and broadcast, the legacy SSE `aesenc` and `aesenclast`, how memory is read, the "
            "cleared bits above the operand, encoding, faults and timing."
        ),
        matches=(
            ("rind.x86_64.rattle.vpmadd52_xmm", (), "adapted"),
            (
                "rind.x86_64.rattle.vpmadd52_ymm",
                (
                    "vg vop.vpmadd52luq.l256",
                    "vg vop.vpmadd52huq.l256",
                    "vg vop.vpmadd52luq.l256.vex",
                    "vg vop.vpmadd52huq.l256.vex",
                ),
                "adapted",
            ),
            (
                "rind.x86_64.rattle.vpmadd52_ymm_load",
                ("vg vpmadd52Load.luq", "vg vpmadd52Load.huq"),
                "adapted",
            ),
            ("rind.x86_64.rattle.vpmadd52_vy", ("vg eop.vpmadd52luq", "vg eop.vpmadd52huq"), "adapted"),
            ("rind.x86_64.rattle.vpmadd52_vy_load", ("vg evMadd52Load.luq", "vg evMadd52Load.huq"), "adapted"),
            ("rind.x86_64.rattle.vpmadd52_zmm", ("vg zop.vpmadd52luq", "vg zop.vpmadd52huq"), "adapted"),
            ("rind.x86_64.rattle.vpmadd52_vz", ("vg e5op.vpmadd52luq", "vg e5op.vpmadd52huq"), "adapted"),
            ("rind.x86_64.rattle.vaes_xmm", (), "adapted"),
            ("rind.x86_64.rattle.vaes_xmm_load", (), "adapted"),
            (
                "rind.x86_64.rattle.vaes_ymm",
                ("vg vop.vaesenc.l256", "vg vop.vaesenclast.l256"),
                "adapted",
            ),
            ("rind.x86_64.rattle.vaes_ymm_load", (), "adapted"),
            ("rind.x86_64.rattle.vaes_zmm", ("vg zop.vaesenc", "vg zop.vaesenclast"), "adapted"),
            (
                "rind.x86_64.rattle.vaes_zmm_high_key",
                ("vg zop.vaesencH", "vg zop.vaesenclastH"),
                "adapted",
            ),
        ),
    ),
)
