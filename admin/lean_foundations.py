"""Shared classification of Lean proof foundations.

Both `admin/lean_dependencies.py` (which enforces ✓ vs ? marks) and `admin/ledger`
(which validates and publishes the TCB & Axiom Ledger) import this module so
the list of unaudited proof trees, non-trivial LLM-written Rust hand-models,
Rind-authored specs awaiting external grounding, and what the maintainer has
signed lives in one place, which `.github/CODEOWNERS` protects.
"""

import datetime
import hashlib
from pathlib import Path
import re
from typing import NamedTuple

# Proof trees that do not count as audited foundations on their own:
# - verified-garbage: LLM-generated ISA models, specs, and proofs; only rests on
#   foundations once refined against an audited ISA (such as Arm ASL via Sail or
#   s2n-bignum's x86.ml) and proven equivalent to Rind/audited specs.
# - curve25519-dalek: Beneficial AI Foundation's Lean proofs, held at ? until
#   externally audited.
# - elliptic-curve: the curve definitions those proofs' statements name.
UNAUDITED_TREES = (
    ("proofs/verified-garbage/", "vendored verified-garbage code"),
    ("proofs/curve25519-dalek/", "Beneficial AI Foundation's unaudited curve25519-dalek proofs"),
    ("proofs/elliptic-curve/", "the elliptic curves Beneficial AI Foundation's specs are stated over, unaudited"),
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
NON_TRIVIAL_HAND_MODELS = frozenset(
    {
        "proofs/Rind/Portable/Compare.lean",
        "proofs/Rind/ReuseCache.lean",
        "proofs/Rind/X86_64/AesGcmModel.lean",
        "proofs/Rind/X86_64/HkdfExpand.lean",
        "proofs/Rind/X86_64/KemModel.lean",
        "proofs/Rind/X86_64/Simd.lean",
        "proofs/Rind/X86_64/VaesInitBinding.lean",
        "proofs/Rind/X86_64/VgAesGcmModel.lean",
        "proofs/Rind/X86_64/XWingModel.lean",
    }
)


# Rind-authored specs awaiting external grounding. A Rind-authored spec is a
# foundation only when it is audited upstream or proven equal to one, as
# `Rind.Sha3` and `Rind.MlKem` are to SymCrypt's Lean specs, `Rind.Vale` and
# `Rind.S2n*` transliterate Vale's and s2n-bignum's, and `Rind.Spec`'s X25519
# is to `Rind.HolX25519`'s transliteration of HOL Light's; one tested only against
# vectors leaves a row ? at best (maintainer, 2026-12-20,
# https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314). Each entry
# maps a module of `admin/lean-reviewed` to the standard it transcribes and the
# definitions, by name or namespace, that state it, or None for all of its
# definitions. The module's other declarations, such as lemmas and helpers that
# grounded specs share, stay reviewed. Each is grounded by, or waits there on, a quest under
# quest/m2/tcb/spec-grounding/, or on a GitHub issue while no audited spec covers it
# (rind#2446 for the AES modes).
SPECS_AWAITING_GROUNDING = {
    "Rind.Exec.ChaCha": (
        "RFC 8439's ChaCha20, Poly1305 and AEAD, RFC 9001's ChaCha20 header "
        "protection, and draft-irtf-cfrg-xchacha",
        (
            "rind.spec.chacha20.hchacha20",
            "rind.spec.chacha20.headerProtectionMask",
            "rind.spec.chacha20poly1305.xKeyNonce",
            "rind.spec.chacha20poly1305.xseal",
            "rind.spec.chacha20poly1305.xopen",
        ),
    ),
    "Rind.Nist": (
        "FIPS 186-5's ECDSA on P-384 and P-521 (P-256 is grounded by HACL*'s audited P-256 specification)",
        (
            "rind.spec.ecdsaP384Sign",
            "rind.spec.ecdsaP384Verifies",
            "rind.spec.ecdsaP521Sign",
            "rind.spec.ecdsaP521Verifies",
        ),
    ),
    "Rind.Exec.HashSpec": ("RFC 8018's PBKDF2", ("rind.spec.pbkdf2",)),
    "Rind.Exec.HpkeSpec": (
        "RFC 9180's HPKE suite-ID encodings and ExtractAndExpand, its DHKEM scalar derivation, "
        "and draft-ietf-hpke-pq's labeled SHAKE256 seed derivation",
        (
            "rind.spec.hpke.deriveSeedInput",
            "rind.spec.hpke.extractAndExpand",
            "rind.spec.hpke.deriveX25519",
            "rind.spec.hpke.scalarValue",
            "rind.spec.hpke.candidate",
            "rind.spec.hpke.deriveNist",
            "rind.spec.hpke.kemSuiteId",
            "rind.spec.hpke.hpkeSuiteId",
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
    "Rind.Exec.SlhDsa": ("FIPS 205's SLH-DSA", ("rind.spec.slhdsa",)),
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
    "Rind.Der.EcdsaSig": ("X.690's DER of ECDSA signatures", None),
    "Rind.Der.Keys": ("X.690's DER of RFC 5280, 5915, 5958, 8017 and 9881 key containers", None),
    "Rind.Der.Oid": ("X.690's DER of object identifiers", None),
    "Rind.Argon2.Spec": ("RFC 9106's Argon2id indexing", None),
    # `Rind.Argon2.HaclBlakeSpec` grounds the one-shot hash, not the streaming
    # invariant stated over it.
    "Rind.Argon2.BlakeSpec": ("RFC 7693's BLAKE2b streaming invariant", ("Rind.Argon2.Hashes",)),
    "Rind.Argon2.HashSpec": ("RFC 9106's H0 and variable-length hash H'", None),
    "Rind.Argon2.BlockSpec": ("RFC 9106's compression function G", None),
    # BLAKE2b's round, `mix` and `schedule` are grounded through
    # `Rind.Argon2.HaclBlakeSpec`; only the BlaMka permutation awaits.
    "Rind.Argon2.MixingSpec": (
        "RFC 9106's BlaMka permutation P",
        ("Rind.Argon2.blaMka", "Rind.Argon2.modifiedAdd", "Rind.Argon2.permute"),
    ),
    "Rind.Argon2.TraversalSpec": ("RFC 9106's memory traversal and tag", None),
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
    "low.x86_64.cpu.HaveAvx512ForMlKem.check",
    "low.x86_64.cpu.HaveAvx512ForRsa.check",
    "low.x86_64.cpu.HaveAvx512Vl.check",
    "low.x86_64.cpu.HaveAvxMovbeForAesGcm.check",
    "low.x86_64.cpu.HaveBmi2Adx.check",
    "low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open",
    "low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal",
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
    "mid.p256.PrivateKey.draw",
    "mid.p384.PrivateKey.draw",
    "mid.p521.PrivateKey.draw",
})

# Predicates of rind's own that only restrict a theorem's inputs, by name past
# the target's namespace, and the caller limit each documents. A caller must
# meet it, so no pinned theorem has to prove it. Never list a claim about code:
# that needs a proof, and admin/lean_dependencies.py refuses it here anyway.
INPUT_PRECONDITIONS: dict[str, str] = {}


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
    # The `module:declaration` keys an axiom's review may name.
    scope: str | None
    what: str


# Each limit fits the largest closure of its kind, as measured on 2026-12-23,
# and no more (maintainer, 2026-12-22): 171 lines for aarch64's AES-256-GCM
# axiom, 125 for an ABI rule over the generic call descriptor, 216 for HACL*'s
# AES, 95 for CBC, 103 for an X25519 shim and 178 for SHA-3's streaming state.
# So rind's ML-DSA and SLH-DSA specs, at 353 and 461, need an audited source.
CATEGORIES = {
    "generated-hol-axiom": Category(
        True, 200, True, r"Rind\.(X86_64|Aarch64)\.Generated\.\w+:rind\.(x86_64|aarch64)\.\w+",
        "a HOL Light theorem admin/hol-axioms restates"),
    "minimal-abi-axiom": Category(
        True, 150, False, r"Rind\.(X86_64|Aarch64)\.Abi:rind\.(x86_64\.sysv_x86_64_call|aarch64\.aapcs64_call)\.\w+",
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
# their proofs, rest on. The digest covers the declaration, all it leads to, and
# for a generated HOL Light axiom the Rust it binds, so changing any of that
# voids the entry. Only a pull request @kixelated approves may add one
# (CONTRIBUTING.md#signed-foundations). Never add, edit or re-hash an entry on
# an agent's own judgment.
HUMAN_REVIEWED_FOUNDATIONS: tuple[Review, ...] = ()

# The only account whose reviews count, which .github/CODEOWNERS also names.
REVIEWERS = frozenset({"@kixelated"})

# The theorems behind the ✓ entries that predate the signatures, which keep
# their marks until the maintainer signs what they rest on. Only remove from
# this list: every other ✓ needs its signatures first. It empties with
# quest/m1/foundations/maintainer-review-current-checkmarks.md.
AWAITING_HUMAN_REVIEW = frozenset({
    "rind.aarch64.md5_context_spec",
    "rind.aarch64.md5_digest_api_spec",
    "rind.aarch64.sha3Family_fips202",
    "rind.aarch64.sha3_family_context",
    "rind.aarch64.sha3_family_digest",
    "rind.aarch64.sha3_family_finish_reset",
    "rind.aarch64.x25519_agree",
    "rind.aarch64.x25519_from_scalar",
    "rind.aarch64.x25519_generate",
    "rind.aarch64.x25519_public_key",
    "rind.aarch64.x25519_shared_secret",
    "rind.armv7.md5_context_spec",
    "rind.armv7.md5_digest_api_spec",
    "rind.mcu.md5_context_spec",
    "rind.mcu.md5_digest_api_spec",
    "rind.portable.md5_context_spec",
    "rind.portable.md5_digest_api_spec",
    "rind.portable.sha3Family_fips202",
    "rind.portable.sha3_family_context",
    "rind.portable.sha3_family_digest",
    "rind.portable.sha3_family_finish_reset",
    "rind.x86_64.md5_context_spec",
    "rind.x86_64.md5_digest_api_spec",
    "rind.x86_64.sha3Family_fips202",
    "rind.x86_64.sha3_family_context",
    "rind.x86_64.sha3_family_digest",
    "rind.x86_64.sha3_family_finish_reset",
})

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

# What no signature can stand in for: these need a proof against an audited
# source (maintainer, 2026-12-21). Module prefixes, with why.
UNSIGNABLE = (
    ("Rind.Der", "DER specs must be proven equal to an audited one"),
    ("Foundations.Isa", "ISA models must be refined against an audited one"),
    ("RindIsa", "ISA models must be refined against an audited one"),
    ("ArmPilot", "ISA models must be refined against an audited one"),
    ("AvxIfma", "vendored LLM-generated code"),
    ("Cosim", "vendored LLM-generated code"),
    ("VerifiedGarbage", "vendored LLM-generated code"),
    ("VgOwned", "vendored LLM-generated code"),
    ("Curve25519Dalek", "externally unaudited proofs"),
    ("ForHumans", "externally unaudited proofs"),
    ("Proofs", "externally unaudited proofs"),
    ("EllipticCurve", "externally unaudited specs"),
)


def unsignable(module) -> str | None:
    """Why no signature can cover anything in `module`, or None."""
    module = ".".join(map(str, module)) if not isinstance(module, str) else module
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
        if why := unsignable(r.module):
            fail(f"is not allowed: {why}")
        # Else a call's signature could clear an axiom no audited proof backs.
        if (scope := CATEGORIES[r.category].scope) and not re.fullmatch(scope, r.key):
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
        if (r.key, r.sha256) in seen:
            fail("is listed twice")
        seen.add((r.key, r.sha256))


def any_target(key):
    """A `module:declaration` key with its target, if any, left open."""
    return re.sub(rf"\b(Rind|rind)\.(?:{_TARGET})(?=\.)", r"\1.*", key)


def signature(key, record, reviews=None):
    """The review that covers a foundation's `record`, or None and why not. A
    changed declaration, or a change to anything under it, has another digest."""
    if "refused" in record:
        return None, f"rests on {record['refused']}"
    why = "has no review"
    for r in HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews:
        category = CATEGORIES[r.category]
        # An axiom speaks for one target's assembly, so no copy shares its review.
        if not (r.key == key if record["axiom"] else any_target(r.key) == any_target(key)):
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


def unsigned(foundations, reviews=None):
    """Why no review covers each of a theorem's `foundations` that none does."""
    return {key: why for key, record in sorted(foundations.items()) if (why := signature(key, record, reviews)[1])}


def full_theorems(entries):
    """The theorems of every Rind entry that claims a ✓."""
    return {t for e in entries if e["library"] == "rind" and e.get("status", "full") == "full" for t in e["theorems"]}


def check_used(foundations, reviews=None):
    """Refuse a review that covers none of the `foundations` a ✓ rests on, as
    one does once anything under what it signed changes."""
    for r in HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews:
        why = [signature(key, record, [r])[1] for key, record in foundations.items() if any_target(key) == any_target(r.key)]
        if all(why):
            raise ValueError(f"admin/lean_foundations.py: {r.key}, reviewed {r.date}, " + (why[0] if why else "is nothing a ✓ rests on"))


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


def of_environment(name) -> bool:
    """Whether `name` is one of `ENVIRONMENT`, in a target's own translation or
    in a family's, `rind.<arch>.<family>`, which translates the same Rust again."""
    name = untargeted(name)
    return name in ENVIRONMENT or name.partition(".")[2] in ENVIRONMENT


_SPEC_MODULES = {tuple(module.split(".")): module for module in SPECS_AWAITING_GROUNDING}


def ungrounded_spec(module: tuple, name: tuple) -> str | None:
    """The entry of `SPECS_AWAITING_GROUNDING`, as `module` or `module:name`,
    that a definition `name` declared in `module` states, or None."""
    owner = _SPEC_MODULES.get(module)
    if owner is None:
        return None
    _, prefixes = SPECS_AWAITING_GROUNDING[owner]
    if prefixes is None:
        return owner
    parts = [str(p) for p in name]
    # A private name is `_private.<module>.<n>.<name>`.
    if parts[0] == "_private":
        parts = parts[next(i for i, p in enumerate(parts) if p.isdigit()) + 1:]
    full = ".".join(parts)
    for prefix in prefixes:
        if full == prefix or full.startswith(prefix + "."):
            return f"{owner}:{prefix}"
    return None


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
            (
                "rind.x86_64.rattle.vaes_xmm",
                ("vg vop.vaesenc.l128", "vg vop.vaesenclast.l128"),
                "adapted",
            ),
            (
                "rind.x86_64.rattle.vaes_xmm_load",
                ("vg vop.vaesenc.l128", "vg vop.vaesenclast.l128"),
                "adapted",
            ),
            (
                "rind.x86_64.rattle.vaes_ymm",
                ("vg vop.vaesenc.l256", "vg vop.vaesenclast.l256"),
                "adapted",
            ),
            (
                "rind.x86_64.rattle.vaes_ymm_load",
                ("vg vop.vaesenc.l256", "vg vop.vaesenclast.l256"),
                "adapted",
            ),
            ("rind.x86_64.rattle.vaes_zmm", ("vg zop.vaesenc", "vg zop.vaesenclast"), "adapted"),
            (
                "rind.x86_64.rattle.vaes_zmm_high_key",
                ("vg zop.vaesencH", "vg zop.vaesenclastH"),
                "adapted",
            ),
        ),
    ),
)
