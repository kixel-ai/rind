"""Shared classification of unaudited Lean proof foundations.

Both `admin/lean_dependencies.py` (which enforces ✓ vs ? marks) and `admin/ledger`
(which validates and publishes the TCB & Axiom Ledger) import this module so
the list of unaudited proof trees, non-trivial LLM-written Rust hand-models and
Rind-authored specs awaiting external grounding lives in one place.
"""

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
# loop does. A quote-checked wrapper that never touches the data does not block:
# one that only picks a function, passes arguments, maps errors, or retries with
# fresh randomness, as the curve key redraws do (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276).
# /rigor#foundations documents those.
# Lists each committed source, whose generated copy for another target counts too.
NON_TRIVIAL_HAND_MODELS = frozenset(
    {
        "proofs/Rind/Aarch64/AesGcmModel.lean",
        "proofs/Rind/Aarch64/Neon.lean",
        "proofs/Rind/ChaChaSealerModel.lean",
        "proofs/Rind/Portable/Compare.lean",
        "proofs/Rind/ReuseCache.lean",
        "proofs/Rind/X86_64/AesGcmModel.lean",
        "proofs/Rind/X86_64/AesNohwCbcModel.lean",
        "proofs/Rind/X86_64/AesNohwModel.lean",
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
            "rind.spec.hpke.deriveX448",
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
    # hashes rind's PSS takes. HACL* signs with d, so the CRT private operation
    # stays (https://github.com/kixel-ai/rind/issues/2444), and it specifies
    # neither RSASSA-PKCS1-v1_5 nor RSAES-OAEP, which no quest grounds yet.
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
        "RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP, including the CRT private operation",
        (
            "rind.spec.rsa.rsasp1Crt",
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
    "Rind.Curve448": (
        "RFC 7748's X448 and RFC 8032's Ed448",
        ("rind.spec.ed448Sign", "rind.spec.ed448Verifies", "rind.spec.rfcx448"),
    ),
    "Rind.Exec.Curve448": ("RFC 7748's X448 and RFC 8032's Ed448", None),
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


# The directories under proofs/Rind/ that hold one target's proofs each.
TARGETS = ("X86_64", "Aarch64", "Armv7", "Portable", "Mcu")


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
