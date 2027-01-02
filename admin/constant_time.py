"""What checks each operation's constant time.

benchmarks/constant-time.toml holds each benchmark's status, which
`admin/bench-report` shows beside Rind's proof marks. `load` refuses one whose
cited harness, Lean theorem, or ALGORITHMS.md routine is missing.

COVERED holds what checks each primitive rind exports, benchmarked or not.
`coverage_errors`, which `admin/check-vg-traces` runs on every change to rind,
refuses an export or a module of rind/src/high or rind/src/aead that no entry
names, and one whose harness is gone. Mapping all the routines an operation
uses to that evidence remains a manual review.
"""

import fnmatch
import pathlib
import re
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
TABLE = "benchmarks/constant-time.toml"

# Each status, by the text its column shows and what that means. The statuses
# describe the assembly, since compiled Rust is tested whatever the assembly has.
STATUSES = {
    "proven": ("proven", "every assembly routine that takes a secret has a constant-time proof on audited, human-written models"),
    "unaudited": ("proven, unaudited", "every assembly routine that takes a secret has a constant-time proof, but some of those proofs rest on unaudited models"),
    "tested": ("tested", "tests or binary analysis check it, and some assembly that takes a secret has no constant-time proof"),
    "public": ("no secret", "the operation takes no secret"),
    "unchecked": ("unchecked", "no constant-time check covers this code on this operating system and CPU"),
}

RULE = (
    "Constant time means that no branch or memory address depends on a secret. A ✓ says nothing about it. "
    "A proven status covers the assembly. The compiled Rust around it is tested. "
    "Those tests run only on Linux, so macOS shows as unchecked."
)

FIELDS = {"operations", "status", "primitives", "arch", "cpu", "routines", "proofs"}


class Refused(ValueError):
    """An entry the evidence does not support."""


# Independent of the report table. Each name identifies live tests in the
# BINSEC suite, which run on every architecture the table names.
BINSEC = "rind/src/test/binsec.rs"
CHECKS = {
    "SHA-3": "digest",
    "SHA-2": "digest",
    "HMAC": "hmac",
    "HKDF": "hkdf",
    "X25519": "x25519",
    "ML-KEM-512, ML-KEM-768, ML-KEM-1024": "mlkem512 mlkem768 mlkem1024",
    "X-Wing": "xwing",
    "ML-DSA signing": "mldsa_44 mldsa_65 mldsa_87",
    "ChaCha20-Poly1305": "chacha20_poly1305",
    "XChaCha20-Poly1305": "xchacha20_poly1305",
    "ChaCha20": "chacha20",
    "AES-GCM": "aes_gcm aes_gcm_sealer",
    "AES block": "aes",
    "QUIC header protection": "quic_header_protection",
    "ECDH P-256, P-384, P-521": "ecdh_p256 ecdh_p384 ecdh_p521",
    "ECDSA signing": "ecdsa_p256 ecdsa_p384 ecdsa_p521",
    "Ed25519 signing": "ed25519",
    "RSA signing and key generation": "rsa2048_sign rsa2048_pss",
    "Key encodings": "key_encodings",
    "HPKE": "hpke",
    "AES-CBC": "aes_cbc",
    "AES key wrap": "aes_kw",
    "HMAC-DRBG": "hmac_drbg",
    "PBKDF2": "pbkdf2",
    "RSA-OAEP decryption": "rsa2048_oaep rsa2048_oaep_refused",
    "Constant-time comparison": "constant_time_verify",
}

# The checks of what docs/benchmarks.md times no operation of, so that
# benchmarks/constant-time.toml cannot cite them.
UNBENCHMARKED = {"AES-CBC", "AES key wrap", "HMAC-DRBG", "PBKDF2", "RSA-OAEP decryption", "Constant-time comparison"}

# Verification and public-key parsing take only public inputs. Match the
# operation too, so a signing row cannot borrow a verification label.
PUBLIC = {
    "Ed25519 verification": ("ed25519-verify",),
    "ECDSA verification": ("p*-ecdsa-verify", "p*-ecdsa-verify-der"),
    "RSA verification": ("rsa2048-*-verify", "rsa2048-load-spki"),
    "ML-DSA verification": ("mldsa*-verify",),
}

# What checks each item rind exports, as `module::Name`, and each module of
# rind/src/high and rind/src/aead, as `high/name`: names in CHECKS or PUBLIC,
# or NO_SECRET. A type that holds a secret, such as a key, takes the checks of
# the algorithms that use it. Each pattern spells its names out, so that a new
# algorithm fails until someone says what checks it: add its harness to
# rind/src/test/binsec.rs, and its name to CHECKS. Where BINSEC cannot decode
# the assembly, it also needs a `ct_sde` or `ct_qemu` trace, which
# admin/check-vg-traces requires of verified-garbage's routines.
NO_SECRET = "NO_SECRET"
ECDH = "ECDH P-256, P-384, P-521"
MLKEM = "ML-KEM-512, ML-KEM-768, ML-KEM-1024"
RSA_SIGNING = "RSA signing and key generation"
KEY_PAIRS = ("ECDSA signing", "Ed25519 signing", "ML-DSA signing", RSA_SIGNING, "Key encodings")
COVERED = {
    "Error|KeyRejected": (NO_SECRET,),
    "Boxed|KeyPair": KEY_PAIRS,
    # The marks themselves, and documentation.
    "__ctgrind::(MemState|RequestError|RunningMode|get_vbits|make_mem_defined|make_mem_undefined|mark_memory|running_on_valgrind)": (NO_SECRET,),
    "doc::inline_assembly_safety": (NO_SECRET,),
    "cpu::(Dit|has_aes_hardware)": (NO_SECRET,),
    # Copies out what the operating system returns.
    "rand::fill": (NO_SECRET,),
    "constant_time::verify": ("Constant-time comparison",),
    "encoding::(Pkcs8|Sec1)": ("Key encodings",),
    "encoding::Spki": (NO_SECRET,),
    "agreement::X25519": ("X25519",),
    "agreement::ECDH_P(256|384|521)": (ECDH,),
    "agreement::(PrivateKey|Scalar|SharedSecret)": ("X25519", ECDH, "Key encodings"),
    "agreement::(Algorithm|PublicKey)": (NO_SECRET,),
    "kem::MlKem(512|768|1024)": (MLKEM, "SHA-3"),
    "kem::XWing": ("X-Wing", MLKEM, "X25519", "SHA-3"),
    "kem::(DecapsulationKey|DecapsulationKeyBytes|EncapsulationKey|Seed|SharedSecret)": (MLKEM, "X-Wing"),
    "kem::(Algorithm|Ciphertext|MlKem)": (NO_SECRET,),
    "hpke::(AES_128_GCM|AES_256_GCM)": ("HPKE", "AES-GCM"),
    "hpke::CHACHA20_POLY1305": ("HPKE", "ChaCha20-Poly1305"),
    "hpke::DHKEM_X25519_HKDF_SHA256": ("HPKE", "X25519", "HKDF"),
    "hpke::(DHKEM_P256_HKDF_SHA256|DHKEM_P384_HKDF_SHA384|DHKEM_P521_HKDF_SHA512)": ("HPKE", ECDH, "HKDF"),
    "hpke::HKDF_SHA(256|384|512)": ("HPKE", "HKDF"),
    "hpke::ML_KEM_(512|768|1024)": ("HPKE", MLKEM),
    "hpke::MLKEM768_X25519": ("HPKE", "X-Wing"),
    "hpke::(Exporter|PrivateKey|PrivateKeyBytes|Recipient|Sender)": ("HPKE",),
    "hpke::(Aead|EncapsulatedKey|Kdf|Kem|PublicKey|Suite)": (NO_SECRET,),
    "rsa::(KeyPair|KeyPairComponents)": (RSA_SIGNING, "Key encodings"),
    "rsa::sign::(PKCS1|PSS)_SHA(256|384|512)": (RSA_SIGNING,),
    "rsa::(DecryptingKey|EncryptingKey|Plaintext)|rsa::OAEP_SHA(256|384|512)|rsa::legacy::OAEP_SHA1": ("RSA-OAEP decryption",),
    "rsa::verify::(PKCS1|PSS)_SHA(256|384|512)|rsa::verify::PSS_SHA(256|384|512)_ANY_SALT": ("RSA verification",),
    "rsa::verify::legacy::(PKCS1_1024_SHA1|PKCS1_1024_SHA256|PKCS1_1024_SHA512|PKCS1_3072_SHA384|PKCS1_SHA1)": ("RSA verification",),
    "rsa::(Ciphertext|KeySize|OaepAlgorithm|OaepLabel|PssSaltLength|PublicKeyComponents|Signature|SigningAlgorithm|VerificationAlgorithm)": (NO_SECRET,),
    "rsa::PublicKey": ("RSA verification",),
    "ecdsa::(KeyPair|Scalar)": ("ECDSA signing", "Key encodings"),
    "ecdsa::sign::P(256|384|521)_SHA(256|384|512)_(ASN1|FIXED)": ("ECDSA signing",),
    "ecdsa::PublicKey|ecdsa::verify::P(256|384|521)_SHA(256|384|512)_(ASN1|FIXED)": ("ECDSA verification",),
    "ecdsa::(Signature|SigningAlgorithm|VerificationAlgorithm)": (NO_SECRET,),
    "ed25519::(KeyPair|Seed)": ("Ed25519 signing",),
    "ed25519::PublicKey": ("Ed25519 verification",),
    "ed25519::Signature": (NO_SECRET,),
    "ml_dsa::(KeyPair|Seed|Signer|MlDsa(44|65|87))": ("ML-DSA signing", "SHA-3"),
    "ml_dsa::(PublicKey|Verifier)": ("ML-DSA verification",),
    "ml_dsa::(Context|ParameterSet|Signature)": (NO_SECRET,),
    # One harness, ct_binsec_digest, runs every hash, MD5 and SHA-1 among them.
    "digest::SHA3_(256|384|512)": ("SHA-3",),
    "digest::(SHA(256|384|512|512_256)|legacy::(MD5|SHA1))": ("SHA-2",),
    "digest::(Context|digest)": ("SHA-2", "SHA-3"),
    "digest::(Algorithm|Digest)": (NO_SECRET,),
    "hmac::(Context|Key|Tag|sign|verify|HMAC_SHA(256|384|512)|legacy::HMAC_SHA1)": ("HMAC",),
    "hkdf::(Prk|Salt|HKDF_SHA(256|384|512)|legacy::HKDF_SHA1)": ("HKDF",),
    "pbkdf2::(Secret|PBKDF2_HMAC_SHA(256|384|512)|legacy::PBKDF2_HMAC_SHA1)": ("PBKDF2",),
    "(hmac|hkdf|pbkdf2)::Algorithm|hkdf::KeyType": (NO_SECRET,),
    "aead::Aes(128|192|256)Gcm": ("AES-GCM",),
    "aead::ChaCha20Poly1305": ("ChaCha20-Poly1305",),
    "aead::(Key|Sealer)": ("AES-GCM", "ChaCha20-Poly1305"),
    "aead::RandomizedNonceKey": ("XChaCha20-Poly1305",),
    "aead::(Algorithm|Nonce|NonceCounter|RandomNonce|Tag)": (NO_SECRET,),
    "aead::gcm::Key": ("AES-GCM",),
    "aead::gcm::(AesGcmAlgorithm|Iv|Tag|TagLength)": (NO_SECRET,),
    "aead::quic::HeaderProtectionKey": ("QUIC header protection",),
    "aead::quic::(QuicAlgorithm|SAMPLE_LEN)": (NO_SECRET,),
    "cipher::(Aes|AesCtr|AesCtrStream)": ("AES block",),
    "cipher::(AesCbcDecryptingKey|AesCbcEncryptingKey)": ("AES-CBC",),
    "cipher::(ChaCha20|ChaCha20Stream)": ("ChaCha20",),
    "key_wrap::AesKek": ("AES key wrap",),
    # Nonces, which are public, and the markers of an AES key size or a wrapping
    # mode, which run nothing themselves.
    "cipher::(Algorithm|CbcIv|ChaChaNonce|CtrNonce)|key_wrap::(Kw|Kwp|Mode)|(cipher|key_wrap)::Aes(128|192|256)": (NO_SECRET,),
    "high/agreement": ("X25519", ECDH),
    "high/(asn1|asn1/der|asn1/oid|pkcs8|sec1)": ("Key encodings",),
    "high/(curve|ecdsa|signature/ecdsa)": ("ECDSA signing", ECDH),
    "high/(ed25519|signature/ed25519)": ("Ed25519 signing",),
    "high/signature/ml_dsa": ("ML-DSA signing",),
    "high/(rsa|signature/rsa)": (RSA_SIGNING,),
    "high/(signature|signature/any)": KEY_PAIRS,
    "high/(oaep|pkcs1)": ("RSA-OAEP decryption", RSA_SIGNING),
    "high/spki": (NO_SECRET,),
    "high/(digest|hash)": ("SHA-2", "SHA-3"),
    "high/hmac": ("HMAC",),
    "high/hmac_drbg": ("HMAC-DRBG",),
    "high/hkdf": ("HKDF",),
    "high/pbkdf2": ("PBKDF2",),
    "high/kem": (MLKEM, "X-Wing"),
    "high/hpke": ("HPKE",),
    "high/constant_time": ("Constant-time comparison",),
    "aead/gcm": ("AES-GCM",),
    "aead/quic": ("QUIC header protection",),
}

# One alternation, so each token starts at its own leftmost delimiter and a
# `//` inside a string, or a quote inside a comment or char literal, is inert.
LEXEME = re.compile(
    r"(?P<comment>//[^\n]*|/\*.*?\*/)"
    r'|(?P<literal>r(?P<hashes>#*)".*?"(?P=hashes)|"(?:\\.|[^"\\])*"|\'(?:\\.[^\']*|[^\'\\])\')',
    re.S,
)


def strip_literals(text, keep=()):
    """`text` with each comment a space and each literal outside `keep` empty,
    so only code's own braces, items, and attributes remain."""
    out, at = [], 0
    while m := LEXEME.search(text, at):
        out.append(text[at : m.start()])
        at = m.end()
        if m["literal"] is not None:
            out.append(m[0] if m[0] in keep else '""')
            continue
        out.append(" ")
        if m[0].startswith("/*"):
            # Block comments nest, and LEXEME ends one at its first `*/`.
            depth = 0
            for mark in re.finditer(r"/\*|\*/", text[m.start() :]):
                depth += 1 if mark[0] == "/*" else -1
                if depth == 0:
                    at = m.start() + mark.end()
                    break
            else:
                at = len(text)
    return "".join(out) + text[at:]


def harness(name, checks=CHECKS):
    """The tests that check `name`."""
    return [f"ct_binsec_{test}" for test in checks[name].split()]


def harness_source(source, root=ROOT):
    """ct-binsec builds rind with Cargo's default features. Preserve just
    those literal names so an arbitrary feature cannot pass as one of them."""
    defaults = tomllib.loads((root / "rind/Cargo.toml").read_text(encoding="utf-8")).get("features", {}).get("default", [])
    return strip_literals(source, {f'"{name}"' for name in defaults})


def harness_error(test, text):
    """Require a file-scope harness with only known, enabled cfg gates.
    Nested functions could inherit a gate from a module or a macro."""
    found = re.search(rf'(?:^|[;}}])\s*((?:#\s*\[[^\]]*\]\s*)*)fn\s+{test}\s*\(', text)
    if not found or text.count("{", 0, found.end()) != text.count("}", 0, found.end()):
        return f"has no live top-level `fn {test}`"
    remaining = re.sub(r'#\s*\[\s*cfg\s*\(\s*feature\s*=\s*"[^"]+"\s*\)\s*\]', "", found[1])
    if re.search(r"#\s*\[\s*(?:r#)?cfg(?:_attr)?\b", remaining) or re.search(r"#!\s*\[\s*(?:r#)?cfg(?:_attr)?\b", text):
        return f"cannot establish that `fn {test}` compiles on every backend"
    return None


def exports(source, read, path=()):
    """Every public item of a module's `source`, as `module::Name`. `read` gives
    the source of the `pub mod name;` at a path. It refuses what could export
    an item it cannot name: a glob, or a call of any macro but the module's own
    that makes no public item."""
    tokens = re.findall(r"\w+!?|::|[{}()\[\];,*#]", strip_literals(source))
    found, i, where = [], 0, "::".join(path) or "rind"
    private = {"zeroable!"}  # macros that make no public item

    def group(pos):
        """Just past the bracket that closes the one at `pos`."""
        depth = 0
        while True:
            depth += (tokens[pos] in "{([") - (tokens[pos] in "})]")
            pos += 1
            if depth == 0:
                return pos

    def item(pos):
        """The end of the item at `pos`, and where its `{}` body starts, if it has one."""
        while tokens[pos] not in (";", "{"):
            pos = group(pos) if tokens[pos] in "([" else pos + 1
        return (group(pos), pos + 1) if tokens[pos] == "{" else (pos + 1, None)

    while i < len(tokens):
        if tokens[i] == "#":
            i = group(i + 1)
            continue
        if tokens[i] == ";":
            i += 1
            continue
        if tokens[i].endswith("!") and tokens[i] != "macro_rules!" and (tokens[i] not in private or "pub" in tokens[i : item(i)[0]]):
            raise Refused(f"{where} calls {tokens[i]}, whose items this cannot read")
        public = tokens[i] == "pub" and tokens[i + 1] != "("
        if public and tokens[i + 1] == "use":
            end = tokens.index(";", i)
            if "*" in tokens[i:end]:
                raise Refused(f"{where} has a glob `pub use`: name each item")
            # A name ends its path where a `,`, `}`, or `;` follows it, renamed or not.
            found += ["::".join([*path, t]) for t, after in zip(tokens[i:end], tokens[i + 1 : end + 1]) if re.match(r"\w", t) and after in ",};"]
            i = end + 1
            continue
        end, body = item(i)
        if tokens[i] == "macro_rules!":
            if "pub" in tokens[i:end]:
                raise Refused(f"{where} has a macro of public items, which this cannot read")
            # A macro it calls could still make one.
            if {t for t in tokens[i + 1 : end] if t.endswith("!")} <= {"stringify!"}:
                private.add(f"{tokens[i + 1]}!")
        if public:
            kinds = ("mod", "struct", "enum", "union", "trait", "fn", "static", "const", "type")
            # `const fn` and `static mut` name their item after the last keyword.
            at = next(k for k in range(i + 1, end) if tokens[k] in kinds and tokens[k + 1] not in (*kinds, "unsafe", "extern", "mut"))
            inner = (*path, tokens[at + 1])
            if tokens[at] != "mod":
                found.append("::".join(inner))
            elif body is None:
                found += exports(read(inner), read, inner)
            else:
                found += exports(" ".join(tokens[body : end - 1]), read, inner)
        i = end
    return found


def surface(root=ROOT):
    """Everything COVERED must name: what rind exports, and its modules above `mid`."""
    src = root / "rind/src"
    found = exports(
        (src / "lib.rs").read_text(encoding="utf-8"), lambda path: src.joinpath(*path).with_suffix(".rs").read_text(encoding="utf-8")
    )
    return found + module_names(p.relative_to(src) for top in ("high", "aead") for p in (src / top).rglob("*.rs"))


def module_names(paths):
    """The module of each source file, at any depth, but for the tests', which
    hold no secret-handling code of rind's, and `high/mod.rs`, which only
    declares the others."""
    modules = [p.parent if p.stem == "mod" else p.with_suffix("") for p in paths]
    return sorted(m.as_posix() for m in modules if len(m.parts) > 1 and not {"test", "tests"} & set(m.parts))


def coverage_errors(items, tests, cited, source, covered=COVERED, checks=CHECKS, unbenchmarked=UNBENCHMARKED):
    """What `covered` lacks for `items`, `surface`'s names: `tests` is every
    live test's module path, `cited` the checks benchmarks/constant-time.toml
    names, and `source` reads a file."""
    errors = []
    owners = {item: [] for item in items}
    used = set()
    for pattern, names in covered.items():
        if re.search(r"[.*+?\\\[{]", pattern):
            errors.append(f"COVERED's `{pattern}` must spell its names out, or a new one could match it")
            continue
        matched = [item for item in items if re.fullmatch(pattern, item)]
        # Each name it spells out must exist, not only some.
        gone = [name for name in spelled(pattern) if name not in owners]
        errors += [f"COVERED names {name}, which rind does not have" for name in gone]
        for item in matched:
            owners[item].append(pattern)
        if not names or NO_SECRET in names and names != (NO_SECRET,):
            errors.append(f"COVERED's `{pattern}` needs its checks, or NO_SECRET alone")
        for name in set(names) - {NO_SECRET}:
            if name not in checks and name not in PUBLIC:
                errors.append(f"COVERED's `{pattern}` names no check {name}")
            used.add(name)
    for item, patterns in owners.items():
        if not patterns:
            errors.append(
                f"{item} has no constant-time check: add its harness to {BINSEC}, or the test that covers it, "
                "and name it in admin/constant_time.py's CHECKS and COVERED, or say there that it takes NO_SECRET"
            )
        elif len(patterns) > 1:
            errors.append(f"COVERED names {item} {len(patterns)} times")
    errors += [f"COVERED uses no {name}" for name in sorted((checks.keys() | PUBLIC.keys()) - used)]
    try:
        text = harness_source(source(BINSEC))
    except FileNotFoundError:
        text = ""
    for name in checks:
        for test in harness(name, checks):
            # A harness commented out, or that its runner does not list, checks nothing.
            why = harness_error(test, text)
            if not why and not any(t.split("::")[-1] == test for t in tests):
                why = f"has no live `fn {test}`"
            if why:
                errors.append(f"{BINSEC} {why}, to check {name} (admin/ct-* run only tests marked #[ignore])")
        if (name in cited) == (name in unbenchmarked):
            errors.append(
                f"{TABLE} cites {name}, so UNBENCHMARKED must not list it" if name in cited else
                f"{TABLE} has no entry for {name}: add one, or list it in UNBENCHMARKED if docs/benchmarks.md times nothing it checks"
            )
    return errors


def spelled(pattern):
    """The names a pattern of literals, `|`, and groups matches."""
    depth, parts = 0, [""]
    for c in pattern:
        depth += (c == "(") - (c == ")")
        if c == "|" and depth == 0:
            parts.append("")
        else:
            parts[-1] += c
    if len(parts) > 1:
        return [name for part in parts for name in spelled(part)]
    if "(" not in pattern:
        return [pattern]
    start = pattern.index("(")
    end = next(i for i in range(start, len(pattern)) if pattern[: i + 1].count("(") == pattern[: i + 1].count(")") > 0)
    return [pattern[:start] + a + b for a in spelled(pattern[start + 1 : end]) for b in spelled(pattern[end + 1 :])]


def cited_checks(root=ROOT):
    """The checks benchmarks/constant-time.toml's entries name."""
    with open(root / TABLE, "rb") as f:
        return {name for e in tomllib.load(f)["constant_time"] for name in e["primitives"]}


def audited(text):
    """The routines ALGORITHMS.md's table names an s2n-bignum constant-time
    theorem for, by architecture. The variable-time samplers' `_SAFE` theorems
    bound only their memory accesses."""
    head, *rows = re.search(r"<!-- admin/prove-bytes inventory -->\n(\|.*?)\n\n", text + "\n\n", re.S)[1].splitlines()
    arches = [cell.strip() for cell in head.strip("|").split("|")][1:]
    found = {arch: set() for arch in arches}
    for row in rows[1:]:
        name, *cells = (cell.strip() for cell in row.strip("|").split("|"))
        for arch, cell in zip(arches, cells):
            if re.search(r"_SAFE`$", cell) and "VARIABLE_TIME" not in cell:
                found[arch].add(name.strip("`"))
    return found


def load(rows, features, root=ROOT, path=None):
    """The table's entries, refusing one that names nothing in `rows` or in
    `features`, each architecture's CPU features, or that its evidence does
    not support."""
    path = path or root / TABLE
    with open(path, "rb") as f:
        entries = tomllib.load(f).get("constant_time", [])
    algorithms = (root / "ALGORITHMS.md").read_text(encoding="utf-8")
    sources = {}

    def source(name):
        if name not in sources:
            sources[name] = (root / name).read_text(encoding="utf-8")
        return sources[name]

    theorems = audited(algorithms)
    binsec = harness_source(source(BINSEC), root)
    for i, e in enumerate(entries, 1):
        def need(ok, why):
            if not ok:
                raise Refused(f"{TABLE}: entry {i}: {why}")

        need(not set(e) - FIELDS, f"unknown keys {sorted(set(e) - FIELDS)}")
        status, arch = e.get("status"), e.get("arch")
        need(status in STATUSES and status != "unchecked", f"unknown status {status}: what no entry covers is unchecked")
        need(e.get("operations") and e.get("primitives"), "needs operations and primitives")
        for pattern in e["operations"]:
            need(any(fnmatch.fnmatchcase(row, pattern) for row in rows), f"{pattern} names no operation")
        need(arch is None or arch in features, f"unknown arch {arch}")
        need(arch or not e.get("cpu"), "CPU features need an arch")
        for feature in e.get("cpu", []):
            need(feature.removeprefix("!") in features[arch], f"unknown {arch} CPU feature {feature}")
        for name in e["primitives"]:
            need(name in PUBLIC or name in CHECKS, f"no primitive {name}")
            if status == "public":
                need(name in PUBLIC, f"{name} takes a secret")
                need(all(op in PUBLIC[name] for op in e["operations"]), f"{name} does not cover these public operations")
            else:
                need(name in CHECKS, f"no constant-time check of {name}")
                for test in harness(name):
                    why = harness_error(test, binsec)
                    need(not why, f"{BINSEC} {why}, for {name}")
        need(status == "unaudited" or not e.get("proofs"), "only an unaudited status cites Lean proofs")
        need(status in ("proven", "unaudited") or not e.get("routines"), "only a proven or unaudited status cites routines")
        need(status != "proven" or e.get("routines"), "a proven status names the routines its audited theorems cover")
        need(status != "unaudited" or e.get("proofs"), "an unaudited status cites its Lean proofs")
        need(arch or status not in ("proven", "unaudited"), "a proof covers one architecture's assembly")
        for routine in e.get("routines", []):
            need(routine in theorems[arch], f"ALGORITHMS.md names no {arch} constant-time theorem for {routine}")
        for proof in e.get("proofs", []):
            directory = {"x86_64": "X86_64", "aarch64": "Aarch64"}.get(arch)
            need(re.fullmatch(rf"proofs/Rind/{directory}/\w+\.lean", proof), f"{proof} is not a {arch} proof")
            need((root / proof).is_file(), f"{proof} does not exist")
            need(re.search(r"^theorem (?:\w+_)?(?:constant_time|constantTime|ct)\b", source(proof), re.M),
                 f"{proof} has no constant-time theorem")
    return entries


def entry_for(entries, row, arch, os_name, cpuid):
    """The entry covering `row` on a host, or None where nothing checks it.
    Two entries never cover one row, since neither would be the truth."""
    found = [
        e for e in entries
        if e.get("arch", arch) == arch
        and all(cpuid.get(f.removeprefix("!")) == (0 if f.startswith("!") else 1) for f in e.get("cpu", []))
        and any(fnmatch.fnmatchcase(row, pattern) for pattern in e["operations"])
        # The checks run on Linux. What takes no secret does so everywhere.
        and (os_name == "linux" or e["status"] == "public")
    ]
    if len(found) > 1:
        raise Refused(f"{TABLE}: {len(found)} entries cover {row} on one host")
    return found[0] if found else None


def text(entry):
    """What the column shows for an entry, or for None, which nothing checks."""
    return STATUSES[entry["status"] if entry else "unchecked"][0]


def evidence(entry):
    if entry.get("proofs"):
        return entry["proofs"][0]
    if entry.get("routines"):
        return "ALGORITHMS.md#s2n-bignums-constant-time-theorems"
    if entry["status"] != "public":
        return BINSEC
    return TABLE


def site(entries):
    """The statuses, their rule, and each entry's evidence, for the site."""
    return {
        "rule": RULE,
        "statuses": {status: {"text": shown, "meaning": meaning} for status, (shown, meaning) in STATUSES.items()},
        "entries": [
            {
                "status": e["status"],
                "evidence": evidence(e),
                "primitive": e["primitives"][0],
            }
            for e in entries
        ],
    }
