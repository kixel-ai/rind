"""What checks each operation's constant time on each benchmark host, for
`admin/bench-report`, which shows it beside Rind's proof marks.

benchmarks/constant-time.toml holds the statuses. `load` refuses one whose
cited harness, Lean theorem, or ALGORITHMS.md routine is missing. Mapping
all the routines an operation uses to that evidence remains a manual review.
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
    "exception": ("exception", "the algorithm’s standard requires memory addresses that depend on a secret. On Linux, tests check the rest"),
    "public": ("no secret", "the operation takes no secret"),
    "unchecked": ("unchecked", "no constant-time check covers this code on this operating system and CPU"),
}

RULE = (
    "Constant time means that no branch or memory address depends on a secret. A ✓ says nothing about it. "
    "A proven status covers the assembly. The compiled Rust around it is tested. "
    "Those tests run only on Linux, so macOS shows as unchecked."
)

FIELDS = {"operations", "status", "primitives", "arch", "cpu", "routines", "proofs", "note"}


class Refused(ValueError):
    """An entry the evidence does not support."""


# Independent of the report table. Each name identifies a live test in the
# BINSEC suite unless it names another test file and the marker to look for.
BINSEC = "rind/src/test/binsec.rs"
CHECKS = {
    "SHA-3": "digest",
    "SHA-2": "digest",
    "HMAC": "hmac",
    "HKDF": "hkdf",
    "X25519": "x25519",
    "ML-KEM-512, ML-KEM-768, ML-KEM-1024": "mlkem512 mlkem768 mlkem1024",
    "X-Wing": ("rind/src/mid/xwing.rs", "fn ct_qemu_xwing("),
    "ML-DSA signing": "mldsa_44 mldsa_65 mldsa_87",
    "ChaCha20-Poly1305": "chacha20_poly1305",
    "XChaCha20-Poly1305": "xchacha20_poly1305",
    "ChaCha20": "chacha20",
    "AES-GCM": "aes_gcm",
    "AES block": "aes",
    "QUIC header protection": "quic_header_protection",
    "ECDH P-256, P-384, P-521": "ecdh_p256 ecdh_p384 ecdh_p521",
    "ECDSA signing": "ecdsa_p256 ecdsa_p384 ecdsa_p521",
    "Ed25519 signing": "ed25519",
    "RSA signing and key generation": "rsa2048_sign rsa2048_pss",
    "Key encodings": ("rind/src/high/signature/any.rs", "low::ct::secret_slice("),
    "SLH-DSA signing": ("rind/src/mid/slhdsa.rs", "fn ct_binsec_slhdsa("),
    "HPKE": "hpke",
    "Argon2id": "argon2",
}

# Verification and public-key parsing take only public inputs. Match the
# operation too, so a signing row cannot borrow a verification label.
PUBLIC = {
    "Ed25519 verification": ("ed25519-verify",),
    "ECDSA verification": ("p*-ecdsa-verify", "p*-ecdsa-verify-der"),
    "RSA verification": ("rsa2048-*-verify", "rsa2048-load-spki"),
    "ML-DSA verification": ("mldsa*-verify",),
    "SLH-DSA verification": ("slhdsa-*-verify",),
}


def harness(name):
    check = CHECKS[name]
    if isinstance(check, str):
        return BINSEC, [f"fn ct_binsec_{test}(" for test in check.split()]
    path, marker = check
    return path, [marker]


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
                file, markers = harness(name)
                for marker in markers:
                    need(marker in source(file), f"{file} has no {marker} for {name}")
        need(status == "unaudited" or not e.get("proofs"), "only an unaudited status cites Lean proofs")
        need(status in ("proven", "unaudited") or not e.get("routines"), "only a proven or unaudited status cites routines")
        need(status != "proven" or e.get("routines"), "a proven status names the routines its audited theorems cover")
        need(status != "unaudited" or e.get("proofs"), "an unaudited status cites its Lean proofs")
        need(arch or status not in ("proven", "unaudited"), "a proof covers one architecture's assembly")
        need((status == "exception") == bool(e.get("note", "").strip()), "an exception, and nothing else, has a note saying why")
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
        # The checks run on Linux. What takes no secret, or cannot be constant
        # time, is so everywhere.
        and (os_name == "linux" or e["status"] in ("public", "exception"))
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
        return harness(entry["primitives"][0])[0]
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
                **({"note": e["note"]} if "note" in e else {}),
            }
            for e in entries
        ],
    }
