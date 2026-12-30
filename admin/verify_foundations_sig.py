#!/usr/bin/env python3
"""Check the maintainer's SSH signature over what a ✓ may trust.

Usage: verify_foundations_sig.py [--root DIR] check | ratchet BASE | sign [KEY] [--rotation-key KEY] [--base REF]

`admin/foundations.sig` signs the tables of `admin/foundations.toml`,
`admin/foundations.allowed_signers`, which pins the maintainer's key, this file,
so that no pull request can disarm it for the next, and the epoch in
`admin/foundations.meta.json`.

`check` verifies it. `ratchet` also compares with the commit BASE: a change to
what is signed needs a higher epoch, so no older signature can return, and a
change of key also needs `admin/foundations.rotation.sig`, the same payload
signed by the key BASE pins. `sign` is `just sign-foundations`.

The merge queue runs BASE's copy of this file against the candidate, so it must
stand alone and never run anything of the tree it checks. No signature covers
the code that reads the tables. See CONTRIBUTING.md#signed-foundations.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
from typing import NamedTuple

SELF = "admin/verify_foundations_sig.py"
SOURCE = "admin/foundations.toml"
SIGNERS = "admin/foundations.allowed_signers"
META = "admin/foundations.meta.json"
SIGNATURE = "admin/foundations.sig"
ROTATION = "admin/foundations.rotation.sig"
# A BASE with any of these has the gate, so it must have them all.
GATE = (SELF, SOURCE, SIGNERS, META, SIGNATURE)

NAMESPACE = "rind-foundations"
PRINCIPAL = "kixelated"
# One key for one principal, so no pattern, authority or second key can widen it.
SIGNER = re.compile(rf'{PRINCIPAL} namespaces="{NAMESPACE}" ((?:sk-)?(?:ssh|ecdsa)-[\w.@-]+ [A-Za-z0-9+/]+=*)')

TABLES = {"AUDITED_FOUNDATIONS", "HUMAN_REVIEWED_FOUNDATIONS", "VENDORED_UPSTREAM", "PINNED_UPSTREAM"}


class Refused(Exception):
    """Why the foundations are not signed."""


def tables(source):
    """The four tables, from the text of admin/foundations.toml."""
    try:
        found = tomllib.loads(source)
        json.dumps(found)
    except (ValueError, TypeError) as e:
        raise Refused(f"cannot read {SOURCE}: {e}") from e
    if found.keys() != TABLES:
        raise Refused(f"{SOURCE} must hold only {', '.join(sorted(TABLES))}")
    return found


class State(NamedTuple):
    """What one tree has signed."""

    epoch: int
    signers: str
    tables: dict
    # The digest of this file there.
    verifier: str

    @property
    def payload(self):
        """The bytes signed, which comments and layout in the tables don't change."""
        return (json.dumps({"epoch": self.epoch, "allowed_signers": self.signers, "tables": self.tables, "verifier": self.verifier}, sort_keys=True, indent=1) + "\n").encode()

    @property
    def content(self):
        return self.signers, self.tables, self.verifier


def signing_key(signers):
    """The one public key an allowed_signers file pins."""
    lines = [line for line in signers.splitlines() if line.strip() and not line.startswith("#")]
    if len(lines) != 1 or not (m := SIGNER.fullmatch(lines[0])):
        raise Refused(f'{SIGNERS} must pin one key, as `{PRINCIPAL} namespaces="{NAMESPACE}" <type> <key>`')
    return m[1]


def state(read):
    """The State of the tree whose files `read` returns."""
    try:
        meta = json.loads(read(META))
    except ValueError as e:
        raise Refused(f"{META} is not JSON: {e}") from e
    if not isinstance(meta, dict) or meta.keys() != {"epoch"} or type(meta["epoch"]) is not int or meta["epoch"] < 1:
        raise Refused(f'{META} must hold only a positive integer, as {{"epoch": 1}}')
    signing_key(signers := read(SIGNERS))
    return State(meta["epoch"], signers, tables(read(SOURCE)), hashlib.sha256(read(SELF).encode()).hexdigest())


def verify(payload, signature, signers, what):
    """Refuse `signature` unless the key `signers` pins made it over `payload`."""
    with tempfile.TemporaryDirectory() as scratch:
        allowed, sig = Path(scratch, "allowed_signers"), Path(scratch, "sig")
        allowed.write_text(signers, encoding="utf-8")
        sig.write_text(signature, encoding="utf-8")
        try:
            done = subprocess.run(["ssh-keygen", "-Y", "verify", "-f", allowed, "-I", PRINCIPAL, "-n", NAMESPACE, "-s", sig],
                                  input=payload, capture_output=True)
        except OSError as e:
            raise Refused(f"cannot run ssh-keygen, which checks {what}: {e}") from e
    if done.returncode:
        raise Refused(f"{what} does not match: {(done.stderr or done.stdout).decode(errors='replace').strip()}. "
                      "Only the maintainer may sign, with `just sign-foundations` (CONTRIBUTING.md#signed-foundations)")


def tree(root):
    """Reads the files of the checkout at `root`."""
    def read(path):
        # A commit holds only a link's target, so the next base would read another file.
        if (root / path).resolve() != root.resolve() / path:
            raise Refused(f"{path} may not be, or be under, a symbolic link")
        try:
            return (root / path).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as e:
            hint = ". The maintainer writes it with `just sign-foundations`" if path in (SIGNATURE, ROTATION) else ""
            raise Refused(f"cannot read {path}: {e}{hint}") from e
    return read


def git(root, *args):
    done = subprocess.run(["git", *args], cwd=root, capture_output=True)
    if done.returncode:
        raise Refused(f"git {' '.join(args)} failed: {done.stderr.decode(errors='replace').strip()}")
    return done.stdout.decode()


def check(root):
    """The State at `root`, refused unless the key it pins signed it."""
    now = state(tree(root))
    verify(now.payload, tree(root)(SIGNATURE), now.signers, f"{SIGNATURE}, the maintainer's signature on {SOURCE}, {SIGNERS} and {SELF},")
    return now


def base_state(root, base):
    """The State at the commit `base`, or None before the gate existed."""
    held = set(git(root, "ls-tree", "--name-only", "--full-tree", base, "--", *GATE).split())
    if not held:
        return None
    if missing := sorted(set(GATE) - held):
        raise Refused(f"{base} lacks {', '.join(missing)}, so nothing can be compared with it")
    return state(lambda path: git(root, "show", f"{base}:{path}"))


def ratchet(root, base):
    """Refuse the tree at `root` unless it is signed and follows the commit `base`."""
    now, before = check(root), base_state(root, base)
    if before is None:
        return
    if now.content != before.content and now.epoch <= before.epoch:
        raise Refused(f"what {SIGNATURE} signs changed since {base[:12]}, so its epoch must pass {before.epoch}, not be {now.epoch}: "
                      "an older signature cannot return")
    if now.epoch < before.epoch:
        raise Refused(f"{META}'s epoch may not fall from {before.epoch} to {now.epoch}")
    if now.signers != before.signers:
        verify(now.payload, tree(root)(ROTATION), before.signers, f"{ROTATION}, the signature by the key {base[:12]} pins,")


def show_changes(before, now):
    """Print what the new signature adds to and removes from what `before` signed."""
    if before is None:
        print("no signature to compare with: this signs every entry")
        return
    for path, old, new in ((SIGNERS, before.signers, now.signers), (SELF, before.verifier, now.verifier)):
        if old != new:
            print(f"{path} changed")
    for name in sorted(TABLES):
        old, new = ({json.dumps(entry, sort_keys=True) for entry in (table if isinstance(table, list) else table.items())}
                    for table in (before.tables[name], now.tables[name]))
        for sign, entries in (("-", old - new), ("+", new - old)):
            for entry in sorted(entries):
                print(f"{sign} {name} {entry}")


def make_signature(payload, public, key):
    """`payload` signed by the private key at `key`, else by the ssh-agent's for `public`."""
    with tempfile.TemporaryDirectory() as scratch:
        if key is None:
            key = Path(scratch, "key.pub")
            key.write_text(public + "\n", encoding="utf-8")
        message = Path(scratch, "payload")
        message.write_bytes(payload)
        try:
            subprocess.run(["ssh-keygen", "-Y", "sign", "-f", key, "-n", NAMESPACE, message], check=True)
        except (OSError, subprocess.CalledProcessError) as e:
            raise Refused(f"cannot sign: {e}") from e
        return Path(f"{message}.sig").read_text(encoding="utf-8")


def sign(root, key=None, rotation_key=None, base="origin/main"):
    """Sign the tree at `root`, at an epoch above its own and `base`'s."""
    before = base_state(root, git(root, "merge-base", base, "HEAD").strip())
    now, signature = state(tree(root)), root / SIGNATURE
    # The first signature takes the epoch committed for it.
    if signature.exists() or before:
        now = now._replace(epoch=max(now.epoch, before.epoch if before else 0) + 1)
    rotated = before is not None and before.signers != now.signers
    show_changes(before, now)
    # Make and check every signature before writing any of them.
    made = make_signature(now.payload, signing_key(now.signers), key)
    verify(now.payload, made, now.signers, "the new signature")
    if rotated:
        old = make_signature(now.payload, signing_key(before.signers), rotation_key)
        verify(now.payload, old, before.signers, "the new rotation signature")
        (root / ROTATION).write_text(old, encoding="utf-8")
    else:
        (root / ROTATION).unlink(missing_ok=True)
    (root / META).write_text(json.dumps({"epoch": now.epoch}) + "\n", encoding="utf-8")
    signature.write_text(made, encoding="utf-8")
    print(f"signed epoch {now.epoch}: commit {META}, {SIGNATURE}" + (f" and {ROTATION}" if rotated else ""))


def main():
    parser = argparse.ArgumentParser(description="Check the maintainer's signature over what a ✓ may trust.")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1], help="the checkout to check")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("check")
    commands.add_parser("ratchet").add_argument("base", help="the commit to compare with")
    signing = commands.add_parser("sign", help="only the maintainer may run this")
    signing.add_argument("key", nargs="?", type=Path, help="the private key, by default the ssh-agent's for the pinned one")
    signing.add_argument("--rotation-key", type=Path, help="the private key --base pins, by default the ssh-agent's")
    signing.add_argument("--base", default="origin/main")
    args = parser.parse_args()
    try:
        match args.command:
            case "check":
                check(args.root)
            case "ratchet":
                ratchet(args.root, args.base)
            case "sign":
                sign(args.root, args.key, args.rotation_key, args.base)
    except Refused as e:
        sys.exit(f"error: {e}")


if __name__ == "__main__":
    main()
