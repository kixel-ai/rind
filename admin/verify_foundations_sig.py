#!/usr/bin/env python3
"""Check the maintainer's SSH signature over what a ✓ may trust.

Usage: verify_foundations_sig.py [--root DIR] check | ratchet BASE | sign [KEY] [--rotation-key KEY] [--base REF]

`admin/foundations.sig` signs the four tables of `admin/lean_foundations.py`
named in TABLES, `admin/foundations.allowed_signers`, which pins the
maintainer's key, and the epoch in `admin/foundations.meta.json`.

`check` verifies it. `ratchet` also compares with the commit BASE: a change to
what is signed needs a higher epoch, so no older signature can return, and a
change of key also needs `admin/foundations.rotation.sig`, the same payload
signed by the key BASE pins. `sign` is `just sign-foundations`.

The merge queue runs BASE's copy of this file against the candidate, so it must
stand alone and never run anything of the tree it checks: it parses the tables
and evaluates only literals. What reads the tables is ordinary reviewed code,
which no signature covers. See CONTRIBUTING.md#signed-foundations.
"""

import argparse
import ast
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple

SELF = "admin/verify_foundations_sig.py"
SOURCE = "admin/lean_foundations.py"
SIGNERS = "admin/foundations.allowed_signers"
META = "admin/foundations.meta.json"
SIGNATURE = "admin/foundations.sig"
ROTATION = "admin/foundations.rotation.sig"
# A BASE with any of these has the gate, so it must have them all.
GATE = (SELF, SIGNERS, META, SIGNATURE)

NAMESPACE = "rind-foundations"
PRINCIPAL = "kixelated"
# One key for one principal, so no pattern, authority or second key can widen it.
SIGNER = re.compile(rf'{PRINCIPAL} namespaces="{NAMESPACE}" ((?:sk-)?(?:ssh|ecdsa)-[\w.@-]+ [A-Za-z0-9+/]+=*)')

SEQUENCES = ("AUDITED_FOUNDATIONS", "HUMAN_REVIEWED_FOUNDATIONS")
MAPPINGS = ("VENDORED_UPSTREAM", "PINNED_UPSTREAM")
TABLES = SEQUENCES + MAPPINGS
# The fields of each entry, with the default of those that have one. The source
# must declare the same, or a signed value could move to another field.
CLASSES = {
    "Foundation": (("name",), ("owner",), ("repo",), ("pin",), ("pattern", None), ("note", ""), ("path", ""), ("agrees", None),
                   ("only", None), ("bundled", None)),
    "Review": (("module",), ("declaration",), ("category",), ("reviewer",), ("date",), ("sha256",), ("justification",), ("upstream", "")),
}
# The one name an entry may interpolate, and so signed wherever one does.
CONSTANT = "SHA"
PROTECTED = frozenset((*TABLES, *CLASSES, CONSTANT))
# What could rebind a protected name without naming it, and more of the same
# that ordinary variables share a name with.
DYNAMIC = frozenset({"__builtins__", "__dict__", "__import__", "_getframe", "delattr", "eval", "exec", "globals", "locals", "setattr", "vars"})
DYNAMIC_MEMBERS = DYNAMIC | {"import_module", "modules"}


class Refused(Exception):
    """Why the foundations are not signed."""


def bindings(node):
    """Every name `node` itself binds, or could rebind."""
    match node:
        case ast.Name(id=name, ctx=ast.Store() | ast.Del()):
            return [name]
        case ast.FunctionDef(name=name) | ast.AsyncFunctionDef(name=name) | ast.ClassDef(name=name) | ast.ExceptHandler(name=name):
            return [name]
        case ast.arg(arg=name) | ast.MatchAs(name=name) | ast.MatchStar(name=name) | ast.MatchMapping(rest=name):
            return [name]
        case ast.Global(names=names) | ast.Nonlocal(names=names):
            return names
        case ast.alias(name=name, asname=asname):
            # `import a.b` binds `a`, and `*` anything.
            return [asname or name.partition(".")[0]]
        case ast.Attribute(attr=name):
            # Another module's or class's, but this one could be imported again.
            return [name]
    return []


def tables(source):
    """The four tables, as JSON's types, read from the text of
    admin/lean_foundations.py and never run. Refuses any other use of a
    protected name that could change what they hold."""
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError, RecursionError) as e:
        raise Refused(f"cannot parse {SOURCE}: {e}") from e

    def refuse(node, why):
        raise Refused(f"{SOURCE}:{getattr(node, 'lineno', '?')}: {why}")

    # Each protected name's one definition, a statement of the module itself.
    defined = {}
    for node in tree.body:
        match node:
            case ast.Assign(targets=[ast.Name(id=name)]) | ast.AnnAssign(target=ast.Name(id=name), value=ast.expr()) | ast.ClassDef(name=name):
                if name in PROTECTED and name not in defined:
                    defined[name] = node
    if missing := sorted(PROTECTED - defined.keys()):
        raise Refused(f"{SOURCE} does not define {', '.join(missing)}")

    for name, fields in CLASSES.items():
        check_class(defined[name], fields, refuse)
    match defined[CONSTANT].value if not isinstance(defined[CONSTANT], ast.ClassDef) else None:
        case ast.Constant(value=str(constant)):
            pass
        case _:
            refuse(defined[CONSTANT], f"{CONSTANT} must be a string")

    # The uses of protected names that read a table or an entry's class.
    allowed = {id(d if isinstance(d, ast.ClassDef) else d.targets[0] if isinstance(d, ast.Assign) else d.target) for d in defined.values()}

    def value(node):
        match node:
            case ast.Constant(value=str() | None):
                return node.value
            case ast.Tuple(elts=items):
                return [value(item) for item in items]
            case ast.JoinedStr(values=parts):
                return "".join(map(value, parts))
            case ast.FormattedValue(value=ast.Name(id=name) as use, conversion=-1, format_spec=None) if name == CONSTANT:
                allowed.add(id(use))
                return constant
        return refuse(node, "a signed table may hold only strings, tuples, None and its entries")

    def entry(node, wanted):
        match node:
            case ast.Call(func=ast.Name(id=name) as use, args=args, keywords=keywords) if name == wanted:
                allowed.add(id(use))
            case _:
                refuse(node, f"must be a {wanted}(...)")
        fields = CLASSES[wanted]
        if len(args) > len(fields):
            refuse(node, f"has more fields than a {wanted}")
        given = {field[0]: value(arg) for field, arg in zip(fields, args)}
        for keyword in keywords:
            if keyword.arg in given or keyword.arg not in {field[0] for field in fields}:
                refuse(node, f"repeats a field, or gives one a {wanted} lacks")
            given[keyword.arg] = value(keyword.value)
        for field, *default in fields:
            if field not in given:
                if not default:
                    refuse(node, f"gives no {field}")
                given[field] = default[0]
        return given

    out = {}
    for name, kind in zip(SEQUENCES, CLASSES):
        body = getattr(defined[name], "value", None)
        if not isinstance(body, ast.Tuple):
            refuse(defined[name], f"{name} must be a tuple")
        out[name] = [entry(item, kind) for item in body.elts]
        # `HUMAN_REVIEWED_FOUNDATIONS: tuple[Review, ...]`
        if isinstance(defined[name], ast.AnnAssign):
            allowed.update(id(n) for n in ast.walk(defined[name].annotation))
    for name in MAPPINGS:
        body = getattr(defined[name], "value", None)
        if not isinstance(body, ast.Dict):
            refuse(defined[name], f"{name} must be a dict")
        out[name] = {}
        for key, item in zip(body.keys, body.values):
            if not isinstance(key, ast.Constant) or not isinstance(key.value, str) or key.value in out[name]:
                refuse(item, f"{name}'s keys must be distinct strings")
            if not isinstance(text := value(item), str):
                refuse(item, f"{name}'s values must be strings")
            out[name][key.value] = text

    # A tuple cannot change, so reading one is safe. A dict can, through any
    # alias, so allow only the reads that make none.
    for node in ast.walk(tree):
        match node:
            case (ast.IfExp(body=ast.Name(id=name) as use) | ast.For(iter=ast.Name(id=name) as use)
                  | ast.comprehension(iter=ast.Name(id=name) as use)) if name in SEQUENCES:
                allowed.add(id(use))
            case ast.Compare(ops=[ast.In() | ast.NotIn()], comparators=[ast.Name(id=name) as use]) if name in MAPPINGS:
                allowed.add(id(use))
            case ast.Call(func=ast.Attribute(value=ast.Name(id=name) as use, attr="items"), args=[], keywords=[]) if name in MAPPINGS:
                allowed.add(id(use))
            case ast.Call(func=ast.Name(id="frozenset"), args=[ast.Name(id=name) as use], keywords=[]) if name in MAPPINGS:
                allowed.add(id(use))
    for node in ast.walk(tree):
        bound = bindings(node)
        if "*" in bound:
            refuse(node, "imports every name, which may replace a signed table")
        named = {*bound, *([node.id] if isinstance(node, ast.Name) else [])}
        if used := sorted(named & (DYNAMIC_MEMBERS if isinstance(node, (ast.Attribute, ast.alias)) else DYNAMIC)):
            refuse(node, f"uses {used[0]}, which could change a signed table unseen")
        if id(node) not in allowed and (used := sorted(named & PROTECTED)):
            refuse(node, f"may change {used[0]}, which only its one signed definition may set")
        if isinstance(node, ast.Constant) and isinstance(node.value, str) and node.value in PROTECTED:
            refuse(node, f"names {node.value} in a string, which could change it unseen")
    return out


def check_class(node, fields, refuse):
    """Refuse an entry's class unless it is a plain NamedTuple of `fields`."""
    match node:
        case ast.ClassDef(bases=[ast.Name(id="NamedTuple")], keywords=[], decorator_list=[]):
            pass
        case _:
            refuse(node, "a signed entry's class must be a plain NamedTuple")
    declared = []
    for item in node.body:
        match item:
            case ast.AnnAssign(target=ast.Name(id=name), value=None):
                declared.append((name,))
            case ast.AnnAssign(target=ast.Name(id=name), value=ast.Constant(value=default)):
                declared.append((name, default))
            case ast.Expr(value=ast.Constant(value=str())) | ast.FunctionDef(name="key"):
                pass
            case _:
                refuse(item, f"{node.name} may hold only its fields and `key`")
    if tuple(declared) != fields:
        refuse(node, f"{node.name}'s fields are not those {SELF} signs, so update both, the verifier first in a pull request of its own")


class State(NamedTuple):
    """What one tree has signed."""

    epoch: int
    signers: str
    tables: dict

    @property
    def payload(self):
        """The bytes signed, which comments and layout in the source don't change."""
        return (json.dumps({"epoch": self.epoch, "allowed_signers": self.signers, "tables": self.tables}, sort_keys=True, indent=1) + "\n").encode()

    @property
    def content(self):
        return self.signers, self.tables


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
    return State(meta["epoch"], signers, tables(read(SOURCE)))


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
    # Python would import a package or an extension module over the source.
    stem = Path(SOURCE).stem
    if shadows := sorted(p.name for p in (root / "admin").iterdir()
                         if p.name.partition(".")[0] == stem and p.name != f"{stem}.py"):
        raise Refused(f"admin/{shadows[0]} would replace {SOURCE}")
    # A tree without one would leave the queue nothing to run on the next.
    tree(root)(SELF)
    now = state(tree(root))
    verify(now.payload, tree(root)(SIGNATURE), now.signers, f"{SIGNATURE}, the maintainer's signature on {SOURCE}'s tables,")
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
