"""The keys that the prove workflow caches each check's result under.

A key's hash covers everything the result can depend on: the files the caller
names, which hold the program it compiles, with every file that program loads
inlined, and each file it reads as it runs; what the check's job always reads,
every file of the fork of s2n-bignum among it; the modules here the check
imports, directly or through another; the dev shell it runs in, by its
derivation, which names every package in it; and the workflow and actions that
run it. A key that misses an input reports a pass for a result never rerun, so
where in doubt, this hashes more.

Each check's module states its own inputs, so that no other check's key changes
with them.
"""

from __future__ import annotations

import ast
import functools
import glob
import re
from pathlib import Path

from prove_lib import host
from prove_lib.host import OUT, Failed, capture

PACKAGE = "admin/prove_lib"
WORKFLOW = Path(".github/workflows/prove.yml")
# What every check reads. `cli` names each check's module without importing it.
COMMON = ("admin/prove", "admin/memory-budget", "thirdparty/s2n-bignum", ".github/actions/nix", ".github/actions/prove")
ENTRY = ("__init__", "__main__", "cli")


def imported(module, root="."):
    """The modules of this package that the module `module` imports, in the checkout `root`."""
    found = set()
    for node in ast.walk(ast.parse(Path(root, PACKAGE, f"{module}.py").read_text())):
        if isinstance(node, ast.ImportFrom) and node.module == "prove_lib":
            found.update(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and (node.module or "").startswith("prove_lib."):
            found.add(node.module.split(".")[1])
        elif isinstance(node, ast.ImportFrom) and node.level or isinstance(node, ast.Import) and any(
                alias.name.split(".")[0] == "prove_lib" for alias in node.names):
            raise Failed(f"{PACKAGE}/{module}.py imports its siblings otherwise than `from prove_lib`, which its key cannot follow")
    return found


def closure(*modules, root="."):
    """The files of these modules and all that they import, in the checkout `root`."""
    found, left = set(), {*ENTRY, *modules}
    while left:
        module = left.pop()
        found.add(module)
        left |= imported(module, root) - found
    return [f"{PACKAGE}/{module}.py" for module in sorted(found)]


def expand(patterns):
    """The files and directories that `patterns` name, failing on one that names none."""
    paths = set()
    for pattern in patterns:
        matched = glob.glob(pattern) if "*" in pattern else [pattern]
        if not matched:
            raise Failed(f"nothing matches {pattern}, which a key covers")
        paths.update(matched)
    return sorted(paths)


def workflow_job(name):
    """The job as written, including block scalars, up to the next sibling.
    Two-space comments between jobs describe the following job."""
    lines, active = [], False
    for line in WORKFLOW.read_text().splitlines():
        if re.match(r"  [^ #]", line):
            active = line == f"  {name}:"
        if active and not line.startswith("  #"):
            lines.append(line)
    if not lines:
        raise Failed(f"{WORKFLOW} has no job {name}")
    return "\n".join(lines) + "\n"


@functools.cache
def shell(name, attribute="drvPath"):
    """The derivation of the dev shell `name`, or another string it gives."""
    system = capture(["nix", "eval", "--impure", "--raw", "--expr", "builtins.currentSystem"])
    return capture(["nix", "eval", "--raw", f".#devShells.{system}.{name}.{attribute}"])


class Job:
    """What the keys of the workflow's job `name` share, read once, since a HOL
    Light run hashes a key for each proof: the module that runs it, the paths it
    always reads, and any text that stands for the parts it reads of others."""

    def __init__(self, name, module, inputs, parts="", dev_shell="hol-light"):
        self.name, self.module, self.inputs, self.parts, self.dev_shell = name, module, inputs, parts, dev_shell

    @functools.cached_property
    def digest(self):
        paths = expand([*COMMON, *self.inputs, *closure(self.module)])
        return host.sha256(self.parts + workflow_job(self.name) + host.files_hash(paths))

    def key(self, name, paths=()):
        """The key `<name>-<hash>` of a result that also depends on `paths`."""
        return f"{name}-" + host.sha256(f"{shell(self.dev_shell)}\n{self.digest}\n{host.rooted_hash(paths)}")

    def save(self, paths, options):
        """Write the key of the whole job's result to `.tmp/prove/keys/<name>`, and
        with `key` print it.

        The workflow saves it once the check passes on main; main's scheduled and
        dispatched runs read no cached result. A push to main skips a check whose
        key main saved, and a release publishes only once that push's run passed
        (sh/release-proved.sh).
        """
        write(self.name, self.key(self.name, paths), options)


def write(name, key, options):
    path = OUT / "keys" / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"{key}\n")
    if options.key_only:
        options.print_key(key)
