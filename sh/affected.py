#!/usr/bin/env python3
"""Print which of the named tasks a diff reaches, one per line, by quest.toml.

Usage: sh/affected.py CHANGED_FILE NAME...

quest.toml is the one map from paths to checks: as `quest test` does, a task is
reached by a change to its `paths` or `inputs`, less its `exclude`. NAME is a
task there, or `workspace` or `all` below.
"""

import re
import sys
import tomllib
from pathlib import Path

# What the local loop (`just check`) adds to the map.
# Formatting and the toolchain, which Quest reaches through its `format` task
# and its dev shell, and the local `rs` module covers itself.
TOOLCHAIN = [".rustfmt.toml", ".rustfmt.unstable.toml", "flake.nix", "flake.lock"]
# The admin crates outside the workspace.
ADMIN_CRATES = ["admin/*/src/", "admin/*/Cargo.toml"]
# With quest.toml's `invalidate_all`, what runs the modules. Not quest.toml:
# running everything would skip the selection an edit there changes, which
# test_affected.py checks on every diff, and `just ci` runs every task.
ORCHESTRATION = ["justfile", "sh/affected.py", "sh/changed.sh", "sh/select.sh"]


def glob(pattern):
    """A path glob's regular expression: `**` is any number of whole segments."""
    *parents, last = pattern.split("/")
    source = "".join("(?:[^/]+/)*" if part == "**" else segment(part) + "/" for part in parents)
    return source + (".*" if last == "**" else segment(last))


def segment(part):
    return re.escape(part).replace(r"\*", "[^/]*").replace(r"\?", "[^/]")


def matcher(patterns):
    """Quest's matching, where a pattern also covers what lies under a directory it names."""
    compiled = [re.compile(glob(pattern.rstrip("/")) + "(?:/.*)?", re.S) for pattern in patterns]
    return lambda path: any(pattern.fullmatch(path) for pattern in compiled)


def selector(manifest, name):
    """The test of whether a changed path reaches `name`."""
    if name == "all":
        return matcher(ORCHESTRATION + manifest["repo"]["invalidate_all"])
    if name not in manifest["tests"] and name != "workspace":
        sys.exit(f"sh/affected.py: quest.toml has no task {name}")
    task = manifest["tests"]["rs" if name == "workspace" else name]
    patterns = task["paths"] + task.get("inputs", [])
    if name in ("rs", "workspace"):
        # `workspace` is what reaches every crate from outside their directories.
        patterns = patterns + TOOLCHAIN + (ADMIN_CRATES if name == "rs" else [])
    reached, excluded = matcher(patterns), matcher(task.get("exclude", []))
    return lambda path: reached(path) and not excluded(path)


def load(path="quest.toml"):
    return tomllib.loads(Path(path).read_text(encoding="utf-8"))


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: sh/affected.py CHANGED_FILE NAME...")
    # Bash reads the names, and keeps a carriage return Windows would add.
    sys.stdout.reconfigure(newline="\n")
    changed = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
    manifest = load()
    for name in sys.argv[2:]:
        if any(map(selector(manifest, name), changed)):
            print(name)


if __name__ == "__main__":
    main()
