"""Load the stable-Rust parser once per generator and cache by source contents."""

import functools
import json
from pathlib import Path
import subprocess


def public_ranges(*, args, ranges):
    """Validate and normalize per-argument public byte ranges.

    A missing entry is deliberately not accepted.  Callers must spell out
    that an argument is wholly secret with ``[]``.  This keeps new wrappers
    from silently widening their observation boundary.
    """
    if not isinstance(args, int) or args < 0:
        raise ValueError("argument count must be a non-negative integer")
    if not isinstance(ranges, (list, tuple)) or len(ranges) != args:
        raise ValueError(f"expected public ranges for exactly {args} arguments")
    result = []
    for arg, entries in enumerate(ranges):
        if not isinstance(entries, (list, tuple)):
            raise ValueError(f"arg {arg}: public ranges must be a list")
        normalized = []
        for entry in entries:
            if not isinstance(entry, (list, tuple)) or len(entry) != 2:
                raise ValueError(f"arg {arg}: public range must be (offset, length)")
            offset, length = entry
            if not all(isinstance(x, int) and x >= 0 for x in (offset, length)):
                raise ValueError(f"arg {arg}: public range values must be non-negative integers")
            if length == 0:
                raise ValueError(f"arg {arg}: public ranges must be non-empty")
            normalized.append((offset, length))
        result.append(tuple(normalized))
    return tuple(result)


@functools.cache
def executable():
    cargo = Path(__file__).with_name("Cargo.toml")
    build = subprocess.check_output(
        ["cargo", "build", "--locked", "--quiet", "--manifest-path", cargo, "--message-format=json-render-diagnostics"],
        text=True,
    )
    return next(row["executable"] for row in map(json.loads, build.splitlines()) if row.get("executable"))


@functools.cache
def parse(source, arch):
    return json.loads(subprocess.check_output([executable(), arch], input=source, text=True))


def function(module, name):
    fn = module["functions"].get(name)
    if not fn or not fn.get("plain"):
        raise ValueError(f"missing, ambiguous or unsupported signature for {name}")
    for item in fn["calls"] + fn["blocks"]:
        if "error" in item:
            raise ValueError(f"{name}: {item['error']}")
    return fn


def signature(fn):
    return ",".join(f"{p['name']}:{p['ty']}" for p in fn["params"])


def imports(module, path, name):
    for item in module["items"]:
        if item.startswith(path + "::"):
            names = item.removeprefix(path + "::").removeprefix("{").removesuffix("}")
            if name in names.split(","):
                return True
    return False


def table(module, alignment):
    return module["records"].get("Table") == {
        "generics": "<const N:usize>", "repr": [f"repr(C,align({alignment}))"], "fields": [[None, "[u8;N]"]],
    }
