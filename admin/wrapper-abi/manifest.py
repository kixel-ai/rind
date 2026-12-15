"""Load the stable-Rust parser once per generator and cache by source contents."""

import functools
import json
from pathlib import Path
import subprocess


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
