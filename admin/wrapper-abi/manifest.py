"""Load the stable-Rust parser once per generator and cache by source contents."""

import atexit
from contextlib import contextmanager
import functools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


if os.name == "nt":
    import msvcrt
else:
    import fcntl


@contextmanager
def _build_lock(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a+b") as lock:
        if os.name == "nt":
            lock.seek(0)
            while True:
                try:
                    lock.seek(0)
                    msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
                except OSError:
                    time.sleep(0.1)
                else:
                    break
        else:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            if os.name == "nt":
                lock.seek(0)
                msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                fcntl.flock(lock.fileno(), fcntl.LOCK_UN)


_private_directory = None


def _private_copy(source, directory):
    global _private_directory
    if _private_directory is None:
        _private_directory = tempfile.TemporaryDirectory(dir=directory, prefix="rind-wrapper-abi-")
        atexit.register(_private_directory.cleanup)
    destination = Path(_private_directory.name) / source.name
    shutil.copy2(source, destination)
    return destination


@functools.cache
def executable():
    cargo = Path(__file__).resolve().with_name("Cargo.toml")
    scratch = cargo.parents[2] / ".tmp"
    scratch.mkdir(parents=True, exist_ok=True)
    # Cargo releases its own lock before we can copy the binary. Keep the
    # next generator from relinking it until we have a private executable.
    with _build_lock(scratch / "wrapper-abi.lock"):
        build = subprocess.check_output(
            ["cargo", "build", "--locked", "--quiet", "--manifest-path", cargo, "--message-format=json-render-diagnostics"],
            text=True,
        )
        source = next(Path(row["executable"]) for row in map(json.loads, build.splitlines()) if row.get("executable"))
        return str(_private_copy(source, scratch))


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
