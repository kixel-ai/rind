"""Cargo output shared by proof and check scripts."""

import hashlib
import os
import subprocess


def target(root):
    return root / (os.environ.get("CARGO_TARGET_DIR") or "target")


def link_target(root, *, local=False):
    """As in sh/tasks/lib.sh, let mbx link a fresh or evicted target before
    creating children. Charon always needs a checkout-local Cargo lock, even
    when the caller sets a shared CARGO_TARGET_DIR."""
    if not local and os.environ.get("CARGO_TARGET_DIR"):
        return target(root)
    directory = root / "target"
    if not directory.exists():
        env = os.environ.copy()
        env.pop("CARGO_TARGET_DIR", None)
        subprocess.run(["cargo", "check", "-p", "rind", "--bins", "--locked"], cwd=root, env=env, check=True)
    return directory


def assembly(root):
    """The scratch lock covers one checkout, even under a shared override."""
    out = target(root) / "prove-asm"
    if os.environ.get("CARGO_TARGET_DIR"):
        out /= hashlib.sha256(os.fsencode(root.resolve())).hexdigest()[:16]
    return out
