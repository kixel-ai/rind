"""rind's fork of s2n-bignum."""

from __future__ import annotations

import functools
import re
from pathlib import Path

from prove_lib.host import run

# What rind changes in s2n-bignum, which `tree` applies to upstream's.
FORK = Path("thirdparty/s2n-bignum")


@functools.cache
def tree():
    """rind's fork of s2n-bignum: upstream's tree at the base `RIND.md` names with
    rind's changes, once `admin/upstream` has checked that it differs from
    upstream's in the files `RIND.md` lists and no other."""
    run(["admin/upstream", "s2n-bignum-fork"])
    return Path(".tmp/upstream/s2n-bignum-fork")


def changed_in_fork():
    """The files that the fork's RIND.md lists as changed from upstream."""
    section = re.search(r"^## Changed files$(.*?)(?=^## |\Z)", (FORK / "RIND.md").read_text(), re.M | re.S)
    return re.findall(r"^- `([^`]*)`", section[1], re.M) if section else []
