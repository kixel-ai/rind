"""Load the benchmark proof inventory in deterministic shard order."""

import json
from pathlib import Path
import tomllib


# Features required by every x86_64 AVX2 kernel. Keep this profile in sync with
# rind/src/low/x86_64/cpu.rs, where the same set is a runtime feature mask.
AVX2_KERNELS = ("avx", "avx2", "bmi1", "bmi2", "popcnt", "ssse3", "sse4.1")


class Entry(dict):
    """A verified row with its shard location for actionable diagnostics."""

    def __init__(self, row, file, number):
        super().__init__(row)
        self.file = file
        self.number = number


def load(path):
    """Read a shard directory or one TOML fixture and reject duplicate tuples.

    Migrated rows carry the private ``_order`` marker so the report keeps the
    proof numbers and first-entry tie-breaks from the former monolithic file.
    Rows without ``_order`` are a deliberate new tail, ordered by filename and
    source position. A row that must precede an existing overlap can opt into
    the same explicit ordering with an unused ``_order`` value.
    """
    path = Path(path)
    files = [path] if path.is_file() else sorted(path.glob("*.toml"))
    if not files:
        raise ValueError(f"{path}: no verified inventory shards")
    seen = {}
    old = {}
    new = []
    for file in files:
        try:
            with file.open("rb") as stream:
                data = tomllib.load(stream)
        except tomllib.TOMLDecodeError as error:
            raise ValueError(f"{file}: {error}") from error
        rows = data.get("verified")
        if not isinstance(rows, list):
            raise ValueError(f"{file}: verified must be an array of tables")
        for number, row in enumerate(rows, 1):
            where = f"{file}: entry {number}"
            if not isinstance(row, dict):
                raise ValueError(f"{where}: expected a table")
            key = json.dumps([row.get(field) for field in ("library", "operations", "arch", "os", "cpu", "since")], sort_keys=True)
            if key in seen:
                raise ValueError(f"{where}: duplicate verified entry {key}, first in {seen[key]}")
            seen[key] = where
            order = row.pop("_order", None)
            row = Entry(row, file, number)
            if order is None:
                new.append(row)
            elif type(order) is not int or order < 0 or order in old:
                raise ValueError(f"{where}: invalid or duplicate _order {order}")
            else:
                old[order] = row
    return [old[index] for index in sorted(old)] + new
