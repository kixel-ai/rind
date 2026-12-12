#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
"""Bytes a merge-queue `Build` job wrote, from the runner host's below recorder.

Run on the slot's host (below keeps 15 days; see dotfiles' host-recorder/README.md):

    quest gate python3 -I admin/queue-writes.py jobs.tsv

`jobs.tsv` has one job per line: id, runner name, started_at, completed_at (UTC,
`%Y-%m-%dT%H:%M:%SZ`), tab separated, from
`gh api repos/kixel-ai/rind/actions/runs/<run>/jobs`. Prints each job's id,
runner, window, bytes, samples, and the slot cgroup it matched.

The job's `Runner.Worker` is the root of every process it ran. The kernel adds
a reaped child's write_bytes to its parent, so the Worker's total over the
window includes every descendant, short-lived ones below's 5 s samples never
see. below records no cgroup IO (its `io.wbytes_per_sec` is `?` for every
cgroup), so this is the closest per-job counter. It counts writes to storage by
the job's processes, not the Nix daemon's store writes.
"""

import csv
import datetime as dt
import io
import re
import subprocess
import sys

UNITS = {"B": 1, "KB": 1024, "MB": 1024**2, "GB": 1024**3, "TB": 1024**4}
SAMPLE_SECONDS = 5
SLOT = "ci-slot-kx-public.service"
TIME = "%Y-%m-%dT%H:%M:%SZ"


def rate(text: str) -> float:
    m = re.fullmatch(r"([\d.]+) ?([KMGT]?B)/s", text.strip())
    return float(m[1]) * UNITS[m[2]] if m else 0.0


def utc(text: str) -> dt.datetime:
    return dt.datetime.strptime(text, TIME).replace(tzinfo=dt.timezone.utc)


def main(path: str) -> None:
    for line in open(path):
        job, runner, started, completed = line.rstrip("\n").split("\t")[:4]
        start, end = utc(started), utc(completed)
        window = [
            (start - dt.timedelta(seconds=10)).strftime(TIME),
            # The Worker exits a few seconds after the job completes.
            (end + dt.timedelta(seconds=30)).strftime(TIME),
        ]
        out = subprocess.run(
            ["nice", "-n19", "ionice", "-c3", "below", "dump", "process", "-b", window[0], "-e", window[1],
             "-f", "timestamp", "comm", "cgroup", "io.wbytes_per_sec", "-O", "csv"],
            capture_output=True, text=True, check=True,
        ).stdout
        total, samples, slots = 0.0, 0, set()
        for row in csv.reader(io.StringIO(out)):
            if len(row) < 4 or row[1] != "Runner.Worker" or SLOT not in row[2]:
                continue
            if not start.timestamp() < int(row[0]) <= end.timestamp() + 30:
                continue
            total += rate(row[3]) * SAMPLE_SECONDS
            samples += 1
            slots.add(row[2].split("/payload")[0].rsplit("/", 1)[-1])
        print(job, runner, started, completed, int(total), samples, ",".join(sorted(slots)), flush=True)


if __name__ == "__main__":
    main(sys.argv[1])
