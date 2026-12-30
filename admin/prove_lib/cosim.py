"""`admin/prove cosim`: the CPU models HOL Light's proofs rest on, against CPUs."""

from __future__ import annotations

import collections
import os
import platform
import re
import threading
import time
from pathlib import Path

from prove_lib import hol, host
from prove_lib.host import OUT, ROOT, Failed, run
from prove_lib.keys import Job

DIR = OUT / "cosim"
SHARDS = 4
# Random AArch32 instructions, after the directed ones.
CASES = 1500
# Rounds of rind's additions to the x86 model.
ROUNDS = 20
FLAG_CASES = Path("proofs/hol-light/x86_flag_cases.tsv")
FLAG_COVERAGE = Path("proofs/hol-light/x86_flag_coverage.tsv")
AARCH32 = hol.FORK / "aarch32/proofs"
PROGRAMS = ("aarch32", "cosim", "flags")

INPUTS = ("admin/upstream",)


def job():
    """What the key of a campaign covers beside the programs it runs."""
    return Job("cosim", "cosim", INPUTS)


def main(options):
    """Cosimulate the fork's AArch32 model in `aarch32/` against qemu-arm, for
    `CASES` random instructions after its directed ones, with
    `aarch32/proofs/simulator.ml` and the executor `cosim_runner.c`, which this
    builds as a static armv7 program. Then cosimulate rind's additions to
    s2n-bignum's x86 model against this CPU with the fork's
    `x86/proofs/rind_cosim.ml`, on s2n-bignum's simulator, whose executor
    assembles each case with the C toolchain. The simulator's list of s2n-bignum's
    own instructions is empty, so the one case of s2n-bignum's own campaign that
    loading it runs is one of those it adds by hand. The SHA extensions'
    instructions run only where the CPU has them.

    First, four single-threaded shards replay the fixed Lean cases on the pinned
    upstream x86 model, alone on the runner's CPUs, each capped at 10 minutes of
    CPU time (about 90 seconds each on an idle 24-CPU machine). Then the two CPU
    campaigns each run in four single-threaded shards, all eight sharing the
    runner's four CPUs. The AArch32 directed cases run in its first shard.
    """
    host.hold("cosim")
    run(["admin/upstream", "s2n-bignum"])
    host.fresh(DIR)
    inline_programs()
    flags = FLAG_CASES.read_text().splitlines(keepends=True)
    check_coverage(flags)
    cpu = Cpu()
    (DIR / "cpu").write_text(f"sha={int(cpu.sha)} zmm={int(cpu.zmm)} expect={cpu.asked}\n")
    job().save(
        [*(DIR / f"{name}-inlined.ml" for name in PROGRAMS), FLAG_CASES, FLAG_COVERAGE, DIR / "generated", DIR / "cpu"], options)
    if options.key_only:
        return
    if platform.machine() != "x86_64" or "avx2" not in cpu.features:
        raise Failed("cosim needs an x86_64 CPU with AVX2")
    run(["armv7-linux-gnueabihf-gcc", "-O2", "-marm", "-march=armv7-a", "-ffreestanding", "-fno-stack-protector",
         "-fomit-frame-pointer", "-nostdlib", "-static", "-Wall", "-Wextra", "-Werror", "-Wl,--no-warn-rwx-segments",
         "-o", DIR / "aarch32-runner", AARCH32 / "cosim_runner.c", AARCH32 / "cosim_start.S", "-lgcc"])
    for name in PROGRAMS:
        hol.compile(DIR, name)
    try:
        replay_flags(flags)
        campaigns(cpu)
    except BaseException:
        host.stop_all()
        raise
    finally:
        # So a run that failed or ran out of time shows each shard's seed and progress.
        print_logs()


def inline_programs():
    (DIR / "tmp").mkdir()
    instructions = DIR / "generated/x86/x86-insns.ml"
    instructions.parent.mkdir(parents=True)
    instructions.write_text("let iclasses_regreg = [];;\nlet iclasses_simplemem = [];;\n")
    for name, program, upstream in (("aarch32", "aarch32/proofs/simulator.ml", None), ("cosim", "x86/proofs/rind_cosim.ml", None),
                                    ("flags", "x86_flag_definedness.ml", ROOT / ".tmp/upstream/s2n-bignum")):
        (DIR / f"{name}.ml").write_text(f'loadt "{program}";;\n')
        hol.inline(DIR, name, upstream)


def check_coverage(flags):
    """Pin counts too, so losing a form under an existing mnemonic (MOV immediate,
    for instance) cannot silently shrink the replay."""
    if len(flags) < SHARDS:
        raise Failed(f"invalid HOL fixture size: {len(flags)}")
    counts = collections.Counter("\t".join(line.rstrip("\n").split("\t")[:2]) for line in flags)
    (DIR / "flags.coverage").write_text("".join(sorted(f"{form}\t{count}\n" for form, count in counts.items())))
    host.compare(FLAG_COVERAGE, DIR / "flags.coverage")


class Cpu:
    """What this run checks, which is part of the result: whether the SHA
    extensions' instructions run, whether s2n-bignum's executor compares the whole
    ZMM and opmask registers, as it does with AVX-512F and AVX-512BW, or the YMM
    ones, and which features the caller demands of the executor."""

    def __init__(self):
        self.features = set(re.findall(r"\w+", Path("/proc/cpuinfo").read_text()))
        self.sha = "sha_ni" in self.features
        self.zmm = {"avx512f", "avx512bw"} <= self.features
        self.asked = os.environ.get("COSIM_EXPECT_FEATURES", "")
        # The executor picks its layout from its own probe, so a run keyed zmm=1
        # demands, beside any the caller set, the features that make it compare
        # the whole ZMM state.
        # `zmm` in the key covers what this adds.
        self.expect = ",".join(filter(None, [self.asked, "avx512f,avx512bw" if self.zmm else ""]))


def share(total, shard):
    """`shard`'s share of `total`: the first shards take what does not divide evenly."""
    return total // SHARDS + (shard < total % SHARDS)


def replay_flags(flags):
    shards = {}
    for shard in range(SHARDS):
        cases = DIR / f"flags.{shard}.tsv"
        cases.write_text("".join(flags[shard::SHARDS]))
        # A CPU-time limit, unlike a wall-clock one, does not depend on what
        # else the runner is doing.
        shards[f"HOL flags {shard}"] = Shard(
            ["bash", "-c", 'ulimit -t 600 && exec "$@"', "bash", DIR / "flags.native", cases],
            DIR / f"flags.{shard}.log", f"Finished HOL flag comparison: {share(len(flags), shard)} cases", stderr=True)
    run_shards(shards)


def campaigns(cpu):
    root, shards = ROOT / DIR, {}
    for shard in range(SHARDS):
        shards[f"aarch32 {shard}"] = Shard(
            ["./aarch32.native"], DIR / f"aarch32.{shard}.log",
            f"Finished AArch32 cosimulation testing: {share(CASES, shard)} cases", {
                **({"RIND_AARCH32_DIRECTED": "0"} if shard else {}),
                "S2N_BIGNUM_SEMATEST_CASES": share(CASES, shard), "S2N_BIGNUM_SEMATEST_SECONDS": 1800,
                "RIND_AARCH32_EXECUTOR": f"qemu-arm -cpu max {root}/aarch32-runner"})
        scratch = root / f"tmp/{shard}"
        scratch.mkdir(parents=True)
        shards[f"x86 {shard}"] = Shard(["./cosim.native"], DIR / f"x86.{shard}.log", None, {
            "TMPDIR": scratch, "S2N_BIGNUM_SEMATEST_CASES": 1, "RIND_COSIM_SHA": int(cpu.sha),
            "RIND_COSIM_ROUNDS": share(ROUNDS, shard), "COSIM_EXPECT_FEATURES": cpu.expect,
            "S2N_BIGNUM_X86_64_EXECUTOR": f"{ROOT / hol.FORK}/tools/simulate-persistent x86"})
    run_shards(shards)


class Shard:
    """A command, its log, and the line the log has once every case ran. A
    campaign stops early at its time limit, so a shard that checked fewer cases
    than it was given fails."""

    def __init__(self, command, log, finished, environment=None, stderr=False):
        self.command, self.log, self.finished, self.stderr = command, log, finished, stderr
        self.environment = environment

    def run(self):
        options = {}
        if self.environment is not None:
            options = dict(cwd=DIR, env={**os.environ, **{name: str(value) for name, value in self.environment.items()}})
        with open(self.log, "wb") as log:
            return host.status_of(self.command, stdout=log, stderr=log if self.stderr else None, **options)


def run_shards(shards):
    """Run every shard at once and to its end, and fail if any did."""
    start, recording, failed = time.monotonic(), threading.Lock(), []

    def watch(name, shard):
        status = shard.run()
        with recording, open(DIR / "times", "a") as times:
            print(f"cosim: {name} exited {status} after {time.monotonic() - start:.0f} s", file=times)
            if status:
                failed.append(name)

    for error in host.together(len(shards), [lambda item=item: watch(*item) for item in shards.items()], keep_going=True):
        if error:
            raise error
    failed += [f"{name} checked too few cases" for name, shard in shards.items()
               if shard.finished and shard.finished not in shard.log.read_text(errors="replace").splitlines()]
    if failed:
        raise Failed(f"cosim failed: {' '.join(failed)}")


NOISE = re.compile(r"^(OK: |Stepping to state|CPU time)")


def print_logs():
    for log in sorted(DIR.glob("aarch32.*.log")):
        print(*(line for line in lines(log) if not NOISE.match(line)), sep="\n")
    for log in sorted(DIR.glob("x86.*.log")):
        print(*lines(log), sep="\n")
    for log in sorted(DIR.glob("flags.*.log")):
        print(log, *lines(log)[-12:], sep="\n")
    if (DIR / "times").exists():
        print((DIR / "times").read_text(), end="", flush=True)


def lines(path):
    return path.read_text(errors="replace").splitlines()
