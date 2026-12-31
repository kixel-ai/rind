"""Plans and runs one target's HOL Light units, in a process of its own.

usage: hol_batch.py plan DIR ARCH STEM... JOBS
       hol_batch.py run DIR ARCH UNIT... JOBS

`plan` inlines the target's base file into `DIR/<arch>-base.ml` and each proof
file `STEM` alone, as `hol.inline` does, and writes each unit, a proof file no
other one loads, to `DIR/<arch>-units/<unit>.ml` and a line of
`DIR/<arch>-units.txt`, its name then the proof files it loads, units in the
order of the `STEM`s.

`run` checks those units with s2n-bignum's `tools/proof_batch`: it compiles the
base into the worker, and each unit past the base into a plugin that changes to
the unit's directory under `DIR/<arch>-run`, runs, and checks its axioms, which
the worker runs in a child of its own, in that order, up to `JOBS` at once. A
unit whose child passed has its log at `DIR/<arch>-batch/logs/<unit>.log`. Two
canaries run with them and must fail, one reading an object file its directory
lacks and one adding an axiom, so a run passes only while the sandbox and the
axiom check hold: if either passes, it exits 3, and no unit's pass counts.
"""

from __future__ import annotations

import os
import resource
import shlex
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

# The canaries: what each must fail with.
READ, AXIOM = "canary_read", "canary_axiom"
MUST_FAIL = {READ: "No such file or directory", AXIOM: "check_axioms: ["}


class Batch:
    def __init__(self, directory, arch, jobs):
        # From `fork.tree`, which the caller checked out. Loaded here, so that a check can import this module for its path alone.
        sys.path.insert(0, ".tmp/upstream/s2n-bignum-fork/tools/proof_batch")
        import compiler
        import runner

        self.compiler, self.runner = compiler, runner
        self.directory, self.arch, self.jobs = Path(directory).resolve(), arch, jobs
        self.hol = Path(os.environ["HOLLIGHT_DIR"]).resolve()
        self.base = self.directory / f"{arch}-base.ml"
        self.units = self.directory / f"{arch}-units"
        self.listing = self.directory / f"{arch}-units.txt"

    def inline(self, source, dest):
        # In the run's directory, as `hol.inline` runs, since the load path starts at `.`.
        self.compiler.run(str(source), ["ocaml", self.hol / "inline_load.ml", source, dest], cwd=self.directory)
        return dest.read_text(errors="surrogateescape")

    def plan(self, stems):
        self.units.mkdir()
        self.listing.write_text("")
        if not stems:
            return
        inlined = self.directory / f"{self.arch}-inlined"
        inlined.mkdir()
        # The path `needs` finds each at, on the load path's first directory.
        generated, own, _ = os.environ["HOLLIGHT_LOAD_PATH"].split(":")
        proofs = {stem: path if os.path.isfile(path := f"{generated}/{self.arch}/{stem}.ml") else f"{own}/{self.arch}/{stem}.ml"
                  for stem in stems}
        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            base = pool.submit(self.inline, Path(os.environ["RIND_PROVE_HOL_BASE"]), self.base)
            texts = dict(zip(stems, pool.map(lambda stem: self.inline(Path(proofs[stem]), inlined / f"{stem}.ml"), stems), strict=True))
            base.result()
        # `inline_load.ml` marks each file it inlines with a comment of its path.
        loads = {stem: {other for other in stems if f"(* {proofs[other]} *)\n" in text} for stem, text in texts.items()}
        for stem in stems:
            if stem not in loads[stem]:
                sys.exit(f"admin/prove: {inlined / stem}.ml lacks inline_load.ml's mark of {proofs[stem]}")
            loads[stem].remove(stem)
        loaded = set().union(*loads.values())
        with open(self.listing, "w") as listing:
            for stem in stems:
                if stem not in loaded:
                    shutil.copy(inlined / f"{stem}.ml", self.units / f"{stem}.ml")
                    print(stem, *sorted(loads[stem]), file=listing)

    def run(self, names):
        """The exit status."""
        self.build = self.directory / f"{self.arch}-batch"
        self.build.mkdir()
        logs = self.build / "logs"
        env = dict(os.environ, HOLLIGHT_DIR=str(self.hol))
        pp = subprocess.check_output([self.hol / "hol.sh", "-pp"], text=True, env=env).strip()
        compile = ["ocamlopt.opt", "-linscan", "-w", "-a", "-pp", pp, "-I", self.hol, "-I", "+unix", "-I", self.build, "-c"]
        base = self.base.read_bytes()
        shutil.copy(self.base, self.build / "proof_base.ml")

        sources = []
        for name in names:
            suffix = self.compiler.split_prefix((self.units / f"{name}.ml").read_bytes(), base, pp)
            if suffix is None:
                sys.exit(f"admin/prove: {self.arch}'s unit {name} runs code before {os.environ['RIND_PROVE_HOL_BASE']}, "
                         "so it cannot share its base")
            sources.append((name, self.write_plugin(name, self.directory / f"{self.arch}-run" / name, suffix)))
        sources += self.canaries()

        start = time.monotonic()
        mapper = self.compiler.build_exporter(self.build)
        self.compiler.run("base", [*compile, "-ppx", shlex.quote(str(mapper)), self.build / "proof_base.ml"], env=env)
        print(f"Compiled {self.arch}'s base ({time.monotonic() - start:.0f} s)", flush=True)

        def compile_plugin(item):
            name, source = item
            start = time.monotonic()
            self.compiler.run(name, [*compile, source], env=env)
            plugin = source.with_suffix(".cmxs")
            self.compiler.run(name, ["ocamlopt", "-shared", "-I", self.hol, "-I", self.build, source.with_suffix(".cmx"), "-o", plugin])
            print(f"Compiled {name} ({time.monotonic() - start:.0f} s)", flush=True)
            return plugin, logs / f"{name}.log"

        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            tasks = list(pool.map(compile_plugin, sources))
        worker = self.runner.build_worker(self.build, self.hol)
        # The worker's own directory is empty, so a unit reads only its own.
        empty = self.directory / f"{self.arch}-worker"
        empty.mkdir()
        os.chdir(empty)
        start = time.monotonic()
        built = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        self.runner.run_batch(worker, tasks, self.jobs, logs / "base.log")
        # The largest resident set of any one process, the compilers' included.
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"Ran {self.arch}'s units in {time.monotonic() - start:.0f} s; peak RSS of one process: "
              + (f"{peak // 1024} MiB" if peak > built else f"at most {built // 1024} MiB, a compiler's"), flush=True)
        for name, expected in MUST_FAIL.items():
            partial = logs / f"{name}.log.partial"
            if (logs / f"{name}.log").exists() or not partial.exists() or expected not in partial.read_text(errors="replace"):
                print(f"admin/prove: the canary {name} did not fail with {expected!r}, so the check cannot be trusted", file=sys.stderr)
                return 3
            print(f"The canary {name} failed, as it must", flush=True)
        return 0 if all((logs / f"{name}.log").exists() for name in names) else 1

    def canaries(self):
        directory = self.directory / f"{self.arch}-run/canary"
        directory.mkdir(parents=True)
        # An object file that exists, which the canary's empty directory lacks.
        undeclared = next(path.relative_to(self.directory).as_posix() for sub in (self.arch, "arm")
                          for path in sorted((self.directory / sub).rglob("*")) if path.is_file())
        (directory / undeclared).parent.mkdir(parents=True)
        bodies = {READ: f"let _ = open_in_bin {ocaml_string(undeclared)};;".encode(), AXIOM: b"let _ = new_axiom `F`;;"}
        return [(name, self.write_plugin(name, directory, body)) for name, body in bodies.items()]

    def write_plugin(self, name, sandbox, body):
        """The plugin's source: the unit past the base, run in `sandbox`, then the
        footer `tools/build-proof.sh` ends each of s2n-bignum's proofs with, which
        `runner.py` checks."""
        # Prefixed, so no unit's module shares a name with one of HOL Light's.
        source = self.build / f"rind_{name}.ml"
        source.write_bytes(self.compiler.PRELUDE + b"open Proof_base;;\n"
                           + f"Sys.chdir {ocaml_string(sandbox)};;\n".encode()
                           + b"let rind_proof_start = Unix.gettimeofday ();;\n" + body + b"\n"
                           + b"Hol_lib.check_axioms ();;\n"
                           + b"let rind_proof_end = Unix.gettimeofday ();;\n"
                           + b'Printf.printf "Running time: %f sec, Start unixtime: %f, End unixtime: %f\\n" '
                           + b"(rind_proof_end -. rind_proof_start) rind_proof_start rind_proof_end;;\n")
        return source


def ocaml_string(text):
    return '"' + str(text).replace("\\", "\\\\").replace('"', '\\"') + '"'


if __name__ == "__main__":
    mode, directory, arch, *names, jobs = sys.argv[1:]
    batch = Batch(directory, arch, int(jobs))
    sys.exit(batch.plan(names) if mode == "plan" else batch.run(names))
