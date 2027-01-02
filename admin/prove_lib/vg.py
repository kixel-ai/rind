"""`admin/prove vg`: pyca/verified-garbage's code, and rind's use of it, against
VG's Lean models and this CPU."""

from __future__ import annotations

import os
import platform
import shutil
import subprocess
from pathlib import Path

from prove_lib import asm, host, isa, lake
from prove_lib.host import OUT, Failed, capture, python, run
from prove_lib.lake import VG
from prove_lib.replay import Certificates, arm_pilot

DIR = OUT / "vg"
UPSTREAM = Path(".tmp/upstream/verified-garbage")
FLAG_CASES = Path("proofs/hol-light/x86_flag_cases.tsv")
# A fixed number, each seeded from its index, so a seed gives the same cases on
# every machine.
PARTS = 16
EMULATORS = {"x86_64": ["sde", "-future", "--"], "aarch64": ["qemu-aarch64", "-cpu", "max,sve-default-vector-length=16"]}
FAULTS = {"x86_64": "mov rax, QWORD PTR [rbx]", "aarch64": "ldr x0, [x1]"}


def main(options):
    """Check pyca/verified-garbage's (VG's) code for this CPU's target against VG's
    Lean models, so a theorem of VG's about a routine rind vendors from it is about
    rind's machine code.

    `admin/import-vg-models --check` checks that `proofs/verified-garbage` holds
    VG's models at its REV with rind's BTR correction; `admin/vg-binding` that each
    routine rind vendors has a generated binding or is listed as uncovered;
    `admin/vg-bytes` that VG's machine code, and each routine rind vendors, is the
    text VG's proofs are about; and the cosimulation, which runs each distinct
    instruction of VG's code, for `VG_COSIM_CASES` random states each from the seed
    `VG_COSIM_SEED` plus directed x86_64 cases, on this CPU, or where it lacks a
    required feature, under Intel SDE or qemu-aarch64. It checks every end state is
    the one VG's model gives; also each instruction of the functions rind proves in
    its own extension of that model (`proofs/verified-garbage/RindIsa/`).
    """
    arch = platform.machine()
    if options.update_inventory and arch != "x86_64":
        raise Failed("vg --update-inventory requires an x86_64 host")
    if arch not in EMULATORS:
        raise Failed("vg needs an x86_64 or aarch64 CPU")
    certificates = Certificates() if arch == "aarch64" else None
    run(["admin/import-vg-models", "--tables"])
    host.hold("vg")
    host.fresh(DIR)
    run(["admin/upstream", "verified-garbage"])
    run(["admin/import-vg-models", "--check", UPSTREAM])
    run(["admin/vg-binding", UPSTREAM])
    run(["admin/test-vg-binding", UPSTREAM])
    # `lake build` alone builds only the default target (vg-cosim). `rind-asm`
    # prints the drop certificates that admin/drop-cosim checks. `AvxIfma` holds
    # the proofs that rind's AVX-IFMA re-encoding of VG's X25519 meets VG's
    # contract from VG's theorem, which `AvxIfma.Axioms` pins to Lean's standard
    # axioms.
    host.hold("lake")
    lake.build(["vg-cosim", "vg-print", "rind-asm", "AvxIfma"], cwd=VG)
    lake.olean_audit(["AvxIfma:modules", "Cosim.Main", "Cosim.PrintMain"], cwd=VG)
    # A subsequent proof invocation refreshes the Lake build tree. Retain
    # the audited executables under the VG lock through the last cosim.
    for name in ("vg-cosim", "vg-print", "rind-asm"):
        shutil.copy(isa.BIN / name, DIR / name)
    host.release("lake")
    failed = False
    if arch == "x86_64":
        # A changed fixture fails the run after the CPU cosimulation, rather than
        # before it. Copy this file to `proofs/hol-light/` once the models' change
        # is meant.
        cases = DIR / "x86_flag_cases.tsv"
        run([DIR / "vg-cosim", "--hol-flags", cases])
        failed |= bool(host.status_of(["diff", "-u", FLAG_CASES, cases]))
    host.hold("scratch")
    build = check_bytes(arch)
    check_drops(build)
    host.release("scratch")
    if arch == "aarch64":
        host.hold_lean_host()
        host.hold("lake")
        arm_pilot(options, certificates)
        host.release("lake")
        host.release_lean_host()
        inventory = DIR / "inventory.txt"
        write(inventory, [DIR / "vg-cosim", "aarch64", "--inventory", DIR / "imported.tsv"])
        host.compare(VG / "Cosim/aarch64-inventory.txt", inventory)
    runner = DIR / "runner"
    run(["rustc", "--edition", "2024", "-O", "-o", runner, "admin/vg-cosim-runner.rs"])
    under = {"CPU": [runner], "emulator": [*EMULATORS[arch], runner]}
    check_fault(arch, under)
    if arch == "x86_64":
        run(["admin/test-vg-cosim", DIR / "vg-cosim"])
    features = [capture([*command, "--features"]) for command in under.values()]
    failed |= cosimulate(arch, features, list(under.values()))
    # Cosimulate all of VG, but record only the forms rind runs. Only an explicit
    # update after successful cosimulation records CPU or SDE.
    if arch == "x86_64" and not failed:
        forms = DIR / "x86_64-forms.tsv"
        write(forms, [DIR / "vg-cosim", "x86_64", "--inventory", DIR / "imported.tsv"])
        python("admin/x86-inventory", "update" if options.update_inventory else "check", forms, *features)
    if failed:
        raise Failed()


def write(path, command):
    path.write_bytes(capture(command, text=False))


def check_bytes(arch):
    printer = DIR / "vg-print"
    # The text of each root Rind.VgAudit binds to its proof, which
    # `admin/vg-bytes` checks is VG's assembly (so VG's printer is trusted to
    # print that `Prog` as it does, which it does not check).
    write(DIR / "progs.txt", [printer, arch])
    programs = ["--progs", DIR / "progs.txt"]
    # And of the code rind runs with AVX-IFMA, which `admin/vg-bytes` checks
    # `rind/src/low/x86_64/avx_ifma/` against, and whose VEX `vpmadd52luq` and
    # `vpmadd52huq` the cosimulation runs.
    if arch == "x86_64":
        write(DIR / "vex.txt", [printer, "x86_64-vex"])
        programs += ["--vex-progs", DIR / "vex.txt"]
    build = asm.Build(arch).make()
    run(["admin/vg-bytes", UPSTREAM, arch, DIR, *programs, "--smoke", "--rind", *build.objects()])
    return build


def check_drops(build):
    """The drop certificates' cosimulation: run the release drop glue on real
    values, on the CPU and under the emulator, and match each drop's memory
    effects to a path of its certificate."""
    arch, runner = build.arch, DIR / "drop-runner"
    isa.drop_glue_object(build, DIR / "drop-glue.o")
    write(DIR / "drops.txt", [DIR / "rind-asm", "drops", arch])
    run(["rustc", "--edition", "2024", "-O", "--target", asm.triple(arch), "--extern", f"rind={build.rlib}",
         "-L", f"dependency={build.deps}", "-C", f"link-arg={DIR / 'drop-glue.o'}", "admin/drop-cosim.rs", "-o", runner])
    write(DIR / "drops-cpu.txt", [runner])
    write(DIR / "drops-emulated.txt", [*EMULATORS[arch], runner])
    python("admin/drop-cosim", DIR / "drops.txt", DIR / "drops-cpu.txt", DIR / "drops-emulated.txt")


def check_fault(arch, under):
    """A case that faults must name its instruction and fail the run, on the CPU
    and under the emulator."""
    want = f"vg-cosim-runner: the CPU faulted (signal 11) in {FAULTS[arch]}"
    for name, command in under.items():
        process = host.start([*command, "--fault-test"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        said = process.communicate()[0].rstrip("\n")
        if (status := host.finish(process)) != 1 or said != want:
            raise Failed(f"the runner's fault test on the {name} exited {status} with: {said}")


def cosimulate(arch, features, runners):
    """Whether any part failed: the groups split into `PARTS`, then rind's own."""
    run(["split", "-n", f"l/{PARTS}", "-d", "-a", "2", DIR / "groups.tsv", DIR / "part."])
    parts = [DIR / f"part.{number:02d}" for number in range(PARTS)]
    cases, seed = os.environ.get("VG_COSIM_CASES") or "4", int(os.environ.get("VG_COSIM_SEED") or 1)

    def check(number, part):
        # Stream each part straight to its runners. Directed images alone take
        # 12.5 MB per x86_64 instruction. Wait for both readers even on failure so
        # a mismatch or a CPU fault fails the job as surely as a generator error.
        readers = [host.start(runner, stdin=subprocess.PIPE) for runner in runners]
        fds = [reader.stdin.fileno() for reader in readers]
        streams = [value for feature, fd in zip(features, fds, strict=True) for value in (feature, f"/dev/fd/{fd}")]
        # Only the generator may hold the readers' ends, or they never close.
        status = host.status_of([DIR / "vg-cosim", arch, part, cases, seed * PARTS + number, *streams],
                                isolated=True, pass_fds=[*fds, *host.locks()])
        for reader in readers:
            reader.stdin.close()
        if status or any([host.finish(reader) for reader in readers]):
            raise Failed(f"cosimulating {part} failed")

    calls = [lambda number=number, part=part: check(number, part) for number, part in enumerate([*parts, "--rind"])]
    errors = [error for error in host.together(len(calls), calls, keep_going=True) if error]
    for error in errors:
        host.say(str(error))
    return bool(errors)

