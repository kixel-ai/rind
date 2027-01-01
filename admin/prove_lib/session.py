"""`admin/prove session`: a HOL Light session for developing a proof."""

from __future__ import annotations

import fcntl
import os
import platform
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from prove_lib import fork, hol, host
from prove_lib.hol import BASE, ocaml_string
from prove_lib.host import CACHE, OUT, ROOT, Failed, capture, say

IMAGES = CACHE / "hol-light"
CHECKPOINTED = "Computation was checkpointed and killed."


def main(options):
    """Start a HOL Light session for a target in which a proof in
    `proofs/hol-light/<arch>/` loads as `admin/prove hol-light` compiles it: the
    target's base file loaded, on `hol.load_path`, in a directory of its own
    holding the object code `Catalog.write_objects` writes for the proofs to read,
    all of them, so unlike `admin/prove hol-light` it lets a proof read a file
    `objects.txt` does not say it reads.

    With a file, it loads the file and exits, failing if any of it fails;
    otherwise it reads OCaml from stdin. Loading the base file takes minutes, so
    the session restores an image `image` checkpointed after it, in under a
    second. It holds `scratch` only while it prepares, so it runs beside other
    sessions and proof runs.

    It needs an x86_64 host, whatever the target is. See UPSTREAM.md, "DMTCP
    cannot checkpoint HOL Light on aarch64".
    """
    system = platform.system(), platform.machine()
    if system != ("Linux", "x86_64"):
        raise Failed("session requires x86_64 Linux, whatever the proof's target (DMTCP cannot checkpoint HOL Light on "
                     f"{' '.join(system)})", 2)
    host.hold("scratch")
    with tempfile.TemporaryDirectory(prefix="session.", dir=ROOT / OUT) as directory:
        directory = Path(directory)
        hol.Catalog(options.arch).write_objects(directory / options.arch)
        restored = image(options.arch)
        host.release("scratch")
        if status := interact(restored, directory, options.file):
            raise Failed(status=status)


def interact(restored, directory, file):
    """The exit status of a session in `directory`."""
    # The image keeps the load path it was built with, so this rebinds it to
    # this worktree's, in `hol.load_path`'s order.
    setup = (f'load_path := ["."; "$"; {ocaml_string(ROOT / "proofs/hol-light")}; {ocaml_string(ROOT / fork.tree())}];;'
             f" Sys.chdir {ocaml_string(directory)};;")
    # HOL Light colors what it prints, which only a terminal shows.
    if not sys.stdout.isatty():
        setup += " set_color_printer false;;"
    setup += "\n"
    if file:
        setup += f"let () = try loadt {ocaml_string(file)}; exit 0 with e -> print_endline (Printexc.to_string e); exit 1;;\n"
    # A Ctrl-C interrupts the OCaml that runs, not this run, which must outlive
    # the session. A handler, since a process inherits an ignored signal.
    signal.signal(signal.SIGINT, lambda *_: None)
    reading, writing = os.pipe()
    # A session never checkpoints itself: `--interval 0` overrides any
    # `DMTCP_CHECKPOINT_INTERVAL`, and a checkpoint would go to its own
    # directory rather than over the shared image.
    process = host.start(["dmtcp_restart", "--new-coordinator", "--coord-port", "0", "--interval", "0", "--ckptdir",
                          directory / "ckpt", "--quiet", *sorted((restored / "ckpt").glob("ckpt_*.dmtcp"))], stdin=reading)
    os.close(reading)
    forwarder = None
    with open(writing, "wb", buffering=0) as stdin:
        try:
            stdin.write(setup.encode())
            if not file:
                forwarder = host.start(["sh", "-c", "trap '' INT; exec cat"], stdout=stdin)
        except BrokenPipeError:
            pass  # Its status says why it exited.
    status = host.finish(process)
    if forwarder:
        # It may still be waiting on a terminal.
        forwarder.kill()
        host.finish(forwarder)
    return status


def image(arch):
    """The directory of the image a session restores for `arch`: HOL Light,
    checkpointed by DMTCP once the target's base file has loaded.

    It builds the image unless one has the same inputs: HOL Light, DMTCP, the
    kernel, whose vDSO DMTCP checks on restore, and the base and changes of the
    fork of s2n-bignum, since the image holds the files the base file loads. Images live
    outside the worktree, so worktrees on the same inputs share one, and building
    one removes those of `arch` no session has used in a week.
    """
    base = BASE[arch]
    marker = f"rind: {base} loaded"
    # The base file's `loads "update_database.ml"` is skipped, as HOL Light's
    # `inline_load.ml` skips it for `hol.inline`. An error in a file `needs`
    # loads only prints and returns unless `use_file_raise_failure` is set, so
    # the marker prints only once the base file has loaded without one. The line
    # this reads is `exit 1;;`, which the toplevel reads instead when any phrase
    # fails, so a failed load exits rather than waiting to be checkpointed.
    init = (f'#use "hol.ml";;\nuse_file_raise_failure := true;;\n'
            f'let loads s = if s <> "update_database.ml" then loads s;;\n'
            f'let () = needs "{base}"; ignore (input_line stdin); Gc.compact (); print_endline "{marker}";;\n')
    dmtcp = shutil.which("dmtcp_restart")
    if not dmtcp:
        raise Failed("no dmtcp_restart on PATH; run in the flake's hol-light shell")
    key = host.sha256("\n".join([str(hol.home()), dmtcp, platform.release(), init, host.files_hash([fork.FORK, "admin/upstream"])]))
    found = IMAGES / f"{arch}-{key[:16]}"
    lock = host.open_lock(IMAGES / f"{found.name}.lock", inherited=False)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not found.is_dir():
            evict(arch)
            build(found, init, marker)
        # Marks the image used while it is locked, so `evict` keeps it.
        os.utime(found)
    finally:
        os.close(lock)
    return found


def build(dest, init, marker):
    directory = host.fresh(f"{dest}.build")
    log = directory / "log"
    (directory / "init.ml").write_text(init)
    say(f"loading {marker.split()[1]} into a HOL Light image, logging to {log}")
    # HOL Light holds its stdin open for writing itself, so it never reads an end
    # of file, and a session the checkpoint did not kill is killed here.
    fifo = directory / "stdin"
    os.mkfifo(fifo)
    writing = os.open(fifo, os.O_RDWR)
    reading = os.open(fifo, os.O_RDONLY)
    os.write(writing, b"exit 1;;\n")
    # The only checkpoint is the one taken here, after the marker: `--interval 0`
    # overrides any `DMTCP_CHECKPOINT_INTERVAL`. HOL Light holds none of this
    # run's locks.
    process = host.start(
        ["dmtcp_launch", "--new-coordinator", "--coord-port", "0", "--port-file", "port", "--interval", "0", "--no-gzip",
         "--ckptdir", "ckpt", "hol_light"], isolated=True, pass_fds=[writing], cwd=directory, stdin=reading, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, errors="replace",
        env=dict(os.environ, HOL_ML_PATH="init.ml", LINE_EDITOR="exec", HOLLIGHT_LOAD_PATH=str(ROOT / fork.tree())))
    os.close(reading)
    message = ""
    with open(log, "w") as output:
        for line in process.stdout:
            output.write(line)
            output.flush()
            if line.rstrip("\n").endswith(marker):
                # `dmtcp_command --kcheckpoint` exits 2 once it has checkpointed
                # and killed the session and prints the same when the session died
                # instead, so the image file, once the session has exited, says
                # whether it succeeded. See UPSTREAM.md, "dmtcp_command fails a
                # checkpoint that succeeds".
                message = capture(["dmtcp_command", "--coord-port", (directory / "port").read_text().strip(), "--kcheckpoint"],
                                  check=False, stderr=subprocess.STDOUT)
                if message != CHECKPOINTED:
                    process.terminate()
    # HOL Light exits nonzero whether it failed or was checkpointed.
    host.finish(process)
    os.close(writing)
    if message != CHECKPOINTED or not list((directory / "ckpt").glob("ckpt_*.dmtcp")):
        print(*log.read_text().splitlines()[-20:], sep="\n", file=sys.stderr)
        raise Failed(f"HOL Light did not load {marker.split()[1]} and checkpoint ({message or 'no marker'}); see {log}")
    (directory / "port").unlink()
    fifo.unlink()
    directory.rename(dest)


def evict(arch):
    """Remove the images of `arch`, and the builds of them left by a failed run,
    that no session has used in a week, each only while its lock is free. Lock
    files stay, since removing one a session holds would let another lock a new
    file of the same name."""
    def unused(path):
        return path.exists() and time.time() - path.stat().st_mtime > 8 * 86400

    for entry in IMAGES.glob(f"{arch}-*"):
        if entry.name.endswith(".lock") or not unused(entry):
            continue
        lock = host.open_lock(IMAGES / f"{entry.name.removesuffix('.build')}.lock", inherited=False)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            if unused(entry):
                host.remove(entry)
        except BlockingIOError:
            pass
        finally:
            os.close(lock)
