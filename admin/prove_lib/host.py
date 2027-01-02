"""The processes, locks and memory a proof run shares with this host's others."""

from __future__ import annotations

import fcntl
import hashlib
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from contextlib import suppress
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEVNULL = subprocess.DEVNULL
# Relative to the checkout, which every command runs in unless it says otherwise.
OUT = Path(".tmp/prove")
# Where the translations and copies go, which Lake reads as `RindGenerated`.
GENERATED = Path("proofs/.generated")
CACHE = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "rind"
START = time.monotonic()


class Failed(Exception):
    """Ends the run with `status`, after `message` if it has one."""

    def __init__(self, message="", status=1):
        super().__init__(message)
        self.status = status


def say(message):
    print(f"admin/prove: {message}", file=sys.stderr, flush=True)


# ------------------------------------------------------------------ processes

# Every process this run started that may still run, and whether the run is
# ending, after which none starts.
running: set[subprocess.Popen] = set()
stopping = False
registry = threading.Lock()


def start(args, isolated=False, **options):
    """Start a process this run stops with everything it started, should the
    run end first. It inherits the locks `hold` takes, so once a hard kill ends
    the run alone, a retry still waits for what it left writing, unless
    `isolated`."""
    sys.stdout.flush()
    with registry:
        if stopping:
            raise Failed(status=1)
        try:
            process = subprocess.Popen([str(arg) for arg in args], close_fds=isolated, **options)
        except FileNotFoundError as error:
            raise Failed(f"cannot run {args[0]}: {error.strerror}", 127) from None
        running.add(process)
    return process


def finish(process):
    """The exit status of a process `start` started, as a shell gives it."""
    status = process.wait()
    with registry:
        running.discard(process)
    return 128 - status if status < 0 else status


def status_of(args, **options):
    """Run a command and return its exit status."""
    return finish(start(args, **options))


def run(args, **options):
    """Run a command, failing with its exit status if it fails."""
    if status := status_of(args, **options):
        raise Failed(f"{shown(args)} exited {status}", status)


def shown(args):
    text = " ".join("python3" if arg == sys.executable else str(arg) for arg in args)
    return text if len(text) <= 200 else f"{text[:200]}..."


def capture(args, *, input=None, text=True, check=True, **options):
    """Run a command and return its standard output, less the last newlines
    where it is text."""
    process = start(args, stdout=subprocess.PIPE, stdin=subprocess.PIPE if input is not None else None, text=text, **options)
    # If a signal interrupts communicate, leave the child registered for
    # stop_all. Waiting here would block the very cleanup that ends it.
    output, _ = process.communicate(input)
    status = finish(process)
    if check and status:
        raise Failed(f"{shown(args)} exited {status}", status)
    return output.rstrip("\n") if text else output


def python(*args, **options):
    run([sys.executable, *args], **options)


def processes():
    """Every process's parent, state and start time, by its id. An id whose start
    time changed is another process. Linux's come from /proc, not from a `ps` that
    a signal to this run's process group could also kill."""
    found = {}
    if platform.system() == "Linux":
        for entry in filter(str.isdigit, os.listdir("/proc")):
            # One may exit at any point of this.
            with suppress(FileNotFoundError, ProcessLookupError):
                # Its name may hold spaces and parentheses.
                fields = Path("/proc", entry, "stat").read_bytes().rpartition(b")")[2].split()
                found[int(entry)] = int(fields[1]), fields[0].decode(), fields[19].decode()
        return found
    listing = subprocess.run(["ps", "-Ao", "pid=,ppid=,state=,lstart="], capture_output=True, text=True, check=True).stdout
    for line in listing.splitlines():
        pid, parent, state, started = line.split(None, 3)
        found[int(pid)] = int(parent), state[0], started
    return found


def stop_tree(pid, number, stopped):
    """Send `number` to process `pid` and everything it started, and record in
    `stopped` when each started. Each is stopped before its children are listed, so
    none starts another, and resumed once it has the signal pending, or a lock it
    inherited would stay held."""
    try:
        os.kill(pid, signal.SIGSTOP)
    except ProcessLookupError:
        return
    try:
        listing = processes()
        if pid in listing:
            stopped[pid] = listing[pid][2]
        for child in [child for child, (parent, *_) in listing.items() if parent == pid]:
            stop_tree(child, number, stopped)
    finally:
        with suppress(ProcessLookupError):
            os.kill(pid, number)
            os.kill(pid, signal.SIGCONT)


# How long what a run stops has to clean up before it is killed, as for
# `docker stop`. Lean, Lake, and Cargo end at once.
GRACE = 10


def left_of(stopped, seconds):
    """Those of `stopped` that still run after up to `seconds`."""
    deadline = time.monotonic() + seconds
    while True:
        listing = processes()
        left = [pid for pid, started in stopped.items()
                if pid in listing and listing[pid][2] == started and listing[pid][1] != "Z"]
        if not left or time.monotonic() >= deadline:
            return left
        time.sleep(0.05)


def stop_all():
    """Stop every process this run started and wait for them, so none outlives it
    holding a lock it inherited. Kill those that ignore it."""
    global stopping
    # A second signal must not end this before every process has its own.
    for number in (*ENDING, signal.SIGUSR1):
        signal.signal(number, lambda *_: None)
    with registry:
        stopping = True
        started = list(running)
    stopped = {}
    for child, (parent, *_) in processes().items():
        # The budget's process sees this run end.
        if parent == os.getpid() and (budget is None or child != budget.pid):
            stop_tree(child, signal.SIGTERM, stopped)
    killed = {}
    for pid in left_of(stopped, GRACE):
        stop_tree(pid, signal.SIGKILL, killed)
    for process in started:
        process.wait()
    left_of(killed, GRACE)


ENDING = (signal.SIGHUP, signal.SIGINT, signal.SIGQUIT, signal.SIGTERM)


def on_signals():
    """End the run with a shell's status for each signal that would, once
    `stop_all` has stopped what it started."""
    def end(number, _):
        raise Failed(status=128 + number)

    for number in ENDING:
        signal.signal(number, end)


def together(slots, calls, keep_going=False):
    """Run each of `calls`, up to `slots` at once, starting them in order.
    Return each one's error, or None, in that order. Once one fails, no more
    start unless `keep_going`, and each left unstarted has None too."""
    errors = [None] * len(calls)
    order, failed = iter(enumerate(calls)), threading.Event()
    turn = threading.Lock()

    def work():
        while keep_going or not failed.is_set():
            with turn:
                item = next(order, None)
            if item is None:
                return
            try:
                item[1]()
            except Exception as error:  # noqa: BLE001 - the caller reports it.
                errors[item[0]] = error
                failed.set()

    workers = [threading.Thread(target=work, daemon=True) for _ in range(min(slots, len(calls)))]
    for worker in workers:
        worker.start()
    for worker in workers:
        worker.join()
    return errors


def each(slots, items, call):
    """`call` on each of `items`, up to `slots` at once, failing if any did."""
    items = list(items)
    for error in together(slots, [lambda item=item: call(item) for item in items]):
        if error:
            raise error


# --------------------------------------------------------------------- memory

COUNTS = ("RIND_PROVE_TRANSLATIONS", "RIND_PROVE_BUILD_THREADS", "RIND_PROVE_SLEAN_THREADS", "LEAN_NUM_THREADS",
          "RIND_PROVE_MAX_MEMORY_GIB", "RIND_PROVE_HOL_JOBS", "RIND_PROVE_BUDGET_MINUTES")


def check_counts():
    """Refuse a variable that sets a count but holds no positive integer."""
    for name in COUNTS:
        value = os.environ.get(name, "")
        if value and not re.fullmatch(r"[1-9][0-9]*", value):
            raise Failed(f"{name} must be a positive integer, not '{value}'", 2)
    if budget_minutes() >= 660:
        raise Failed("RIND_PROVE_BUDGET_MINUTES must be under 660, since `just prove` stops a run after 12 hours", 2)


def count(name, default):
    """The count the variable `name` sets, or else `default`'s."""
    value = os.environ.get(name)
    return int(value) if value else default() if callable(default) else default


def cpus():
    if hasattr(os, "sched_getaffinity"):
        return len(os.sched_getaffinity(0))
    return os.cpu_count() or 1


def memory_gib():
    """The whole GiB a phase may use: the live headroom (`admin/memory-budget
    --live`, which already reserves 1/8 for page cache and systemd-oomd), up to
    `RIND_PROVE_MAX_MEMORY_GIB`, so one proof on a large shared host cannot
    starve sibling builds."""
    live = int(capture([sys.executable, ROOT / "admin/memory-budget", "--live"])) >> 30
    return min(live, count("RIND_PROVE_MAX_MEMORY_GIB", 32))


def jobs_fitting(each, base, cap=None):
    """How many jobs of at most `each` GiB fit past a base of `base` GiB, no
    more than the CPUs or an optional measured `cap`."""
    limit = min(cpus(), cap or cpus())
    return max(1, min(limit, (memory_gib() - base) // each))


# ---------------------------------------------------------------------- locks

held: dict[str, int] = {}


def hold(name):
    """Take `.tmp/prove/<name>.lock`, waiting while another run in this worktree
    holds it, until `release` or exit. Taking it again reuses this run's
    descriptor, which holds it already rather than waiting on itself.

    `scratch` guards what every run and session rewrites: the asm build and its
    symbol index. `hol-light` and `cosim` guard their own directories for a
    whole run. `lean` guards its translation directories and generated Lean
    sources through the build. `lake` guards `proofs/.lake/build` from a build
    to the last command that reads it. Everything else a run writes is its own.
    """
    first = name not in held
    if first:
        held[name] = open_lock(ROOT / OUT / f"{name}.lock")
    fcntl.flock(held[name], fcntl.LOCK_EX)
    if first and name == "lake":
        # The elan cache may already hold untrusted mappings from a previous
        # sync. Keep all stock builds and the sibling slean cache outside it.
        import lean_cache
        os.environ["LAKE_CACHE_DIR"] = str(lean_cache.local_cache(ROOT / "proofs", CACHE))


def release(name):
    fcntl.flock(held[name], fcntl.LOCK_UN)


def locks():
    """The descriptors of the locks this run's processes inherit."""
    return [*held.values(), *([] if lean_slot is None else [lean_slot])]


def open_lock(path, inherited=True):
    path.parent.mkdir(parents=True, exist_ok=True)
    # Truncating renews its mtime.
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o666)
    os.set_inheritable(fd, inherited)
    return fd


# ------------------------------------------------------------------ Lean slots

lean_slot = None
# The most slots any host has, which `admin/memory-budget` lowers to what this one fits.
MAX_SLOTS = 16
# The process that ends this run at the end of its budget.
budget = None


def budget_minutes():
    """How long a local run may prove once it takes its Lean slot: 4 hours, twice
    a cold `lean` run on azure-x64 and the longest deadline `quest gate` gives a
    command on its own."""
    return count("RIND_PROVE_BUDGET_MINUTES", 240)


def start_lean_budget():
    """Start that budget, once a slot. At its end `admin/memory-budget --lean-budget`
    signals this run to stop its commands and exit 124, unlike a failed proof."""
    global budget
    if budget:
        return
    minutes = budget_minutes()

    def timed_out(*_):
        raise Failed(f"timed out while proving, {minutes} minutes after taking its Lean slot; "
                     "this is not a proof failure (RIND_PROVE_BUDGET_MINUTES sets the budget)", 124)

    signal.signal(signal.SIGUSR1, timed_out)
    # Not one of the processes this run stops: it ends with this run.
    budget = subprocess.Popen(
        [sys.executable, str(ROOT / "admin/memory-budget"), "--lean-budget", str(minutes), str(os.getpid())],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)


def stop_lean_budget():
    """End that budget, so it neither stops what follows the slot nor covers for
    the next slot's."""
    global budget
    if budget is None:
        return
    # It may signal until it is gone. Not SIG_IGN, which a command would inherit.
    signal.signal(signal.SIGUSR1, lambda *_: None)
    # On SIGTERM it would report that the run was stopped from outside.
    budget.kill()
    budget.wait()
    budget = None


def hold_lean_host():
    """Bound the heavy local Lean phases across one user's concurrent checkouts:
    one at a time, or on Linux up to `MAX_SLOTS` as CPUs, RAM and cgroup limits
    allow.

    Only the head of lean-queue.lock may take a slot beyond lean.lock, which
    older checkouts also hold. We count those holders, but an older script
    starting later cannot check slots it does not know about, such as those past
    lean-8.lock, so a run takes the lowest free one. Rebase such checkouts
    before mixing them on a large host. CI skips these locks so jobs on
    shared runner slices do not hit timeout-minutes.

    A run that waits too long for a slot exits 75, and a taken slot starts the
    run's time budget.
    """
    global lean_slot
    if os.environ.get("GITHUB_ACTIONS") == "true" or lean_slot is not None:
        return
    locks = CACHE / "locks"
    # `just prove` stops a run after 12 hours. Leave the whole budget before
    # that, and an hour for the dev shell this script does not see start.
    wait = max(1, 660 * 60 - int(time.monotonic() - START) - budget_minutes() * 60)
    first = open_lock(locks / "lean.lock")
    if platform.system() == "Linux":
        # Pass the whole range so a smaller host limit never hides a holder.
        slots = [first, *(open_lock(locks / f"lean-{n}.lock") for n in range(2, MAX_SLOTS + 1))]
        # `nix develop` sets no cap, and `quest gate` leaves the scope
        # `sh/subshell.sh` capped. Without one, this run waits to run alone.
        status_of(["bash", "-c", 'source "$1" && cap_gate_scope', "bash", ROOT / "sh/memory-cap.sh"])
        # It locks this process's descriptors, which keep the lock once it exits,
        # and the queue's, which only it has open, so its exit frees that one.
        queue = open_lock(locks / "lean-queue.lock")
        waiter = start([sys.executable, ROOT / "admin/memory-budget", "--lean-slot", *slots, queue, os.getpid(),
                        "--wait-seconds", wait], stdout=subprocess.PIPE, text=True)
        os.close(queue)
        taken = waiter.stdout.read()
        waiter.stdout.close()
        if status := finish(waiter):
            raise Failed(status=status)
        first = slots[int(taken) - 1]
        for fd in slots:
            if fd != first:
                os.close(fd)
    else:
        try:
            fcntl.flock(first, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            say(f"waiting for another local Lean proof ({locks}/lean.lock)")
            waiting = threading.Thread(target=fcntl.flock, args=(first, fcntl.LOCK_EX), daemon=True)
            waiting.start()
            waiting.join(wait)
            if waiting.is_alive():
                raise Failed(f"timed out after waiting {wait} s for a Lean slot; no Lean proof ran, so none failed", 75) from None
    lean_slot = first
    start_lean_budget()


def release_lean_host():
    global lean_slot
    stop_lean_budget()
    if lean_slot is not None:
        fcntl.flock(lean_slot, fcntl.LOCK_UN)
        os.close(lean_slot)
        lean_slot = None


# --------------------------------------------------------------------- hashes

def files_under(paths):
    """Every file in `paths`, files or directories, in an order that depends on
    nothing but the paths. Lake's build directories are left out."""
    found = []
    for path in map(str, paths):
        if os.path.isdir(path) and not os.path.islink(path):
            for directory, names, files in os.walk(path):
                names[:] = [name for name in names if name != ".lake"]
                found += [file for name in files if is_file(file := os.path.join(directory, name))]
        elif is_file(path):
            found.append(path)
        elif not os.path.lexists(path):
            raise Failed(f"{path}: no such file or directory")
    return sorted(found, key=os.fsencode)


def is_file(path):
    return os.path.isfile(path) and not os.path.islink(path)


def files_hash(paths):
    """A line for each file in `paths`, as `sha256sum` prints it."""
    lines = []
    for path in files_under(paths):
        with open(path, "rb") as file:
            lines.append(f"{hashlib.file_digest(file, 'sha256').hexdigest()}  {path}\n")
    return "".join(lines)


SOURCE_LINES = re.compile(rb"^ *Source: '[^'\n]*', lines [0-9]+:[0-9]+-[0-9]+:[0-9]+.*\n?", re.M)


def rooted(data):
    """`data` with the checkout's path and Cargo's home replaced by placeholders,
    without the line of each Aeneas doc comment that cites the Rust's source
    lines, which no proof reads.

    So a key over files this run generates, which can name those paths, such as
    a HOL Light program with its loads inlined, is the same wherever a runner
    checks the repository out, and an edit that only moves translated code keeps
    it.
    """
    cargo = os.environ.get("CARGO_HOME") or Path.home() / ".cargo"
    data = data.replace(os.fsencode(os.getcwd()), b"@ROOT@").replace(os.fsencode(cargo), b"@CARGO@")
    return SOURCE_LINES.sub(b"", data)


def rooted_hash(paths):
    """Like `files_hash`, but of each file as `rooted` gives it. The HOL Light
    object catalog is left out: it belongs to the per-architecture keys and
    the standalone byte comparison, and Lean hashes the proofs tree here."""
    return "".join(f"{hashlib.sha256(rooted(Path(path).read_bytes())).hexdigest()}  {path}\n"
                   for path in files_under(paths) if path != "proofs/hol-light/objects.txt")


def sha256(data):
    return hashlib.sha256(data.encode() if isinstance(data, str) else data).hexdigest()


def fresh(path):
    """An empty directory at `path`."""
    remove(path)
    Path(path).mkdir(parents=True)
    return Path(path)


def remove(*paths):
    for path in map(Path, paths):
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path)
        else:
            path.unlink(missing_ok=True)


def install(source, dest):
    """Copy the file `source` to `dest`, as `write` does."""
    write(dest, Path(source).read_bytes())


def write(dest, data):
    """Make `data` the file `dest`, unless it holds the same bytes already, so an
    unchanged file keeps its timestamp and Lake has nothing to rehash."""
    dest, data = Path(dest), data.encode() if isinstance(data, str) else data
    if not dest.is_file() or dest.read_bytes() != data:
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.unlink(missing_ok=True)
        dest.write_bytes(data)
        dest.chmod(0o644)


def compare(want, got, label=None):
    """Fail unless two files hold the same, after showing how they differ."""
    names = ["--label", label[0], "--label", label[1]] if label else []
    run(["diff", "-u", *names, want, got])
