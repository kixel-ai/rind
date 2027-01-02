"""Lake and Lean, for `proofs/` and the workspaces under it."""

from __future__ import annotations

import fcntl
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
from contextlib import contextmanager
from pathlib import Path

import lean_cache
from lean_source import imports
from prove_lib import host, pins
from prove_lib.host import CACHE, OUT, ROOT, Failed, run, say, status_of

PROOFS = Path("proofs")
VG = PROOFS / "verified-garbage"
LEAN_CACHE = ROOT / "admin/lean_cache.py"


def build(targets, status=False, cwd=PROOFS, **options):
    """Build `targets` with stock Lean, returning the exit status if `status`.

    Lake builds as many modules at once as `LEAN_NUM_THREADS` says, which
    `RIND_PROVE_BUILD_THREADS` overrides for it, by default as many as fit in the
    memory budget, which `admin/lean_cache.py` samples for the parent workspace.
    Standalone VG retains Lake's default unless given a thread count, and peaked
    at 4 GiB with it. In a full build one module peaked at 8.4 GiB and four at once
    at 11.5, most taking under 3. So one fits in 9 GiB, and each further one
    takes 3 more.

    slean elaborates every module in one process, which peaks at one point of the
    build however many threads it has. Built in full and cold on azure-arm, it took
    3,454 s and 21.5 GiB with four threads, swap included, 2,768 s and 22.5 with
    eight, and 2,258 s and 23.9 with sixteen, which filled the swap that
    `sh/memory-cap.sh` allows at the 24 GiB where it throttles. So it takes up to
    eight (`lean_cache.SLEAN_THREADS`), or `RIND_PROVE_SLEAN_THREADS`.
    """
    return (status_of if status else run)([sys.executable, LEAN_CACHE, "build", *targets], cwd=cwd, **options)


def lean(args, cwd=PROOFS, capture=False, proofs=False, **options):
    """Run stock Lean. Only replay and the audits read the proof build."""
    return inside(["lean", *args], cwd, capture, proofs, **options)


def inside(command, cwd=PROOFS, capture=False, proofs=False, recover=True, **options):
    """Run `command` in the Lake environment of the workspace `cwd`. Where
    `recover`, a failure over an empty artifact of proofs/ or standalone VG
    restores it and tries again. The spec workspace and deliberately failing
    fixtures never do."""
    wrapper = environment(cwd, proofs) if recover else ["lake", "env"]
    # A caller's own variables can change what Lake answers.
    if "env" not in options and (env := variables(cwd, proofs)):
        options["env"] = env
        command = [env["LEAN"] if command[0] == "lean" else command[0], *command[1:]]
        wrapper = [*wrapper[:-1], f"in-{wrapper[-1]}"] if len(wrapper) > 2 else []
    return (host.capture if capture else run)([*wrapper, *command], cwd=cwd, **options)


VARIABLES, ASKING = {}, threading.Lock()


def variables(cwd=PROOFS, proofs=False):
    """What `lake env` sets in the workspace `cwd`, asked once for as long as the
    files that configure it stay the same, or None where Lake fails."""
    workspace = Path(cwd).resolve()
    proofs = proofs and workspace == PROOFS.resolve()
    files = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", *([lean_cache.REPLAY] if proofs else [])]
    key = (workspace, *((workspace / name).read_bytes() if (workspace / name).is_file() else None for name in files))
    with ASKING:
        if key not in VARIABLES:
            found = lean_cache.environment(workspace, proofs)
            VARIABLES[key] = found and {name: value for name, value in found.items() if os.environ.get(name) != value}
        return VARIABLES[key] and {**os.environ, **VARIABLES[key]}


def check_each(items, check):
    """`check` on each of `items`, within Lake's build allowance (see `build`).
    Under the Lake lock these only read the build, unless lean_cache must repair
    empty outputs."""
    slots = host.count("RIND_PROVE_BUILD_THREADS", lambda: host.count("LEAN_NUM_THREADS", lambda: host.jobs_fitting(3, 6, 4)))
    if min(slots, len(items)) > 1 and any(any(lean_cache.empty_outputs(lib)) for _, lib in lean_cache.libraries(PROOFS)):
        slots = 1
    host.each(slots, items, check)


def environment(cwd, proofs):
    """Recover empty artifacts for proofs/ and standalone VG. The spec workspace
    and deliberately failing fixtures call Lake directly."""
    workspace = Path(cwd).resolve()
    if workspace not in {PROOFS.resolve(), VG.resolve()}:
        return ["lake", "env"]
    return [sys.executable, LEAN_CACHE, "proof-env" if proofs and workspace == PROOFS.resolve() else "env"]


def checker_imports(drivers):
    """A checker executes its imports. Stock Lake owns the whole closure."""
    for driver in drivers:
        names = [m for m in imports((PROOFS / driver).read_text()) if m.split(".")[0] not in ("Init", "Std", "Lean")]
        if not names:
            raise Failed(f"no workspace imports in {driver}")
        yield from names


def default_libraries():
    """The libraries that `proofs/lakefile.toml` builds by default."""
    root = lakefile(PROOFS)
    if not set(root["defaultTargets"]) <= {library["name"] for library in root["lean_lib"]}:
        raise Failed("a default target of proofs/lakefile.toml is not a lean_lib")
    return root["defaultTargets"]


def lakefile(directory):
    return tomllib.loads((Path(directory) / "lakefile.toml").read_text())


def query(targets, *options, cwd=PROOFS):
    return host.capture(["lake", "query", *options, *targets], cwd=cwd).splitlines()


def repo_closure(roots=(), cwd=PROOFS):
    """The modules `roots` reach that this repository holds, themselves included:
    their transitive imports among Lake's inventory of the local libraries,
    including path dependencies. Each root is a module or `<library>:modules`,
    and by default the default libraries'."""
    return local_modules(*graph(roots, cwd), cwd)


def graph(roots, cwd):
    modules = set()
    for target in roots or [f"{library}:modules" for library in default_libraries()]:
        modules.update(query([target], "--text", cwd=cwd) if target.endswith(":modules") else [target])
    modules.discard("")
    if not modules:
        raise Failed("no modules to audit")
    return modules, set().union(*transitive_imports(modules, cwd).values())


IMPORTS = {}


def transitive_imports(modules, cwd=PROOFS):
    """Each of `modules` with every module it reaches, which Lake reads once
    until `build_proofs` starts over."""
    known = IMPORTS.setdefault(Path(cwd).resolve(), {})
    names = sorted(set(modules) - known.keys())
    # Keep the query batches bounded.
    for at in range(0, len(names), 256):
        batch = names[at:at + 256]
        lines = query([f"+{module}:transImports" for module in batch], "--json", cwd=cwd)
        known.update(zip(batch, map(json.loads, lines), strict=True))
    return {module: known[module] for module in modules}


# These commands can reject a proof even though they add no declaration
# for kernel replay to check. Their elaborators and witness registrations
# must come from stock Lean. Recheck their uses against the proof files.
PIN_CHECK = re.compile(rb"(?m)^\s*example\b|#(?:check_witness|bv_axioms|bv_witness|check_spec_boundary)\b"
                       rb"|\brun_(?:cmd|meta)\b|checkExemptions|checkSpecBoundary|rind\.requireWitness")
PIN_ELABORATORS = {"Rind.CallBoundary", "Rind.HypothesisWitness", "Rind.BvAxioms", "Rind.BvWitness", "Rind.SpecBoundary"}


def stock_checks(modules):
    """Aeneas templates import Types. Standalone checks and #guard tests
    execute their imports. Pin checks inspect the compiled declarations."""
    generated = {glob for lib in lakefile(PROOFS)["lean_lib"] if lib.get("srcDir") == ".generated"
                 for glob in lib["globs"]}
    roots, pins = set(), {}
    for name in modules:
        if not name.startswith("Rind."):
            continue
        base = Path(".generated" if name in generated else ".")
        source = base / (name.replace(".", "/") + ".lean")
        text = (PROOFS / source).read_bytes()
        if (name.endswith((".Types", ".WitnessMarks")) or name.startswith("Rind.SpecTest.") or name in PIN_ELABORATORS
                or re.search(rb"#guard\b", text)):
            roots.add(name)
        elif PIN_CHECK.search(text):
            pins[name] = base, source
    return roots, pins


def build_proofs(roots, drivers=(), verdicts=""):
    """Build each module once. Where a checker and a proof share a definition
    the stock file the checker executes is also the one the kernel replays.
    With a directory of `verdicts`, skip a stock recheck that passed before."""
    IMPORTS.clear()
    modules, imported = graph(roots, PROOFS)
    closure = modules | imported
    checkers, pins = stock_checks(closure)
    checkers.update(checker_imports(drivers))
    stock = {m for m in closure if not m.startswith("Rind.")}
    if checkers:
        stock.update(*graph(checkers, PROOFS))
    if stock:
        build([f"+{m}" for m in sorted(stock)])
    run([sys.executable, LEAN_CACHE, "proofs", *sorted(stock & closure), "--", *sorted(closure - stock)], cwd=PROOFS)
    # No output files: the declarations under audit remain those of the
    # build above. The view includes executable IR only from stock Lean.
    # Each took up to 2.5 GiB in a full x86_64 run.
    recheck({name: pins[name] for name in sorted(pins.keys() - stock)}, verdicts)
    return local_modules(modules, imported, PROOFS)


def recheck(pinned, verdicts):
    """Elaborate each of `pinned` again with stock Lean, or trust its marker."""
    options = ["-j1", "-DmaxRecDepth=1024"]
    passed = None
    if verdicts and pinned and (env := variables(proofs=True)):
        # Not the module's own build, which the recheck does not read.
        loads = {name: set(names) - {name} for name, names in transitive_imports(pinned).items()}
        passed = pins.Passed(verdicts, env, "pin", options, loads, {name: PROOFS / source for name, (_, source) in pinned.items()})
    due = [name for name in pinned if not (passed and passed.has(name))]
    say(f"rechecking {len(due)} of {len(pinned)} modules with stock Lean")

    def check(name):
        base, source = pinned[name]
        lean([*options, f"--root={base}", source], proofs=True)
        done.append(name)

    done = []
    try:
        check_each(due, check)
    finally:
        # Another module's failure takes nothing from those that passed.
        if passed:
            passed.save(done)
            pins.evict(verdicts)


def local_modules(modules, imported, cwd):
    # Asking Lake for Rind:modules in a spec-only checkout would read imports
    # of proofs whose Rust translations only the full Lean job generates.
    # Use the local libraries' source directories from the Lake manifests.
    root = lakefile(cwd)
    if root["name"] == "spec":
        if forbidden := sorted(module for module in imported if module.split(".")[0] in {"Mathlib", "Aeneas"}):
            raise Failed("spec-server imports forbidden proof modules: " + ", ".join(forbidden))
    packages = [(Path(cwd), root)]
    for needed in root.get("require", []):
        if "path" in needed:
            path = Path(cwd) / needed["path"]
            packages.append((path, lakefile(path)))
    sources = {path / library.get("srcDir", ".") for path, package in packages for library in package["lean_lib"]}
    return sorted(modules | {module for module in imported
                             if any((base / (module.replace(".", "/") + ".lean")).is_file() for base in sources)})


def olean_audit(roots, cwd=PROOFS):
    """Audit the compiled modules an executable's `roots` reach for compiler
    overrides. The manifest is a file, since a large graph passes the limits on
    a command's length."""
    with tempfile.TemporaryDirectory(prefix="olean-audit.", dir=ROOT / OUT) as directory:
        modules = Path(directory) / "modules"
        modules.write_text("".join(f"{module}\n" for module in repo_closure(roots, cwd)))
        lean(["--run", ROOT / "admin/olean-audit.lean", ROOT / "admin/tcb-allowlist", "--executable", f"@{modules}"], cwd=cwd)


def lean_deps():
    """Fetch Mathlib and Aeneas for the Lean proofs, returning with `lake` held.
    Where they must be fetched or built, that takes a Lean slot, which this also
    leaves held.

    Mathlib's cache unpacks a copy into each checkout, so take Mathlib and Aeneas
    from Lake's artifact cache, which `lakefile.toml` turns on, when another
    checkout already put them there. `--no-cache` keeps Lake from unpacking a copy
    of Aeneas's release archive. Otherwise start from clean, so Lake fetches that
    archive rather than building Aeneas's modules the cache lacks, and put all of
    Mathlib and Aeneas in the cache for the next checkout. One checkout at a time
    does so, and the next looks in the cache again. See UPSTREAM.md, "Mathlib's
    cache unpacks a copy into each checkout".
    """
    def cached():
        # 3 where the cache lacks something.
        status = status_of(["lake", "build", "--no-build", "--no-cache", "Mathlib", "Aeneas"], cwd=PROOFS)
        if status not in (0, 3):
            raise Failed(f"lake build --no-build Mathlib Aeneas exited {status}", status)
        return not status

    host.hold("lake")
    lean_packages("restore")
    if not cached():
        # In the order every other run takes them.
        host.release("lake")
        host.hold_lean_host()
        host.hold("lake")
        fetch = host.open_lock(CACHE / "locks/lean-deps.lock")
        try:
            fcntl.flock(fetch, fcntl.LOCK_EX)
            if not cached():
                run(["lake", "clean"], cwd=PROOFS)
                run(["lake", "exe", "cache", "get"], cwd=PROOFS)
                build(["Mathlib", "Aeneas"])
        finally:
            os.close(fetch)
    lean_packages("save")


def lean_packages(action, proofs=PROOFS):
    """Keep the Git directory of each repository Lake checks out for the proofs in
    `~/.cache/rind/lake-packages/<revision>.git`, so a new worktree, or a runner's
    after actions/checkout cleans it, checks them out from there rather than
    fetching all of them from GitHub again. Lake's own artifact cache holds what
    they build.

    `restore` gives Lake each checkout it lacks, at the manifest's revision and
    URL, which Lake compares, and `save` keeps the ones Lake fetched. Neither
    changes a checkout that exists. Each entry appears by rename, and one no run
    restored for 14 days goes. Runs of other checkouts do the same at once, so each
    holds an entry's lock to read, add or drop it. A lock file stays, since another
    run may be waiting on it.
    """
    kept = CACHE / "lake-packages"
    packages = (proofs / ".lake/packages").absolute()
    for directory in (kept, packages):
        directory.mkdir(parents=True, exist_ok=True)
    for entry in kept.iterdir():
        if entry.suffix == ".lock" or not unused(entry):
            continue
        if entry.name.startswith(".tmp."):
            # A killed `save` left it, and no other run reads it.
            remove_entry(entry)
            continue
        with entry_lock(entry, fcntl.LOCK_EX | fcntl.LOCK_NB) as taken:
            if taken and unused(entry):
                remove_entry(entry)
    # A damaged entry must fail, not lead Git up to rind's own repository.
    environment = dict(os.environ, GIT_CEILING_DIRECTORIES=str(packages))

    def git(directory, *args, **options):
        return status_of(["git", "-C", directory, *args], env=environment, **options) == 0

    for package in json.loads((proofs / "lake-manifest.json").read_text())["packages"]:
        if package["type"] != "git":
            continue
        name, url, revision = package["name"].strip("«»"), package["url"], package["rev"]
        directory, entry = packages / name, kept / f"{revision}.git"
        if action == "restore" and not os.path.lexists(directory):
            with entry_lock(entry):
                try:
                    os.utime(entry)
                except FileNotFoundError:
                    continue
                partial = packages / f".{name}.{os.getpid()}"
                host.fresh(partial)
                if (copied(entry, partial / ".git") and git(partial, "remote", "set-url", "origin", url)
                        and git(partial, "checkout", "-q", "--force", "--detach", revision, "--")):
                    partial.rename(directory)
                else:
                    say(f"dropping {entry}, which {name} does not check out from, so Lake fetches it")
                    host.remove(partial)
                    remove_entry(entry)
        elif action == "save" and not os.path.lexists(entry):
            head = subprocess.run(["git", "-C", directory, "rev-parse", "HEAD"], env=environment, capture_output=True, text=True)
            if head.stdout.strip() != revision:
                continue
            with entry_lock(entry), tempfile.TemporaryDirectory(prefix=".tmp.", dir=kept) as partial:
                # Another checkout may have kept it while this one waited.
                if os.path.lexists(entry):
                    continue
                copy = Path(partial) / "git"
                shutil.copytree(directory / ".git", copy, symlinks=True)
                (copy / "index").unlink(missing_ok=True)
                try:
                    copy.rename(entry)
                except OSError:
                    # A checkout from before the lock may have kept it first.
                    if not entry.is_dir():
                        raise


@contextmanager
def entry_lock(entry, how=fcntl.LOCK_EX):
    """Hold the lock of an entry `lean_packages` keeps, or give False where `how`
    does not wait for it."""
    with entry.with_name(f".{entry.name}.lock").open("a") as lock:
        try:
            fcntl.flock(lock, how)
        except BlockingIOError:
            yield False
        else:
            yield True


def unused(entry):
    try:
        return time.time() - entry.stat().st_mtime > 15 * 86400
    except FileNotFoundError:
        return False


def remove_entry(entry):
    # A checkout from before the lock may remove it too.
    shutil.rmtree(entry, onexc=missing)


def missing(_, path, error):
    if not isinstance(error, FileNotFoundError):
        raise error


def copied(source, dest):
    try:
        shutil.copytree(source, dest, symlinks=True)
    except (OSError, shutil.Error) as error:
        say(f"{source}: {error}")
        return False
    return True
