"""Lake and Lean, for `proofs/` and the workspaces under it."""

from __future__ import annotations

import fcntl
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from contextlib import contextmanager
from pathlib import Path

from prove_lib import host
from prove_lib.host import CACHE, OUT, ROOT, Failed, run, say, status_of

PROOFS = Path("proofs")
VG = PROOFS / "verified-garbage"
LEAN_CACHE = ROOT / "admin/lean_cache.py"


def build(targets, status=False, cwd=PROOFS, **options):
    """Build `targets` in a proofs Lake workspace, returning the exit status if `status`.

    Lake builds as many modules at once as `LEAN_NUM_THREADS` says, which
    `RIND_PROVE_BUILD_THREADS` overrides for it, by default as many as fit in the
    memory budget, which `admin/lean_cache.py` samples for the parent workspace.
    Standalone VG retains Lake's default unless given a thread count. Elaborating
    Rind.X86_64.MlDsaRoutines alone peaked at 15 GiB, Rind.Aarch64.MlKemDecapKey
    at 8.5, and most modules under 3; four at once peaked at 24 GiB. So one fits
    in 15 GiB, and each further one takes 4 more.
    """
    return (status_of if status else run)([sys.executable, LEAN_CACHE, "build", *targets], cwd=cwd, **options)


def lean(args, cwd=PROOFS, capture=False, **options):
    """Recover empty artifacts for proofs/ and standalone VG. The spec workspace
    and deliberately failing fixtures call Lake directly."""
    command = [sys.executable, LEAN_CACHE] if Path(cwd).resolve() in {PROOFS.resolve(), VG.resolve()} else ["lake"]
    return (host.capture if capture else run)([*command, "env", "lean", *args], cwd=cwd, **options)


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
    modules = set()
    for target in roots or [f"{library}:modules" for library in default_libraries()]:
        modules.update(query([target], "--text", cwd=cwd) if target.endswith(":modules") else [target])
    modules.discard("")
    if not modules:
        raise Failed("no modules to audit")
    # Keep the query batches bounded.
    facets, imported = [f"+{module}:transImports" for module in sorted(modules)], set()
    for at in range(0, len(facets), 256):
        for line in query(facets[at:at + 256], "--json", cwd=cwd):
            imported.update(json.loads(line))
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
