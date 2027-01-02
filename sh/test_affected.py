#!/usr/bin/env python3
"""Test sh/affected.py's selections, and hold each workflow's push `paths:`,
which YAML cannot import, to quest.toml's map."""

import json
import re
import runpy
import subprocess
import sys
import unittest
from pathlib import Path

sys.path += ["sh", "admin"]
from affected import glob, load, matcher, selector
from prove_lib import bytes as prove_bytes, keys

MANIFEST = load()
TASKS = MANIFEST["tests"]

# The admin files only one of prove.yml's push paths and the tasks that check
# the proofs offline names. Anything else belongs in both.
PROVE_ONLY = matcher([
    # Tests and fixtures only a full proof run executes.
    "admin/test-*", "admin/spec-tests/list-core-models.lean", "admin/panic-guard.lean", "admin/panic-guard-fixture.lean",
])
TASKS_ONLY = matcher([
    # The offline checks' own tests and tools.
    "admin/*-test", "admin/audit-scope", "admin/bench-report", "admin/constant_time.py", "admin/replay_status.py",
    # Where the ledger reads the audited foundations' pins from.
    "admin/audit",
    # Importers of code whose output prove.yml checks instead.
    "admin/import-aws-lc", "admin/import-boringssl", "admin/import-openssl", "admin/import-sail",
    # Manifests and ignore rules the ledger only lists.
    "admin/**/Cargo.toml", "admin/**/.gitignore",
])


def output(*command):
    return subprocess.check_output(command, text=True, encoding="utf-8")


def push_paths(workflow):
    return json.loads(output("yq", "-o=json", ".on.push.paths", str(workflow)))


def workflow_paths(name):
    return push_paths(f".github/workflows/{name}.yml")


def filtered(patterns, path):
    """GitHub's filter: the last pattern to match decides."""
    hit = False
    for pattern in patterns:
        if re.fullmatch(glob(pattern.removeprefix("!")), path, re.S):
            hit = not pattern.startswith("!")
    return hit


class Selection(unittest.TestCase):
    def check(self, name, reached, missed):
        reaches = selector(MANIFEST, name)
        for path in reached:
            self.assertTrue(reaches(path), f"{path} does not reach {name}")
        for path in missed:
            self.assertFalse(reaches(path), f"{path} reaches {name}")

    def test_patterns(self):
        for pattern, reached, missed in [
            ("a/", ["a/b", "a/b/c"], ["ab", "b/a/c"]),
            ("a*/**", ["ab/c", "ab/c/d"], ["b/a/c"]),
            ("a/*.rs", ["a/b.rs"], ["a/b/c.rs", "a/b_rs"]),
            ("a/**/*.rs", ["a/b.rs", "a/b/c/d.rs"], ["a/b.r"]),
            ("**/a", ["a", "b/c/a", "b/a/c"], ["ba"]),
            ("a?", ["ab"], ["a", "a/"]),
        ]:
            for path in reached + missed:
                self.assertEqual(matcher([pattern])(path), path in reached, (pattern, path))

    def test_ledger(self):
        # Every hand-model quote input, but not ordinary documentation.
        self.check("ledger", [
            "rind/src/high/digest.rs", "proofs/Rind/X86_64/Digest.lean", "benchmarks/lean-proofs/x86_64/aes.json",
            "proofs/docs/ledger.md", "admin/lean_registry.py", "admin/proof-quotes-hand-models", "admin/check-quote.sh",
        ], ["docs/architecture.md", "rind-tests/tests/api.rs"])

    def test_self_tests(self):
        # Live invariants follow repository inputs. Each self-test follows
        # only the scripts and fixtures it exercises.
        proof, rust = "proofs/Rind/X86_64/Digest.lean", "rind/src/low/x86_64/mont_exp.rs"
        inventory = "benchmarks/verified/aes.toml"
        shared = [proof, rust, inventory, "proofs/copies.toml", "proofs/Rind/X86_64/Axioms.lean",
                  "proofs/Rind/Aarch64/Generated/S2nBignum.lean"]
        self.check("bench", [
            *shared, "quest/README.md", "admin/bench-live-test", "admin/apple-bytes", ".github/workflows/bench.yml",
        ], [])
        self.check("bench-test", [
            "admin/bench-report", "admin/apple-bytes", "admin/prove-bytes",
            "admin/verified.py", "admin/verified-test", "admin/bench-report-test",
        ], [*shared, "quest/README.md", "quest/m2/README.md", ".github/workflows/bench.yml", "admin/bench-live-test"])
        sail = ["admin/sail-snapshot", "admin/import-sail", "admin/sail/provenance", "admin/sail/Armv9.lean.txt"]
        self.check("audit", ["quest/README.md", rust, *sail], ["admin/audit-test"])
        self.check("audit-test", [
            "admin/audit", "admin/audit-test", "admin/bench-report", "ALGORITHMS.md", "Cargo.lock", "rind-ring/Cargo.toml",
            "rind/src/lib.rs", "admin/loom/src/lib.rs", "sh/tasks/audit-test.sh", *sail,
        ], ["quest/README.md", proof, rust, "rind-ring/src/aead.rs"])
        self.check("ledger", [*shared, "admin/lean_source.py", "admin/lean-translations", "admin/test-scope.toml"], [])
        self.check("ledger-test", [
            "admin/ledger", "admin/lean_source.py", "admin/proof-quotes", "admin/lean-translations", "admin/verified.py",
            "admin/ledger-test", "admin/lean-translations-test", "admin/proof-quotes-test",
        ], [*shared, "quest/README.md", "admin/memory-budget"])
        self.check("ledger-ratchet", [
            "admin/panic-guard", "proofs/panic-guard.toml", proof, "admin/lean-modules", "admin/lean-heartbeats-allowlist",
        ], [rust, "admin/lean_foundations.py"])
        self.check("prove-test", ["admin/memory-budget", "sh/prove.sh", "sh/test-prove.sh", "proofs/hol-light/objects.txt"], [proof, rust])

    def test_panic_guard(self):
        self.check("panic-guard", ["rind/src/mid/mlkem.rs", "proofs/panic-guard.toml", "admin/panic-guard", "sh/tasks/panic-guard.sh"],
                   ["proofs/Rind/X86_64/Digest.lean", "admin/panic-guard-test", "rind-ring/src/aead.rs"])
        self.check("panic-guard-test", ["admin/panic-guard", "admin/panic-guard-test"], ["rind/src/mid/mlkem.rs", "proofs/panic-guard.toml"])

    def test_artifact_cache(self):
        cache = [
            "admin/artifact-cache/worker.mjs", "admin/artifact-cache/lake-hash.json",
            "admin/lake-cache-sync", "admin/lake-cache-sync-test", "sh/tasks/artifact-cache.sh",
        ]
        proof = ["admin/prove", "admin/prove_lib/cache.py", "admin/translation-cache-test"]
        self.check("artifact-cache", cache + ["flake.nix", "flake.lock", "sh/subshell.sh"], proof)
        self.check("prove-test", proof, cache)
        self.assertEqual(TASKS["artifact-cache"]["tier"], "pr")

    def test_drop_listings(self):
        # What decides the release drop code, or the proofs' copy of it, but not the theorems on it. A pull
        # request leaves the rest of rind's source to the nightly run.
        code = ["rind/src/aead.rs", "rind/src/low/posint.rs", "Cargo.lock", "flake.lock", "admin/drop-glue.rs",
                "admin/drop-listings", "proofs/Rind/Drop/Aarch64Listing.lean", "proofs/verified-garbage/RindIsa/Drop.lean"]
        rest = ["rind/src/high/asn1.rs", "rind/src/low/x86_64/bignum_mux.rs"]
        neither = ["rind-tests/tests/zeroing.rs", "proofs/Rind/Drop/Aarch64Code.lean", "docs/architecture.md"]
        self.check("drop-listings", code, rest + neither)
        self.check("drop-listings-full", code + rest, neither)
        self.check("drop-listings-test", ["admin/drop-listings", "flake.lock"], ["rind/src/aead.rs", "admin/prove"])
        self.assertFalse(TASKS["drop-listings-test"]["cache"])

    def test_abi_check(self):
        # The assembly and its wrappers on a pull request, and what calls them each night.
        callers = ["rind/src/high/rsa.rs", "rind/src/mid/chacha20.rs"]
        self.check("abi-check", ["rind/src/low/x86_64/bignum_mux.rs", "rind/src/low/abi.rs", "Cargo.lock"], callers)
        self.check("abi-check-extended", callers, ["docs/architecture.md"])

    def test_constant_time(self):
        # The manifest, on any change to rind or to what it names.
        code = ["rind/src/low/x86_64/aes_gcm.rs", "rind/src/mid/mlkem.rs", "rind/src/high/kem.rs", "rind/src/aead/gcm.rs",
                "rind/src/cipher.rs", "rind/src/test/binsec.rs", "admin/ct-binsec"]
        self.check("vg-traces", [*code, "rind/src/lib.rs", "admin/constant_time.py", "benchmarks/constant-time.toml"], ["docs/architecture.md"])
        self.assertEqual(TASKS["vg-traces"]["tier"], "pr")

    def test_vartime(self):
        # A backend's own directory reaches its targets alone, and code they share every one.
        backends = ("x86_64", "aarch64", "portable")
        for backend in backends:
            name = f"vartime-{backend}"
            others = [f"rind/src/low/{other}/mod.rs" for other in backends if other != backend]
            self.check(name, [
                f"rind/src/low/{backend}/mod.rs", "rind/src/low/generic/ctr.rs", "rind/src/low/mod.rs", "rind/src/low/new/mod.rs",
                "rind/src/mid/mlkem.rs", "rind/src/high/rsa.rs", "rind/src/lib.rs", "admin/ct-vartime", "admin/ct-vartime.toml", "Cargo.lock",
            ], [*others, "admin/ct-vartime-test", "docs/architecture.md", "quest/README.md", "site/build.py"])
            self.assertEqual(TASKS[name]["tier"], "pr")
            self.assertTrue(Path("rind/src/low", backend).is_dir())
        self.check("vartime-test", ["admin/ct-vartime", "admin/ct-vartime-test"], ["admin/ct-vartime.toml", "rind/src/low/mod.rs"])

    def test_vartime_targets(self):
        # The tasks scan each of admin/ct-vartime's targets once.
        scan = runpy.run_path("admin/ct-vartime")
        names = [name.removeprefix("vartime-") for name in TASKS if name.startswith("vartime-") and name != "vartime-test"]
        for name in names:
            self.assertIn(f"admin/ct-vartime {name}\n", Path(f"sh/tasks/vartime-{name}.sh").read_text(encoding="utf-8"))
        self.assertEqual(sorted(target for name in names for target in scan["GROUPS"][name]), sorted(scan["TARGETS"]))

    def test_win64_stack(self):
        self.check("win64-stack", ["rind/src/low/x86_64/aes_gcm.rs", "admin/win64-stack"], ["admin/win64-stack-test"])
        self.check("win64-stack-test", [
            "admin/win64-stack", "admin/win64-stack-test", "admin/ct-vartime", "rind/src/low/x86_64/openssl/sha256_block_data_order_avx2.windows.s",
        ], ["rind/src/low/x86_64/aes_gcm.rs"])

    def test_dependencies(self):
        self.check("deny", ["Cargo.lock", "admin/parse-asm/Cargo.lock", "deny.toml", "rind/Cargo.toml"], ["rind-tests/Cargo.toml"])
        self.check("vet", ["Cargo.lock", "supply-chain/audits.toml", "rind/Cargo.toml"], ["rind-tests/Cargo.toml"])

    def test_pe_bytes(self):
        # A module outside the backends can hold an inlined call of a routine.
        self.check("pe-bytes", ["rind/src/low/x86_64/aes_gcm.rs", "rind/src/mid/aes_gcm.rs", "rind/src/high/rsa.rs", "admin/apple-bytes", "proofs/hol-light/objects.txt"],
                   ["docs/architecture.md", "quest/README.md", "site/build.py"])
        self.assertEqual(TASKS["pe-bytes"]["tier"], "pr")
        self.assertFalse(TASKS["pe-bytes"]["cache"])

    def test_prove_bytes(self):
        self.check("prove-bytes", [
            "rind/src/low/x86_64/bignum_mux.rs", "admin/parse-asm/src/main.rs", "ALGORITHMS.md", "thirdparty/s2n-bignum/arm/proofs/base.ml",
            "admin/prove_lib/hol_axioms.py", "admin/test-hol-axioms", "admin/apple-bytes", "admin/hol-axioms-aarch64.toml", "flake.lock",
            # What the key takes only parts of: admin/apple-bytes reads the rows.
            "benchmarks/verified/aes.toml", "Cargo.lock",
            # What the key takes only where it exists.
            ".cargo/config.toml",
        ], ["docs/architecture.md", "quest/README.md", "site/build.py", "proofs/Rind/X86_64/Digest.lean", "rind-ring/src/aead.rs",
            "rind-tests/tests/zeroing.rs", "rind/src/mid/sha3.rs", "rind/src/high/signature/rsa.rs", "rind/src/low/portable/keccak.rs", "rind/src/low/generic/md5.rs"])
        self.assertEqual(TASKS["prove-bytes"]["tier"], "pr")
        self.assertFalse(TASKS["prove-bytes"]["cache"])
        # Every whole file that the key of prove.yml's `bytes` job hashes but the
        # workflow itself, which the check does not read, rind's source, which
        # `test_prove_bytes_source` covers, and the zeroing tests, which
        # admin/drop-manifest reads in `drops` too.
        read = output("git", "ls-files", "--", *keys.expand([*prove_bytes.INPUTS, *keys.COMMON, *keys.closure("bytes")])).splitlines()
        self.assertTrue(any(path.startswith("rind/src/mid/") for path in read))
        zeroing = "rind-tests/tests/zeroing.rs"
        self.check("drops", [zeroing], [])
        self.check("prove-bytes", [path for path in read if not path.startswith("rind/src/") and path != zeroing], [])

    def test_prove_bytes_source(self):
        """A file of rind's that holds code, a table or a layout that the check
        compares reaches it, wherever the file is."""
        def home(path):
            """The file that defines the Rust item `path`."""
            parts = path.split("::")[1:]
            for end in range(len(parts), 0, -1):
                module = Path("rind/src", *parts[:end])
                for file in (module.with_suffix(".rs"), module / "mod.rs"):
                    if file.is_file():
                        return str(file)
            self.fail(f"no file of rind's defines {path}")

        def named(pattern, *paths):
            files = output("git", "ls-files", "--", *paths).splitlines()
            return {match for file in files for match in re.findall(pattern, Path(file).read_text(encoding="utf-8"))}

        listed = {line.split()[2] for line in output("admin/prove-bytes", "list").splitlines()}
        # The release ELF check's and the Apple check's programs, and the axioms' objects.
        programs = named(r"\brind::\w+(?:::\w+)+", "proofs/verified-garbage/RindIsa", "proofs/Rind/*/Release", "proofs/Rind/*/Generated",
                         "proofs/hol-light/objects.txt")
        assembly = [f"rind/src/low/{arch}/*.rs" for arch in ("aarch64", "x86_64")]
        # Tables the assembly names, and the types of a routine's arguments but for
        # the tests' `abi` ones, whose layout admin/hol-axioms reads.
        operands = named(r"\b(?:sym|const) (crate::\w+(?:::\w+)+)", *assembly)
        types = {path for path in named(r": &(?:mut )?\[?(crate::\w+(?:::\w+)*::[A-Z]\w*[a-z]\w*)", *assembly)
                 if not path.startswith("crate::low::abi::")}
        for found in (listed, programs, operands, types):
            self.assertTrue(found)
        self.assertTrue(any(not path.startswith("crate::low::") for path in operands))
        self.check("prove-bytes", sorted({home(path) for path in listed | programs | operands | types}), [])

    def test_queue_jobs(self):
        # aarch64 alone runs prove-bytes, so each job's selection names it.
        jobs = json.loads(output("yq", "-o=json", ".jobs", ".github/workflows/queue-build.yml"))
        self.assertEqual(jobs["build"]["env"]["CHECK_MODULES"], "-prove-bytes")
        self.assertIn("prove-bytes", jobs["linux-aarch64"]["env"]["CHECK_MODULES"].split())
        # An entry is only found under the very path prove.yml saved it from.
        bytes_job = json.loads(output("yq", "-o=json", ".jobs.bytes", ".github/workflows/prove.yml"))
        restored, saved = ({step["with"]["path"] for step in job["steps"] if "the HOL Light statements" in step.get("name", "")}
                           for job in (jobs["linux-aarch64"], bytes_job))
        self.assertEqual(len(restored), 1)
        self.assertEqual(restored, saved)

    def test_structure_source(self):
        # Every source file the passes read, in any layer or none, and their script.
        self.check("structure-source", [
            "rind/src/lib.rs", "rind/src/low/x86_64/cpu.rs", "rind/src/high/hash.rs", "admin/structure",
            "rind-tests/tests/crosschecks_rsa.rs", "admin/test-scope.toml",
            "admin/aeneas-lint-test", "admin/panic-lints", "rind-ring/src/lib.rs", "rind-ring/src/aead.rs", "rind-ring/Cargo.toml",
            "fuzz/Cargo.toml", "fuzz/fuzzer/sha2.rs",
        ], ["docs/architecture.md"])

    def test_aeneas_lint(self):
        self.check("aeneas-lint", [
            "rind/src/high/hash.rs", "admin/aeneas-lint", "admin/aeneas-lint-test", "admin/prove", "UPSTREAM.md",
        ], ["rind-tests/tests/api.rs", "docs/architecture.md"])

    def test_hygiene(self):
        # A citation or a path in the docs may name any file, or be in one.
        self.check("hygiene", ["UPSTREAM.md", "flake.nix", ".github/workflows/ctgrind.yml", "rind/src/lib.rs", "quest/README.md"], [])

    def test_local(self):
        self.check("rs", [
            "rind/src/lib.rs", "thirdparty/vectors/README.md", "clippy.toml", ".rustfmt.toml", "flake.lock",
            "admin/wrapper-abi/src/main.rs",
        ], ["admin/prove", "docs/platforms.md", "proofs/README.md"])
        # Outside every member, but not every crate's.
        self.check("workspace", ["Cargo.lock", "flake.nix"], ["admin/wrapper-abi/src/main.rs", "README.md"])
        self.check("all", ["sh/affected.py", "sh/dispatch.sh", "sh/tasks/lib.sh", "justfile"], ["quest.toml", "sh/pins.sh"])
        # Each task script is a narrow cache input. A bench-only edit does not
        # invalidate the Rust or ABI tasks, while the bench task itself runs.
        self.check("bench", ["sh/tasks/bench.sh"], ["sh/tasks/rs.sh", "sh/tasks/abi-check.sh"])
        self.check("rs", ["sh/tasks/rs.sh"], ["sh/tasks/bench.sh"])
        self.check("abi-check", ["sh/tasks/abi-check.sh"], ["sh/tasks/bench.sh"])
        for name in ("quest", "shell"):
            self.check(name, ["quest.toml"], [])

    def test_exclude(self):
        manifest = {"tests": {"a": {"paths": ["a/"], "exclude": ["a/*.md"]}}}
        self.assertEqual([selector(manifest, "a")(path) for path in ("a/b", "a/b.md")], [True, False])

    def test_unknown(self):
        with self.assertRaises(SystemExit):
            selector(MANIFEST, "nothing")


class Agreement(unittest.TestCase):
    def test_rust_tasks(self):
        # rs-extended and rs-extended-full are the rest of rs, for the same crates.
        for key in ("paths", "unit_inputs"):
            for name in ("rs-extended", "rs-extended-full"):
                self.assertEqual(TASKS["rs"][key], TASKS[name][key])

    def test_every_filter_is_checked(self):
        named = {path.stem for path in Path(".github/workflows").glob("*.yml") if push_paths(path)}
        self.assertEqual(named, {"site-deploy", "nix-cache", "release", "prove"},
                         "compare a new push filter with quest.toml here")

    def test_site(self):
        # Deploy immediately when quoted prose changes; the schedule picks up the other inputs.
        lines = Path("site/inputs.txt").read_text(encoding="utf-8").splitlines()
        listed = {line for line in lines if line and not line.startswith("#")}
        self.assertEqual(set(TASKS["site"]["paths"]), listed | {
            "site/", "sh/site.sh", "flake.nix", "flake.lock", ".github/actions/nix/"})
        prose = {
            "README.md", "docs/cookbook.md", "docs/migrating/guide.md",
            "docs/platforms.md", "docs/randomness.md",
        }
        self.assertLessEqual(prose, listed)
        self.assertEqual(set(workflow_paths("site-deploy")), prose | {
            "site/**", ".github/workflows/site-deploy.yml"})

        schedule = json.loads(output("yq", "-o=json", ".on.schedule", ".github/workflows/site-deploy.yml"))
        self.assertTrue(schedule, "site-deploy.yml needs a schedule for inputs outside the push filter")

    def test_nix_cache(self):
        # What the shells it publishes evaluate from, and what names them.
        self.assertEqual(set(workflow_paths("nix-cache")), set(MANIFEST["repo"]["shell"]) | {
            "flake.nix", "flake.lock", "quest.toml", "proofs/lean-toolchain",
            ".github/workflows/nix-cache.yml"})

    def test_release(self):
        packages = json.loads(output("cargo", "metadata", "--format-version", "1", "--no-deps", "--locked"))["packages"]
        manifests = [Path(p["manifest_path"]).relative_to(Path.cwd()).as_posix() for p in packages if p["publish"] != []]
        self.assertTrue(manifests)
        for manifest in manifests:
            self.assertTrue(filtered(workflow_paths("release"), manifest), f"release.yml ignores {manifest}")

    def test_prove(self):
        paths = workflow_paths("prove")
        tasks = [selector(MANIFEST, name) for name in ("bench", "bench-test", "ledger", "ledger-test", "panic-guard", "prove-test", "drops")]
        files = output("git", "ls-files", "--cached", "--others", "--exclude-standard", "admin").splitlines()
        self.assertTrue(files)
        for path in files:
            pushed, tested = filtered(paths, path), any(reaches(path) for reaches in tasks)
            if pushed and not tested:
                self.assertTrue(PROVE_ONLY(path), f"prove.yml's paths name {path}, but quest.toml's proof tasks do not")
            if tested and not pushed:
                self.assertTrue(TASKS_ONLY(path), f"quest.toml's proof tasks name {path}, but prove.yml's paths do not")


if __name__ == "__main__":
    unittest.main()
