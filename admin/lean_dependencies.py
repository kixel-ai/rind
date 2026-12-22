"""Propagate foundation provenance through kernel replay dependency groups."""

from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from lean_axioms import STANDARD, load_allowed
from lean_foundations import (
    ENTRY_CHECKS,
    INPUT_PRECONDITIONS,
    SPECS_AWAITING_GROUNDING,
    unaudited_reason,
    ungrounded_spec,
    untargeted,
)
from lean_source import strip


ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / "benchmarks/lean-proofs.json"
# Toolchain libraries and upstream mathematics and Rust semantics pinned by Lake.
UPSTREAM = {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aeneas", "AeneasMeta", "Aesop"}

# Declaration keywords that can make a reviewed source contribute to the
# kernel replay. Comments and literals are masked before this runs.
REVIEWED_DECLARATION = re.compile(
    r"(?<![A-Za-z0-9_'.!?])"
    r"(?:def|theorem|lemma|abbrev|opaque|instance|structure|inductive|class|axiom)"
    r"(?![A-Za-z0-9_'.!?])"
)


def validate_reviewed_sources(root=ROOT):
    """Reject reviewed proof sources that contain no Lean declarations."""
    reviewed = root / "admin/lean-reviewed"
    for line_number, line in enumerate(reviewed.read_text().splitlines(), 1):
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        directory = root / "proofs" / Path(*fields[0].split("."))
        for leaf in fields[1:]:
            source = directory / f"{leaf}.lean"
            # Most reviewed names are generated translation modules and have
            # no hand-written source file under proofs/. Validate those that
            # do have a source here.
            if not source.is_file():
                continue
            if not REVIEWED_DECLARATION.search(strip(source.read_text(), elab=True)):
                raise ValueError(
                    f"admin/lean-reviewed line {line_number} names {source.relative_to(root)}, "
                    "which declares zero Lean declarations"
                )


def format_name(parts):
    """Render Lean name components without losing numeric or escaped parts."""
    rendered = []
    for part in parts:
        if isinstance(part, int):
            rendered.append(str(part))
        elif isinstance(part, str):
            rendered.append(f"«{part}»" if "." in part else part)
        else:
            raise ValueError(f"invalid Lean name component {part!r}")
    return ".".join(rendered)


def audited_axioms():
    """Resolve upstream contracts by module and exact allowed name, even in mixed files."""
    admin = Path(__file__).resolve().parent
    allowed = load_allowed(admin.parent / "proofs/allowed-axioms.jsonl")
    audited = set()
    for suffix in ("", "-x86_64", "-aarch64"):
        with (admin / f"hol-axioms{suffix}.toml").open("rb") as manifest:
            for entry in tomllib.load(manifest)["axiom"]:
                # Rind-authored HOL Light statements and bindings are unaudited.
                if entry.get("rind"):
                    continue
                arch = entry["wrapper"].split("::")[2]
                module = ("Rind", arch.capitalize(), "Generated", entry.get("module", "S2nBignum"))
                name = ("rind", arch, entry["name"])
                if name not in allowed:
                    raise ValueError(f"unlisted HOL Light axiom {name}")
                audited.add((module, name))
    quotes = subprocess.check_output([sys.executable, admin / "proof-quotes", "list"], text=True)
    for line in quotes.splitlines():
        source, file, leaf = line.split()
        if source not in {"fiat-crypto", "vale", "saw", "nsym"}:
            raise ValueError(f"unknown quote source {source}")
        module = ("Rind", *file.removesuffix(".lean").split("/"))
        # The ledger requires a unique declaration in that file. Refuse
        # ambiguous short names even across files in the same translation.
        name, = (n for n in allowed if n[:2] == ("rind", module[1].lower()) and n[-1] == leaf)
        audited.add((module, name))
    return audited


def excluded(module):
    """Apply the ledger exclusions even if a module also has reviewed declarations."""
    root = {
        "ArmPilot": "verified-garbage/",
        "AvxIfma": "verified-garbage/",
        "Cosim": "verified-garbage/",
        "VerifiedGarbage": "verified-garbage/",
        "VgOwned": "verified-garbage/",
        "RindIsa": "verified-garbage/",
        "Curve25519Dalek": "curve25519-dalek/",
        "EllipticCurve": "elliptic-curve/",
        "ForHumans": "curve25519-dalek/",
        "Proofs": "curve25519-dalek/",
    }.get(module[0], "")
    return unaudited_reason(f"proofs/{root}{'/'.join(module)}.lean")


def trusted_declaration(module, name, kind, reviewed_modules, reviewed_axioms):
    """Whether an axiom, or a definition a statement rests on, is audited."""
    if kind == "axiom":
        return name in STANDARD or ((module, name) in reviewed_axioms and not excluded(module))
    if kind == "bv_decide":
        # Replay checks both the certificate marker and the axiom's exact
        # type, and admin/check-bv-lrat the certificate it names.
        return True
    if kind == "definition":
        return module[0] in UPSTREAM or (module in reviewed_modules and not excluded(module))
    raise ValueError(f"unknown declaration kind {kind}")


class Graph:
    """One replay group's declarations, walked the way a theorem trusts them.

    The kernel checked every proof, so a theorem is only as good as what its
    statement means and the axioms its proof uses. Each declaration is
    therefore visited in one of two ways:

    - stated: something the reader must take at its word, namely all a pinned
      theorem's statement or a reached axiom's statement names, through every
      definition's type and body. An unaudited definition here blocks.
    - proven: something only a checked proof uses. Definitions and lemmas
      here are free, but the axioms they reach are not, and each such axiom's
      statement is stated, a trusted one's too, since a contract over an
      unaudited model promises nothing.

    A stated theorem contributes its statement, and its proof as proven. One
    name can have several declarations, since Lean lets modules prove one
    statement differently, and every one of them counts.
    """

    def __init__(self, rows, reviewed_modules, reviewed_axioms):
        self.reviewed_modules = reviewed_modules
        self.reviewed_axioms = reviewed_axioms
        self.declarations = defaultdict(list)
        # What each pinned theorem's statement assumes and concludes.
        self.statements = {}
        for owner, parts, kind, types, bodies, *statement in rows:
            name = tuple(parts)
            if kind not in ("axiom", "bv_decide", "definition", "theorem"):
                raise ValueError(f"unknown declaration kind {kind}")
            self.declarations[name].append(
                (tuple(owner), kind, [tuple(d) for d in types], [tuple(d) for d in bodies])
            )
            if statement:
                self.statements[name] = statement[0]
        for alternatives in self.declarations.values():
            for _, _, types, bodies in alternatives:
                for dep in (*types, *bodies):
                    if dep not in self.declarations:
                        raise ValueError(f"missing dependency {dep}")

    def blockers(self, name, stated):
        """The unaudited modules or specs this declaration itself belongs to."""
        for owner, kind, _, _ in self.declarations[name]:
            if kind == "theorem" or (kind == "definition" and not stated):
                continue
            spec = ungrounded_spec(owner, name) if kind == "definition" else None
            if spec or not trusted_declaration(owner, name, kind, self.reviewed_modules, self.reviewed_axioms):
                yield owner, spec or format_name(owner)

    def successors(self, name, stated):
        """What a declaration visited one way leads to, and how that is visited."""
        for _, kind, types, bodies in self.declarations[name]:
            # cake_lpr decides a bv_decide axiom's closed proposition whoever
            # wrote the formula, so its terms need no audit, only their axioms.
            statement = kind == "axiom" or (stated and kind != "bv_decide")
            for dep in types:
                yield dep, statement
            for dep in bodies:
                yield dep, stated and kind == "definition"

    def start(self, root):
        """A pinned theorem's statement and proof."""
        return (root, True)

    def visit(self, roots):
        """Every (declaration, stated) pair the roots reach, dependencies first
        except around a cycle."""
        seen, order = set(), []
        for root in roots:
            if self.start(root) in seen:
                continue
            seen.add(self.start(root))
            stack = [(self.start(root), self.successors(*self.start(root)))]
            while stack:
                node, rest = stack[-1]
                for dep in rest:
                    if dep not in seen:
                        seen.add(dep)
                        stack.append((dep, self.successors(*dep)))
                        break
                else:
                    order.append(node)
                    stack.pop()
        return order

    def classify(self, roots):
        """Every unaudited foundation of each root, sorted, and the modules
        whose definitions the roots' statements rest on."""
        order = self.visit(roots)
        bits, reach, stated_modules = {}, {}, set()
        for name, stated in order:
            mask = 0
            for _, reason in self.blockers(name, stated):
                mask |= 1 << bits.setdefault(reason, len(bits))
            reach[name, stated] = mask
            if stated:
                stated_modules.update(o for o, kind, _, _ in self.declarations[name] if kind == "definition")
        # One pass settles everything but cycles, such as mutual inductives,
        # so repeat until nothing changes.
        changed = True
        while changed:
            changed = False
            for node in order:
                mask = reach[node]
                for dep in self.successors(*node):
                    mask |= reach[dep]
                if mask != reach[node]:
                    reach[node] = mask
                    changed = True
        reasons = sorted(bits)
        return {root: [r for r in reasons if reach[self.start(root)] >> bits[r] & 1] for root in roots}, stated_modules

    def paths(self, root):
        """For each unaudited module a root reaches, a shortest path to one of
        its declarations, the first in dependency-name order."""
        start = self.start(root)
        queue, came_from, found = deque([start]), {start: None}, {}
        while queue:
            node = queue.popleft()
            for owner, _ in self.blockers(*node):
                if format_name(owner) not in found:
                    found[format_name(owner)] = {"declaration": format_name(owner + node[0]), "path": self.path(came_from, node)}
            for dep in sorted(set(self.successors(*node)), key=lambda d: (format_name(d[0]), d[1])):
                if dep not in came_from:
                    came_from[dep] = node
                    queue.append(dep)
        return found

    def path(self, came_from, node):
        names = []
        while node is not None:
            names.append(format_name(self.declarations[node[0]][0][0] + node[0]))
            node = came_from[node]
        return names[::-1]


def replay_groups(directory, reviewed_modules, reviewed_axioms):
    """Yield each replay group's graph. Groups reuse names, so never mix them."""
    for path in sorted(Path(directory).glob("*.jsonl")):
        with path.open() as stream:
            yield Graph(map(json.loads, stream), reviewed_modules, reviewed_axioms)


def evidence_of(directory, roots, reviewed_modules, reviewed_axioms, declared=None):
    """What each pinned theorem rests on: its unaudited `blockers`, and the
    requirements its statement `assumes`, plus the modules whose definitions
    those statements name. `declared` collects every (module, name) replayed."""
    wanted = {tuple(n.split(".")): n for n in roots}
    blockers, statements, stated_modules = {}, {}, set()
    for graph in replay_groups(directory, reviewed_modules, reviewed_axioms):
        here = sorted(wanted.keys() & graph.declarations.keys())
        found, stated = graph.classify(here)
        stated_modules |= stated
        for name in here:
            blockers.setdefault(wanted[name], set()).update(found[name])
        for name, statement in graph.statements.items():
            if name not in wanted or statements.setdefault(wanted[name], statement) is not statement:
                raise ValueError(f"the kernel replay read an unpinned or second statement of {format_name(name)}")
        if declared is not None:
            declared.update((owner, name) for name, alternatives in graph.declarations.items()
                            for owner, kind, _, _ in alternatives if kind == "definition")
    if missing := roots - blockers.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    if missing := roots - statements.keys():
        raise ValueError(f"the kernel replay read no statement of {sorted(missing)}")
    evidence = {
        root: {
            "blockers": sorted(blockers[root]),
            "assumes": deduplicate([r for a in statements[root]["assumes"] if (r := requirement(a, statements, root))]),
        }
        for root in sorted(roots)
    }
    return evidence, stated_modules


def deduplicate(requirements):
    return [json.loads(r) for r in sorted({json.dumps(r, sort_keys=True) for r in requirements})]


def reach_dependencies(directory, roots, reviewed_modules, reviewed_axioms):
    """Report every unaudited module reachable from each theorem root, each
    with a path that demonstrates it."""
    result = {}
    for graph in replay_groups(directory, reviewed_modules, reviewed_axioms):
        for root in sorted(roots):
            if (name := tuple(root.split("."))) in graph.declarations:
                for module, finding in graph.paths(name).items():
                    current = result.setdefault(root, {}).get(module)
                    if current is None or (len(finding["path"]), finding["path"]) < (len(current["path"]), current["path"]):
                        result[root][module] = finding
                result.setdefault(root, {})
    if missing := roots - result.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    return result


def covers(claim, assumption, exact):
    """Whether a pinned theorem's `claim` is `assumption` or a generalization.

    Both are kernel-replay.lean's expressions. A variable of the claim's own
    statement stands for anything, but one of the assumption's only for itself.
    Unless `exact`, a claim about a result, such as a new key's invariant,
    also covers the assumption where its argument depends on its variables."""
    bound = {}

    def has_variable(e):
        return isinstance(e, list) and (e[:1] == ["v"] or any(map(has_variable, e)))

    def same(c, a):
        if not isinstance(c, list) or not isinstance(a, list):
            return type(c) is type(a) and c == a
        if c[:1] == ["v"]:
            return bound.setdefault(c[1], a) == a
        return len(c) == len(a) and all(map(same, c, a))

    def arguments(e):
        args = []
        while e[0] == "a":
            args.append(e[2])
            e = e[1]
        return e, args

    if exact:
        return same(claim, assumption)
    (_, claimed), (_, assumed) = arguments(claim), arguments(assumption)
    return head(claim) == head(assumption) and len(claimed) == len(assumed) and all(
        has_variable(c) or same(c, a) for c, a in zip(claimed, assumed)
    )


def head(e):
    while e[0] == "a":
        e = e[1]
    return e


def requirement(node, statements, owner, within=None):
    """What it takes to accept one assumption of the theorem `owner`, or None.

    A requirement names the assumption and `by`, the pinned theorems that
    prove it, and may have `parts`, requirements that suffice together. An
    assumption counts as proven in one of these ways:

    - it says something of nothing but data, or only that this CPU passes the
      entry guard's and dispatch's checks (`ENTRY_CHECKS`);
    - it restricts an input as `INPUT_PRECONDITIONS` reviewed;
    - a pinned theorem proves it outright;
    - it is an invariant of a value, such as a key, that a pinned theorem
      establishes, normally the value's constructor. Where `owner` only
      preserves it, as a hash's update does, any other theorem that
      establishes some case of it, such as the empty input's, starts it;
    - it only stands for assumptions that are each proven.

    Everything else stays open, with `by` empty: a claim about rind's code or
    one no variable of the theorem limits, whatever its name.
    """
    code = [tuple(c) for c in node["code"] if untargeted(c) not in ENTRY_CHECKS]
    if not node.get("carries") and checks_entry(node):
        return None
    predicate = node["predicate"] and tuple(node["predicate"])
    if predicate and not code and not node["closed"] and untargeted(predicate) in INPUT_PRECONDITIONS:
        return None
    # A proof under a condition on its own variables is not one for all of them.
    by = {name for name, s in statements.items() if any(covers(c, node["expr"], True) for c in s["concludes"])
          and not any(map(conditional, s["assumes"]))}
    if predicate and not node["closed"]:
        def establishing(matches):
            return {name for name, s in statements.items() if any(map(matches, s["establishes"]))}

        by |= establishing(lambda c: covers(c, node["expr"], False))
        if owner in by:
            by |= establishing(lambda c: head(c) == head(node["expr"])) - {owner}
    name = describe(node) if predicate or node.get("carries") else within or describe(node)
    result = {"assumption": name, "by": sorted(by)}
    if node["parts"] and not node.get("carries"):
        parts = [r for part in node["parts"] if (r := requirement(part, statements, owner, name))]
        if not parts and not (predicate and invariant(node)):
            return None
        if not (predicate and invariant(node)):
            result["parts"] = parts
        return result
    # An equation or a bound on the theorem's inputs.
    if not (node.get("carries") or predicate or node["closed"] or code):
        return None
    return result


def checks_entry(node):
    """Whether an assumption says nothing of rind but that the CPU passes its checks."""
    if node["parts"]:
        return all(map(checks_entry, node["parts"]))
    return all(untargeted(c) in ENTRY_CHECKS for c in node["claims"])


def conditional(node):
    """Whether an assumption limits the theorem's variables, other than by CPU."""
    if node["parts"]:
        return any(map(conditional, node["parts"]))
    return not node["closed"] and not (node["claims"] and checks_entry(node))


def invariant(node):
    """Whether an assumption constrains the theorem's data, beyond what the
    CPU's checks and the code it runs decide."""
    if node["parts"]:
        return any(map(invariant, node["parts"]))
    claims = [c for c in node["claims"] if untargeted(c) not in ENTRY_CHECKS]
    return bool(claims) and not node["closed"] and not node["code"]


def describe(node):
    """Name an assumption by its predicate, or else by the code or constants it is about."""
    if node.get("carries"):
        return "data carrying " + ", ".join(sorted({format_name(c) for c in node["carries"]}))
    if node["predicate"]:
        return format_name(node["predicate"])
    return "a claim about " + ", ".join(sorted({format_name(c) for c in node["code"] or node["claims"]}))


def open_assumptions(theorems, evidence):
    """The assumptions of an entry's pinned `theorems` that none of them
    proves, by theorem. A proof counts only once its own assumptions are
    proven, so two theorems cannot vouch for each other."""
    closed = set()

    def met(r):
        return not closed.isdisjoint(r["by"]) or ("parts" in r and all(map(met, r["parts"])))

    def unmet(r):
        if met(r):
            return []
        return [x for p in r.get("parts", []) for x in unmet(p)] or [r["assumption"]]

    while new := {t for t in theorems if t not in closed and all(map(met, evidence[t]["assumes"]))}:
        closed |= new
    return {t: sorted({x for r in evidence[t]["assumes"] for x in unmet(r)}) for t in theorems if t not in closed}


def theorem_roots(entries):
    """Require unescaped, qualified constants, preserving Lean name boundaries."""
    roots = set()
    for i, entry in enumerate(entries, 1):
        if entry["library"] != "rind":
            if "theorems" in entry:
                raise ValueError(f"entry {i}: only rind proofs take theorems")
            continue
        names = entry.get("theorems")
        if not isinstance(names, list) or not names or not all(
            isinstance(n, str) and re.fullmatch(r"(?:rind|Rind)(?:\.[A-Za-z_][A-Za-z_0-9']*)+", n)
            for n in names
        ) or len(set(names)) != len(names):
            raise ValueError(f"entry {i}: expected distinct, fully qualified Lean theorems")
        roots.update(names)
    return roots


def locked(packages, edge):
    """Resolve a Cargo.lock edge, `name [version [(source)]]`, to exactly one package."""
    match = re.fullmatch(r"(\S+)(?: (\S+)(?: \((.+)\))?)?", edge)
    if not match:
        raise ValueError(f"Cargo.lock: malformed dependency {edge!r}")
    name, version, source = match.groups()
    found = [p for p in packages if p["name"] == name and version in (None, p["version"])
             and source in (None, p.get("source"))]
    if len(found) != 1:
        raise ValueError(f"Cargo.lock: dependency {edge!r} matches {len(found)} packages")
    return found[0]


def translated_crates():
    """Name the crates whose items admin/prove's Charon `--include` arguments translate."""
    names = set()
    for arg in re.findall(r"--include\s+('[^']*'|\S+)", (ROOT / "admin/prove").read_text()):
        names.update(re.findall(r"(?<![:\w])([a-z_][a-z_0-9]*)::", arg))
    return names - {"crate", "core", "alloc", "std"}


def cargo_inputs():
    """Pin the library's manifest and the locked crates its translations read.

    These are rind's direct dependencies, whose items it names, and the
    dependencies of theirs whose items admin/prove translates, such as subtle's
    behind curve25519-dalek. The rest of the closure holds crates no translated
    target builds, such as wasm-bindgen behind getrandom; the kernel replay
    key, over the generated translations, covers whatever of it reaches them.
    Release versions and dev-only crates stay out.
    """
    manifest = tomllib.loads((ROOT / "rind/Cargo.toml").read_text())
    tables = [manifest, *manifest.get("target", {}).values()]
    deps = {spec.get("package", name) if isinstance(spec, dict) else name
            for table in tables for kind in ("dependencies", "build-dependencies")
            for name, spec in table.get(kind, {}).items()}
    for table in tables:
        table.pop("dev-dependencies", None)
    manifest["package"].pop("version")
    packages = tomllib.loads((ROOT / "Cargo.lock").read_text())["package"]
    rind = locked([p for p in packages if "source" not in p], "rind")
    # Cargo.lock lists dev-dependencies alongside the rest.
    direct = [p for p in (locked(packages, e) for e in rind.get("dependencies", [])) if p["name"] in deps]
    if {p["name"] for p in direct} != deps:
        raise ValueError("Cargo.lock does not cover rind's dependencies")
    crates = {p["name"].replace("-", "_") for p in direct}
    for ident in sorted(translated_crates() - crates):
        found = {(p["name"], p["version"]): p for d in direct for e in d.get("dependencies", [])
                 if (p := locked(packages, e))["name"].replace("-", "_") == ident}
        if len(found) != 1:
            raise ValueError(f"admin/prove translates {ident}, which {len(found)} locked "
                             "dependencies of rind's dependencies provide")
        direct.extend(found.values())
    fields = ("name", "version", "source", "checksum")
    pinned = {(p["name"], p["version"]): {k: p.get(k) for k in fields} for p in direct}
    return manifest, [pinned[k] for k in sorted(pinned)]


def checksum(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def input_digest(roots, *, pass_key=False):
    """Fingerprint the translations' sources and the proofs, apart from the replay verdicts.

    The proof shell (flake.nix and flake.lock) stays out, since the replay key
    hashes its derivation alongside the generated translations.
    """
    paths = subprocess.check_output([
        "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
        "proofs", "admin/lean_*.py", "admin/lean-reviewed", "admin/lean-modules", "admin/lean-translations",
        "admin/olean-audit.lean", "admin/tcb-allowlist", "admin/prove", "admin/lean-copies", "admin/limb32-proof", "admin/prove-bytes", "admin/kernel-replay*",
        "admin/check-bv-lrat*", "admin/ledger", "admin/hol-axioms*", "admin/proof-quotes",
        "admin/import-*", "admin/*vectors.rs", "admin/check-quote.sh", "admin/check-hand-model-quotes", "admin/assembly-wrapper-bindings",
        "admin/wrapper-abi", "admin/drop-glue*", "admin/linked-words", "admin/dalek-closure", "admin/vg-*",
        "admin/translation-cache.sh", "rind/src", "rind/build.rs", "thirdparty/s2n-bignum",
    ], cwd=ROOT)
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())
    inputs = [sorted(roots), cargo_inputs(), workspace["workspace"]["package"]]
    for name in sorted(paths.decode().split("\0")[:-1]):
        # The CI pass hashes the scoped driver separately. Keep strict evidence
        # and the replay's before/after check bound to the entire checkout.
        if pass_key and name in ("admin/prove", "proofs/hol-light/objects.txt"):
            continue
        with (ROOT / name).open("rb") as f:
            inputs.append((name, hashlib.file_digest(f, "sha256").hexdigest()))
    return checksum(inputs)


def read_summary(roots, *, check_inputs=True, path=None):
    """Fail closed on a missing, malformed, or tampered summary in offline reports.

    When `check_inputs` is True, also require the whole-tree `input_digest(roots)`
    to match (used for report refreshes and `--strict-lean`). PR-tier `just ci`
    checks pass `check_inputs=False` so ordinary Rust/proof/script PRs validate
    structure, checksum, root set, and marks without running a full Lean replay.
    """
    path = SUMMARY if path is None else path
    summary = json.loads(path.read_text())
    reasons = summary.get("theorems") if isinstance(summary, dict) else None
    inputs = summary.get("inputs") if isinstance(summary, dict) else None
    if (
        not isinstance(reasons, dict)
        or not isinstance(inputs, str)
        or not re.fullmatch(r"[0-9a-f]{64}", inputs)
        or summary.get("checksum") != checksum([inputs, reasons])
        or reasons.keys() != roots
        or any(r is not None and (not isinstance(r, str) or not r.strip()) for r in reasons.values())
    ):
        raise ValueError(f"{path}: invalid Lean evidence, run admin/prove lean")
    if check_inputs and inputs != input_digest(roots):
        raise ValueError(f"{path}: stale Lean evidence, proof inputs differ from this checkout. Run admin/prove lean")
    return reasons


def summarize(directory, roots):
    """Combine all occurrences of each root without mixing translation environments."""
    modules = set()
    for line in (ROOT / "admin/lean-reviewed").read_text().splitlines():
        if fields := line.partition("#")[0].split():
            modules.update(tuple(fields[0].split(".")) + (leaf,) for leaf in fields[1:])
    axioms = audited_axioms()
    wanted = {tuple(n.split(".")): n for n in roots}
    reasons = {}
    owners = set()
    ungrounded = set()

    def rows(stream):
        for line in stream:
            row = json.loads(line)
            owners.add(tuple(row[0]))
            yield row

    for path in sorted(directory.glob("*.jsonl")):
        with path.open() as stream:
            group = classify_dependencies(rows(stream), modules, axioms, ungrounded)
        for name in wanted.keys() & group.keys():
            root = wanted[name]
            reason = group[name]
            if root not in reasons or (reason and (not reasons[root] or reason < reasons[root])):
                reasons[root] = reason
    if missing := roots - reasons.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    # A stale entry would pre-approve whatever module later takes its name.
    if stale := sorted(".".join(m) for m in modules - owners):
        raise ValueError(f"admin/lean-reviewed names modules no replayed proof reaches: {stale}")
    if unreviewed := sorted(SPECS_AWAITING_GROUNDING.keys() - {".".join(m) for m in modules}):
        raise ValueError(f"admin/lean_foundations.py names unreviewed specs: {unreviewed}")
    declared = {
        module if names is None else f"{module}:{name}"
        for module, (_, names) in SPECS_AWAITING_GROUNDING.items()
        for name in (names or [None])
    }
    if stale := sorted(declared - ungrounded):
        raise ValueError(f"admin/lean_foundations.py names specs the kernel replay never declares: {stale}")
    return reasons


def write_summary(directory, roots, expected, reasons, *, strict_inputs):
    """Leave the verified artifact even when the checked-in copy is current."""
    summary = {"inputs": expected, "theorems": reasons, "checksum": checksum([expected, reasons])}
    body = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    output = Path(directory).parent / SUMMARY.name
    output.write_text(body)
    existing_reasons = None
    if SUMMARY.exists():
        try:
            existing_reasons = read_summary(roots, check_inputs=strict_inputs)
        except (ValueError, OSError):
            existing_reasons = None
    if existing_reasons != reasons or (strict_inputs and SUMMARY.read_text() != body):
        sys.exit(f"{SUMMARY} differs from replay, review and copy {output} into benchmarks/")
    if SUMMARY.read_text() != body:
        print(
            f"lean_dependencies: all {len(reasons)} theorem verdicts match {SUMMARY} "
            f"(inputs digest moved; updated copy written to {output})",
            file=sys.stderr,
        )


if __name__ == "__main__":
    with (ROOT / "benchmarks/verified.toml").open("rb") as inventory:
        roots = theorem_roots(tomllib.load(inventory)["verified"])
    if sys.argv[1:] in (["--inputs"], ["--pass-inputs"]):
        print(input_digest(roots, pass_key=sys.argv[1] == "--pass-inputs"))
        sys.exit()
    if sys.argv[1:] == ["--roots"]:
        print(*sorted(roots), sep="\n")
        sys.exit()
    argv = sys.argv[1:]
    if argv and argv[0] == "--reach":
        if len(argv) < 2:
            sys.exit("--reach requires a dependencies directory")
        directory = Path(argv[1])
        json_output = "--json" in argv[2:]
        all_roots = "--all" in argv[2:]
        invalid = [arg for arg in argv[2:] if arg.startswith("--") and arg not in ("--json", "--all")]
        if invalid:
            sys.exit(f"unknown --reach option(s): {', '.join(invalid)}")
        requested = [arg for arg in argv[2:] if not arg.startswith("--")]
        selected = roots if all_roots or not requested else set(requested)
        unknown = selected - roots
        if unknown:
            sys.exit(f"unknown theorem root(s): {', '.join(sorted(unknown))}")
        reviewed_modules = set()
        for line in (ROOT / "admin/lean-reviewed").read_text().splitlines():
            if fields := line.partition("#")[0].split():
                reviewed_modules.update(tuple(fields[0].split(".")) + (leaf,) for leaf in fields[1:])
        report = reach_dependencies(directory, selected, reviewed_modules, audited_axioms())
        if json_output:
            print(json.dumps(report, indent=2, sort_keys=True))
        else:
            for root in sorted(report):
                print(root)
                for module, finding in sorted(report[root].items()):
                    print(f"  {module}: {finding['declaration']}")
                    print(f"    path: {' -> '.join(finding['path'])}")
        sys.exit()
    strict_inputs = False
    if argv and argv[0] == "--strict-inputs":
        strict_inputs = True
        argv = argv[1:]
    directory, expected = argv
    reasons = summarize(Path(directory), roots)
    if input_digest(roots) != expected:
        sys.exit("Lean proof inputs changed during replay, rerun admin/prove lean")
    # Only a complete run writes this receipt, and only stable inputs can seal it.
    receipt = Path(directory).parent / "receipt"
    if receipt.exists():
        receipt.replace(receipt.with_name("checked"))
    write_summary(directory, roots, expected, reasons, strict_inputs=strict_inputs)
