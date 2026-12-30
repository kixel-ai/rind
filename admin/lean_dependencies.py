"""Classify what each pinned theorem rests on, from the kernel replay's dependency graph."""

from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from contextlib import nullcontext
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
from typing import NamedTuple

from verified import load as load_verified_inventory

import lean_copies
from lean_axioms import STANDARD, load_allowed
from lean_foundations import (
    ENVIRONMENT,
    HUMAN_REVIEWED_FOUNDATIONS,
    INPUT_PRECONDITIONS,
    OMITTED_FROM_COPIES,
    TARGETS,
    VENDORED_UPSTREAM,
    any_target,
    check_declared,
    check_inventory,
    computing_hand_model,
    concerns,
    exempt,
    full_theorems,
    lean_path,
    lineages,
    listed_in,
    listing,
    of_environment,
    pinned_upstream,
    quoted_axioms,
    reviewed_modules,
    shown,
    signature,
    translated,
    unaudited_reason,
    ungrounded_spec,
    unsignable,
    unsigned,
    untargeted,
    within,
)
from lean_source import strip
from prove_lib import manifest as extraction
from s2n_fork import changed_files, forked


ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / "benchmarks/lean-proofs"
# Toolchain libraries and upstream mathematics and Rust semantics pinned by Lake.
UPSTREAM = {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aeneas", "AeneasMeta", "Aesop"}

# Declaration keywords whose meaning a statement can rest on, which is all a
# review is for: the kernel checks theorems, and an axiom has its own review.
# Comments and literals are masked before this runs.
REVIEWED_DECLARATION = re.compile(
    r"(?<![A-Za-z0-9_'.!?])"
    r"(?:def|abbrev|opaque|instance|structure|inductive|class)"
    r"(?![A-Za-z0-9_'.!?])"
)


def validate_reviewed_sources(root=ROOT):
    """Reject reviewed sources that define nothing a statement could name."""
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
                    "which defines nothing for a statement to rest on"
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


@functools.cache
def hol_axioms():
    """Each entry of admin/hol-axioms's manifests for a target with upstream
    theorems, by the axiom it generates."""
    entries = {}
    for suffix in ("", "-x86_64", "-aarch64"):
        with (ROOT / f"admin/hol-axioms{suffix}.toml").open("rb") as manifest:
            for entry in tomllib.load(manifest)["axiom"]:
                entries["rind", entry["wrapper"].split("::")[2], entry["name"]] = entry
    return entries


@functools.cache
def generated_hol_axioms():
    """Include ARMv7's local proofs for reachability only. They never qualify
    as upstream contracts for auditing or signing."""
    entries = hol_axioms().copy()
    with (ROOT / "admin/hol-axioms-armv7.toml").open("rb") as manifest:
        for entry in tomllib.load(manifest)["axiom"]:
            entries["rind", "armv7", entry["name"]] = entry
    return entries


def audited_axioms(entries=None, changed=None):
    """Resolve upstream contracts by module and exact allowed name, even in mixed files."""
    allowed = load_allowed(ROOT / "proofs/allowed-axioms.jsonl")
    entries = hol_axioms() if entries is None else entries
    if changed is None:
        changed, _ = changed_files((ROOT / "thirdparty/s2n-bignum/RIND.md").read_text())
    audited = set()
    for name, entry in entries.items():
        if name not in allowed:
            raise ValueError(f"unlisted HOL Light axiom {name}")
        # Rind-authored HOL Light statements and bindings are unaudited, and so
        # is what upstream never proved: a routine or proof rind's fork
        # changes.
        if not (entry.get("rind") or forked(entry, changed)):
            audited.add((("Rind", name[1].capitalize(), "Generated", entry.get("module", "S2nBignum")), name))
    return audited | quoted_axioms().keys()


# Where proofs/ holds the modules that admin/prove writes.
GENERATED = f"{lean_copies.OVERLAY.removeprefix('proofs/')}/"


def source_file(module):
    """A module's source under proofs/, whose lakefile gives each library's root."""
    if ".".join(map(str, module)) in lean_copies.manifest().generated:
        return f"{GENERATED}{'/'.join(map(str, module))}.lean"
    root = {
        "ArmPilot": "verified-garbage/",
        "AvxIfma": "verified-garbage/",
        "Cosim": "verified-garbage/",
        "VerifiedGarbage": "verified-garbage/",
        "VgOwned": "verified-garbage/",
        "RindIsa": "verified-garbage/",
    }.get(module[0], "")
    return f"{root}{'/'.join(map(str, module))}.lean"


def excluded(module):
    """Apply the ledger exclusions even if a module also has reviewed declarations.
    They name a copy, which lies elsewhere, as they do its source."""
    return unaudited_reason(f"proofs/{source_file(module).removeprefix(GENERATED)}")


@functools.cache
def local_modules():
    """Module names supplied by the root Lake workspace and path libraries."""
    root = ROOT / "proofs"
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    packages = [(root, lake)]
    for req in lake.get("require", []):
        if "path" in req:
            path = root / req["path"]
            packages.append((path, tomllib.loads((path / "lakefile.toml").read_text())))
    found = set()
    for base, package in packages:
        for library in package.get("lean_lib", []):
            source = base / library.get("srcDir", ".")
            if not source.is_dir():
                continue
            for path in source.rglob("*.lean"):
                rel = path.relative_to(source).with_suffix("")
                found.add(tuple(rel.parts))
    return frozenset(found)


def upstream(module):
    """Whether `module` is a source file from a pinned library.

    A namespace prefix alone is not package provenance. Keep a repository-local
    module named like a pinned package under the signed-foundation rules.
    """
    if module[0] in UPSTREAM:
        return True
    if module in local_modules():
        return False
    if module[0] not in pinned_upstream():
        return False
    package = ROOT / "proofs/.lake/packages" / module[0]
    candidates = (
        package.joinpath(*module).with_suffix(".lean"),
        package.joinpath(*module[1:]).with_suffix(".lean"),
    )
    return any(path.is_file() for path in candidates)


def trusted_declaration(module, name, kind, reviewed_modules, reviewed_axioms):
    """Whether an axiom, or a definition a statement rests on, is audited."""
    if kind == "axiom":
        return name in STANDARD or ((module, name) in reviewed_axioms and not excluded(module))
    if kind == "bv_decide":
        # Replay checks both the certificate marker and the axiom's exact
        # type, and admin/check-bv-lrat the certificate it names.
        return True
    if kind == "definition":
        return upstream(module) or (module in reviewed_modules and not excluded(module))
    raise ValueError(f"unknown declaration kind {kind}")


# What starts the namespace that `declare_templates` gives each of Aeneas's
# templates, inside its translation's own. No name of rind's holds a space.
TEMPLATE = "aeneas "
# The file of a replay's graphs that holds what those templates declare.
TEMPLATES = "templates.declarations"

# Where each kind of node `addNodes` in admin/kernel-replay.lean writes holds
# the index of another, after its tag.
NODE_CHILDREN = {"a": (0, 1), "l": (0, 1), "p": (0, 1), "t": (0, 1, 2), "j": (2,)}


# Targets whose Aeneas translations can share a Rust path across namespaces.
_BRIDGE_TARGETS = frozenset(t.lower() for t in TARGETS) | {"der"}


def _unpack_lams(nodes, idx):
    doms = []
    while nodes[idx][0] == "l":
        doms.append(nodes[idx][1])
        idx = nodes[idx][2]
    return doms, idx


def _unpack_pis(nodes, idx):
    doms = []
    while nodes[idx][0] == "p":
        doms.append(nodes[idx][1])
        idx = nodes[idx][2]
    return doms, idx


def _unpack_app(nodes, idx):
    args = []
    while nodes[idx][0] == "a":
        args.append(nodes[idx][2])
        idx = nodes[idx][1]
    args.reverse()
    return idx, args


def _const_of(nodes, idx):
    return tuple(nodes[idx][1]) if nodes[idx][0] == "c" else None


def _is_bvar(nodes, idx, k):
    return nodes[idx][0] == "b" and nodes[idx][1] == k


# What Lean calls the function it makes of a `match`. It numbers them after
# whichever declaration needed each first, which every later one then names.
MATCHER = re.compile(r"(match|_sparseCasesOn)_\d+")


def shared(value, target):
    """`value` as text that every target's copy shares, where `target` is the
    one whose copy it is of. A mention of another target stays, since it would
    mean something else here."""
    if target:
        module = target.capitalize()

        def names(parts):
            # A name can occur inside a private name, or nested in the facts
            # of an inductive, constructor or recursor (contentOf).
            if not isinstance(parts, (list, tuple)):
                return parts
            return ["*" if i and (parts[i - 1], part) in (("rind", target), ("Rind", module))
                    else names(part) for i, part in enumerate(parts)]

        def level(text):
            return text.replace(f"._@.Rind.{module}.", "._@.Rind.*.")

        # addNodes emits universe names as text. A string literal containing
        # the same characters must retain its exact value.
        match value:
            case ["c" | "made" as tag, name, levels]:
                value = [tag, names(name), list(map(level, levels))]
            case ["j", name, index, expr]:
                value = ["j", names(name), index, expr]
            case ["s", universe]:
                value = ["s", level(universe)]
            case [name, str() as digest] if isinstance(name, (list, tuple)):
                value = [names(name), digest]
            case [list() as levels, facts]:
                value = [list(map(level, levels)), names(facts)]
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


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
      unaudited model promises nothing. Only a `bv_decide` axiom's is not:
      admin/check-bv-lrat refuses a formula that is not plain data of Lean's
      own library, which leaves nothing to take at its word.

    A stated theorem contributes its statement, and its proof as proven. One
    name can have several declarations, since Lean lets modules prove one
    statement differently, and every one of them counts.
    """

    def __init__(self, rows, reviewed_modules, reviewed_axioms, contents=(),
                 reviews=HUMAN_REVIEWED_FOUNDATIONS, sources=ROOT / "proofs", templates=()):
        self.reviewed_modules = reviewed_modules
        self.reviewed_axioms = reviewed_axioms
        self.reviews = reviews
        self.sources = sources
        # What the replay describes: each declaration's module, first and last
        # source lines, what Lean generated beside it, and its content.
        self.contents, self.shown = {}, {}
        for owner, parts, lines, beside, *content in contents:
            # Lines with a name are those of the declaration that made this one.
            first, last, *maker = lines or (None, None)
            own = [first, last] if lines and not maker else None
            self.contents[tuple(parts)] = (tuple(owner), own, [tuple(n) for n in beside], content)
            self.shown[tuple(parts)] = lines and [first, last]
        self.closures, self.contained, self.records, self.stand_ins = {}, {}, {}, {}
        self.aliases, self._bridges, self._bridge_visiting = {}, {}, set()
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
        # Aeneas's own declarations of what it leaves to rind, by the
        # declaration of rind's that `declare_templates` finds each stands for.
        self.templates = defaultdict(list)
        for owner, parts, read, *content in templates:
            if (name := tuple(parts)) in self.contents or name in self.declarations:
                raise ValueError(f"{format_name(name)} is a name for Aeneas's templates alone")
            self.contents[name] = (tuple(owner), None, [], content)
            if read:
                self.templates[tuple(read)].append(name)

    def blockers(self, name, stated):
        """The unaudited modules or listed entries this declaration itself belongs to."""
        for owner, kind, _, _ in self.declarations[name]:
            if kind == "theorem" or (kind == "definition" and not stated):
                continue
            listed = ungrounded_spec(owner, name) if kind == "definition" else None
            if listed and self.cleared(name, "tiny-spec"):
                listed = None
            # No signature clears a model that computes on data.
            if kind == "definition" and (model := computing_hand_model(owner, name)):
                listed = model
            if listed or not (
                trusted_declaration(owner, name, kind, self.reviewed_modules, self.reviewed_axioms)
                or kind == "axiom" and self.cleared(name, "minimal-abi-axiom")
            ):
                yield owner, listed or format_name(owner)

    def successors(self, name, stated):
        """What a declaration visited one way leads to, and how that is visited."""
        for _, kind, types, bodies in self.declarations[name]:
            statement = stated or kind == "axiom"
            for dep in types:
                yield dep, statement
            for dep in bodies:
                yield dep, stated and kind == "definition"

    def cleared(self, name, category):
        """Whether a signature of `category` stands in for an audited source."""
        if name not in self.contents or not any(r.category == category for r in self.reviews):
            return False
        key, record = self.record(self.unit(name))
        review, _ = signature(key, record, self.reviews)
        return review is not None and review.category == category

    def closure(self, name):
        """Every described declaration `name`'s meaning rests on, itself
        included. The kernel checked the proofs, and rind's translated Rust is
        what a statement is about, so neither is followed, nor are toolchain
        libraries, which Lake pins. A proof is no part of it either. But what
        its statement rests on is, and what a `match` does, wherever Lean keeps
        the proof or the `match`."""
        if name not in self.closures:
            found, seen, todo = {name}, {name}, [name]
            while todo:
                n = todo.pop()
                deps = set(self.contents[n][2])
                for _, kind, types, bodies in self.declarations[n]:
                    deps.update(types, () if kind == "theorem" else bodies)
                for dep in deps - seen:
                    seen.add(dep)
                    own = not self.is_proof(dep) and not any(upstream(owner) or translated(owner) for owner, *_ in self.declarations[dep])
                    if own:
                        found.add(dep)
                    if own or self.is_proof(dep) or self.is_matcher(dep):
                        todo.append(dep)
            self.closures[name] = found
        return self.closures[name]

    def is_proof(self, name):
        """Whether the replay describes `name` as a theorem."""
        return name in self.contents and self.contents[name][3][0] == "theorem"

    def is_matcher(self, name):
        """Whether the replay describes `name` as what Lean made of a `match`,
        and not as a declaration somebody wrote under such a name."""
        if name not in self.contents or not MATCHER.fullmatch(str(name[-1])):
            return False
        _, lines, _, (kind, _) = self.contents[name]
        return kind == "definition" and lines is None

    def content(self, name, target):
        """What one declaration's type and then its value say, as digests after
        its universes, the same for every target's copy, where `target` is the
        one whose copy is read. Lean names the side proofs and the matchers it
        makes by number, after whichever declaration needed each first, so
        neither counts by name. A proof counts by what it states, since the
        kernel takes any proof of a statement for any other, and a matcher by
        all it is."""
        if (name, target) not in self.contained:
            _, (levels, facts, nodes, terms) = self.contents[name][3]
            digests = []
            for tag, *parts in nodes:
                if tag == "c" and (self.is_proof(made := tuple(parts[0])) or self.is_matcher(made)):
                    tag, parts = "made", [self.meaning(made, target), parts[1]]
                for i in NODE_CHILDREN.get(tag, ()):
                    parts[i] = digests[parts[i]]
                digests.append(checksum(shared([tag, *parts], target)))
            self.contained[name, target] = shared([levels, facts], target), [digests[t] for t in terms]
        return self.contained[name, target]

    def meaning(self, name, target):
        """A digest of what one declaration says, as `content` reads it."""
        return checksum([self.contents[name][3][0], *self.content(name, target)])

    def stand_in(self, name):
        """Whether `name` is an `opaque` that says only that some value has its
        type, and that type is the one Aeneas gives what it stands for: no
        proof can assume more of it, so it needs no signature. Fails where no
        template of this run's own translations declares it, where any that does
        gives another type, where its type reaches a definition of rind's, and
        where its value names one, or a proof, that its type does not."""
        if name not in self.stand_ins:
            declared = self.declarations[name]
            _, _, types, bodies = declared[0]
            self.stand_ins[name] = (
                len(declared) == 1 and name in self.contents and self.contents[name][3][0] == "opaque"
                and bool(self.templates[name])
                and all(self.typed(t) == self.typed(name) for t in self.templates[name])
                and all(upstream(owner) and kind == "definition" for n in bodies for owner, kind, _, _ in self.declarations[n])
                and self.generated(types)
            )
        return self.stand_ins[name]

    def typed(self, name):
        """A declaration's universes and a digest of its type."""
        universes, (type_, *_) = self.content(name, None)
        return universes, type_

    def generated(self, names):
        """Whether all that `names` rest on is a pinned library's, Aeneas's
        translation, or a stand-in for what that leaves out."""
        seen, todo = set(names), list(names)
        while todo:
            for owner, kind, types, bodies in self.declarations[name := todo.pop()]:
                if upstream(owner):
                    continue
                if not (translated(owner) or kind == "theorem" or self.stand_in(name)):
                    return False
                deps = {*types, *(bodies if kind == "definition" else ())} - seen
                seen |= deps
                todo.extend(deps)
        return True

    def _ctor_arity(self, ctor_name):
        if ctor_name not in self.contents:
            return None
        _, _, _, (kind, (_, facts, nodes, terms)) = self.contents[ctor_name]
        if kind != "constructor":
            return None
        _induct, _cidx, num_params = facts
        doms, _ = _unpack_pis(nodes, terms[0])
        return len(doms) - num_params

    def _translated_inductive(self, name):
        """For an Aeneas-translated inductive `rind.<target>.<path>`, return
        `(target, path, num_params, ctors)`."""
        if not name or name not in self.contents or len(name) < 3 or name[0] != "rind" or name[1] not in _BRIDGE_TARGETS:
            return None
        owner, _, _, (kind, (_, facts, _, _)) = self.contents[name]
        if kind != "inductive" or not translated(owner):
            return None
        num_params, _all_types, ctors = facts
        return name[1], name[2:], num_params, [tuple(c) for c in ctors]

    def _field_proj_index(self, nodes, idx, struct_name, var_bvar):
        nd = nodes[idx]
        if nd[0] == "j" and tuple(nd[1]) == struct_name and _is_bvar(nodes, nd[3], var_bvar):
            return nd[2]
        fn, args = _unpack_app(nodes, idx)
        c = _const_of(nodes, fn)
        if c and len(args) >= 1 and _is_bvar(nodes, args[-1], var_bvar) and c in self.contents:
            owner, _, _, (kind, (_, _, cnodes, cterms)) = self.contents[c]
            if kind == "definition" and translated(owner):
                _, cbody = _unpack_lams(cnodes, cterms[1])
                cnd = cnodes[cbody]
                if cnd[0] == "j" and tuple(cnd[1]) == struct_name and _is_bvar(cnodes, cnd[3], 0):
                    return cnd[2]
        return None

    def _matcher_arm_patterns(self, matcher_name):
        """Parse a compiler-generated `match_N`'s type, verifying parametricity
        over a universally quantified motive, and extract each arm's pattern."""
        if not matcher_name or not self.is_matcher(matcher_name):
            return None
        _, _, _, (kind, (_, _, nodes, terms)) = self.contents[matcher_name]
        if kind != "definition" or not terms:
            return None
        doms, ret = _unpack_pis(nodes, terms[0])
        rfn, rargs = _unpack_app(nodes, ret)
        if nodes[rfn][0] != "b" or len(rargs) != 1 or nodes[rargs[0]][0] != "b":
            return None
        motive_from_end, scrut_from_end = nodes[rfn][1], nodes[rargs[0]][1]
        if motive_from_end != scrut_from_end + 1:
            return None
        m = scrut_from_end
        motive_pos = len(doms) - 1 - motive_from_end
        scrut_pos = len(doms) - 1 - scrut_from_end
        if motive_pos < 0 or scrut_pos != motive_pos + 1:
            return None
        mdoms, mret = _unpack_pis(nodes, doms[motive_pos])
        if len(mdoms) != 1 or nodes[mret][0] != "s":
            return None
        patterns = []
        for a_idx in range(m):
            arm_pos = scrut_pos + 1 + a_idx
            arm_doms, arm_ret = _unpack_pis(nodes, doms[arm_pos])
            afn, aargs = _unpack_app(nodes, arm_ret)
            expected_motive = (arm_pos - motive_pos - 1) + len(arm_doms)
            if not _is_bvar(nodes, afn, expected_motive) or len(aargs) != 1:
                return None
            pat_idx = aargs[0]
            if nodes[pat_idx][0] == "b":
                patterns.append(("wild", len(arm_doms), None, False))
            else:
                pfn, pargs = _unpack_app(nodes, pat_idx)
                pc = _const_of(nodes, pfn)
                if not pc:
                    return None
                if len(arm_doms) == 1 and _const_of(nodes, arm_doms[0]) == ("Unit",):
                    patterns.append(("ctor", 0, pc, True))
                else:
                    k = len(arm_doms)
                    tail = pargs[len(pargs) - k:] if k else []
                    if k and not all(_is_bvar(nodes, tail[j], k - 1 - j) for j in range(k)):
                        return None
                    patterns.append(("ctor", k, pc, False))
        return motive_pos, patterns

    def _is_twin_struct_expr(self, nodes, expr_idx, src_ty, dst_ty, var_bvar):
        si, di = self._translated_inductive(src_ty), self._translated_inductive(dst_ty)
        if not (si and di) or si[0] == di[0] or si[1] != di[1] or si[2] != 0 or di[2] != 0:
            return False
        if len(si[3]) != 1 or len(di[3]) != 1:
            return False
        s_ctor, d_ctor = si[3][0], di[3][0]
        k = self._ctor_arity(s_ctor)
        if not k or self._ctor_arity(d_ctor) != k:
            return False
        fn, args = _unpack_app(nodes, expr_idx)
        if _const_of(nodes, fn) != d_ctor or len(args) != k:
            return False
        for i, arg in enumerate(args):
            if self._field_proj_index(nodes, arg, src_ty, var_bvar) == i:
                continue
            afn, aargs = _unpack_app(nodes, arg)
            ac = _const_of(nodes, afn)
            if ac and len(aargs) == 1 and self._is_bridge(ac) and self._field_proj_index(nodes, aargs[0], src_ty, var_bvar) == i:
                continue
            return False
        return True

    def _is_conv_of_var(self, nodes, expr_idx, var_bvar):
        if _is_bvar(nodes, expr_idx, var_bvar):
            return True
        fn, args = _unpack_app(nodes, expr_idx)
        c = _const_of(nodes, fn)
        if not (c and args and _is_bvar(nodes, args[-1], var_bvar) and self._is_bridge(c)):
            return False
        # Verify leading args to a polymorphic bridge (e.g. `resultOfDer α`) match its type-param count.
        _, _, _, (_, (_, _, bnodes, bterms)) = self.contents[c]
        btdoms, _ = _unpack_pis(bnodes, bterms[0])
        return len(args) == len(btdoms) and all(bnodes[d][0] == "s" for d in btdoms[:-1])

    def _is_bridge(self, name):
        """Whether `name` is a kernel-verified same-Rust-path isomorphism or
        container map between two Aeneas translations (`rind.der.<P>` ↔
        `rind.<target>.<P>`)."""
        if name in self._bridges:
            return self._bridges[name]
        if name in self._bridge_visiting or name not in self.contents or len(self.declarations[name]) != 1:
            return False
        self._bridge_visiting.add(name)
        res = self._check_bridge(name)
        self._bridge_visiting.remove(name)
        self._bridges[name] = res
        return res

    def _check_bridge(self, name):
        _, _, _, (kind, (_, _, nodes, terms)) = self.contents[name]
        if kind != "definition" or len(terms) < 2 or self.unsignable(name):
            return False
        doms, body = _unpack_lams(nodes, terms[1])
        tdoms, tret = _unpack_pis(nodes, terms[0])
        # 1a. Same-Rust-path struct isomorphism (e.g. oidOfDer / oidToDer).
        if len(doms) == 1 and len(tdoms) == 1:
            src_c, dst_c = _const_of(nodes, tdoms[0]), _const_of(nodes, tret)
            if src_c and dst_c and self._is_twin_struct_expr(nodes, body, src_c, dst_c, 0):
                return True
        # 1b & 1c. Exhaustive matcher over twin inductive or Result/Option container.
        if len(doms) >= 1:
            bfn, bargs = _unpack_app(nodes, body)
            mp = self._matcher_arm_patterns(_const_of(nodes, bfn))
            if mp is not None:
                m_params, patterns = mp
                if len(bargs) == m_params + 2 + len(patterns) and _is_bvar(nodes, bargs[m_params + 1], 0):
                    arms = bargs[m_params + 2:]
                    if len(tdoms) == 1:
                        si = self._translated_inductive(_const_of(nodes, tdoms[0]))
                        di = self._translated_inductive(_const_of(nodes, tret))
                        if si and di and si[0] != di[0] and si[1] == di[1] and si[2] == 0 and di[2] == 0:
                            s_ctors, d_ctors = si[3], di[3]
                            if [c[-1] for c in s_ctors] == [c[-1] for c in d_ctors] and len(patterns) == len(s_ctors):
                                seen_ctors = set()
                                ok = True
                                for (pkind, parity, pctor, unit_dummy), arm_idx in zip(patterns, arms):
                                    if pkind != "ctor" or pctor not in s_ctors or pctor in seen_ctors:
                                        ok = False
                                        break
                                    seen_ctors.add(pctor)
                                    want_d = d_ctors[s_ctors.index(pctor)]
                                    adoms, abody = _unpack_lams(nodes, arm_idx)
                                    if len(adoms) != (1 if unit_dummy else parity):
                                        ok = False
                                        break
                                    afn, aargs = _unpack_app(nodes, abody)
                                    if _const_of(nodes, afn) != want_d or len(aargs) != parity:
                                        ok = False
                                        break
                                    if not all(self._is_conv_of_var(nodes, aargs[j], parity - 1 - j) for j in range(parity)):
                                        ok = False
                                        break
                                if ok and len(seen_ctors) == len(s_ctors):
                                    return True
                    # Result / Option container bridge preserving constructor names.
                    sfn, sargs = _unpack_app(nodes, tdoms[-1])
                    dfn, dargs = _unpack_app(nodes, tret)
                    sc, dc = _const_of(nodes, sfn), _const_of(nodes, dfn)
                    if sc == dc and sc in (("Aeneas", "Std", "core", "result", "Result"), ("Option",)):
                        want_ctors = (
                            {("Aeneas", "Std", "core", "result", "Result", "Ok"),
                             ("Aeneas", "Std", "core", "result", "Result", "Err")}
                            if sc[-1] == "Result" else {("Option", "some"), ("Option", "none")}
                        )
                        seen_ctors = set()
                        ok = True
                        for (pkind, parity, pctor, unit_dummy), arm_idx in zip(patterns, arms):
                            if pkind != "ctor" or pctor not in want_ctors or pctor in seen_ctors:
                                ok = False
                                break
                            seen_ctors.add(pctor)
                            adoms, abody = _unpack_lams(nodes, arm_idx)
                            if len(adoms) != (1 if unit_dummy else parity):
                                ok = False
                                break
                            afn, aargs = _unpack_app(nodes, abody)
                            if _const_of(nodes, afn) != pctor:
                                ok = False
                                break
                            payload = aargs[len(dargs):]
                            if len(payload) != parity:
                                ok = False
                                break
                            t_pos = 0 if pctor[-1] in ("Ok", "some") else 1
                            st_c = _const_of(nodes, sargs[t_pos]) if t_pos < len(sargs) else None
                            dt_c = _const_of(nodes, dargs[t_pos]) if t_pos < len(dargs) else None
                            for j in range(parity):
                                vb = parity - 1 - j
                                if self._is_conv_of_var(nodes, payload[j], vb):
                                    continue
                                if st_c and dt_c and self._is_twin_struct_expr(nodes, payload[j], st_c, dt_c, vb):
                                    continue
                                ok = False
                                break
                            if not ok:
                                break
                        if ok and seen_ctors == want_ctors:
                            return True
        # 1c-Slice: `Slice.from (List.map bridge s.val) proof` (e.g. oidsToDer).
        if len(doms) == 1 and len(tdoms) == 1:
            sfn, _ = _unpack_app(nodes, tdoms[0])
            dfn, _ = _unpack_app(nodes, tret)
            if _const_of(nodes, sfn) == ("Aeneas", "Std", "Slice") and _const_of(nodes, dfn) == ("Aeneas", "Std", "Slice"):
                bfn, bargs = _unpack_app(nodes, body)
                if _const_of(nodes, bfn) == ("Aeneas", "Std", "Slice", "from") and len(bargs) >= 3:
                    mfn, margs = _unpack_app(nodes, bargs[-2])
                    pfn, _ = _unpack_app(nodes, bargs[-1])
                    pc = _const_of(nodes, pfn)
                    if _const_of(nodes, mfn) == ("List", "map") and len(margs) == 4 and (pc and self.is_proof(pc)):
                        mapper = _const_of(nodes, margs[2])
                        # Verify the mapped list is `s.val` (projection 0 of bvar 0).
                        sval = nodes[margs[3]]
                        vfn, vargs = _unpack_app(nodes, margs[3])
                        is_sval = (
                            (sval[0] == "j" and tuple(sval[1]) == ("Aeneas", "Std", "Slice") and sval[2] == 0 and _is_bvar(nodes, sval[3], 0))
                            or (_const_of(nodes, vfn) == ("Aeneas", "Std", "Slice", "val") and vargs and _is_bvar(nodes, vargs[-1], 0))
                        )
                        if is_sval and mapper and self._is_bridge(mapper):
                            return True
        return False

    def alias(self, name):
        """Whether `name` is a non-template, kernel-verified same-Rust-path
        type-isomorphism bridge (`rind.der.<P>` ↔ `rind.<target>.<P>`) or a
        compiler-generated matcher of a theorem statement, which makes no claim
        about Rust code or target `cfg` behavior."""
        if name not in self.aliases:
            ok = False
            if name in self.contents and len(self.declarations[name]) == 1 and not self.templates[name]:
                owner, _, _, (kind, _) = self.contents[name]
                if (
                    kind == "definition" and not self.unsignable(name)
                    and not any(self.unsignable(n) for n in self.closure(name))
                    and not computing_hand_model(owner, name)
                    and not listing("API policy", owner, name)
                    and not ungrounded_spec(owner, name)
                ):
                    ok = (
                        (self.is_matcher(name) and any(k == "theorem" for _, k, _, _ in self.declarations.get(name[:-1], ())))
                        or self._is_bridge(name)
                    )
            self.aliases[name] = ok
        return self.aliases[name]

    def unit(self, name):
        """The declaration a reader sees `name` in: the one whose source also
        makes it, as a type's makes its constructors, and whose digest covers
        it, or else itself."""
        owner, lines, *_ = self.contents[name]
        for cut in range(1, len(name)):
            parent = name[:cut]
            if parent not in self.contents or self.contents[parent][0] != owner or name not in self.closure(parent):
                continue
            around = self.contents[parent][1]
            if not lines or around and around[0] <= lines[0] and lines[1] <= around[1]:
                return parent
        return name

    def unsignable(self, name):
        """Why no signature can cover `name`, judged by its kind and what it names."""
        owner, _, _, (kind, _) = self.contents[name]
        uses = {format_name(dep) for _, _, types, bodies in self.declarations[name] for dep in (*types, *bodies)
                if not any(translated(module) for module, *_ in self.declarations[dep])}
        return unsignable(format_name(owner), format_name(name), kind, uses)

    def key(self, name):
        """What a signature calls a declaration."""
        return f"{format_name(self.contents[name][0])}:{format_name(name)}"

    def record(self, name):
        """What the maintainer signs of a declaration, and its key: the digest
        and size of all it rests on, and its own source."""
        if name not in self.records:
            owner, _, _, (kind, _) = self.contents[name]
            closure = self.closure(name)
            target = name[1] if len(name) > 2 and name[0] == "rind" and name[1].capitalize() in TARGETS else None
            # The meaning of what names a matcher holds the matcher's.
            signed = sorted(shared([n, self.meaning(n, target)], target) for n in closure if n == name or not self.is_matcher(n))
            source = source_text(self.sources, owner, self.shown[name])
            # No Lean term holds what an upstream theorem's axiom speaks for: its
            # Rust, and the theorem, which a quoted axiom's docstring states.
            quoted = (owner, name) in quoted_axioms()
            rust = checksum(rust_binding(name)) if quoted or kind == "axiom" and name in hol_axioms() else None
            spans = defaultdict(list)
            for n in closure:
                module, span, *_ = self.contents[n]
                if span and format_name(module) not in VENDORED_UPSTREAM and not self.unsignable(n):
                    spans[module].append(span)
            record = {
                "axiom": kind == "axiom",
                "lines": sum(source_lines(self.sources, m, at) for m, at in spans.items()),
                "sha256": checksum([signed, rust, *([source] if quoted else [])]),
                "source": source,
                **({"rust": rust} if rust else {}),
            }
            if self.stand_in(name):
                record["stand_in"] = True
            elif refused := sorted({f"{format_name(self.contents[n][0])}: {why}" for n in closure if (why := self.unsignable(n))}):
                record["refused"] = refused[0]
            elif not record["source"]:
                record["refused"] = "a declaration with no source to read"
            elif self.alias(name):
                record["alias"] = True
            self.records[name] = (self.key(name), record)
        return self.records[name]

    def foundations(self, root):
        """The record of each declaration the maintainer must sign before
        `root` counts: every axiom its proof uses and every definition its
        statement or theirs rests on. The kernel's own axioms, `bv_decide`'s
        certificates, which cake_lpr rechecks, toolchain libraries, vendored
        upstream specs and translated Rust need none. Nor does a matcher that
        another record's digest holds, whose own text shows the `match`. A
        `stand_in` is listed only so that an edit to it shows before the next
        replay."""
        found, matchers, seen, todo = set(), set(), set(), [self.start(root)]
        while todo:
            name, stated = node = todo.pop()
            if node in seen:
                continue
            seen.add(node)
            todo.extend(self.successors(name, stated))
            for owner, kind, _, _ in self.declarations[name]:
                if (kind == "axiom" and name not in STANDARD) or (kind == "definition" and stated):
                    if not (upstream(owner) or translated(owner) or format_name(owner) in VENDORED_UPSTREAM):
                        if name not in self.contents:
                            raise ValueError(f"the replay describes no {format_name(name)}, which {format_name(root)} rests on")
                        (matchers if self.is_matcher(name) else found).add(name)
        found |= {n for n in matchers if not any(n in self.closure(self.unit(user)) for user in found)}
        return dict(self.record(self.unit(name)) for name in found)

    def named(self):
        """The key and record of every target's copy of what a review names."""
        wanted = {any_target(r.key) for r in self.reviews}
        copies = {n: self.record(n) for n in self.contents if any_target(self.key(n)) in wanted and self.unit(n) == n}
        return {n: copy for n, copy in copies.items() if any(concerns(r, *copy) for r in self.reviews)}

    def signed(self):
        """The record of each copy a review covers, whether or not a ✓ rests on
        it yet, and of each declaration under it, whose own text an edit can
        change. Another target's copy with another digest is not signed."""
        covered = {n for n, copy in self.named().items() if signature(*copy, self.reviews)[0]}
        # What names a matcher shows it, and `check_vendored` pins what is vendored.
        under = {self.unit(d) for n in covered for d in self.closure(n)
                 if not self.is_matcher(d) and format_name(self.contents[d][0]) not in VENDORED_UPSTREAM}
        return dict(self.record(n) for n in covered | under)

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
        """Propagate blockers and generated HOL axioms in the same fixed point.
        Even an audited axiom needs replay evidence when a ✓ reaches it."""
        order = self.visit(roots)
        bits, hol, reach, stated_modules = {}, {}, {}, set()
        generated = generated_hol_axioms()
        for name, stated in order:
            mask = 0
            for _, reason in self.blockers(name, stated):
                mask |= 1 << bits.setdefault(reason, len(bits) + len(hol))
            if name in generated and any(kind == "axiom" for _, kind, _, _ in self.declarations[name]):
                mask |= 1 << hol.setdefault(format_name(name), len(bits) + len(hol))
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

        def reached(index):
            names = sorted(index)
            return {root: [n for n in names if reach[self.start(root)] >> index[n] & 1] for root in roots}

        return reached(bits), stated_modules, reached(hol)

    def paths(self, root):
        """For each blocker `classify` gives a root, a shortest path to one of
        its declarations, the first in dependency-name order."""
        start = self.start(root)
        queue, came_from, found = deque([start]), {start: None}, {}
        while queue:
            node = queue.popleft()
            for owner, reason in self.blockers(*node):
                if reason not in found:
                    found[reason] = {"declaration": format_name(owner + node[0]), "path": self.path(came_from, node)}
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


def rust_binding(name):
    """The Rust an upstream theorem's axiom speaks for: how HOL Light's manifest
    binds it, where that generates it, and the file holding the wrapper and its
    `asm!` block, with every file that one takes assembly or tables from."""
    if entry := hol_axioms().get(name):
        start = (ROOT / "rind/src" / "/".join(entry["wrapper"].split("::")[1:-1])).with_suffix(".rs")
    else:
        start, = (ROOT / rust for (_, quoted), rust in quoted_axioms().items() if quoted == name)
    todo, texts = [start], {}
    while todo:
        path = todo.pop()
        shown = path.relative_to(ROOT).as_posix()
        if shown not in texts:
            texts[shown] = path.read_text()
            if path.suffix == ".rs":
                todo.extend(taken_files(path, texts[shown]))
    return [entry, texts]


def taken_files(path, text):
    """The files a Rust file's `include!`s and foreign `asm!` symbols name."""
    for symbol in re.findall(r"\bsym\s+(\w+(?:::\w+)+)", text):
        first, *modules, _ = symbol.split("::")
        root = {"crate": ROOT / "rind/src", "super": path.parent, "vg": path.parent / "vg"}.get(first)
        if not (root and modules and (file := root.joinpath(*modules).with_suffix(".rs")).is_file()):
            raise ValueError(f"{path}: cannot tell which file holds {symbol}")
        yield file
    for include in re.finditer(r"\binclude(?:_str|_bytes)?!\s*\(\s*", text):
        # A macro names a file by its argument, which the invocations spell out.
        argument = re.compile(r'"([^"]+)"|concat!\(\s*"([^"]*)",\s*stringify!\(\$\w+\),\s*"([^"]*)"\s*\)').match(text, include.end())
        if not argument:
            raise ValueError(f"{path}: cannot tell what {text[include.start():].splitlines()[0]} includes")
        whole, before, after = argument.groups()
        names = [whole] if whole else [f"{before}{word}{after}" for word in sorted(set(re.findall(r"\w+", text)))]
        files = [file for name in names if (file := path.parent / name).is_file()]
        if not files:
            raise ValueError(f"{path}: no file for {argument[0]}")
        yield from files


# What can start the command after a declaration. Anything else continues it.
COMMAND = re.compile(
    r"\s*(?:\Z|@\[|#|deriving\s+instance\b|(?:abbrev|alias|attribute|axiom|class|def|elab|end|example|export|include|inductive"
    r"|initialize|instance|lemma|local|macro|macro_rules|meta|mutual|namespace|noncomputable|nonrec|notation|omit|opaque|open|partial"
    r"|private|protected|public|run_cmd|scoped|section|set_option|structure|syntax|theorem|universe|unsafe|variable)\b)"
)


def declares(text, source):
    """Whether `source` is all of a declaration in `text`, not just its start."""
    at = text.find(source)
    while at >= 0:
        end = at + len(source)
        if text[at - 1:at] in ("", "\n") and text[end:end + 1] in ("", "\n") and COMMAND.match(strip(text[end:])):
            return True
        at = text.find(source, at + 1)
    return False


def originals(module, tracked):
    """The committed files that hold a module's text: its own, or else those
    admin/lean-copies makes it from. One that Aeneas writes from Rust has none."""
    return sorted({lean_path(chain[0]) for chain in lineages(module, tracked)})


def edited(foundations, root=ROOT, tracked=None):
    """Why each of a theorem's `foundations` that this checkout no longer holds
    as recorded is stale, so that an edit voids its review before the next
    replay does. All that a foundation rests on is another, so their own texts
    suffice. Only the replay sees what changes a text's meaning from outside
    it, such as an `open`, or a module admin/prove generates from Rust."""
    if tracked is None:
        tracked = subprocess.check_output(["git", "ls-files", "proofs"], cwd=root, text=True).splitlines()
    tracked = set(tracked)

    @functools.cache
    def shared(text):
        return re.sub(rf"(?i:{'|'.join(TARGETS)})", "*", text)

    @functools.cache
    def texts(module):
        return [(root / path).read_text() for path in originals(module, tracked)]

    changed = {}
    for key, record in sorted(foundations.items()):
        module, _, name = key.partition(":")
        held = texts(module)
        if "original" in record:
            same = record["original"] == checksum(held)
        else:
            same = not held or any(declares(shared(text), shared(record["source"])) for text in held)
        if not same:
            changed[key] = "changed since the last replay"
        elif "rust" in record and record["rust"] != checksum(rust_binding(tuple(name.split(".")))):
            changed[key] = "speaks for Rust that changed since the last replay"
    return changed


def pin_originals(evidence, root=ROOT, tracked=None):
    """Where a copy differs from its original by more than its target's name,
    record the original files' digest, so that any edit to them voids it."""
    if tracked is None:
        tracked = subprocess.check_output(["git", "ls-files", "proofs"], cwd=root, text=True).splitlines()
    for e in evidence.values():
        for key in edited(e.get("foundations", {}), root, tracked):
            held = [(root / path).read_text() for path in originals(key.partition(":")[0], set(tracked))]
            e["foundations"][key]["original"] = checksum(held)


def source_path(sources, module):
    return Path(sources) / source_file(module)


def source_lines(sources, module, spans):
    """How many lines of a module some declarations' spans hold beyond comments."""
    merged = []
    for first, last in sorted(spans):
        if merged and first <= merged[-1][1]:
            merged[-1][1] = max(last, merged[-1][1])
        else:
            merged.append([first, last])
    return sum(bool(line.strip()) for span in merged for line in strip(source_text(sources, module, span)).split("\n"))


def source_text(sources, module, lines):
    """A declaration's own text, or none where Lean records no place for it."""
    if not lines:
        return ""
    return "\n".join(source_path(sources, module).read_text().split("\n")[lines[0] - 1:lines[1]])


def described(entries, reviews=HUMAN_REVIEWED_FOUNDATIONS):
    """What the replay must describe: each theorem behind a ✓, and each
    declaration a review names, in every target it may be copied to."""
    names = full_theorems(entries)
    for r in reviews:
        names.add(r.declaration)
        if (open_name := any_target(r.declaration)) != r.declaration:
            names.update(open_name.replace("*", t.lower(), 1) for t in TARGETS)
    return names


def replay_groups(directory, reviewed_modules, reviewed_axioms, reviews=HUMAN_REVIEWED_FOUNDATIONS, sources=ROOT / "proofs"):
    """Yield each replay group's graph. Groups reuse names, so never mix them."""
    for path in sorted(Path(directory).glob("*.jsonl")):
        yield replay_group(path, reviewed_modules, reviewed_axioms, reviews, sources)


def replay_group(path, reviewed_modules, reviewed_axioms, reviews, sources):
    """The graph of the replay group in `path`."""
    def rows(path):
        return map(json.loads, path.read_text().splitlines() if path.exists() else [])

    with path.open() as stream:
        return Graph(map(json.loads, stream), reviewed_modules, reviewed_axioms, rows(path.with_suffix(".declarations")),
                     reviews, sources, rows(path.with_name(TEMPLATES)))


def declare_templates(directory, translations, sources=ROOT / "proofs", env=os.environ, allowed=None):
    """Write what Aeneas itself declares in place of each type and function
    that `translations`, the directories it wrote in this run, leave to rind's
    `*External.lean`, for `Graph.stand_in`: its `*External_Template.lean`, which
    nothing imports, each compiled where its translation reads those names.
    Each declaration goes with the one of rind's, in any of the replay's graphs
    in `directory`, that its translation finds by that name: the first in its
    namespace or one above."""
    templates = [(t, (*t.parent.relative_to(d).parts, "Types"))
                 for d in sorted({Path(d) for d in translations}) for t in sorted(d.rglob("*External_Template.lean"))]
    if allowed is not None:
        templates = [(t, types) for t, types in templates if ".".join(types) in allowed]
    with tempfile.TemporaryDirectory() as built:
        env = {**env, "LEAN_PATH": os.pathsep.join(filter(None, (built, env.get("LEAN_PATH"))))}

        def declare(at):
            template, types = templates[at]
            header, *declarations = re.split(r"(?m)^(?=/-- \[)", template.read_text())
            scope, opened = re.search(r"(?m)^namespace (\S+)\n(open .*\n)?", source_path(sources, types).read_text()).groups()
            # The types' template imports nothing that declares a sibling's namespace.
            if "FunsExternal" not in template.name:
                opened = None
            # One that names what only a hand-written module declares keeps an
            # error in its type, which then matches none.
            text = "#guard_msgs (drop all) in\n".join([f"{header}namespace {scope}.«{TEMPLATE}{at}»\n{opened or ''}", *declarations])
            source = Path(built) / f"Template{at}.lean"
            source.write_text(text)
            subprocess.run(["lean", f"--root={built}", "-o", source.with_suffix(".olean"), source], cwd=sources, env=env, check=True)
            return len(re.findall(r"(?m)^axiom\b", text))

        with ThreadPoolExecutor(min(8, os.cpu_count())) as pool:
            declared = sum(pool.map(declare, range(len(templates))))
        out = Path(built) / TEMPLATES
        subprocess.run(["lean", "--run", ROOT / "admin/kernel-replay.lean", f"--describe-only={out}",
                        *(f"Template{at}" for at in range(len(templates)))], cwd=sources, env=env, check=True)
        rows = [json.loads(row) for row in out.read_text().splitlines()]
    ours = {tuple(json.loads(row)[1]) for path in Path(directory).glob("*.jsonl") for row in path.open()}

    def read(name):
        at = next(i for i, part in enumerate(name) if str(part).startswith(TEMPLATE))
        return next((n for i in range(at, -1, -1) if (n := (*name[:i], *name[at + 1:])) in ours), None)

    if (found := sum(kind == "axiom" for *_, kind, _ in rows)) != declared:
        raise ValueError(f"read {found} of the {declared} declarations in Aeneas's templates")
    (Path(directory) / TEMPLATES).write_text("".join(
        json.dumps([owner, name, read(name) if kind == "axiom" else None, kind, content]) + "\n"
        for owner, name, _, _, kind, content in rows))


def add_records(found, records):
    """Collect the records another replay group gives."""
    for key, record in records.items():
        if found.setdefault(key, record) != record:
            raise ValueError(f"two replay groups disagree on {key}")


def add_foundations(found, graph, theorems):
    """Collect each theorem's foundations from another group that replays it."""
    for theorem in theorems:
        if (name := tuple(theorem.split("."))) in graph.declarations:
            add_records(found.setdefault(theorem, {}), graph.foundations(name))


# The evidence of a declaration under no signature that precedes its ✓.
UNSIGNED = {"blockers": [], "assumes": [], "foundations": {}}


def signed_ahead(records, evidence):
    """The evidence of each declaration signed, or under one that is, that none
    of `evidence`'s theorems lists: itself, under its own key, whose colon no
    theorem's name holds."""
    listed = {k for e in evidence.values() for k in e.get("foundations", ())}
    return {k: UNSIGNED | {"foundations": {k: r}} for k, r in records.items() if k not in listed}


def foundations_of(graphs, theorems):
    """Each theorem's foundations, from every group that replays it."""
    found = {}
    for graph in graphs:
        add_foundations(found, graph, theorems)
    if missing := theorems - found.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    return found


class GroupEvidence(NamedTuple):
    """What one replay group says of the pinned theorems it replays."""

    foundations: dict
    signed: dict
    named: dict
    # Each theorem's blockers, and the modules that prove it.
    blockers: dict
    hol_axioms: dict
    owners: dict
    stated_modules: set
    statements: dict
    # Every (module, name) the group defines.
    declared: set
    witnesses: set


def group_evidence(path, wanted, reviewed_modules, reviewed_axioms, signing, reviews, sources, required=frozenset()):
    """Read one replay group for `evidence_of`, which can run each in a process
    of its own, so it returns only what the others' must be merged with."""
    graph = replay_group(path, reviewed_modules, reviewed_axioms, reviews, sources)
    foundations = {}
    add_foundations(foundations, graph, signing)
    here = sorted(wanted.keys() & graph.declarations.keys())
    found, stated, hol = graph.classify(here)
    return GroupEvidence(
        foundations, graph.signed(), dict(graph.named().values()),
        {wanted[name]: found[name] for name in here},
        {wanted[name]: hol[name] for name in here},
        {wanted[name]: {format_name(row[0]) for row in graph.declarations[name]} for name in here},
        stated, graph.statements,
        {(owner, name) for name, alternatives in graph.declarations.items()
         for owner, kind, _, _ in alternatives if kind == "definition"},
        {(name, owner) for name in required for owner, *_ in graph.declarations.get(name, ())},
    )


def evidence_of(directory, roots, reviewed_modules, reviewed_axioms, declared=None, signing=frozenset(),
                reviews=HUMAN_REVIEWED_FOUNDATIONS, sources=ROOT / "proofs", owners=None, workers=1):
    """What each pinned theorem rests on: its unaudited `blockers`, and the
    requirements its statement `assumes`, plus the modules whose definitions
    those statements name. Those in `signing` also list the `foundations` the
    maintainer must sign, and what is signed before any of them needs it, with
    all under that, is there by its own key (`signed_ahead`). `declared` collects every (module, name) replayed,
    and `owners` the modules that prove each theorem. `workers` processes read the
    groups, the largest first, since the last one to start sets when they end."""
    wanted = {tuple(n.split(".")): n for n in roots}
    blockers, statements, stated_modules, foundations, signed, named = {}, {}, set(), {}, {}, {}
    hol = defaultdict(set)
    paths = sorted(Path(directory).glob("*.jsonl"), key=lambda p: p.stat().st_size, reverse=True)
    required_path = Path(sources) / "required-witnesses.txt"
    required = {tuple(name.split(".")) for name in required_path.read_text().splitlines()} if required_path.is_file() else set()
    required_owners = defaultdict(set)
    read = functools.partial(group_evidence, wanted=wanted, reviewed_modules=reviewed_modules, reviewed_axioms=reviewed_axioms,
                             signing=signing, reviews=reviews, sources=sources, required=required)
    with ProcessPoolExecutor(workers) if workers > 1 else nullcontext() as pool:
        for group in pool.map(read, paths) if pool else map(read, paths):
            for name, owner in group.witnesses:
                required_owners[name].add(owner)
            for theorem, records in group.foundations.items():
                add_records(foundations.setdefault(theorem, {}), records)
            add_records(signed, group.signed)
            add_records(named, group.named)
            stated_modules |= group.stated_modules
            for theorem, found in group.blockers.items():
                blockers.setdefault(theorem, set()).update(found)
                hol[theorem].update(group.hol_axioms[theorem])
            if owners is not None:
                for theorem, modules in group.owners.items():
                    owners.setdefault(theorem, set()).update(modules)
            for name, statement in group.statements.items():
                if name not in wanted or statements.setdefault(wanted[name], statement) is not statement:
                    raise ValueError(f"the kernel replay read an unpinned or second statement of {format_name(name)}")
            if declared is not None:
                declared |= group.declared
    if collisions := {name: owners for name, owners in required_owners.items() if len(owners) > 1}:
        detail = ", ".join(f"{format_name(name)} ({', '.join(sorted(format_name(owner) for owner in owners))})"
                           for name, owners in sorted(collisions.items()))
        raise ValueError(f"required witness declarations have multiple owners: {detail}")
    if missing := roots - blockers.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    if missing := roots - statements.keys():
        raise ValueError(f"the kernel replay read no statement of {sorted(missing)}")
    # A review that covers no copy keeps each it names, so that `check_used` can
    # say what changed.
    for r in reviews:
        copies = {key: record for key, record in named.items() if concerns(r, key, record)}
        if not any(signature(key, record, [r])[0] for key, record in copies.items()):
            add_records(signed, copies)
    outright = unconditional(statements)
    evidence = {
        root: {
            "blockers": sorted(blockers[root]),
            **({"hol_axioms": sorted(hol[root])} if hol[root] else {}),
            "assumes": assumptions(root, statements, outright),
            **({"foundations": dict(sorted(foundations[root].items()))} if root in signing else {}),
        }
        for root in sorted(roots)
    }
    return evidence | signed_ahead(signed, evidence), stated_modules


def unconditional(statements):
    """The pinned theorems that hold without a condition on their own variables,
    since a proof under one is not a proof for all of them."""
    return {name for name, s in statements.items() if not any(map(conditional, s["assumes"]))}


def assumptions(owner, statements, outright):
    """What it takes to accept all the theorem `owner` assumes, each noting the
    predicates its conclusion makes that condition `within`."""
    return deduplicate([
        r | ({"within": [format_name(p) for p in a["within"]]} if a.get("within") else {})
        for a in statements[owner]["assumes"] for r in requirements(a, statements, owner, outright)
    ])


def deduplicate(requirements):
    return [json.loads(r) for r in sorted({json.dumps(r, sort_keys=True) for r in requirements})]


def reach_dependencies(directory, roots, reviewed_modules, reviewed_axioms):
    """Report every blocker of each theorem root, by the name its evidence
    gives it, each with a path that demonstrates it."""
    result = {}
    for graph in replay_groups(directory, reviewed_modules, reviewed_axioms):
        for root in sorted(roots):
            if (name := tuple(root.split("."))) in graph.declarations:
                for blocker, finding in graph.paths(name).items():
                    current = result.setdefault(root, {}).get(blocker)
                    if current is None or (len(finding["path"]), finding["path"]) < (len(current["path"]), current["path"]):
                        result[root][blocker] = finding
                result.setdefault(root, {})
    if missing := roots - result.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    return result


def operands(e):
    """The subexpressions of one of kernel-replay.lean's expressions, whose
    first item is its kind, and how many binders each is under."""
    match e[0]:
        case "a":
            return [(e[1], 0), (e[2], 0)]
        case "l" | "p":
            return [(e[1], 0), (e[2], 1)]
        case "t":
            return [(e[1], 0), (e[2], 0), (e[3], 1)]
        case "j":
            return [(e[3], 0)]
        case _:
            return []


def covers(claim, assumption, exact):
    """Whether a pinned theorem's `claim` is `assumption` or a generalization.

    Both are kernel-replay.lean's expressions. A variable of the claim's own
    statement stands for anything, but one of the assumption's only for itself.
    Unless `exact`, a claim about a result, such as a new key's invariant,
    also covers the assumption where its argument depends on its variables."""
    if head(claim)[0] != "v" and head(claim) != head(assumption):
        return False
    bound = {}

    def has_variable(e):
        return e[0] == "v" or any(has_variable(x) for x, _ in operands(e))

    def same(c, a):
        if c[0] == "v":
            # It was bound first, so it cannot depend on what is bound within.
            return not escapes(a) and bound.setdefault(c[1], a) == a
        within, other = operands(c), operands(a)
        if c[0] != a[0] or not within:
            return c == a
        return (c[0] != "j" or c[1:3] == a[1:3]) and all(same(x, y) for (x, _), (y, _) in zip(within, other))

    def arguments(e):
        args = []
        while e[0] == "a":
            args.append(e[2])
            e = e[1]
        return e, args

    if exact:
        return same(claim, assumption)
    (_, claimed), (_, assumed) = arguments(claim), arguments(assumption)
    return head(claim)[0] != "v" and len(claimed) == len(assumed) and all(
        has_variable(c) or same(c, a) for c, a in zip(claimed, assumed)
    )


def head(e):
    while e[0] == "a":
        e = e[1]
    return e


def requirements(node, statements, owner, outright, within=None):
    """What it takes to accept one assumption of the theorem `owner`, all of it.

    A requirement names the assumption and `by`, the pinned theorems that
    prove it, and may have `parts`, requirements that suffice together. An
    assumption counts as proven in one of these ways:

    - it only restricts the theorem's variables, as a length's bound or a
      choice of algorithm does;
    - it says only what the machine and system return (`ENVIRONMENT`);
    - it restricts an input as `INPUT_PRECONDITIONS` reviewed;
    - one of the `unconditional` pinned theorems, `outright`, proves it;
    - it is an invariant of a value of rind's own type, such as a key, or a
      predicate that runs no code, and a pinned theorem establishes it,
      normally the value's constructor. Where `owner` only preserves it, as a
      hash's update does, any other theorem that establishes some case of it,
      such as the empty input's, starts it;
    - it only stands for assumptions that are each proven.

    Everything else stays open, with `by` empty: a claim about rind's code or
    one no variable of the theorem limits, whatever its name.
    """
    code = [tuple(c) for c in node["code"] if not of_environment(c)]
    if not node.get("carries") and (environmental(node) or selects(node["expr"])):
        return []
    predicate = node["predicate"] and tuple(node["predicate"])
    if predicate and not code and not node["closed"] and untargeted(predicate) in INPUT_PRECONDITIONS:
        return []
    by = {name for name in outright if any(covers(c, node["expr"], True) for c in statements[name]["concludes"])}
    # Only constructors make a value of rind's own type, so what each result
    # satisfies, every such value does. A routine's contract for one length,
    # say, is none for another, so `value` allows a number that the conclusion
    # runs no code on, such as the scalar a key holds, but none that it does.
    if predicate and not node["closed"] and (node["value"] or not code):
        def establishing(matches):
            return {name for name, s in statements.items()
                    if any(matches(c) and (name in outright or c not in s["concludes"]) for c in s["establishes"])}

        by |= establishing(lambda c: covers(c, node["expr"], False))
        if owner in by:
            by |= establishing(lambda c: head(c) == head(node["expr"])) - {owner}
    name = describe(node) if predicate or node.get("carries") else within or describe(node)
    result = {"assumption": name, "by": sorted(by)}
    if node["parts"] and not node.get("carries"):
        if predicate and invariant(node):
            return [result]
        parts = deduplicate([r for part in node["parts"] for r in requirements(part, statements, owner, outright, name)])
        # Only its parts can prove it where no theorem proves the whole.
        return [result | {"parts": parts}] if parts and by else parts
    # An equation or a bound on the theorem's inputs.
    if not (node.get("carries") or predicate or node["closed"] or code):
        return []
    return [result]


def environmental(node, narrows=True):
    """Whether an assumption says something of rind's environment and nothing else.

    A part that names nothing of rind's may only narrow what the environment
    returned, as `o = none` does under `∃ o, check = ok o`. Otherwise it could
    be false, which proves anything, as could a denial of what it returned. The
    `body` of a `∀` or an implication must pass by itself, and narrow nothing,
    since that could limit what the `∀` ranges over. Any other binder may hide a
    second claim, as a subtype's does."""
    if parts := node["parts"]:
        met = [environmental(p, narrows) for p in parts]
        return any(met) and all(m or (narrows and not p["claims"] and escapes(p["expr"])) for m, p in zip(met, parts))
    denies = {("False",), ("Not",)} & {tuple(c) for c in constants(node["expr"])}
    if not node["claims"] or denies or not all(map(of_environment, node["claims"])):
        return False
    return environmental(node["body"], False) if "body" in node else not binds(node["expr"])


def selects(e):
    """Whether an assumption is `True`, or only gives a variable of the theorem
    a named value, as `algorithm = AES_128_GCM` does, which says nothing of it."""
    match e:
        case ["c", ["True"], []]:
            return True
        case ["a", ["a", ["a", ["c", ["Eq"], _], _], ["v", _]], ["c", _, _]]:
            return True
        case ["a", ["a", ["a", ["c", ["Eq"], _], _], ["c", _, _]], ["v", _]]:
            return True
    return False


def escapes(e, depth=0):
    """Whether an expression mentions a variable bound outside it but within its assumption."""
    return e[0] == "b" and e[1] >= depth or any(escapes(x, depth + under) for x, under in operands(e))


def binds(e):
    """Whether an expression binds a variable anywhere."""
    return any(under or binds(x) for x, under in operands(e))


def conditional(node):
    """Whether an assumption limits the theorem's variables, other than by its
    environment. One `within` a predicate the theorem concludes is part of what
    that predicate says, as the lengths a routine's contract admits are."""
    return "within" not in node and not node["closed"] and not environmental(node)


def invariant(node):
    """Whether an assumption constrains the theorem's data, beyond what its
    environment and the code it runs decide."""
    if node["parts"]:
        return any(map(invariant, node["parts"]))
    claims = [c for c in node["claims"] if not of_environment(c)]
    return bool(claims) and not node["closed"] and not node["code"]


def describe(node):
    """Name an assumption by its predicate, or else by the code or constants it is about."""
    if node.get("carries"):
        return "data carrying " + ", ".join(sorted({format_name(c) for c in node["carries"]}))
    if node["predicate"]:
        return format_name(node["predicate"])
    about = sorted({format_name(c) for c in node["code"] or node["claims"] or constants(node["expr"])}) or ["nothing"]
    return f"a claim about {about[0]}" + (f" and {len(about) - 1} more" if about[1:] else "")


def constants(e):
    """The constants an expression names."""
    return [e[1]] if e[0] == "c" else [c for x, _ in operands(e) for c in constants(x)]


def open_assumptions(theorems, evidence):
    """The assumptions of an entry's pinned `theorems` that none of them
    proves, by theorem. A proof counts only once its own assumptions are
    proven, so two theorems cannot vouch for each other. A condition `within`
    a predicate that a theorem concludes is met where another theorem assumes
    that predicate: Lean checked that its proof meets the condition at every
    use. Nothing else pinned shows that a caller does."""
    closed = set()
    used = {(r["assumption"], t) for user in theorems for r in named(evidence[user]["assumes"])
            for t in r["by"] if t != user}

    def assumed(t):
        return [r for r in evidence[t]["assumes"] if used.isdisjoint((p, t) for p in r.get("within", []))]

    def met(r):
        return not closed.isdisjoint(r["by"]) or ("parts" in r and all(map(met, r["parts"])))

    def unmet(r):
        if met(r):
            return []
        return [x for p in r.get("parts", []) for x in unmet(p)] or [r["assumption"]]

    while new := {t for t in theorems if t not in closed and all(map(met, assumed(t)))}:
        closed |= new
    return {t: sorted({x for r in assumed(t) for x in unmet(r)}) for t in theorems if t not in closed}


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
    """Name the crates whose items Charon's `--include` flags in proofs/extract/ translate."""
    names = set()
    for flag in extraction.flags(ROOT):
        if flag.startswith("--include "):
            names.update(re.findall(r"(?<![:\w])([a-z_][a-z_0-9]*)::", flag))
    return names - {"crate", "core", "alloc", "std"}


def cargo_inputs(manifest=None, lock=None):
    """Pin the library's manifest and the locked crates its translations read.

    These are rind's direct dependencies, whose items it names, and the
    dependencies of theirs whose items admin/prove translates. The rest of the closure holds crates no translated
    target builds, such as wasm-bindgen behind getrandom; the kernel replay
    key, over the generated translations, covers whatever of it reaches them.
    Release versions and dev-only crates stay out. The texts default to this
    checkout's, and admin/lean-modules passes its base's.
    """
    manifest = tomllib.loads((ROOT / "rind/Cargo.toml").read_text() if manifest is None else manifest)
    tables = [manifest, *manifest.get("target", {}).values()]
    deps = {spec.get("package", name) if isinstance(spec, dict) else name
            for table in tables for kind in ("dependencies", "build-dependencies")
            for name, spec in table.get(kind, {}).items()}
    for table in tables:
        table.pop("dev-dependencies", None)
    manifest["package"].pop("version")
    packages = tomllib.loads((ROOT / "Cargo.lock").read_text() if lock is None else lock)["package"]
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


# Prose that nothing the Lean job runs reads. `proof_files` in
# admin/prove_lib/lean.py and prove.yml's push paths leave out the same files, which
# admin/proof-docs-test checks. Name each path: admin/prove reads other Markdown,
# such as thirdparty/s2n-bignum/RIND.md.
PROOF_DOCS = ("proofs/README.md", "proofs/docs/*.md")


# The files the evidence fingerprint covers, which admin/lean-modules also holds
# a scoped run to.
INPUT_PATHSPECS = (
    "proofs", "admin/lean_*.py", "admin/lean-reviewed", "admin/lean-modules", "admin/lean-translations",
    "admin/olean-audit.lean", "admin/tcb-allowlist", "admin/prove", "admin/prove_lib", "admin/lean-copies", "admin/prove-bytes", "admin/kernel-replay*",
    "admin/check-bv-lrat*", "admin/ledger", "admin/hol-axioms*", "admin/s2n_fork.py", "admin/proof-quotes",
    "admin/import-*", "admin/*vectors.rs", "admin/check-quote.sh", "admin/verified.py", "admin/proof-quotes-hand-models", "admin/assembly-wrapper-bindings",
    "admin/wrapper-abi", "admin/drop-glue*", "admin/linked-words", "admin/kraken-objects", "admin/aarch64-words", "admin/vg-*",
    "rind/src", "rind/build.rs", "thirdparty/s2n-bignum",
    *(f":(exclude){doc}" for doc in PROOF_DOCS),
)


def input_paths():
    """List the files the evidence fingerprint covers."""
    paths = subprocess.check_output([
        "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *INPUT_PATHSPECS,
    ], cwd=ROOT)
    return sorted(paths.decode().split("\0")[:-1])


def input_digest(roots, *, pass_key=False):
    """Fingerprint the translations' sources and the proofs, apart from the replay verdicts.

    The proof shell (flake.nix and flake.lock) stays out, since the replay key
    hashes its derivation alongside the generated translations.
    """
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())
    inputs = [sorted(roots), cargo_inputs(), workspace["workspace"]["package"]]
    for name in input_paths():
        # The CI pass hashes the scoped driver separately. Keep strict evidence
        # and the replay's before/after check bound to the entire checkout.
        if pass_key and (name in ("admin/prove", "proofs/hol-light/objects.txt") or name.startswith("admin/prove_lib/")):
            continue
        with (ROOT / name).open("rb") as f:
            inputs.append((name, hashlib.file_digest(f, "sha256").hexdigest()))
    return checksum(inputs)


# Use the name alone so old evidence is readable while a proof or inventory
# change adds or removes pins. Paths only contain these fixed labels.
FAMILIES = {
    "aes": ("aes",),
    "chacha": ("chacha",),
    "curve25519": ("ed25519", "edwards", "x25519"),
    "hpke": ("hpke", "setup"),
    "mldsa": ("mldsa",),
    "mlkem": ("mlkem", "xwing"),
    "nist": ("p256", "p384", "p521", "runsp"),
    "rsa": ("rsa", "pkcs1", "pss"),
    "hash": ("sha", "runssha", "md5", "digest", "hmac", "kdf", "context", "key_new", "sign_spec", "verify_spec"),
}


def shard(name):
    target, _, local = name.lower().partition(".")[2].partition(".")
    if target not in {t.lower() for t in TARGETS}:
        return "shared.json"
    family = next((key for key, prefixes in FAMILIES.items() if local.startswith(prefixes)), "shared")
    return f"{target}/{family}.json"


def summary_files(inputs, evidence):
    """One theorem or foundation per line. Store each foundation once, even
    when used across shards or signed ahead of its first theorem. Only the
    shared checksum binds the full replay digest, so refreshing that digest
    doesn't rewrite every family."""
    records = {}
    groups = defaultdict(dict)
    groups["shared.json"] = {}
    for name, row in evidence.items():
        if "foundations" in row:
            add_records(records, row["foundations"])
            row = row | {"foundations": sorted(row["foundations"])}
        if ":" not in name:
            groups[shard(name)][name] = row

    def section(title, rows):
        if not rows:
            return f'  "{title}": {{}}'
        lines = ",\n".join(f"    {json.dumps(name)}: {json.dumps(row, sort_keys=True)}" for name, row in sorted(rows.items()))
        return f'  "{title}": {{\n{lines}\n  }}'

    files = {"meta.json": json.dumps({"inputs": inputs}) + "\n"}
    for path, rows in groups.items():
        shared = path == "shared.json"
        digest = checksum([path, rows, *([inputs, records] if shared else [])])
        sections = [f'  "checksum": "{digest}"']
        if shared:
            sections.append(section("foundations", records))
        sections.append(section("theorems", rows))
        files[path] = "{\n" + ",\n".join(sections) + "\n}\n"
    return files


def save_summary(path, inputs, evidence):
    """Replace a whole snapshot, including the removal of obsolete shards."""
    files = summary_files(inputs, evidence)
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        stage = Path(directory) / "new"
        old = Path(directory) / "old"
        for name, body in files.items():
            file = stage / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(body.encode())
        if path.exists():
            path.rename(old)
        try:
            stage.rename(path)
        except OSError:
            if old.exists():
                old.rename(path)
            raise


def load_summary(path):
    """Validate *all* shards before using even one verdict. Re-encoding
    checks paths, checksums, duplicates (including JSON keys), and schema.
    read_summary checks completeness against the independent theorem pins."""
    def invalid(where):
        return ValueError(f"{where}: invalid Lean evidence. Restore main's copy, and `just prove lean --changed` writes the right one")

    files = {}
    if path.is_symlink() or not path.is_dir():
        raise invalid(path)
    for entry in path.iterdir():
        if entry.is_symlink():
            raise invalid(entry)
        if entry.is_dir():
            children = list(entry.iterdir())
            if not children or entry.name not in {t.lower() for t in TARGETS}:
                raise invalid(entry)
        else:
            children = [entry]
        for file in children:
            if file.is_symlink() or not file.is_file() or file.suffix != ".json":
                raise invalid(file)
            files[file.relative_to(path).as_posix()] = file.read_bytes().decode()
    meta = json.loads(files.get("meta.json", "null"))
    inputs = meta.get("inputs") if isinstance(meta, dict) else None
    if not isinstance(inputs, str) or not re.fullmatch(r"[0-9a-f]{64}", inputs):
        raise invalid(path / "meta.json")
    evidence = {}
    records = {}
    for name, text in files.items():
        if name == "meta.json":
            continue
        data = json.loads(text)
        rows = data.get("theorems") if isinstance(data, dict) else None
        if (not isinstance(rows, dict) or rows.keys() & evidence.keys()
                or not all(map(valid_evidence, rows.values())) or any(":" in t for t in rows)):
            raise invalid(path / name)
        evidence.update(rows)
        if name == "shared.json":
            records = data.get("foundations")
            if (not isinstance(records, dict) or not all(map(valid_record, records.values()))
                    or any(":" not in k for k in records)):
                raise invalid(path / name)
    if not records.keys() >= {k for e in evidence.values() for k in e.get("foundations", [])}:
        raise invalid(path)
    evidence = {
        name: e | {"foundations": {k: records[k] for k in e["foundations"]}} if "foundations" in e else e
        for name, e in evidence.items()
    }
    evidence |= signed_ahead(records, evidence)
    expected = summary_files(inputs, evidence)
    for name in expected.keys() | files.keys():
        if files.get(name) != expected.get(name):
            raise invalid(path / name)
    return inputs, evidence


def read_summary(roots, *, check_inputs=True, path=None):
    """Fail closed on a missing, malformed, or tampered summary in offline reports.

    When `check_inputs` is True, also require the whole-tree `input_digest(roots)`
    to match (used for report refreshes and `--strict-lean`). PR-tier `just ci`
    checks pass `check_inputs=False` so ordinary Rust/proof/script PRs validate
    structure, checksum, root set, and marks without running a full Lean replay.
    """
    path = SUMMARY if path is None else path
    inputs, evidence = load_summary(path)
    if (theorems := {name for name in evidence if ":" not in name}) != roots:
        raise ValueError(f"{path}: invalid Lean evidence: benchmarks/verified/ pins other theorems, such as "
                         f"{min(theorems ^ roots)}. `just prove lean --changed` writes the right snapshot")
    # A historical snapshot may name a retired axiom while we merge or
    # compare it. Only a report for the checkout needs today's manifest.
    for theorem, record in evidence.items():
        for name in record.get("hol_axioms", []):
            if tuple(name.split(".")) not in generated_hol_axioms():
                raise ValueError(f"{path}: {theorem} reaches unknown HOL Light axiom {name}")
    if check_inputs and inputs != input_digest(roots):
        raise ValueError(f"{path}: stale Lean evidence, proof inputs differ from this checkout. Run admin/prove lean")
    return evidence


def valid_evidence(e):
    """Whether a theorem's evidence has the shape `evidence_of` writes."""
    def names(x):
        return isinstance(x, list) and all(isinstance(n, str) and n.strip() for n in x)

    def assumed(r):
        return (
            isinstance(r, dict) and r.keys() <= {"assumption", "by", "parts", "within"} and names([r.get("assumption")])
            and names(r.get("by")) and names(r.get("within", [])) and isinstance(r.get("parts", []), list) and all(map(assumed, r.get("parts", [])))
        )

    return (
        isinstance(e, dict) and e.keys() - {"foundations", "hol_axioms"} == {"blockers", "assumes"} and names(e["blockers"])
        and ("hol_axioms" not in e or (
            names(e["hol_axioms"]) and e["hol_axioms"] and e["hol_axioms"] == sorted(set(e["hol_axioms"]))
            and all(re.fullmatch(r"rind\.\w+\.\w+", n) for n in e["hol_axioms"])
        ))
        and isinstance(e["assumes"], list) and all(map(assumed, e["assumes"])) and names(e.get("foundations", []))
    )


def valid_record(r):
    """Whether a foundation's record has the shape `Graph.record` writes."""
    return (
        isinstance(r, dict) and r.keys() - {"alias", "original", "refused", "rust", "stand_in"} == {"axiom", "lines", "sha256", "source"}
        and isinstance(r["axiom"], bool) and type(r["lines"]) is int and isinstance(r["source"], str)
        and isinstance(r.get("refused", ""), str) and r.get("stand_in", True) is True and r.get("alias", True) is True
        and all(isinstance(d, str) and re.fullmatch(r"[0-9a-f]{64}", d) for d in (r["sha256"], r.get("rust", "0" * 64), r.get("original", "0" * 64)))
    )


def check_partial_declarations(declared):
    """A partial graph can check each replayed copy, but cannot reject a
    registry entry on the grounds that no module anywhere declares it."""
    replayed = defaultdict(set)
    for module, name in declared:
        replayed[format_name(module)].add(shown(name))
    for module, names in replayed.items():
        for _, key, listed in listed_in(module):
            here = any(within(name, listed) for name in names)
            if here == (key in OMITTED_FROM_COPIES.get(module, {})):
                raise ValueError(f"{module} {'declares' if here else 'does not declare'} {listed}, for {key}")


def summarize(directory, roots, signing, owners=None, workers=1, delta=False):
    """The evidence for every root, refusing a review nothing needs."""
    modules = reviewed_modules()
    declared = set()
    evidence, stated = evidence_of(directory, roots, modules, audited_axioms(), declared, signing, owners=owners, workers=workers)
    # Delta replay intentionally contains only affected groups. Inventory and
    # unused-entry checks require the complete graph and remain full-run gates.
    if not delta:
        # A stale entry would pre-approve whatever module later takes its name.
        if stale := sorted(".".join(m) for m in modules - stated):
            raise ValueError(f"admin/lean-reviewed names modules no pinned theorem's statement rests on: {stale}")
        if stale := sorted(untargeted_unused(declared)):
            raise ValueError(f"admin/lean_foundations.py names definitions the kernel replay never declares: {stale}")
        check_inventory(modules)
        check_declared(declared)
    else:
        check_partial_declarations(declared)
    pin_originals(evidence)
    return evidence


def delta_roots(directory, roots, affected):
    """Index owners and available statements once, before classifying groups."""
    paths = list(Path(directory).glob("*.jsonl"))
    if not paths:
        raise ValueError(f"{directory}: delta replay produced no dependency graphs")
    wanted = {tuple(root.split(".")): root for root in roots}
    found, replayed = set(), set()
    for path in paths:
        with path.open() as stream:
            for owner, parts, _, _, _, *statement in map(json.loads, stream):
                if (theorem := wanted.get(tuple(parts))) is not None:
                    if format_name(owner) in affected:
                        found.add(theorem)
                    if statement:
                        replayed.add(theorem)
    return found, replayed


def missing_delta_roots(committed, affected, available, refreshed):
    """Only affected modules replay. The audit also reads unchanged imports.

    Trust kernel ownership for refreshes. The snapshot omits conclusions, so
    an affected prover with identical evidence can still lose a credit. A
    newly gained credit with no previous `by` edge can wait for nightly replay.
    """
    missing = (affected - available) | (refreshed - affected)
    for theorem, record in committed.items():
        if theorem not in available and any(affected.intersection(r["by"]) for r in named(record["assumes"])):
            missing.add(theorem)
    return missing


def restore_delta_assumptions(evidence, committed, replayed):
    """Compare whole trees in the partial graph before retaining outside credits.

    Project the committed tree through the same flattening as requirements().
    A compound requirement loses its wrapper when none of its provers replay.
    No assumption name alone identifies an application of a predicate.
    """
    def project(requirements):
        projected = []
        for requirement in requirements:
            by = [name for name in requirement["by"] if name in replayed]
            if "parts" not in requirement:
                projected.append(requirement | {"by": by})
                continue
            parts = project(requirement["parts"])
            if by:
                projected.append(requirement | {"by": by, "parts": parts})
            else:
                # assumptions() attaches the outer context after flattening.
                context = {"within": requirement["within"]} if "within" in requirement else {}
                projected.extend(part | context for part in parts)
        # Keep collisions: if two distinct claims project to the same
        # leaf, the replay deduplicates them and we must ask for a full run.
        return sorted(projected, key=lambda r: json.dumps(r, sort_keys=True))

    missing = set()
    for theorem in replayed:
        old = committed[theorem]["assumes"]
        if project(old) != evidence[theorem]["assumes"]:
            missing.add(theorem)
        else:
            evidence[theorem]["assumes"] = old
    return missing


def untargeted_unused(declared):
    """The environment and input preconditions no replayed definition is."""
    names = {untargeted(name) for _, name in declared}
    # A translation family, as of_environment reads one, may alone declare it.
    names |= {name.partition(".")[2] for name in names}
    return (ENVIRONMENT | INPUT_PRECONDITIONS.keys()) - names


def write_summary(directory, roots, expected, evidence, *, strict_inputs):
    """Leave the verified artifact even when the checked-in copy is current."""
    output = Path(directory).parent / SUMMARY.name
    save_summary(output, expected, evidence)
    existing = None
    if SUMMARY.exists():
        try:
            existing = read_summary(roots, check_inputs=strict_inputs)
        except (ValueError, OSError):
            existing = None
    if existing != evidence:
        sys.exit(f"{SUMMARY} differs from replay, review and replace {SUMMARY} with {output}")
    if load_summary(SUMMARY)[0] != expected:
        print(
            f"lean_dependencies: all {len(evidence)} theorem verdicts match {SUMMARY} "
            f"(inputs digest moved; updated copy written to {output})",
            file=sys.stderr,
        )


def named(requirements):
    """Each requirement, and each of its parts."""
    return [x for r in requirements for x in [r, *named(r.get("parts", []))]]


def changes_to(old, new):
    """How a theorem's evidence changes, a line for each thing it loses or
    gains, and whether the maintainer must look at it: at anything but which
    blockers hold a theorem back that some held back before."""
    if old is None or new is None:
        return ["newly pinned" if old is None else "no longer pinned"], True

    def facts(e):
        lines = {f"blockers {b}" for b in e["blockers"]}
        lines.update(f"hol_axioms {a}" for a in e.get("hol_axioms", []))
        for r in named(e["assumes"]):
            within = f", within {', '.join(r['within'])}" if "within" in r else ""
            lines.add(f"assumes {r['assumption']}, proven by {', '.join(r['by']) or 'nothing'}{within}")
        return lines | {
            f"foundations {k} {r['sha256']}"
            + (", a stand-in" if "stand_in" in r else ", an alias" if "alias" in r else "")
            for k, r in e.get("foundations", {}).items()
        }

    lost, gained = facts(old) - facts(new), facts(new) - facts(old)
    fields = [f for f in ("assumes", "foundations", "hol_axioms") if old.get(f) != new.get(f)]
    lines = [f"- {x}" for x in sorted(lost)] + [f"+ {x}" for x in sorted(gained)]
    lines += [f"{f} differ only in structure" for f in fields if not any(x.startswith(f) for x in lost | gained)]
    return lines, bool(fields) or bool(old["blockers"]) != bool(new["blockers"])


def reaches(name, old, new, owners, affected):
    """Whether a change to the modules `affected` can be why a theorem's
    evidence differs from the committed. What it rests on, and what it assumes,
    are up to what its own module imports, and who proves that to the provers'."""
    if old is None or new is None or old.get("foundations") != new.get("foundations") or owners.get(name, set()) & affected:
        return True
    proofs = [{(r["assumption"], p) for r in named(e["assumes"]) for p in r["by"]} for e in (old, new)]
    return any(p not in owners or owners[p] & affected for _, p in proofs[0] ^ proofs[1])


def moved_marks(entries, old, new):
    """The entries of benchmarks/verified/ whose mark the evidence no
    longer fits: a ✓ that something now blocks, or a ? that nothing does."""
    def held(e, evidence):
        return any(evidence[t]["blockers"] for t in e["theorems"]) or bool(open_assumptions(e["theorems"], evidence))

    for i, e in enumerate(entries, 1):
        if "theorems" in e:
            status, known = e.get("status", "full"), old.keys() >= set(e["theorems"])
            if status == "full" and held(e, new):
                yield f"entry {i} ({', '.join(e['operations'])}): its ✓ does not hold"
            elif status == "assumed" and not held(e, new) and not (known and not held(e, old)):
                yield f"entry {i} ({', '.join(e['operations'])}): nothing holds it at ? now"


def compare_changed(directory, roots, entries, evidence, owners, affected=None, delta=False, refreshed=()):
    """Hold a pull request to the committed verdicts, and write the right ones
    beside the graphs where any differ. Fails only where the change can be why:
    a change to the modules `affected`, or, given none, to what classifies them,
    which also answers for a ✓ that the verdicts, right or not, do not bear out."""
    inputs, committed = load_summary(SUMMARY)
    if delta:
        # A signed-ahead record is keyed by its declaring module and name, so
        # include affected records even when no pinned theorem reaches them.
        keys = roots | {
            key for key in committed.keys() | evidence.keys()
            if ":" in key and key.partition(":")[0] in (affected or set())
        }
    else:
        keys = committed.keys() | evidence.keys()
    differing = {t: tuple(e.get(t, UNSIGNED if ":" in t else None) for e in (committed, evidence))
                 for t in sorted(keys) if committed.get(t) != evidence.get(t)}
    marks = list(moved_marks(entries, committed, committed | evidence if delta else evidence))
    for mark in marks:
        print(f"\nneeds the maintainer: benchmarks/verified/ {mark}", file=sys.stderr)
    if not differing:
        print(f"lean_dependencies: all {len(keys)} theorem verdicts match {SUMMARY}", file=sys.stderr)
        return not marks or affected is not None
    # Even after escalation, only edited entries and what the change reaches
    # are ours. Other differences may already be stale on main.
    ours = {t for t, (old, new) in differing.items()
            if affected is None or t in refreshed or reaches(t, old, new, owners, affected)}
    # The digest stays that of the last full run, which alone replays every
    # proof, so nothing takes this file for one.
    output = Path(directory).parent / SUMMARY.name

    alike = defaultdict(list)
    for theorem, (old, new) in differing.items():
        lines, review = changes_to(old, new)
        alike[theorem not in ours, not review, tuple(lines)].append(theorem)
    for (others, plain, lines), theorems in sorted(alike.items()):
        note = "stale before this change" if others else "blockers only" if plain else "needs the maintainer"
        print(f"\n{len(theorems)} theorem(s), {note}:", *(f"  {t}" for t in theorems), *(f"    {x}" for x in lines), sep="\n", file=sys.stderr)
    if delta:
        merged = dict(committed)
        for theorem in ours:
            if theorem in evidence:
                merged[theorem] = evidence[theorem]
            else:
                merged.pop(theorem, None)
        save_summary(output, inputs, merged)
    else:
        save_summary(output, inputs, evidence)
    print(f"\nlean_dependencies: {len(ours)} of {len(evidence)} theorem verdicts change here, and {len(differing) - len(ours)} were stale "
          f"before. Review and replace {SUMMARY} with {output}", file=sys.stderr)
    return not ours


if __name__ == "__main__":
    entries = load_verified_inventory(ROOT / "benchmarks/verified")
    roots = theorem_roots(entries)
    # Record foundations for every ✓, including theorems in AWAITING_HUMAN_REVIEW,
    # so the site's audit pages and /foundations list every unsigned foundation
    # verbatim and `admin/ledger` checks their sources before signing.
    signing = full_theorems(entries)
    if sys.argv[1:] in (["--inputs"], ["--pass-inputs"]):
        if sys.argv[1] == "--pass-inputs":
            # The pass key hashes regular files. Reject any other entries
            # (including symlinks) before a cache hit can skip the replay.
            load_summary(SUMMARY)
        print(input_digest(roots, pass_key=sys.argv[1] == "--pass-inputs"))
        sys.exit()
    if sys.argv[1:] == ["--roots"]:
        print(*sorted(roots), sep="\n")
        sys.exit()
    if sys.argv[1:] == ["--described"]:
        print(*sorted(described(entries)), sep="\n")
        sys.exit()
    argv = sys.argv[1:]
    if argv and argv[0] == "--templates":
        if len(argv) not in (2, 3) or (len(argv) == 3 and not argv[2].startswith("--modules=")):
            sys.exit("--templates requires a dependencies directory and optional --modules=file")
        allowed = None
        if len(argv) == 3:
            allowed = set(Path(argv[2].partition("=")[2]).read_text().split())
        declare_templates(argv[1], [ROOT / line for line in (ROOT / ".tmp/prove/aeneas-wrote").read_text().splitlines()], allowed=allowed)
        sys.exit()
    if argv and argv[0] == "--foundations":
        # What to sign for some theorems, by default each a ✓ rests on.
        if len(argv) < 2:
            sys.exit("--foundations requires a dependencies directory")
        theorems = {a for a in argv[2:] if a != "--json"} or full_theorems(entries)
        if unknown := theorems - described(entries):
            sys.exit(f"the replay describes only what a ✓ claims, not {', '.join(sorted(unknown))}")
        found = foundations_of(replay_groups(argv[1], reviewed_modules(), audited_axioms()), theorems)
        users = defaultdict(list)
        for theorem, records in sorted(found.items()):
            for key in records:
                users[key].append(theorem)
        records = {k: r for rs in found.values() for k, r in rs.items()}
        missing = unsigned(records)
        if "--json" in argv:
            print(json.dumps({k: records[k] | {"signed": k not in missing, "theorems": users[k]} for k in sorted(records)}, indent=2))
        else:
            for key in sorted(records):
                r = records[key]
                print(f"{r['sha256']} {r['lines']:4} {key} {missing.get(key, 'needs none' if exempt(r) else 'is signed')}")
            print(f"{len(missing)} of {len(records)} foundations unsigned", file=sys.stderr)
        sys.exit()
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
        report = reach_dependencies(directory, selected, reviewed_modules(), audited_axioms())
        if json_output:
            print(json.dumps(report, indent=2, sort_keys=True))
        else:
            for root in sorted(report):
                print(root)
                for blocker, finding in sorted(report[root].items()):
                    print(f"  {blocker}: {finding['declaration']}")
                    print(f"    path: {' -> '.join(finding['path'])}")
        sys.exit()
    if argv == ["--committed"]:
        # Before a scoped run proves anything, that it can compare at its end.
        load_summary(SUMMARY)
        sys.exit()
    workers = int(argv.pop(0).removeprefix("--workers=")) if argv and argv[0].startswith("--workers=") else 1
    delta = "--delta" in argv
    if delta:
        argv.remove("--delta")
    mode = argv.pop(0) if argv and argv[0] in ("--strict-inputs", "--changed") else None
    strict_inputs = mode == "--strict-inputs"
    # A scoped run names the affected module list unless the classifier itself
    # changed. Any edited snapshot theorem names follow that list.
    directory, expected, *affected = argv
    refreshed = set(affected[1:])
    owners = {}
    replay_roots = roots
    compare_roots = roots
    if delta:
        if mode != "--changed" or not affected:
            sys.exit("--delta requires --changed and an affected module list")
        _, committed = load_summary(SUMMARY)
        committed_roots = {name for name in committed if ":" not in name}
        if committed_roots != roots:
            sys.exit("--delta requires the committed theorem set to match benchmarks/verified/; restore the merged snapshot and run a full `admin/prove lean`")
        modules = set(Path(affected[0]).read_text().split())
        compare_roots, replay_roots = delta_roots(directory, roots, modules)
        if missing := missing_delta_roots(committed, compare_roots, replay_roots, refreshed):
            print(f"lean_dependencies: need verdicts-full for edited or dependent statements: {sorted(missing)}", file=sys.stderr)
            sys.exit(3)
        signing &= replay_roots
    evidence = summarize(Path(directory), replay_roots, signing, owners, workers, delta=delta)
    if delta:
        missing = restore_delta_assumptions(evidence, committed, replay_roots)
        if missing:
            print(f"lean_dependencies: changed assumptions need verdicts-full: {sorted(missing)}", file=sys.stderr)
            sys.exit(3)
    if input_digest(roots) != expected:
        sys.exit("Lean proof inputs changed during replay, rerun admin/prove lean")
    if mode == "--changed":
        modules = set(Path(affected[0]).read_text().split()) if affected else None
        sys.exit(not compare_changed(directory, compare_roots, entries, evidence, owners, modules, delta=delta, refreshed=refreshed))
    # Only a complete run writes this receipt, and only stable inputs can seal it.
    receipt = Path(directory).parent / "receipt"
    if receipt.exists():
        receipt.replace(receipt.with_name("checked"))
    write_summary(directory, roots, expected, evidence, strict_inputs=strict_inputs)
