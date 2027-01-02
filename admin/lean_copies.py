"""The Lean modules nobody writes by hand, and how each is made.

`proofs/copies.toml` lists them: what Aeneas translates (`[families]`), one
target's proofs copied from another's (`[[copy]]`), and small modules put
together from sections of others (`[[compose]]`). All are written under
`proofs/.generated/`, which Git ignores and Lake reads as `RindGenerated`, so
nothing generated lies among the sources in `proofs/Rind/`.

A copy is its source with the target's name replaced and these markers
applied, each a comment, so that the source's own proof reads none of them:

- `-- COPY-BEGIN <tag>` to `-- COPY-END <tag>` holds lines the source uses;
- `/- COPY-BEGIN <tag>` to `COPY-END <tag> -/` holds lines it does not;
- `/- <tag> -/ <text> /- end -/` is part of a line the source uses;
- `-- <tag>: <line>` is a line it does not, and `/- <tag>: <text> -/` part of one.

A `<tag>` that names a target, `not-<target>`, or one of the manifest's
`[tags]` says which targets have the text: a copy drops what its target lacks
and uncomments what it has. Any other tag is a section some rule cuts by name.
A remark may follow the tag, as in `-- COPY-BEGIN <tag>: <remark>`.

Every rule must still do something, and every marker must match, so that an
edit to a source cannot silently change what its copies say.
"""

from __future__ import annotations

import functools
import re
import sys
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Iterator, Mapping, NoReturn

from lean_source import imports

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "proofs/copies.toml"
LAKEFILE = "proofs/lakefile.toml"
SOURCES = "proofs"
OVERLAY = "proofs/.generated"
LIBRARY = "RindGenerated"
TARGETS = ("X86_64", "Aarch64", "Portable", "Mcu")

_TAG = r"[a-z0-9][a-z0-9_-]*"
# One marker line. A dormant section opens with `/-` and closes with `-/`.
_MARKER = re.compile(rf"^(?P<indent>[ \t]*)(?P<open>-- |/- |)COPY-(?P<edge>BEGIN|END) (?P<tag>{_TAG})(?P<rest>[^\n]*)$", re.M)
# What a marker, or a misspelt one, says somewhere in its line, and the lines
# with it that must be one: any with `COPY-BEGIN` or `COPY-END`, but for those a
# `limb32` line gives its copy, and the older markers without `COPY-`.
_EDGE = re.compile(r"\b(?:BEGIN|END)\b")
_SUSPECT = re.compile(r"(?![ \t]*-- limb32\+ ).*\bCOPY-(?:BEGIN|END)\b|[ \t]*(?:-- |/- )(?:BEGIN|END) |[ \t]*END .* -/$")
_LINE = re.compile(rf"^(?P<indent>[ \t]*)-- (?P<tag>{_TAG}):(?: |$)", re.M)
_INLINE = re.compile(rf"/- (?P<tag>{_TAG}): (?P<text>[^\n]*?) -/")
# Part of a line the source uses, and what either half of its markers alone says.
_WORDS = re.compile(rf"/- (?P<tag>{_TAG}) -/ (?P<text>[^\n]*?) /- end -/")
_HALF = re.compile(rf"/- (?P<tag>{_TAG}) -/")


class CopyError(ValueError):
    """A manifest or marker that says nothing definite."""


def fail(where: str, why: str) -> NoReturn:
    raise CopyError(f"{where}: {why}")


def reached(made: "Manifest", modules: list[str], leaves: bool = False) -> set[str]:
    """Every generated module reached through imports, or only first leaves."""
    found, seen, stack = set(), set(), [(module, "") for module in modules]
    while stack:
        module, importer = stack.pop()
        if not module.startswith("Rind.") or module in seen:
            continue
        seen.add(module)
        if not made.exists(module):
            detail = f", which {importer} imports" if importer else ""
            fail(module, f"is neither in proofs/ nor made by {MANIFEST}{detail}")
        if module in made.generated:
            found.add(module)
            if leaves:
                continue
        stack.extend((other, module) for other in made.imports(module))
    return found


@dataclass(frozen=True)
class Section:
    """The text between two markers, as offsets into its file."""

    tag: str
    dormant: bool
    # From the start of the opening marker's line to the end of the closing one's.
    start: int
    end: int
    # What lies between the two marker lines.
    body: tuple[int, int]


def sections(text: str, where: str) -> list[Section]:
    """Every marked section, outermost first, refusing any that is malformed."""
    if "BEGIN" not in text and "END" not in text:
        return []
    marked = {}
    for edge in _EDGE.finditer(text):
        start, stop = text.rfind("\n", 0, edge.start()) + 1, text.find("\n", edge.end())
        if m := _MARKER.match(text, start):
            marked[start] = m
        elif _SUSPECT.match(line := text[start:stop if stop >= 0 else len(text)]):
            fail(f"{where}:{text.count(chr(10), 0, start) + 1}", f"malformed copy marker `{line.strip()}`")
    found, stack = [], []
    for start, m in marked.items():
        line = f"{where}:{text.count(chr(10), 0, start) + 1}"
        opening, tag, rest = m["open"], m["tag"], m["rest"]
        if m["edge"] == "BEGIN":
            if not opening or rest and not re.match(r": \S", rest):
                fail(line, f"malformed copy marker `{m[0].strip()}`")
            stack.append((m, line))
            continue
        if not stack:
            fail(line, f"COPY-END {tag} without a COPY-BEGIN")
        begin, at = stack.pop()
        dormant = begin["open"] == "/- "
        if begin["tag"] != tag:
            fail(line, f"COPY-END {tag} closes COPY-BEGIN {begin['tag']} ({at})")
        if (opening, rest) != (("", " -/") if dormant else ("-- ", "")):
            fail(line, f"COPY-END {tag} must be written `{f'COPY-END {tag} -/' if dormant else f'-- COPY-END {tag}'}`")
        end = min(m.end() + 1, len(text))
        found.append(Section(tag, dormant, begin.start(), end, (begin.end() + 1, start)))
    if stack:
        fail(stack[-1][1], f"COPY-BEGIN {stack[-1][0]['tag']} is never closed")
    return sorted(found, key=lambda s: s.start)


@dataclass(frozen=True)
class Edit:
    """One replacement in a copy, over single lines unless `find` names `\\n`."""

    find: re.Pattern[str]
    into: str
    # Only on lines that match this, and only in these declarations.
    on: re.Pattern[str] | None = None
    within: tuple[str, ...] = ()
    # The entry as the manifest writes it.
    shown: str = ""

    def apply(self, text: str, where: str) -> tuple[str, int]:
        if self.within:
            out, last, count = [], 0, 0
            for start, end in spans(text, self.within):
                made, n = self._over(text[start:end], where)
                out += [text[last:start], made]
                last, count = end, count + n
            return "".join((*out, text[last:])), count
        return self._over(text, where)

    def _over(self, text: str, where: str) -> tuple[str, int]:
        if self.on is None:
            return self._sub(text, where)
        out, last, count = [], 0, 0
        for m in self.on.finditer(text):
            if m.start() < last:
                continue
            start = text.rfind("\n", 0, m.start()) + 1
            end = text.find("\n", m.start())
            end = len(text) if end < 0 else end
            made, n = self._sub(text[start:end], where)
            out += [text[last:start], made]
            last, count = end, count + n
        return "".join((*out, text[last:])), count

    def _sub(self, text: str, where: str) -> tuple[str, int]:
        made, count = self.find.subn(self.into, text)
        if count and r"\n" not in self.find.pattern and any("\n" in m[0] for m in self.find.finditer(text)):
            fail(where, f"{self.shown} matches across lines, so exclude `\\n` or name it")
        return made, count


@functools.lru_cache(maxsize=None)
def _declaration(names: tuple[str, ...]) -> re.Pattern[str]:
    return re.compile(
        r"^(?:@\[[^\]\n]*\] *)?(?:(?:private|protected|public|noncomputable|local) +)*"
        rf"(?:theorem|def|abbrev|lemma|instance|opaque) +(?:{'|'.join(map(re.escape, names))})(?![\w.'])", re.M)


def spans(text: str, names: tuple[str, ...]) -> Iterator[tuple[int, int]]:
    """Each named declaration, from its keyword's line to the next blank line."""
    for m in _declaration(names).finditer(text):
        end = text.find("\n\n", m.start())
        yield m.start(), len(text) if end < 0 else end + 1


def omit(text: str, name: str) -> tuple[str, int]:
    """`text` without a declaration, its attributes, its docstring, and the
    blank line after them."""
    count = 0
    for start, end in reversed(list(spans(text, (name,)))):
        while start and (above := text[:start - 1].rfind("\n") + 1) < start and (line := text[above:start - 1]):
            if line.endswith("-/"):
                above = text.rfind("/--", 0, start)
                if above < 0 or "\n\n" in text[above:start]:
                    break
            elif not line.startswith("@["):
                break
            start = above
        text, count = text[:start] + text[end + 1:], count + 1
    return text, count


# `low::generic::mont` is one Rust file compiled twice, over 64-bit limbs in
# `limb64` and 32-bit ones in `limb32`, and Aeneas translates both to the same
# Lean but for the widths. So each limb `U64` becomes `U32` and each double limb
# `U128` a `U64`, the radix `2^64` becomes `2^32`, and its exponents `64` and
# `128` become `32` and `64` (and a top bit's shift `63` becomes `31`). A type
# may end a name, as in `CopyU64` or `opaque_u64`.
_NARROW = {"U128": "U64", "u128": "u64", "U64": "U32", "u64": "u32"}
_WIDTH = re.compile(r"(U128|u128|U64|u64)(?![0-9])")
_FEWER = {"128": "64", "64": "32", "63": "31"}
_BITS = re.compile(r"(?<![\w.])(128|64|63)(?!\w)")


def limb32(text: str, where: str) -> str:
    """A 64-bit Montgomery proof over 32-bit limbs. Its source marks what the
    rest of a line does not carry over: `-- limb32: <line>` replaces the next
    line, `-- limb32+ <line>` inserts one, the section `limb64` holds lines only
    the 64-bit proof takes, and `block` holds `mul_add2`'s block, four limbs at
    64 bits and eight at 32, so a `4` there becomes `8`."""
    held = sections(text, where)
    out, pending, at = [], None, 0
    for line in text.splitlines(keepends=True):
        inside = {s.tag for s in held if s.start <= at < s.end}
        at += len(line)
        indent, body = re.fullmatch(r"([ \t]*)(.*\n?)", line).groups()
        if "limb64" in inside or _MARKER.match(line):
            if "limb64" not in inside and "block" not in inside:
                out.append(line)
        elif body.startswith("-- limb32: "):
            if pending is not None:
                fail(where, f"two `-- limb32:` lines in a row at `{line.strip()}`")
            pending = indent + body.removeprefix("-- limb32: ")
        elif body.startswith("-- limb32+ "):
            out.append(indent + body.removeprefix("-- limb32+ "))
        elif pending is not None:
            out.append(pending)
            pending = None
        else:
            line = _WIDTH.sub(lambda m: _NARROW[m[1]], line.replace("limb64", "limb32"))
            line = _BITS.sub(lambda m: _FEWER[m[1]], line)
            out.append(re.sub(r"(?<![\w.])4(?!\w)", "8", line) if "block" in inside else line)
    if pending is not None:
        fail(where, "a `-- limb32:` line replaces nothing")
    return "".join(out)


@dataclass(frozen=True)
class Part:
    """Sections of a module a composed one takes, in the module's order."""

    module: str
    only: tuple[str, ...]


@dataclass(frozen=True)
class Rule:
    """How one module is made."""

    module: str
    # Where the manifest says so.
    where: str
    # What it copies, or what it puts together, for which `source` is None.
    source: str | None
    parts: tuple[Part, ...] = ()
    drop: tuple[str, ...] = ()
    only: tuple[str, ...] = ()
    omit: tuple[str, ...] = ()
    edits: tuple[Edit, ...] = ()
    rename: tuple[tuple[str, str], ...] = ()
    head: str = ""
    tail: str = ""
    limb32: bool = False
    # What the copy must not say, commented or not.
    forbid: re.Pattern[str] | None = None


@dataclass
class Uses:
    """What rendering found each rule still does, by the entry and whose it is."""

    declared: dict[tuple[str, str], None] = field(default_factory=dict)
    used: set[tuple[str, str]] = field(default_factory=set)

    def note(self, where: str, what: str, count: int) -> None:
        self.declared[where, what] = None
        if count:
            self.used.add((where, what))

    def idle(self) -> list[str]:
        return [f"{MANIFEST}: {where}: {what} changes nothing" for where, what in self.declared if (where, what) not in self.used]


def target_of(module: str) -> str:
    """The target whose proofs a module of Rind's belongs to, or ''."""
    part = module.split(".")[1] if module.count(".") else ""
    return part if part in TARGETS else ""


def path_of(module: str) -> str:
    return f"{module.replace('.', '/')}.lean"


class Manifest:
    """`proofs/copies.toml`, and every module it makes."""

    def __init__(self, root: Path = ROOT):
        self.root = root
        try:
            data = tomllib.loads((root / MANIFEST).read_text())
        except tomllib.TOMLDecodeError as error:
            fail(MANIFEST, str(error))
        known = {"tags", "families", "edits", "copy", "compose", "tables", "declarations"}
        if extra := sorted(data.keys() - known):
            fail(MANIFEST, f"unknown table {', '.join(extra)}")
        self.uses = Uses()
        self._rendered: dict[str, str] = {}
        self._rendering: list[str] = []
        self._sections: dict[str, list[Section]] = {}
        self.tags = self._tags(data.get("tags", {}))
        self.families, self.translations = self._families(data.get("families", {}))
        self.over = {name: tuple(entry["over"]) for name, entry in data.get("families", {}).items() if "over" in entry}
        self.tables = tuple(data.get("tables", {}).get("modules", ()))
        # What a copy's declarations are called, beyond its target's name.
        self.declarations = tuple(
            (re.compile(entry["copies"]), re.compile(entry["find"]), entry["with"]) for entry in data.get("declarations", ()))
        self.groups = {name: tuple(self._entries(entries, f"edits.{name}")) for name, entries in data.get("edits", {}).items()}
        self.rules: dict[str, Rule] = {}
        for n, entry in enumerate(data.get("copy", ()), 1):
            for rule in self._copies(entry, f"copy {n}"):
                self._add(rule)
        for n, entry in enumerate(data.get("compose", ()), 1):
            for rule in self._composed(entry, f"compose {n}"):
                self._add(rule)
        named = [*self.rules, *self.translations, *self.tables]
        if len(named) != len(set(named)):
            fail(MANIFEST, f"several entries make {', '.join(sorted({m for m in named if named.count(m) > 1}))}")
        # Every module that lies under `proofs/.generated/`.
        self.generated = frozenset(named)

    # Reading the manifest.

    def _tags(self, table: Mapping[str, list[str]]) -> dict[str, frozenset[str]]:
        """The targets that have what each tag marks."""
        tags = {t.lower(): frozenset({t}) for t in TARGETS}
        tags |= {f"not-{t.lower()}": frozenset(TARGETS) - {t} for t in TARGETS}
        for tag, targets in table.items():
            if tag in tags or not re.fullmatch(_TAG, tag) or not set(targets) <= set(TARGETS):
                fail(MANIFEST, f"tags.{tag} is not a new tag for some of {', '.join(TARGETS)}")
            tags[tag] = frozenset(targets)
        return tags

    def _families(self, table: Mapping[str, dict]) -> tuple[dict[str, tuple[str, ...]], dict[str, str]]:
        """The families each needs, and the family of each module Aeneas writes."""
        families, modules = {}, {}
        for name, entry in table.items():
            if extra := sorted(entry.keys() - {"imports", "modules", "over"}):
                fail(MANIFEST, f"families.{name} has unknown {', '.join(extra)}")
            families[name] = tuple(entry.get("imports", ()))
            for leaf in entry.get("modules", ("Types", "Funs")):
                modules[f"Rind.{name}.{leaf}"] = name
        for name, needs in families.items():
            if unknown := sorted(set(needs) - families.keys()):
                fail(MANIFEST, f"families.{name} imports {', '.join(unknown)}, which is no family")
            for other in table[name].get("over", ()):
                if f"Rind.{other}.Types" not in modules:
                    fail(MANIFEST, f"families.{name} is over {other}, which Aeneas does not translate")
        return families, modules

    def _entries(self, entries: Iterable[dict], where: str) -> Iterator[dict]:
        for entry in entries:
            if extra := sorted(entry.keys() - {"find", "text", "with", "delete", "on", "in", "to"}):
                fail(MANIFEST, f"{where} has an edit with unknown {', '.join(extra)}")
            if sum(key in entry for key in ("find", "text", "delete")) != 1 or ("with" in entry) == ("delete" in entry):
                fail(MANIFEST, f"{where} needs `find` or `text`, and `with`, or `delete` alone, in {entry}")
            yield entry

    def _edit(self, entry: dict, names: Mapping[str, str]) -> Edit:
        def fill(text: str) -> str:
            return re.sub(r"\{(\w+)\}", lambda m: names.get(m[1], m[0]), text)

        try:
            if "delete" in entry:
                find, into = re.compile(rf"^(?:{fill(entry['delete'])})\n", re.M), ""
            elif "text" in entry:
                find, into = re.compile(re.escape(fill(entry["text"]))), fill(entry["with"]).replace("\\", r"\\")
            else:
                find, into = re.compile(fill(entry["find"]), re.M), fill(entry["with"])
            on = re.compile(fill(entry["on"]), re.M) if "on" in entry else None
        except re.error as error:
            fail(MANIFEST, f"{entry}: {error}")
        within = entry.get("in", ())
        return Edit(find, into, on, (within,) if isinstance(within, str) else tuple(within),
                    "`" + (entry.get("find") or entry.get("text") or entry.get("delete", "")) + "`")

    def _add(self, rule: Rule) -> None:
        # admin/lean_foundations.py takes these for Aeneas's, which need no signature.
        if rule.module.rpartition(".")[2] in ("Types", "Funs"):
            fail(MANIFEST, f"{rule.where} makes {rule.module}, a name only Aeneas's translations may have")
        if rule.module in self.rules:
            fail(MANIFEST, f"{rule.where} and {self.rules[rule.module].where} both make {rule.module}")
        self.rules[rule.module] = rule

    @staticmethod
    def _names(source: str, copy: str) -> dict[str, str]:
        names = {"From": source, "To": copy, "Up": copy.rpartition(".")[0], "Target": copy.split(".")[0]}
        return names | {key.lower(): value.lower() for key, value in names.items()}

    def _copies(self, entry: dict, where: str) -> Iterator[Rule]:
        known = {"from", "to", "modules", "as", "use", "drop", "only", "omit", "edits", "rename", "head", "tail", "limb32", "forbid"}
        if extra := sorted(entry.keys() - known):
            fail(MANIFEST, f"{where} has unknown {', '.join(extra)}")
        source, modules = entry["from"], entry["modules"]
        where += f", {source}.{modules[0]}"
        if "as" in entry and len(modules) != 1:
            fail(MANIFEST, f"{where}: `as` renames one module")
        for copy in [entry["to"]] if isinstance(entry["to"], str) else entry["to"]:
            names = self._names(source, copy)
            at = f"{where} to {copy}"
            edits = []
            for group in entry.get("use", ()):
                if group not in self.groups:
                    fail(MANIFEST, f"{where}: no edits.{group}")
                edits += [(f"edits.{group}", self._edit(e, names)) for e in self.groups[group]]
            edits += [(at, self._edit(e, names)) for e in self._entries(entry.get("edits", ()), where)
                      if "to" not in e or copy == e["to"] or copy in e["to"] and not isinstance(e["to"], str)]
            if "rename" in entry:
                rename = tuple((self._fill(old, names), self._fill(new, names)) for old, new in entry["rename"].items())
            elif source == "Portable":
                # `low::portable` is Rust's own path on every target.
                rename = (("Rind.Portable", f"Rind.{copy}"), ("rind.portable", f"rind.{copy.lower()}"))
            else:
                rename = ((source, copy), (source.lower(), copy.lower()))
            for leaf in modules:
                yield Rule(
                    f"Rind.{copy}.{entry.get('as', leaf)}", at, f"Rind.{source}.{leaf}",
                    drop=tuple(entry.get("drop", ())), only=tuple(entry.get("only", ())), omit=tuple(entry.get("omit", ())),
                    edits=tuple(Edit(e.find, e.into, e.on, e.within, f"{owner}\0{e.shown}") for owner, e in edits),
                    rename=rename, head=self._fill(entry.get("head", ""), names), tail=self._fill(entry.get("tail", ""), names),
                    limb32=entry.get("limb32", False),
                    forbid=re.compile(self._fill(entry["forbid"], names), re.M) if "forbid" in entry else None)

    def _composed(self, entry: dict, where: str) -> Iterator[Rule]:
        if extra := sorted(entry.keys() - {"to", "module", "parts", "head", "tail"}):
            fail(MANIFEST, f"{where} has unknown {', '.join(extra)}")
        for copy in [entry["to"]] if isinstance(entry["to"], str) else entry["to"]:
            names = self._names("", copy)
            yield Rule(
                f"Rind.{copy}.{entry['module']}", f"{where}, {copy}.{entry['module']}", None,
                parts=tuple(Part(f"Rind.{part['from']}", tuple(part["only"])) for part in entry.get("parts", ())),
                head=self._fill(entry.get("head", ""), names), tail=self._fill(entry.get("tail", ""), names))

    @staticmethod
    def _fill(text: str, names: Mapping[str, str]) -> str:
        return re.sub(r"\{(\w+)\}", lambda m: names.get(m[1], m[0]), text)

    # Making the modules.

    def text(self, module: str) -> str:
        """A module's text: a copy's as made now, and any other's as in `proofs/`."""
        if module in self.rules:
            return self.render(module)
        try:
            return (self.root / self.path(module)).read_text()
        except FileNotFoundError:
            by = f", which {self.rules[self._rendering[-1]].where} reads," if self._rendering else ""
            fail(self.path(module), f"{module}{by} does not exist")

    def path(self, module: str) -> str:
        """Where a module of Rind's lies, relative to the repository."""
        return f"{OVERLAY if module in self.generated else SOURCES}/{path_of(module)}"

    def render(self, module: str) -> str:
        if module not in self._rendered:
            if module in self._rendering:
                fail(MANIFEST, f"{module} is copied from itself")
            self._rendering.append(module)
            self._rendered[module] = self._make(self.rules[module])
            self._rendering.pop()
        return self._rendered[module]

    def sections(self, module: str) -> list[Section]:
        if module not in self._sections:
            self._sections[module] = sections(self.text(module), self.path(module))
        return self._sections[module]

    def _make(self, rule: Rule) -> str:
        if rule.source is None:
            return rule.head + "".join(self._cut(rule, part.module, part.only) for part in rule.parts) + rule.tail
        text = self._cut(rule, rule.source, rule.only) if rule.only else self.text(rule.source)
        text = self._mark(rule, text)
        for name in rule.omit:
            text, count = omit(text, name)
            self.uses.note(rule.where, f"omit {name}", count)
        for edit in rule.edits:
            owner, _, shown = edit.shown.partition("\0")
            text, count = edit.apply(text, rule.where)
            self.uses.note(owner, shown, count)
        if rule.limb32:
            text = limb32(text, rule.where)
        for old, new in rule.rename:
            text = text.replace(old, new)
        if rule.forbid and (left := rule.forbid.search(text)):
            fail(rule.where, f"{rule.module} still says `{left[0].strip()}`")
        return rule.head + text + rule.tail

    def _cut(self, rule: Rule, source: str, tags: tuple[str, ...]) -> str:
        """The named sections of a module, without their markers."""
        text, held = self.text(source), self.sections(source)
        for tag in tags:
            self.uses.note(rule.where, f"only {tag}", any(s.tag == tag for s in held))
        return "".join(text[s.body[0]:s.body[1]] for s in held if s.tag in tags)

    def _mark(self, rule: Rule, text: str) -> str:
        """A copy's text with each marker applied for its target. A marker that
        stays a comment stays, since a copy of the copy may need it."""
        target = target_of(rule.module)
        # Its own source already has what its target does.
        same = rule.source is not None and target_of(rule.source) == target
        def has(tag: str) -> bool | None:
            return target in self.tags[tag] if tag in self.tags else None

        out, last = [], 0
        for section in sections(text, rule.source or "") if "COPY-BEGIN" in text else ():
            if section.start < last:
                continue
            dropped = section.tag in rule.drop
            if section.tag in rule.drop:
                self.uses.note(rule.where, f"drop {section.tag}", True)
            if dropped or not same and not section.dormant and has(section.tag) is False:
                out.append(text[last:section.start])
                last = section.end
            elif not same and section.dormant and has(section.tag):
                out += [text[last:section.start],
                        text[section.start:section.body[0]].replace("/- COPY", "-- COPY", 1),
                        self._mark(rule, text[slice(*section.body)]),
                        text[section.body[1]:section.end].replace("COPY-END", "-- COPY-END", 1).replace(" -/", "", 1)]
                last = section.end
            elif section.dormant:
                out.append(text[last:section.end])
                last = section.end
        for tag in rule.drop:
            self.uses.note(rule.where, f"drop {tag}", False)
        text = "".join((*out, text[last:])) if out else text
        if same:
            return text
        if "/- end -/" in text:
            # With the space after it, or with its line where it has one alone.
            lacks = "|".join(re.escape(tag) for tag, targets in self.tags.items() if target not in targets)
            text = re.sub(rf"(?m)^ */- (?:{lacks}) -/ [^\n]*? /- end -/\n|/- (?:{lacks}) -/ [^\n]*? /- end -/ ?", "", text)
        text = _LINE.sub(lambda m: m["indent"] if has(m["tag"]) else m[0], text)
        return _INLINE.sub(lambda m: m["text"] if has(m["tag"]) else m[0], text)

    # What the tools ask.

    def copies(self) -> tuple[tuple[str, str], ...]:
        """Each copy with the module it is made from. One put together from
        several, or from none, is a copy of no module."""
        return tuple((rule.source, module) for module, rule in self.rules.items() if rule.source)

    def exists(self, module: str) -> bool:
        return module in self.generated or (self.root / self.path(module)).is_file()

    def imports(self, module: str) -> list[str]:
        """What a module of Rind's imports, though nothing need have made it yet."""
        if family := self.translations.get(module):
            # Aeneas splits a translation into `Types` and `Funs`, each over what
            # the `External` module beside it defines by hand, or over others. The
            # one that leaves nothing opaque has no such module.
            base, _, leaf = module.rpartition(".")
            if leaf not in ("Types", "Funs"):
                return []
            below = [f"Rind.{other}.{leaf}" for other in self.over.get(family, ())]
            external = [f"{module}External"] * self.exists(f"{module}External")
            # `Portable.Curves.Funs` is split from its family's own `Funs`, whose
            # `Types` it shares.
            types = f"{base}.Types" if f"{base}.Types" in self.translations else f"Rind.{family}.Types"
            return [types] * (leaf == "Funs") + (below or external)
        return [] if module in self.tables else list(imports(self.text(module)))

    def closure(self, families: Iterable[str]) -> set[str]:
        """These families and every one their translations import."""
        found, stack = set(), list(families)
        while stack:
            if (family := stack.pop()) not in found:
                found.add(family)
                stack += self.families[family]
        return found

    def shadows(self) -> list[str]:
        """Files among the sources that Lake would read for a generated module's."""
        return [path for module in sorted(self.generated) if (self.root / (path := f"{SOURCES}/{path_of(module)}")).exists()]

    def check(self) -> None:
        """Refuse a marker or a rule that no longer says anything definite."""
        if shadows := self.shadows():
            fail(shadows[0], f"is a module {MANIFEST} makes, but lies among the sources ({len(shadows)} such files). "
                 "`admin/lean-copies --prune` moves those an older checkout generated to .tmp/. If you wrote it, drop its rule instead")
        problems = []
        seen: dict[str, str] = {}
        for path in sorted((self.root / SOURCES / "Rind").rglob("*.lean")):
            module = ".".join(path.relative_to(self.root / SOURCES).with_suffix("").parts)
            where = str(path.relative_to(self.root))
            text = path.read_text()
            try:
                held = sections(text, where)
            except CopyError as error:
                problems.append(str(error))
                continue
            target = target_of(module)
            marks = [(s.tag, s.dormant, s.start) for s in held]
            marks += [(m["tag"], True, m.start()) for pattern in (_LINE, _INLINE) for m in pattern.finditer(text) if m["tag"] in self.tags]
            words = [(m["tag"], False, m.start()) for m in _WORDS.finditer(text)] if "/- end -/" in text else []
            marks += words
            if len(words) != text.count("/- end -/") or len(words) != sum(m["tag"] in self.tags for m in _HALF.finditer(text)):
                problems.append(f"{where}: a `/- <tag> -/` and its `/- end -/` do not match")
            for tag, dormant, start in marks:
                seen.setdefault(tag, where)
                if tag in self.tags and target and (target in self.tags[tag]) == dormant:
                    problems.append(f"{where}:{text.count(chr(10), 0, start) + 1}: {target} {'has' if dormant else 'lacks'} `{tag}`, "
                                    f"so its text must {'not ' if dormant else ''}be a comment")
        if problems:
            raise CopyError("\n".join(problems))
        for module in self.rules:
            self.render(module)
        problems += self.uses.idle()
        cut = {tag for rule in self.rules.values() for tag in (*rule.drop, *rule.only, *(t for part in rule.parts for t in part.only))}
        cut |= {"limb64", "block"} if any(rule.limb32 for rule in self.rules.values()) else set()
        problems += [f"{where}: no rule names its section `{tag}`" for tag, where in seen.items() if tag not in self.tags and tag not in cut]
        implied = {t.lower() for t in TARGETS} | {f"not-{t.lower()}" for t in TARGETS}
        problems += [f"{MANIFEST}: tags.{tag} marks nothing" for tag in self.tags if tag not in implied and tag not in seen]
        if problems:
            raise CopyError("\n".join(problems))

    def globs(self) -> str:
        """`RindGenerated`'s modules, as `proofs/lakefile.toml` lists them."""
        return "globs = [\n" + "".join(f'  "{module}",\n' for module in sorted(self.generated)) + "]\n"

    def check_lakefile(self, fix: bool = False) -> None:
        """Refuse a list of Lake's that is not exactly what this makes, or `fix` it."""
        path = self.root / LAKEFILE
        text = path.read_text()
        head, found, rest = text.partition(f'[[lean_lib]]\nname = "{LIBRARY}"\n')
        m = re.search(r"^globs = \[\n(?:  \"[\w.]+\",\n)*\]\n", rest, re.M)
        if not found or not m:
            fail(LAKEFILE, f"has no {LIBRARY} library with a list of globs")
        if m[0] == self.globs():
            return
        if not fix:
            fail(LAKEFILE, f"{LIBRARY} does not list exactly the modules {MANIFEST} makes; run `admin/lean-copies --fix`")
        path.write_text(head + found + rest[:m.start()] + self.globs() + rest[m.end():])

    def write(self) -> None:
        """Write every copy. One that did not change keeps its date, so Lake need
        not hash it again."""
        for module in self.rules:
            path, text = self.root / self.path(module), self.render(module)
            if not path.is_file() or path.read_text() != text:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)

    def prune(self) -> list[str]:
        """Remove each file from the overlay that nothing here makes."""
        gone = []
        for path in sorted((self.root / OVERLAY).rglob("*.lean")):
            if ".".join(path.relative_to(self.root / OVERLAY).with_suffix("").parts) not in self.generated:
                path.unlink()
                gone.append(str(path.relative_to(self.root)))
        return gone


@functools.lru_cache(maxsize=None)
def manifest(root: Path = ROOT) -> Manifest:
    return Manifest(root)
