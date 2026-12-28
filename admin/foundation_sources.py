"""What the maintainer compares each foundation with, and the order to sign them in.

`just foundations` runs its steps: `modules` prints what to build, unless the last
run's graphs still hold, `state` what that build starts from, `graphs` reads what
each ✓ rests on from it, and `list` writes the list.

`admin/foundation-sources.toml` names each one's source and suggests its
category. It only guides the reader: no proof, digest or mark reads it, so
adding a source rebuilds nothing and voids no signature, and a wrong one can
mislead a reviewer but never sign for them.
"""

from collections import defaultdict
from contextlib import contextmanager
import hashlib
import inspect
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tomllib

from lean_dependencies import declare_templates, input_paths, source_file
from lean_foundations import CATEGORIES, any_target, committed, copied, copies, full_theorems, lean_path, lineages, unsignable
from lean_source import strip

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "admin/foundation-sources.toml"
PROVE = ROOT / ".tmp/prove"
GRAPHS = PROVE / "foundations"
LIST = ROOT / ".tmp/foundations.md"

# The four things a source can be. The first group of each is what `shown` needs.
UPSTREAM = re.compile(r"https://github\.com/([\w.-]+/[\w.-]+)/blob/[0-9a-f]{40}/([^\s#]+)#(L\d+(?:-L\d+)?)")
RUST = re.compile(r"(rind/src/[\w/]+\.rs)::(\S.*)")
STANDARD = re.compile(r"(RFC|FIPS) (\d+(?:-\d+)?), (section|appendix) (\w+(?:\.\w+)*)(?:, \S.*)?")
NOTE = re.compile(r"(own|unknown): \S.*")
STANDARD_LINKS = {
    "RFC": "https://www.rfc-editor.org/rfc/rfc{0}#{1}-{2}",
    "FIPS": "https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.{0}.pdf",
}
# The longest Rust item shown whole. A longer one is mostly assembly, whose
# stand-in claims only its type, so its signature is enough.
WHOLE = 45


def load(path=SOURCES):
    """Each declaration's suggested category and its sources."""
    with path.open("rb") as f:
        tables = tomllib.load(f)
    found = {}
    for category, rows in tables.items():
        for key, sources in rows.items():
            if key in found:
                raise ValueError(f"{path.name} lists {key} twice")
            found[key] = category, [sources] if isinstance(sources, str) else sources
    return found


# What can hide a bracket or a name in Rust: a comment, a string or a character.
HIDDEN = re.compile(r"""//[^\n]*|/\*.*?\*/|\bb?r(#*)".*?"\1|"(?:\\.|[^"\\])*"|'(?:\\[^\n']+|\\'|[^\\'\n])'""", re.S)
GENERICS = re.compile(r"<[^<>]*>")
# The attributes and qualifiers before an item's keyword.
ABOVE = re.compile(r"(?:#\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*(?:(?:pub(?:\([^)]*\))?|const|unsafe|default)\s+)*\Z")


def masked(text):
    """Rust with its comments and literals blanked, every place kept."""
    return HIDDEN.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), text)


def item_end(text, at):
    """Where the item starting at `at` ends: past the braces that close it, or
    its semicolon."""
    depth = 0
    for m in re.compile(r"[(\[{}\])]|;").finditer(text, at):
        if m[0] in "([{":
            depth += 1
        elif m[0] != ";":
            depth -= 1
            if depth <= 0 and m[0] == "}":
                return m.end()
        elif depth == 0:
            return m.end()
    return len(text)


def short(path):
    """A type's or trait's own name, without its path, generics or borrow."""
    path = re.sub(r"^&\s*('\w+\s+)?(mut\s+)?", "", path.strip())
    while (bare := GENERICS.sub("", path)) != path:
        path = bare
    return path.strip().rpartition("::")[2]


def holders(text, part, start, end):
    """Each region of `text` that `part` of a Rust path names: `Type`'s own
    `impl`s, `<Type as Trait>`'s, or a module, trait or `macro!`."""
    if part.endswith("!"):
        pattern = rf"\bmacro_rules!\s*{re.escape(part[:-1])}\b"
    elif part.startswith("<"):
        pattern = r"\bimpl\b"
    else:
        pattern = rf"\b(?:mod|trait)\s+{re.escape(part)}\b|\bimpl\b"
    for m in re.compile(pattern).finditer(text, start, end):
        if m[0] == "impl":
            header = text[m.end():text.index("{", m.end())]
            # `impl<...>`, whose generics may nest.
            if header.startswith("<"):
                depth = 0
                for i, c in enumerate(header):
                    depth += (c == "<") - (c == ">" and header[i - 1] != "-")
                    if depth == 0:
                        header = header[i + 1:]
                        break
            trait, of, typ = header.partition(" where ")[0].rpartition(" for ")
            named = f"<{short(typ)} as {short(trait)}>" if of else short(typ)
            if named != part:
                continue
        yield m.start(), item_end(text, m.start())


def rust_item(text, path):
    """The lines, from 1, of each item `path` names in a Rust file, such as
    `HaveAvx2::check`, `<Digest as AsRef>::as_ref` or `variant!::state`. A path
    under several `cfg`s names several."""
    code = masked(text)
    *parts, name = re.findall(r"<[^>]*>|[^:<]+", path)
    regions = [(0, len(code))]
    for part in parts:
        regions = [r for start, end in regions for r in holders(code, part, start, end)]
    pattern = (rf"\bmacro_rules!\s*{re.escape(name[:-1])}(?!\w)" if name.endswith("!") else
               # The last is an item a macro call declares, as `asn1_oid! { id_X25519 ... }`.
               rf"(?<!')\b(?:fn|struct|enum|union|trait|type|const|static|mod)\s+{re.escape(name)}(?!\w)"
               rf"|\b\w+!\s*\{{\s*{re.escape(name)}(?!\w)")
    found = []
    for start, end in regions:
        for m in re.compile(pattern).finditer(code, start, end):
            # A derived impl's source is the attribute above the type.
            begin = m.start() - len(ABOVE.search(code[:m.start()])[0].lstrip())
            first, last = (code.count("\n", 0, at) + 1 for at in (begin, item_end(code, m.start()) - 1))
            if (first, last) not in found:
                found.append((first, last))
    return found


def rust_text(text, first, last):
    """An item's own text, or its signature where the rest is long."""
    lines = text.split("\n")[first - 1:last]
    if len(lines) > WHOLE:
        code = masked("\n".join(lines))
        head = code.count("\n", 0, code.index("{")) + 1
        lines = [*lines[:head], f"    // {len(lines) - head} more lines, to line {last}"]
    indent = min((len(x) - len(x.lstrip()) for x in lines if x.strip()), default=0)
    return "\n".join(x[indent:] for x in lines)


def malformed(source, root=ROOT):
    """Why a source says nothing a reader could open, or None."""
    if m := RUST.fullmatch(source):
        file = root / m[1]
        if not file.is_file():
            return f"names no file {m[1]}"
        return None if rust_item(file.read_text(), m[2]) else f"names no {m[2]} in {m[1]}"
    if any(form.fullmatch(source) for form in (UPSTREAM, STANDARD, NOTE)):
        return None
    return "is no link to a line at a full commit, rind Rust item, standard's section, or `own:` or `unknown:` note"


def check(sources, foundations, declared, root=ROOT):
    """Refuse an entry of admin/foundation-sources.toml that is malformed or for
    a declaration that `declared` says is gone, and any of `foundations`, which
    a ✓ rests on or a signature covers, that has none and is no stand-in the
    replay cleared."""
    wrong = []
    for key, (category, listed) in sorted(sources.items()):
        module, _, name = key.partition(":")
        if (kind := CATEGORIES.get(category)) is None:
            wrong.append(f"{key} has unknown category {category!r}")
        elif kind.scope and not kind.scope(key):
            wrong.append(f"{key} cannot be a {category}, which is {kind.what}")
        elif not kind.axiom and key != any_target(key):
            # A definition's one signature covers every target's copy.
            wrong.append(f"{key} should leave its target open, as {any_target(key)}")
        elif not declared(module, name):
            wrong.append(f"{key} is declared nowhere, so remove it")
        elif why := unsignable(module, name):
            wrong.append(f"{key} cannot be signed: {why}")
        wrong += [f"{key} lists no source"] if not listed else [
            f"{key}: {source!r} {why}" for source in listed if (why := malformed(source, root))]
    wrong += [f"{key} has no source to sign it against" for key in sorted(
        {name_of(k, r) for k, r in foundations.items() if "stand_in" not in r} - sources.keys())]
    if wrong:
        raise ValueError("\n".join(f"admin/foundation-sources.toml: {x}" for x in wrong))


def name_of(key, record):
    """What a signature on a foundation names: an axiom, or a definition with
    its target left open."""
    return key if record["axiom"] else any_target(key)


def modules(theorems, declarations, root=ROOT, tracked=None):
    """The modules that prove `theorems`: committed ones, whose names
    `admin/ledger`'s `declarations` reads, or else copies made of them, since
    not every copy a name allows is made."""
    tracked, found = (committed() if tracked is None else tracked), defaultdict(set)
    for path in tracked:
        if not re.fullmatch(r"proofs/Rind/.*\.lean", path):
            continue
        made = [path.removeprefix("proofs/").removesuffix(".lean").replace("/", ".")]
        for module in made:  # Grows, since a copy may be copied on.
            for source, copy in copies():
                whole = source.endswith(".*") and module.startswith(source[:-1])
                to = copy + module[len(source) - 2:] if whole else copy if source == module else None
                if to and to not in made:
                    made.append(to)
            for chain in lineages(module, tracked):
                if chain[0] == made[0]:
                    for theorem in theorems & {copied(name, chain) for name in declarations(root / path)}:
                        found[theorem].add(module)
    if missing := sorted(theorems - found.keys()):
        raise ValueError(f"no committed file under proofs/Rind, nor a copy of one, proves {', '.join(missing)}")
    return sorted(set().union(*({m for m in ms if lean_path(m) in tracked} or ms for ms in found.values())))


class Block:
    """One signature: a declaration, in every target whose copy has the same digest."""

    def __init__(self, name, keys, record):
        self.name, self.record = name, record
        self.targets = sorted({m[1] for k in keys if name != k and (m := re.match(r"Rind\.(\w+)\.", k))})
        self.text = record["source"]
        # What there is to read, where the record counts all it rests on too.
        self.lines = sum(bool(line.strip()) for line in strip(self.text, elab=True).split("\n"))


def blocks_of(records):
    """The signatures that would cover some foundations, by (name, digest)."""
    keys = defaultdict(list)
    for key, record in sorted(records.items()):
        keys[name_of(key, record), record["sha256"]].append(key)
    return {at: Block(at[0], ks, records[ks[0]]) for at, ks in keys.items()}


def reading(blocks, chosen, read):
    """How many lines `chosen` leaves to read. Copies that differ only in what
    they rest on share one text."""
    return sum(lines for _, lines in {(blocks[at].text, blocks[at].lines) for at in chosen} if _ not in read)


def signing_order(blocks, entries):
    """Every block once, with the entries it completes: first all of the entry
    with the fewest signatures left, breaking ties by unread lines. In an
    entry, a declaration follows all it rests on, whose closures are shorter. No
    digest decides a place, so a list read before one changed still reads alike."""
    left = {entry: set(needed) for entry, needed in entries.items() if needed}
    read = set()
    while left:
        entry = min(left, key=lambda e: (len(left[e]), reading(blocks, left[e], read), e))
        for at in sorted(left[entry], key=lambda at: (blocks[at].record["lines"], at[0], blocks[at].targets)):
            done = []
            for other in sorted(left):
                left[other].discard(at)
                if not left[other]:
                    done.append(other)
                    del left[other]
            read.add(blocks[at].text)
            yield at, entry, done


def shown(source, root=ROOT):
    """A source as the listing prints it: a line, and any Rust."""
    if m := RUST.fullmatch(source):
        text = (root / m[1]).read_text()
        places = rust_item(text, m[2])
        where = ", ".join(f"{m[1]}:{first}-{last}" for first, last in places)
        return f"`{m[2]}`, {where}", [rust_text(text, first, last) for first, last in places]
    if m := STANDARD.fullmatch(source):
        return f"[{source}]({STANDARD_LINKS[m[1]].format(m[2], m[3], m[4])})", []
    if m := UPSTREAM.fullmatch(source):
        return f"[{m[1]}, {m[2]} {m[3]}]({source})", []
    kind, _, why = source.partition(": ")
    return f"{'Nothing upstream' if kind == 'own' else '**Source unknown**'}: {why}", []


def label(number, entry):
    """An entry of benchmarks/verified.toml, as `admin/bench-report` numbers it."""
    return f"{', '.join(entry['operations'])}{' on ' + entry['arch'] if 'arch' in entry else ''} (entry {number})"


def listing(records, users, entries, sources, commit, root=ROOT):
    """Every unsigned foundation as Markdown, in the order to sign them.
    `records` holds the unsigned ones and `users` the theorems that rest on
    each, `entries` those entries of benchmarks/verified.toml, by number, and
    `commit` the text they were read at."""
    blocks = blocks_of(records)
    of = {key: (name_of(key, r), r["sha256"]) for key, r in records.items()}
    helped = defaultdict(set)
    for key, theorems in users.items():
        if key in of:
            helped[of[key]].update(theorems)
    needed = {n: {at for at, theorems in helped.items() if theorems & set(e["theorems"])} for n, e in entries.items()}
    order = list(signing_order(blocks, needed))
    labels = {n: label(n, e) for n, e in entries.items()}

    yield "# Foundations left to sign\n"
    yield (f"{len(order)} signatures, {reading(blocks, blocks, set())} lines of Lean to read. "
           "[How signing works](/quest/m1/foundations/maintainer-review-current-checkmarks.md).\n")
    yield ("Each block follows all it rests on, so ask of it only whether its own text says what its source does. "
           "An `opaque` stands for Rust that no proof can see inside, so compare only its type: "
           "a value after `:=` just shows Lean that the type has one.\n")
    yield (f"Accept a block by its name and targets, with the commit this was read at, `{commit}`. "
           "Its number is only a place in this list, and changes.\n")
    yield "| ✓ | Signatures | Lines | Left when its turn comes |\n|---|---|---|---|"
    turns = list(dict.fromkeys(entry for _, entry, _ in order))
    for entry in [*turns, *(e for e in labels if e not in turns)]:
        own = sum(e == entry for _, e, _ in order)
        yield f"| {labels[entry]} | {len(needed[entry])} | {reading(blocks, needed[entry], set())} | {own} |"

    first, turn = {}, None
    for number, (at, entry, done) in enumerate(order, 1):
        block = blocks[at]
        if entry != turn:
            turn = entry
            yield f"\n## {labels[entry]}"
        yield f"\n### {number}. `{block.name}`{' for ' + ', '.join(block.targets) if block.targets else ''}\n"
        category, listed = sources.get(block.name, (None, []))
        lines = block.record["lines"]
        size = f"{block.lines} line{'s' * (block.lines != 1)}, {lines} with all it rests on"
        yield f"- {category or '**no category**'}, {size}"
        if refused := block.record.get("refused"):
            yield f"- **Cannot be signed:** rests on {refused}"
        elif category and lines > CATEGORIES[category].lines:
            yield f"- **Cannot be signed:** a {category} may rest on {CATEGORIES[category].lines} lines"
        used_by = [n for n in needed if at in needed[n]]
        theorems = sorted({t.split(".", 2)[2] for t in helped[at]})
        yield f"- Helps {'entries' if len(used_by) > 1 else 'entry'} {', '.join(map(str, used_by))}: {', '.join(f'`{t}`' for t in theorems)}"
        if re.search(r"\.match_\d+$", block.name):
            yield "- Covers only which cases a `match` in the text below takes"
        rust = []
        for source in listed:
            line, texts = shown(source, root)
            rust += texts
            yield f"- {'' if NOTE.fullmatch(source) else 'Compare with '}{line}"
        if not listed:
            yield "- **No source.** Add it to admin/foundation-sources.toml"
        if block.text in first:
            yield (f"\nThe same text as {first[block.text]}, but Lean reads it, or something under it, "
                   "differently here, so it needs its own signature.")
        else:
            first[block.text] = number
            yield f"\n```lean\n{block.text}\n```"
            yield from (f"\n```rust\n{text}\n```" for text in rust)
        remain = {n: len(needed[n] - {a for a, _, _ in order[:number]}) for n in needed}
        yield f"\n{len(order) - number} left after this one" + (
            "." if done else f", {remain[entry]} of them for {labels[entry]}.")
        for finished in done:
            yield f"\n**After this one, {labels[finished]} is fully signed.**"


def state(theorems):
    """What the graphs depend on. What only judges them, such as a signature,
    stays out, so the maintainer can sign and list again without a build."""
    digest = hashlib.sha256("\n".join([*sorted(theorems), inspect.getsource(declare_templates)]).encode())
    paths = [p for p in input_paths() if not re.fullmatch(r"admin/(lean_\w+\.py|lean-reviewed|ledger|import-.*)", p)]
    for path in [*paths, "Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"]:
        digest.update(f"\n{path} {hashlib.sha256((ROOT / path).read_bytes()).hexdigest()}".encode())
    return digest.hexdigest()


def ledger():
    return runpy.run_path(str(ROOT / "admin/ledger"))


@contextmanager
def lake_lock():
    """Serialize graph readers and writers with this checkout's Lake build."""
    import fcntl  # Windows has none, and runs only the ledger's check.

    PROVE.mkdir(parents=True, exist_ok=True)
    with (PROVE / "lake.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def fresh(theorems):
    kept = GRAPHS / "state"
    return kept.is_file() and kept.read_text() == state(theorems)


def graphs(theorems, before):
    """Write what each declaration under `theorems` rests on, as a full
    `admin/prove lean` does, from the modules it built when their `state` was
    `before`. Nothing is replayed: the run that keeps a ✓ checks the proofs and
    these digests again."""

    def lean(*command, **kw):
        return subprocess.run([*map(str, command)], cwd=ROOT / "proofs", check=True, text=True, **kw)

    with lake_lock():
        if GRAPHS.exists():
            shutil.rmtree(GRAPHS)
        (GRAPHS / "dependencies").mkdir(parents=True)
        named, manifest = GRAPHS / "theorems", GRAPHS / "modules"
        roots = modules(theorems, ledger()["declarations"])
        named.write_text("\n".join(sorted(theorems)) + "\n")
        imports = lean("lake", "query", "--json", *(f"+{m}:transImports" for m in roots), stdout=subprocess.PIPE).stdout
        under = set(roots).union(*map(json.loads, imports.splitlines()))
        manifest.write_text("\n".join(sorted(m for m in under if (ROOT / "proofs" / source_file(m.split("."))).is_file())) + "\n")
        lean("python3", ROOT / "admin/lean_cache.py", "env", "lean", "-j4", "--run", ROOT / "admin/kernel-replay.lean",
             "--workers=4", f"--skip-replay={manifest}", "--allowed-axioms=allowed-axioms.jsonl",
             f"--dependencies={GRAPHS / 'dependencies'}", f"--roots={named}", f"--describe={named}", f"@{manifest}")
        # Which stand-ins have the type Aeneas gives them, and so need no signature.
        lean("lake", "env", "python3", ROOT / "admin/lean_dependencies.py", "--templates", GRAPHS / "dependencies")
        if state(theorems) != before:
            sys.exit("a proof, the Rust or a tool changed since the build began, so run it again")
        (GRAPHS / "state").write_text(before)


def main(argv):
    with (ROOT / "benchmarks/verified.toml").open("rb") as f:
        entries = {n: e for n, e in enumerate(tomllib.load(f)["verified"], 1) if full_theorems([e])}
    theorems = full_theorems(entries.values())
    match argv:
        case ["modules"]:
            with lake_lock():
                if fresh(theorems):
                    return
            print(*modules(theorems, ledger()["declarations"]), sep="\n")
        case ["state"]:
            print(state(theorems))
        case ["graphs", before]:
            graphs(theorems, before)
        case ["list"]:
            with lake_lock():
                if not fresh(theorems):
                    sys.exit("stale foundation graphs, run just foundations again")
                found = json.loads(subprocess.check_output(
                    [sys.executable, ROOT / "admin/lean_dependencies.py", "--foundations", GRAPHS / "dependencies", "--json"], text=True))
                records = {key: r for key, r in found.items() if not r["signed"]}
                sources = load()
                commit = subprocess.check_output(["git", "describe", "--always", "--dirty", "--abbrev=40", "--exclude=*"], cwd=ROOT, text=True).strip()
                report = "\n".join(listing(records, {key: r["theorems"] for key, r in records.items()}, entries, sources, commit)) + "\n"
                if not fresh(theorems):
                    sys.exit("stale foundation graphs, run just foundations again")
                LIST.write_text(report)
            print(LIST)
            documented = {key for key, (_, listed) in sources.items() if listed}
            if missing := sorted({name_of(key, r) for key, r in records.items()} - documented):
                sys.exit("\n".join(["admin/foundation-sources.toml lists no source for:", *missing]))
        case _:
            sys.exit("usage: admin/foundation_sources.py modules | state | graphs <state> | list")


if __name__ == "__main__":
    main(sys.argv[1:])
