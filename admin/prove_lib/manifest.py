"""What `proofs/extract/*.toml` says Charon and Aeneas translate.

`shared.toml` describes the format. Anything the files get wrong stops the run
that reads them: an unknown key, flag or group, a group nothing uses, or a
translation that `proofs/copies.toml` does not list.
"""

from __future__ import annotations

import re
import tomllib
from dataclasses import dataclass
from pathlib import Path

from prove_lib.host import ROOT, Failed

DIRECTORY = "proofs/extract"
COPIES = "proofs/copies.toml"
# In the order that extraction takes a translation of each in turn. The first
# two's Aeneas steps are the longest.
TARGETS = ("portable", "mcu", "x86_64", "aarch64", "armv7")
FLAG = re.compile(r"--(?:start-from|include|opaque) \S.*|--rustc-arg=\S+")
CHECKING = "checking"
# The targets for which `admin/parse-asm` emits checking wrappers.
CHECKED = ("x86_64", "aarch64")


@dataclass(frozen=True)
class Translation:
    # The family of `proofs/copies.toml` it makes, or `<target>.Kdf`.
    name: str
    # The file that lists it.
    manifest: str
    triple: str
    # Charon's flags, and `checking` where the wrappers' go.
    args: tuple[str, ...]
    rustflags: str = ""
    target_dir: str = ""
    # The families of its target whose names it reads.
    siblings: tuple[str, ...] = ()
    namespace: str = ""
    # x86_64's generator table rows are 512-word literals, and Ed25519's tables
    # of B's odd multiples 1024-word ones, which elaborate past Aeneas's default
    # recursion depth of 2048.
    recdepth: int = 8192
    # Whether Aeneas keeps every trait method and its own recursion depth.
    aeneas_defaults: bool = False

    @property
    def target(self):
        return self.name.split(".")[0]

    @property
    def part(self):
        """The name below its target's, or nothing for the target's own."""
        return self.name.partition(".")[2]

    @property
    def family(self):
        """The family of `proofs/copies.toml` that has its modules."""
        return self.target if self.part == "Kdf" else self.name

    @property
    def stem(self):
        return self.name.lower().replace(".", "-")

    @property
    def subdir(self):
        return "Rind/" + self.name.replace(".", "/")

    def charon(self, checking=()):
        """Charon's arguments, with those of the `checking` wrappers."""
        words = []
        for flag in self.args:
            if flag == CHECKING:
                words += [word for wrapper in checking for word in ("--include", wrapper)]
            else:
                words += flag.split(" ", 1)
        return words


def load(root=ROOT):
    """Every translation, those of one target together."""
    files = {path.stem: path.read_text() for path in Path(root, DIRECTORY).glob("*.toml")}
    return resolve(files, Path(root, COPIES).read_text())


def resolve(texts, copies):
    """The translations that the manifests in `texts`, by the names of their files,
    list for the families of the `proofs/copies.toml` in `copies`."""
    if set(texts) != {*TARGETS, "shared"}:
        raise Failed(f"{DIRECTORY} holds {', '.join(sorted(texts))}, not a file for each target and shared.toml")
    files = {}
    for stem, text in texts.items():
        try:
            files[stem] = tomllib.loads(text)
        except tomllib.TOMLDecodeError as error:
            raise wrong(stem, f"is not TOML: {error}") from None
    shared = files["shared"].get("groups", {})
    used, translations = set(), {}
    for stem in (*TARGETS, "shared"):
        for translation in read(stem, files[stem], shared, used):
            if translation.name in translations:
                raise wrong(stem, f"lists {translation.name} twice")
            translations[translation.name] = translation
    for stem, file in files.items():
        if unused := sorted(name for name in file.get("groups", {}) if (stem, name) not in used):
            raise wrong(stem, f"has groups that no translation uses: {', '.join(unused)}")
    check_families(translations, tomllib.loads(copies)["families"])
    return list(translations.values())


def flags(root=ROOT):
    """Every flag the files write, once for each time one does. For the checks that
    ask only which Rust is translated, on any checkout."""
    for path in sorted(Path(root, DIRECTORY).glob("*.toml")):
        file = tomllib.loads(path.read_text())
        for table in (*file.get("groups", {}).values(), *file["translation"]):
            yield from (arg for arg in table["args"] if arg.startswith("--"))


def wrong(stem, message):
    return Failed(f"{DIRECTORY}/{stem}.toml {message}")


def read(stem, file, shared, used):
    """The translations that the manifest `stem` lists. Adds each group they name
    to `used`, with the file that holds it."""
    fields = {"triple", "rustflags", "target_dir"}
    known(stem, file, fields | {"groups", "translation"})
    groups = {("shared", name): group for name, group in shared.items()}
    if stem != "shared":
        own = file.get("groups", {})
        if again := sorted(set(own) & set(shared)):
            raise wrong(stem, f"has groups that shared.toml has: {', '.join(again)}")
        groups |= {(stem, name): group for name, group in own.items()}
    holders = {name: holder for holder, name in groups}

    def expand(args, within=()):
        for arg in args:
            if arg == CHECKING:
                if stem not in CHECKED:
                    raise wrong(stem, "names `checking`, but its target has no such wrappers")
                yield arg
            elif FLAG.fullmatch(arg):
                yield arg
            elif arg.startswith("-") or arg not in holders:
                raise wrong(stem, f"has {arg!r}, which is neither a flag nor a group")
            elif arg in within:
                raise wrong(stem, f"has the group {arg} within itself")
            else:
                key = holders[arg], arg
                known(key[0], groups[key], {"args"})
                used.add(key)
                yield from expand(groups[key]["args"], (*within, arg))

    for entry in file["translation"]:
        known(stem, entry, {"name", "triple", "siblings", "namespace", "recdepth", "aeneas_defaults", "args"})
        values = {name: file[name] for name in fields if name in file} | entry
        name = values["name"]
        values["namespace"] = values.get("namespace", f"rind.{name.lower()}")
        values["siblings"] = tuple(values.get("siblings", ()))
        values["args"] = tuple(expand(entry["args"]))
        if stem != "shared" and name.split(".")[0].lower() != stem:
            raise wrong(stem, f"lists {name}, which is not of its target")
        yield Translation(manifest=stem, **values)


def known(stem, table, names):
    if unknown := sorted(set(table) - names):
        raise wrong(stem, f"has unknown keys: {', '.join(unknown)}")


def check_families(translations, families):
    """Fail unless `proofs/copies.toml` lists each translation, and each family's
    imports there reach the siblings that its translation reads."""
    if odd := {translation.family for translation in translations.values()} ^ set(families):
        raise Failed(f"{DIRECTORY} and {COPIES} differ on {', '.join(sorted(odd))}")

    def reached(family):
        found = {family}
        for name in [*families[family].get("imports", []), *families[family].get("over", [])]:
            # `<target>.Kdf` is the target's.
            found |= {name} | (reached(name) if name in families else set())
        return found

    for translation in translations.values():
        siblings = {f"{translation.target}.{sibling}" for sibling in translation.siblings}
        if unmade := sorted(siblings - set(translations)):
            raise wrong(translation.manifest, f"puts {translation.name} above {', '.join(unmade)}, which it does not list")
        if missed := sorted(siblings - reached(translation.family)):
            raise Failed(f"{COPIES} gives {translation.name} no import of {', '.join(missed)}")


def layers(translations):
    """`translations` in the order their Lean is normalized: each target's own,
    then the rest, each after the siblings among them that it reads."""
    left, ordered = {translation.name: translation for translation in translations}, []

    def take(translation, above=()):
        if translation.name in above:
            raise wrong(translation.manifest, f"puts {translation.name} above itself")
        for sibling in translation.siblings:
            if below := left.get(f"{translation.target}.{sibling}"):
                take(below, (*above, translation.name))
        if left.pop(translation.name, None):
            ordered.append(translation)

    for translation in sorted(translations, key=lambda translation: bool(translation.part)):
        if translation.name in left:
            take(translation)
    return ordered
