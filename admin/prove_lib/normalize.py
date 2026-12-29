"""Turns what Aeneas wrote into the Lean that `proofs/` imports.

Each edit works around something Aeneas emits that Lean refuses, or keeps two
translations from defining one name, and `UPSTREAM.md` tracks the former. None
rewrites the code of a definition: at most an edit renames a field, or drops a
declaration that another translation makes alike.
"""

from __future__ import annotations

import re
from pathlib import Path

from prove_lib import host
from prove_lib.host import GENERATED, OUT, Failed


def install(translation):
    """Install what Aeneas wrote for `translation`, once what it reads is."""
    wrote = OUT / f"lean-{translation.stem}" / translation.subdir
    types, funs = (Path(wrote, f"{file}.lean").read_text() for file in ("Types", "Funs"))
    dest = GENERATED / translation.subdir
    if translation.name == "Der":
        files = der(types, funs)
    elif translation.part == "Kdf":
        files = kdf(types, funs, dest)
    elif translation.part:
        files = family(translation, types, funs, dest.parent)
    else:
        files = target(types, funs, dest)
    for name, text in files.items():
        host.write(dest / f"{name}.lean", text)


def split(text):
    return text.split("\n\n")


def without_doc(block):
    return re.sub(r"^/--.*?-/\n", "", block, flags=re.S)


# ------------------------------------------------------- One target's own code

def target(types, funs, dest):
    """A target's own translation, or `ReuseCache`."""
    files = {"Types": types, "Funs": without_iter_mut(funs, dest)}
    if dest.name == "Portable":
        files["Funs"], files["Curves/Funs"] = split_agreement(files["Funs"])
    return files


ITER_MUT = re.compile(r"^/-- Trait implementation: \[core::slice::iter::\{impl core::iter::traits::iterator::Iterator<&.a mut T> "
                      r"for core::slice::iter::IterMut<.a, T>\}\]\n.*?^\}\n(?:[ \t]*\n)?", re.M | re.S)


def without_iter_mut(funs, dest):
    """armv7's translation alone carries `IterMut`'s `Iterator` impl, which Lean
    refuses: its `next` is Aeneas's model, which returns a back function the
    trait's `next` lacks. Nothing reads the impl, as `HmacKey::new`'s loops call
    that model directly, so drop it, and fail if anything still names it, or if
    this drops more than the instance's dozen-odd lines, as when its closing
    brace moves.
    See UPSTREAM.md, "Aeneas emits `IterMut`'s `Iterator` impl"."""
    if (dropped := sum(block.count("\n") for block in ITER_MUT.findall(funs))) > 20:
        raise Failed(f"the IterMut filter dropped {dropped} lines")
    funs = ITER_MUT.sub("", funs)
    if "IterMut.Insts.CoreIterTraitsIteratorIterator" in funs:
        raise Failed(f"{dest}/Funs.lean still names IterMut's Iterator impl")
    return funs


def split_agreement(funs):
    """Portable extracts the agreement API in the same pass as X25519. Keep its
    DER loader out of the base all the other families import. As for
    AesOps.KeyBits, move whole Aeneas declarations unchanged."""
    header, body = funs.split("namespace rind.portable\n\n")
    declarations, end = body.split("\n\nend rind.portable")
    base, agreement = [], []
    for block in split(declarations):
        (agreement if re.search(r"^def\s+high\.(agreement|curve)\.", block, re.M) else base).append(block)
    if not any("\ndef high.agreement.x25519_from_pkcs8\n" in block for block in agreement):
        raise Failed("missing portable X25519 key loader")

    def module(header, blocks):
        return f"{header}namespace rind.portable\n\n" + "\n\n".join(blocks) + f"\n\nend rind.portable{end}"

    return module(header, base), module(header.replace("Rind.Portable.FunsExternal", "Rind.Portable.Curves.FunsExternal"), agreement)


# ---------------------------------------------------- DER and the key schedule

def der(types, funs):
    """Aeneas declares `Option<T>`'s and `Context<T>`'s `Type` impls over a `T` of
    any universe, which their `from_bytes`, a trait default whose body binds a
    `Parser`, cannot take; every type here is in `Type`. See UPSTREAM.md, "Aeneas
    declares a generic impl's parameter at any universe". Only binders,
    `{T : Type _}` and `(T : Type _)`, change."""
    types, funs = (re.sub(r"([({][A-Za-z_]* : Type) _([)}])", r"\1\2", text) for text in (types, funs))
    # Aeneas's anonymous Discriminant instances collide at import with each
    # target's copies of these four enums. DER never reads their tags. Keep the
    # other instances, including EcPrivateKeyVer's explicit tag.
    types = re.sub(r"^@\[discriminant isize\]\n(inductive (?:high\.asn1\.(?:Error|pkix\.MlDsaPrivateKey)"
                   r"|error\.(?:KeyFormatError|Error)) where)$", r"\1", types, flags=re.M)
    return {"Types": types, "Funs": funs}


ERROR = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:inductive|structure|def|impl_def)\s+((?:high\.asn1\.Error|error\.)\S*)", re.M)


def kdf(types, funs, dest):
    """Aeneas names both of `ZeroablePrimitive`'s `Copy` clauses, which
    `NonZeroU32::get` brings in, `markerCopyInst`, which Lean refuses as a
    duplicate field. Nothing reads them, so rename the second.
    See UPSTREAM.md, "Aeneas emits duplicate trait-clause fields"."""
    types = types.replace('"markerCopyInst", "markerCopyInst"', '"markerCopyInst", "markerCopyInst1"')
    types = re.sub(r"^  markerCopyInst : core.marker.Copy Self_NonZeroInner$",
                   "  markerCopyInst1 : core.marker.Copy Self_NonZeroInner", types, flags=re.M)
    funs = re.sub(r"^  markerCopyInst := core.num.niche_types.NonZeroU32Inner.Insts.CoreMarkerCopy$",
                  "  markerCopyInst1 := core.num.niche_types.NonZeroU32Inner.Insts.CoreMarkerCopy", funs, flags=re.M)
    return {file: without_errors(text, dest, file) for file, text in (("Types", types), ("Funs", funs))}


def without_errors(text, dest, file):
    """The key schedule's errors are the target's own, so that HPKE's keys, a
    family above both, can return either's: drop this translation's copy of
    each, once it matches."""
    def errors(blocks):
        return {match[1]: without_doc(block) for block in blocks if (match := ERROR.search(block))}

    path = dest.parent / f"{file}.lean"
    base = errors(split(path.read_text()))
    if file == "Types" and "error.Error" not in base:
        raise Failed(f"{path} lacks error.Error")
    for name, body in errors(split(text)).items():
        if base.get(name, body) != body:
            raise Failed(f"{dest}/{file}.lean translates {name} otherwise than {path}")
    return "\n\n".join(block for block in split(text) if not ((match := ERROR.search(block)) and match[1] in base))


# ------------------------------------------------- A family of a target's code

# Attributes may wrap or share the keyword's line, and the name may start
# the next line; a quoted attribute argument may hold `]`, and an unquoted one
# one level of brackets, as `@[discriminant isize [1]]` does.
DECLARATION = re.compile(
    r'(?:@\[(?:"[^"]*"|\[[^\]]*\]|[^\]"])*\]\s*)*(?:(?:noncomputable|private|protected|partial)\s+)*'
    r'(?:def|impl_def|structure|inductive|class|abbrev|opaque|axiom|instance|theorem)\s+(\S+)')
SLICE_NE = "core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice cmpPartialEqInst)"
# What `AesOps` declares rather than its target.
BLOCK_OPERATIONS = ("low.x86_64.aes.", "low.x86_64.aes_nohw.", "low.x86_64.aes_ctr.",
                    "low.x86_64.ghash.", "low.x86_64.ghash_nohw.", "low.generic.ctr.")


def family(translation, types, funs, base):
    """A family's translation, without each declaration that its target's in
    `base` makes too: the error types and their conversions, whose global names,
    such as their `@[discriminant]` instances, two sibling translations would
    otherwise both take. The family reads the same definition from the namespace
    above its own, and Lean checks each use there. Shared declarations must match
    after stripping their doc comments, except where `trait_subset` allows less.
    A sibling's declarations are dropped the same way, and its namespace is
    opened below this family's, so a name the family leaves to it resolves there.
    """
    name = translation.part
    if name == "MlDsa":
        types, funs = name_byte_arrays(types, funs)
    if name in ("MlKem", "XWing", "Setup"):
        types, funs = name_algorithm_bounds(types, funs, name)
    files = {"Types": without_shared(translation, "Types", types, base), "Funs": without_shared(translation, "Funs", funs, base)}
    if name == "AesOps":
        files["Funs"], files["KeyBits"] = split_key_bits(files["Funs"], translation.namespace)
    if name == "Setup":
        files = {file: over_siblings(translation, file, text) for file, text in files.items()}
    if name in ("ChaChaApi", "Edwards32"):
        # `Symmetric` derives the same global instances for the same enums, as
        # `Edwards` does for `Edwards32`'s, and nothing reads this family's.
        files["Types"] = re.sub(r"^@\[discriminant [a-z0-9]*\]\n", "", files["Types"], flags=re.M)
    return files


def name_byte_arrays(types, funs):
    """Aeneas names all three of ML-DSA's `Params` bounds on its encodings
    `utilByteArrayInst`, which Lean refuses as duplicate fields, so name each
    after its type, in the structure and in each impl, which list them in one
    order; Lean checks each impl's against its type. The generic code still reads
    them by that name, which `FunsExternal` resolves by the array's type.
    See UPSTREAM.md, "Aeneas emits duplicate trait-clause fields"."""
    names = []

    def rename(match):
        names.append(f"utilByteArray{match[1]}Inst")
        return f"  {names[-1]} : mid.util.ByteArray Self_{match[1]}"

    types = re.sub(r"^  utilByteArrayInst : mid\.util\.ByteArray Self_([A-Za-z]*)$", rename, types, flags=re.M)
    impls = re.compile(r"(?:^  utilByteArrayInst := .*\n)+", re.M)

    def impl(match):
        fields = match[0].splitlines()
        if len(fields) != len(names):
            raise Failed(f"MlDsa/Funs.lean: a Params impl has {len(fields)} ByteArray bounds, not {len(names)}")
        return "".join(f"{field.replace('utilByteArrayInst', name, 1)}\n" for name, field in zip(names, fields))

    # ML-DSA-44's, -65's, and -87's.
    funs, count = impls.subn(impl, funs)
    if count != 3:
        raise Failed(f"MlDsa/Funs.lean has {count} Params impls, not 3")
    return types, funs


def name_algorithm_bounds(types, funs, name):
    """The KEM API's `Algorithm` bounds several associated types by one trait, and
    Aeneas names every such bound alike, in the structure and in each impl. Name
    each after its type in both, which list them in one order; Lean checks each
    impl's against its type."""
    structure, = re.findall(r"^structure high\.kem\.Algorithm .*?\n\n", types, re.M | re.S)
    bound = re.compile(r"^  (\w+)Inst : (?:high\.kem\.Plain|core\.clone\.Clone) Self(?:_(\w+))?$", re.M)
    names = {}

    def rename(match):
        names.setdefault(match[1], []).append(f"{match[1]}{match[2] or ''}Inst")
        return match[0].replace(f"{match[1]}Inst", names[match[1]][-1], 1)

    types = types.replace(structure, bound.sub(rename, structure))

    def impl(match):
        left = {bound: list(fields) for bound, fields in names.items()}
        block = re.sub(r"^  (\w+)Inst :=", lambda field: f"  {left[field[1]].pop(0)} :=" if field[1] in left else field[0],
                       match[0], flags=re.M)
        if any(left.values()):
            raise Failed(f"{name}/Funs.lean: an Algorithm impl lacks {left}")
        return block

    funs, count = re.subn(r"(?<= := \{\n)  sealedSealedInst :=.*?^\}", impl, funs, flags=re.M | re.S)
    # HPKE's keys reach ML-KEM's impl and X-Wing's.
    if count != (wanted := 2 if name == "Setup" else 1):
        raise Failed(f"{name}/Funs.lean has {count} Algorithm impls, not {wanted}")
    # The one reader of a renamed bound: an `EncapsulationKey` clones its `EncapKey`.
    funs = re.sub(r"^def high\.kem\.EncapsulationKey\.Insts\.CoreCloneClone\.clone\n.*?\n\n",
                  lambda match: match[0].replace(".corecloneCloneInst.", ".corecloneCloneEncapKeyInst."), funs, flags=re.M | re.S)
    return types, funs


def without_shared(translation, file, text, base):
    name, namespace, known = translation.part, f"namespace {translation.namespace}", {}
    sources = [base / f"{file}.lean", *(base / sibling / f"{file}.lean" for sibling in translation.siblings)]
    if "AesOps" in translation.siblings and file == "Funs":
        sources.append(base / "AesOps/KeyBits.lean")
    for source in sources:
        for block in split(source.read_text()):
            if declaration := declared(block):
                # Otherwise deduplication could silently move the operations
                # back into the base imported by curves and ChaCha20.
                if name == "AesOps" and declaration.startswith(BLOCK_OPERATIONS):
                    raise Failed(f"{source} declares {declaration}, which belongs in AesOps")
                known[declaration] = source, block
    # `Portable`'s Curve25519 is on 64-bit limbs, so the family on 32-bit ones
    # keeps its own, and shares nothing that reaches the other.
    own = "low.portable.curve25519." if name == "Edwards32" else None
    # `AesOps` writes into its target's namespace.
    opens = " ".join(f"rind.{translation.target}.{sibling}".lower() for sibling in translation.siblings if sibling != "AesOps")
    kept = []
    for block in split(text):
        declaration = declared(block)
        if declaration in known and not (own and declaration.startswith(own)):
            source, other = known[declaration]
            if own and own in without_doc(block):
                raise Failed(f"{source} declares {declaration} over the limbs {translation.name}'s {file}.lean does not use")
            if without_doc(block) != without_doc(other) and not trait_subset(block, other):
                raise Failed(f"{translation.name}'s {file}.lean translates {declaration} otherwise than {source}")
            continue
        if opens and block.split("\n", 1)[0] == namespace:
            block = block.replace(namespace, f"{namespace}\nopen {opens}", 1)
        if translation.name in ("X86_64.AesOps", "X86_64.Aes") and file == "Types":
            block = without_spans(block)
        kept.append(block)
    return "\n\n".join(kept)


def declared(block):
    match = DECLARATION.match(without_doc(block))
    return match and match[1]


def without_spans(block):
    """Lake hashes comments too. Moving a Rust definition must not invalidate
    the shared ABI through an unchanged type or the vpaes key length."""
    return re.sub(r"(?m)^( *Source: '[^']*'), lines \d+:\d+-\d+:\d+", r"\1", block)


def trait_subset(copy, original):
    """Whether a family's copy of a shared trait structure or impl only omits
    fields that the target's has.

    Under `-filter-trait-methods`, Aeneas drops trait methods a family does not
    reach from its copy of a shared trait structure and its impls. Each field it
    keeps must equal the target's or be `ok` of it, an associated constant the
    family leaves opaque, which it reads as a computation where the target's
    translation has its value. An impl may also spell out the slice inequality
    default that `MlKem/FunsExternal` proves. See UPSTREAM.md, "Aeneas emits slice
    inequality only when reached"."""
    ours, theirs = without_doc(copy), without_doc(original)
    if copy.startswith("/-- Trait declaration:") and original.startswith("/-- Trait declaration:"):
        ours, theirs, separator = ours.partition(" where\n"), theirs.partition(" where\n"), " :"
    elif ours.endswith("\n}") and theirs.endswith("\n}"):
        ours, theirs = (re.sub(r"\bimpl_def\b", "def", text[:-2], count=1).partition(" := {\n") for text in (ours, theirs))
        separator = " :="
    else:
        return False
    if ours[0] != theirs[0] or not ours[2] or not theirs[2]:
        return False
    ours, theirs = parse_fields(ours[2], separator), parse_fields(theirs[2], separator)
    if ours is None or theirs is None:
        return False
    if separator == " :":
        return all(theirs.get(field) == value for field, value in ours.items())
    return all(theirs.get(field) in (value, f"ok {value}") or (field, field in theirs, value) == ("ne", False, SLICE_NE)
               for field, value in ours.items())


def parse_fields(body, separator):
    fields, current = {}, None
    for line in body.splitlines():
        if line.startswith("  ") and not line.startswith("   ") and separator in line:
            field, value = line[2:].split(separator, 1)
            current = field.strip()
            fields[current] = value.strip()
        elif current is None:
            return None
        else:
            fields[current] = f"{fields[current]} {line.strip()}".strip()
    return fields


def split_key_bits(funs, namespace):
    """The shared ABI needs only types and opaque calls. Keep key_bits independent
    of the loop models: give it its own module without a second Charon or Aeneas
    pass."""
    blocks = split(funs)
    # The normal header imports FunsExternal and its AES block models.
    header = "\n\n".join(blocks[:blocks.index(f"namespace {namespace}") + 1])
    header = re.sub(r"(?m)^public import Rind\..*\n", "", header)
    bits, = (block for block in blocks if declared(block) == "low.x86_64.vpaes_x86_64.key_bits")
    blocks.remove(bits)
    return "\n\n".join(blocks), "\n\n".join([header, without_spans(bits), f"end {namespace}\n"])


def over_siblings(translation, file, text):
    """HPKE's siblings define everything it leaves opaque, so it imports their
    translations in place of a hand-written `TypesExternal` and `FunsExternal`."""
    if file == "Funs":
        text = text.replace("public import Aeneas\n", "public import Aeneas\npublic import Rind.Core.Alloc\n")
    return text.replace(f"public import Rind.{translation.name}.{file}External\n",
                        "".join(f"public import Rind.{translation.target}.{sibling}.{file}\n" for sibling in translation.siblings))
