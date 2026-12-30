"""Join the program lists that `Rind.X86_64.Registry` reads to rind-asm's release inventory."""

from collections import Counter
from pathlib import Path
import re

from lean_source import strip

ROOT = Path(__file__).resolve().parent.parent
ISA = ROOT / "proofs/verified-garbage/RindIsa"


def inventory(isa=ISA):
    """Require exactly the family lists that the registry can see, without filters or overrides."""
    paths = {}
    top = strip((isa / "Proven.lean").read_text())
    for arch in ("AArch64", "X86_64"):
        if not re.search(rf"^public import RindIsa\.Proven\.{arch}$", top, re.M):
            raise ValueError(f"rind-asm omits {arch}")
        aggregate = strip((isa / "Proven" / f"{arch}.lean").read_text())
        lists = {"functions": [], "blocks": []}
        for shard in sorted((isa / "Proven" / arch).glob("*.lean")):
            module = f"RindIsa.Proven.{arch}.{shard.stem}"
            if f"public import {module}" not in aggregate.splitlines():
                raise ValueError(f"rind-asm omits {module}")
            source = shard.read_text()
            for kind, family in re.findall(r"^def (functions|blocks)\.(\w+) ", strip(source), re.M):
                if family != shard.stem:
                    raise ValueError(f"{kind}.{family} in wrong shard {module}")
                lists[kind].append(f"{kind}.{family}")
            # Functions (including the two graphs), inline blocks and loop parts.
            for match in re.finditer(r'(?:\bpath := |\()"(rind::low::[\w:]+)"(, 0x[\da-f]+,)?', source):
                path = match[1]
                if path in paths:
                    raise ValueError(f"duplicate program {path} in {module} and {paths[path][1]}")
                kind = "part" if match[2] else "block" if match[0].startswith("(") else "function"
                paths[path] = kind, module
        for kind, name in (("functions", "proven"), ("blocks", "provenBlocks")):
            body = re.search(rf"^def {name} : [^\n]+ :=\s*\[([^\]]+)\]\.flatten\s*(?=def |end )", aggregate, re.M)
            if not body or sorted(item.strip() for item in body[1].split(",")) != lists[kind]:
                raise ValueError(f"rind-asm {arch}.{name} must concatenate every {kind} shard exactly once")
    return paths


TOKEN = re.compile(r"\bregistered_(?:program|statics)%")
REFERENCE = re.compile(rf'{TOKEN.pattern}\s+"(rind::low::[\w:]+)"')


def check(isa=ISA, bindings=ROOT / "proofs/Rind", listing=None):
    paths = inventory(isa)
    for file in bindings.rglob("*.lean"):
        source = file.read_text()
        # A test names what the elaborator refuses.
        if not TOKEN.search(source) or file.name.endswith("Test.lean"):
            continue
        references = REFERENCE.findall(source)
        if len(references) != len(TOKEN.findall(strip(source))):
            raise ValueError(f"{file}: expected a literal Rust path for every assembly binding")
        for path in references:
            if path not in paths or paths[path][0] == "part":
                raise ValueError(f"{file}: no byte-checked program registered for {path}")
    if listing is not None:
        # Check the very stream admin/prove compares with the release builds.
        printed = Counter(re.findall(r"^(function|block|part) (\S+)", listing.read_text(), re.M))
        expected = Counter((kind, path) for path, (kind, _) in paths.items())
        if printed != expected:
            raise ValueError(f"rind-asm inventory mismatch: missing {expected - printed}, extra {printed - expected}")
