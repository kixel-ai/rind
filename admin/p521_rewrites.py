"""Inventory of x86_64 P-521 inline blocks with a proved rewrite."""

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Block:
    module: str
    scratch: str
    safe: bool


BLOCKS = {
    "bignum_mul_p521": Block(module="MulP521", scratch="rbx", safe=True),
}


MODEL_DIR = "proofs/verified-garbage/RindIsa/X86_64"


def models():
    return [f"{MODEL_DIR}/{block.module}.lean" for block in BLOCKS.values()]


def check_safe(root):
    for routine, block in BLOCKS.items():
        path = root / "proofs/Rind/X86_64" / f"{block.module}.lean"
        specs = re.findall(r"^def spec : HolRewrite\.Spec Args where\n((?:^  .*\n)+)",
                           path.read_text(), re.MULTILINE)
        expected = ["true" if block.safe else "false"]
        if len(specs) != 1 or re.findall(r"^  safe := (.*)$", specs[0], re.MULTILINE) != expected:
            raise SystemExit(f"{path}: Spec.safe disagrees with the P-521 inventory for {routine}")


if __name__ == "__main__":
    print(*models(), sep="\n")
