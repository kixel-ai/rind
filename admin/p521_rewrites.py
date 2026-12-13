"""Inventory of x86_64 P-521 inline blocks with a proved rewrite."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Block:
    module: str
    scratch: str
    safe: bool


BLOCKS = {
    "bignum_mul_p521": Block(module="MulP521", scratch="rbx", safe=True),
}
