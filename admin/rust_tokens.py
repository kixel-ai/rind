"""Rust's tokens, for the checks that read source and compile nothing."""

from __future__ import annotations

import re
from typing import NamedTuple


class RustError(Exception):
    """What this cannot read, which no check may pass."""


TOKEN = re.compile(
    r"""(?P<space>\s+|//[^\n]*)
    |(?P<comment>/\*)
    |(?P<raw>(?:br|cr|r)(?P<hashes>\#*)")
    |(?P<string>(?:b|c)?"(?:[^"\\]|\\.)*")
    |(?P<char>b?'(?:\\(?:x[0-9a-fA-F]{2}|u\{[^}]*\}|.)|[^\\'])')
    |(?P<word>(?:'|\$|r\#)?\w+)
    |(?P<mark>::|.)""",
    re.X | re.S,
)
# An item's name, which a macro may take as an argument.
NAME = re.compile(r"\$?[^\W\d]")
NESTED = re.compile(r"/\*|\*/")
CLOSE = {"(": ")", "[": "]", "{": "}"}
# What may stand before an item's keyword.
MODIFIERS = {"pub", "const", "async", "unsafe", "extern", "default", "safe"}
ITEMS = {"fn", "const", "static", "struct", "enum", "union", "impl", "mod", "trait", "type", "use", "macro_rules"}


class Token(NamedTuple):
    text: str
    start: int


def tokens(text: str) -> list[Token]:
    """Rust's tokens, without comments and whitespace."""
    found, pos = [], 0
    while pos < len(text):
        match = TOKEN.match(text, pos)
        start, pos = pos, match.end()
        if match["space"]:
            continue
        if match["comment"]:
            depth = 1
            while depth:
                if not (edge := NESTED.search(text, pos)):
                    raise RustError("a block comment never ends")
                depth += 1 if edge[0] == "/*" else -1
                pos = edge.end()
            continue
        if match["raw"]:
            end = '"' + match["hashes"]
            at = text.find(end, pos)
            if at < 0:
                raise RustError("a raw string never ends")
            pos = at + len(end)
        elif text[start] == '"' and not match["string"]:
            raise RustError("a string never ends")
        # `r#expect` names what `expect` does.
        found.append(Token(text[start:pos].removeprefix("r#") if match["word"] else text[start:pos], start))
    return found


def closing(toks: list[Token], at: int) -> int:
    """Where the bracket that `toks[at]` opens closes."""
    stack = []
    for i in range(at, len(toks)):
        if toks[i].text in CLOSE:
            stack.append(CLOSE[toks[i].text])
        elif toks[i].text in CLOSE.values():
            if not stack or stack.pop() != toks[i].text:
                raise RustError("brackets do not match")
            if not stack:
                return i
    raise RustError("a bracket never closes")


def arguments(toks: list[Token]) -> list[list[Token]]:
    """What the commas outside any bracket separate."""
    parts, i = [[]], 0
    while i < len(toks):
        end = closing(toks, i) if toks[i].text in CLOSE else i
        if toks[i].text == ",":
            parts.append([])
        else:
            parts[-1] += toks[i:end + 1]
        i = end + 1
    return [part for part in parts if part]
