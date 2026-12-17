"""Lean identifiers and source masking for lean-modules and the ledger."""

import re


# Lean.isIdFirst and Lean.isIdRest in Init.Meta.Defs.
ID_FIRST = (
    r"A-Za-z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
    r"\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb"
    r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
)
ID_REST = ID_FIRST + r"0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"

# What can open a span `strip` masks: a comment, an escaped name, a string, a
# raw string (whose quotes need no escape, closed by a quote and as many `#` as
# opened it), or a whole character literal (which may hold a double quote).
OPEN = re.compile(
    r"""--|/-|«|"|r#*"|'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'"""
)
NESTED = re.compile(r"/-|-/")
# The rest of a string literal, up to the end of the text if nothing closes it.
STRING = re.compile(r'[^"\\]*(?:\\.?[^"\\]*)*"?', re.S)


def strip(src, *, elab=False):
    """Mask comments, string literals, and escaped identifier text."""
    # No piece may be empty: the last one's end is the last character emitted.
    out = []
    n = len(src)
    copied = i = 0
    # Each step jumps to the next opening, since a step per character takes
    # seconds over every proof.
    while opening := OPEN.search(src, i):
        at, i = opening.span()
        token = opening[0]
        if token[0] in "r'":
            # An `r` or `'` that continues an identifier opens nothing.
            before = src[at - 1] if at > copied else out[-1][-1] if out else " "
            if before.isalnum() or before in ("_'." if token[0] == "r" else "_'"):
                i = at + 1
                continue
        if at > copied:
            out.append(src[copied:at])
        if token == "--":
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif token == "/-":
            depth = 1
            while depth:
                edge = NESTED.search(src, i)
                if not edge:
                    i = n
                    break
                depth += 1 if edge[0] == "/-" else -1
                i = edge.end()
            out.append(" ")
        elif token == "«":
            j = src.find("»", i)
            # Hex preserves the name without leaving keywords or spaces in
            # the text the declaration and tactic scans read.
            name = src[i : j if j >= 0 else n].encode().hex()
            out.append(f"«{name}»")
            i = n if j < 0 else j + 1
        elif token == '"':
            i = STRING.match(src, i).end()
            # Keep the first keyword of an elab command as an inert hex string
            # for attributing unsafe terms. A string never contributes tokens.
            keyword = ""
            if elab and re.match(r"^[ \t]*elab\s", src[src.rfind("\n", 0, at) + 1 : at]):
                keyword = src[at + 1 : i - 1].strip().encode().hex()
            out.append(f'"{keyword}"')
        elif token[0] == "r":
            close = '"' + token[1:-1]
            j = src.find(close, i)
            i = n if j < 0 else j + len(close)
            out.append(" ")
        else:
            out.append(" ")
        copied = i
    if copied < n:
        out.append(src[copied:])
    return "".join(out)
