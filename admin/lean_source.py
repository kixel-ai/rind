"""Lean identifiers, import headers and source masking for the proofs' tools."""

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
# Lean.Parser.interpolatedStrFn alternates literal chunks with full Lean terms.
# Recognize the macros used in the proof trees, including a simple location
# argument to throwErrorAt. A longer identifier ending in s! is ordinary code.
INTERPOLATED = re.compile(
    rf"(?<![{ID_REST}.])(?:[sfm]!|println!|dbg_trace|throwError|throwErrorAt\s+\S+|trace\[[^\]]+\])\s*\Z"
)
CHUNK = re.compile(r'[^"\\{]*(?:\\.[^"\\{]*)*(["{]?)', re.S)
TERM_OPEN = re.compile(OPEN.pattern + r"|[{}]")


def starts_interpolation(out):
    """Look past whitespace and masked comments between the macro and its quote."""
    prefix = next((part for part in reversed(out) if not part.isspace()), "")
    return INTERPOLATED.search(prefix) is not None


def strip(src, *, elab=False, keep_lines=False):
    """Mask comments, literal text and escaped names, retaining interpolated terms."""
    # No piece may be empty: the last one's end is the last character emitted.
    out = []
    n = len(src)
    copied = i = 0
    # One brace depth per active interpolated term. Nested literals and
    # comments consume their own braces before the term scanner sees them.
    depths = []
    # Each step jumps to the next opening, since a step per character takes
    # seconds over every proof.
    while opening := (TERM_OPEN if depths else OPEN).search(src, i):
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
        elif token == "{" or (token == "}" and depths[-1]):
            depths[-1] += 1 if token == "{" else -1
            out.append(token)
        elif token == "}" or (token == '"' and starts_interpolation(out)):
            if token == "}":
                depths.pop()
                out.append("}")
            chunk = CHUNK.match(src, i)
            i = chunk.end()
            out.append('""')
            if chunk[1] == "{":
                depths.append(0)
                out.append("{")
        elif token == '"':
            i = STRING.match(src, i).end()
            # Keep the first keyword of an elab command as an inert hex string
            # for attributing unsafe terms.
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
        if keep_lines and (lines := src.count("\n", at, i)):
            out.append("\n" * lines)
        copied = i
    if copied < n:
        out.append(src[copied:])
    return "".join(out)


TRIVIA = re.compile(r"\s+|--[^\n]*|/-")
BLOCK_MARKER = re.compile(r"/-|-/")


def skip_trivia(source, pos):
    while trivia := TRIVIA.match(source, pos):
        pos = trivia.end()
        if trivia[0] == "/-":
            depth = 1
            for marker in BLOCK_MARKER.finditer(source, pos):
                depth += 1 if marker[0] == "/-" else -1
                if depth == 0:
                    pos = marker.end()
                    break
            else:
                return len(source)
    return pos


HEADER = re.compile(r"(?:module|prelude|public|meta|import|all)\b|[A-Z][\w.]*")


def imports(source):
    """Read just the import header, skipping nested comments between tokens."""
    pos = 0
    while token := HEADER.match(source, skip_trivia(source, pos)):
        pos = token.end()
        if token[0][0].isupper():
            yield token[0]
