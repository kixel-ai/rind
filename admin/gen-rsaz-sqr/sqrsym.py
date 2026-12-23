"""Symbolic lane emulator of RsazSqr's model instructions.

Registers hold E-terms (tuples, as admin/gen-rsaz-mul/mulsym.py) or pointers
('ptr', base, offset). Memory maps (base, offset) to the E-term of the
quadword stored there; a read of an address with no entry is a leaf the
caller names through `reader`.
"""

import re
from pathlib import Path

MODEL = Path("proofs/verified-garbage/RindIsa/X86_64/RsazSqr.lean")


def block(name):
    text = MODEL.read_text()
    body = text.split(f"def {name} : List Instr := [\n", 1)[1].split("\n]\n", 1)[0]
    return [x.strip() for x in body.split(",\n")]


ZERO = ("leaf", "0", 0)


def ub(e):
    t = e[0]
    if t == "leaf":
        return e[2]
    if t == "add":
        return ub(e[1]) + ub(e[2])
    if t in ("mul", "mul32"):
        return ub(e[1]) * ub(e[2])
    if t == "shr":
        return ub(e[1]) >> 29
    if t == "mask":
        return min(ub(e[1]), 2**29 - 1)
    if t == "q":
        return 2**29 - 1
    raise Exception(e)


def fits(e):
    t = e[0]
    if t == "leaf":
        return True
    if t == "add":
        return fits(e[1]) and fits(e[2]) and ub(e[1]) + ub(e[2]) < 2**64
    if t == "mul":
        return fits(e[1]) and fits(e[2]) and ub(e[1]) * ub(e[2]) < 2**64
    if t == "mul32":
        return fits(e[1]) and fits(e[2]) and ub(e[1]) < 2**32 and ub(e[2]) < 2**32
    return fits(e[1])


def lean(e):
    t = e[0]
    if t == "leaf":
        return f"(.leaf ({e[1]}) {e[2]})"
    if t in ("add", "mul", "mul32"):
        return f"(.{t} {lean(e[1])} {lean(e[2])})"
    if t in ("shr", "mask"):
        return f"(.{t} {lean(e[1])})"
    if t == "q":
        return f"(.q {lean(e[1])} ({e[2]}))"
    raise Exception(e)


def nat(e, env):
    """Evaluate an E-term's unwrapped value with leaves from env."""
    t = e[0]
    if t == "leaf":
        return 0 if e[1] == "0" else env[e[1]]
    if t == "add":
        return nat(e[1], env) + nat(e[2], env)
    if t in ("mul", "mul32"):
        return nat(e[1], env) * nat(e[2], env)
    if t == "shr":
        return nat(e[1], env) >> 29
    if t == "mask":
        return nat(e[1], env) % 2**29
    if t == "q":
        return nat(e[1], env) * env[e[2]] % 2**29
    raise Exception(e)


MEM = r"(\(m \.\w+ (?:\(-?\d+\)|-?\d+)\)|\{ base := \.\w+, index := some \.\w+, scale := 1, disp := 0 \})"


def parse_m(t):
    t = t.strip()
    m = re.fullmatch(r"\(m \.(\w+) \(?(-?\d+)\)?\)", t)
    if m:
        return m.group(1), int(m.group(2)), None
    m = re.fullmatch(r"\{ base := \.(\w+), index := some \.(\w+), scale := 1, disp := 0 \}", t)
    assert m, t
    return m.group(1), 0, m.group(2)


def norm(ins):
    """Strip the `.vg (..)`, `vop (..)`, `.vop (..)` and `.pad 1 (..)` wrappers."""
    for pre in (".vg (", "vop (", ".vop (", ".pad 1 ("):
        if ins.startswith(pre):
            assert ins.endswith(")"), ins
            return norm(ins[len(pre) : -1])
    return ins


class St:
    def __init__(s, reader):
        s.v = {}
        s.g = {}
        s.mem = {}
        s.reader = reader
        s.trace = []
        s.flags = None

    def addr(s, base, d):
        p = s.g[base]
        assert p[0] == "ptr", (base, p)
        return (p[1], p[2] + d)

    def load(s, a):
        assert a[1] % 8 == 0, a
        if a in s.mem:
            return s.mem[a]
        return s.reader(a)

    def ea(s, mm, trace=True):
        base, d, idx = parse_m(mm)
        assert idx is None
        a = s.addr(base, d)
        if trace:
            s.trace.append(a)
        return a


def vadd(x, y):
    return [("add", p, q) for p, q in zip(x, y)]


def step(s, ins):
    i = norm(ins)
    m = re.fullmatch(r"\.vshift \.psrlq \.l256 \.(\w+) \.(\w+) 29", i)
    if m:
        s.v[m.group(1)] = [("shr", e) for e in s.v[m.group(2)]]
        return
    m = re.fullmatch(r"\.vbin \.(vpaddq|vpmuludq|vpand|vpxor) \.l256 \.(\w+) \.(\w+) \.(\w+)", i)
    if m:
        op, d, a, b = m.groups()
        if op == "vpxor":
            assert a == b
            s.v[d] = [ZERO] * 4
            return
        x, y = s.v[a], s.v[b]
        if op == "vpaddq":
            r = vadd(x, y)
        elif op == "vpmuludq":
            r = [("mul32", p, q) for p, q in zip(x, y)]
        else:
            assert b == "xmm15"
            r = [("mask", p) for p in x]
        s.v[d] = r
        return
    m = re.fullmatch(r"\.vbinLoad \.(vpmuludq|vpaddq) \.l256 \.(\w+) \.(\w+) " + MEM, i)
    if m:
        op, d, a, mm = m.groups()
        base = s.ea(mm)
        x = s.v[a]
        y = [s.load((base[0], base[1] + 8 * k)) for k in range(4)]
        s.v[d] = [("mul32", p, q) for p, q in zip(x, y)] if op == "vpmuludq" else vadd(x, y)
        return
    m = re.fullmatch(r"(?:\.vmovdquLoad \.l256|\.vmovdquLoadD32) \.(\w+) " + MEM, i)
    if m:
        d, mm = m.groups()
        base = s.ea(mm)
        s.v[d] = [s.load((base[0], base[1] + 8 * k)) for k in range(4)]
        return
    m = re.fullmatch(r"(?:\.vmovdquStore|\.vmovdqaStore) \.l256 " + MEM + r" \.(\w+)", i)
    if m:
        mm, x = m.groups()
        base = s.ea(mm)
        for k in range(4):
            s.mem[(base[0], base[1] + 8 * k)] = s.v[x][k]
        return
    m = re.fullmatch(r"\.vpermq \.(\w+) \.(\w+) 0x93", i)
    if m:
        x = s.v[m.group(2)]
        s.v[m.group(1)] = [x[3], x[0], x[1], x[2]]
        return
    m = re.fullmatch(r"\.vpblendd \.l256 \.(\w+) \.(\w+) \.(\w+) 3", i)
    if m:
        d, a, b = m.groups()
        x, y = s.v[a], s.v[b]
        s.v[d] = [y[0], x[1], x[2], x[3]]
        return
    m = re.fullmatch(r"\.vpbroadcastq \.l256 \.(\w+) \.(\w+)", i)
    if m:
        s.v[m.group(1)] = [s.v[m.group(2)][0]] * 4
        return
    m = re.fullmatch(r"\.vpbroadcastqLoad \.(\w+) " + MEM, i)
    if m:
        a = s.ea(m.group(2))
        s.v[m.group(1)] = [s.load(a)] * 4
        return
    m = re.fullmatch(r"\.vmovd \.(\w+) \.(\w+)", i)
    if m:
        x = s.g[m.group(2)]
        assert x[0] == "q", x
        s.v[m.group(1)] = [x, ZERO, ZERO, ZERO]
        return
    m = re.fullmatch(r"\.vmovq \.(\w+) \.(\w+)", i)
    if m:
        s.v[m.group(1)] = [s.g[m.group(2)], ZERO, ZERO, ZERO]
        return
    m = re.fullmatch(r"\.movqR \.(\w+) \.(\w+)", i)
    if m:
        s.g[m.group(1)] = s.v[m.group(2)][0]
        return
    m = re.fullmatch(r"\.mov \.(\w+) \(\.reg \.(\w+)\)", i)
    if m:
        s.g[m.group(1)] = s.g[m.group(2)]
        return
    m = re.fullmatch(r"\.mov \.(\w+) \(\.mem " + MEM + r"\)", i)
    if m:
        s.g[m.group(1)] = s.load(s.ea(m.group(2)))
        return
    m = re.fullmatch(r"\.mov32 \.(\w+) \(\.imm (\d+)\)", i)
    if m:
        s.g[m.group(1)] = ("count", int(m.group(2)))
        return
    m = re.fullmatch(r"\.lea \.(\w+) " + MEM, i)
    if m:
        d, mm = m.groups()
        base, disp, idx = parse_m(mm)
        if idx is None:
            p = s.g[base]
            s.g[d] = ("ptr", p[1], p[2] + disp)
        else:
            s.g[d] = ("add", s.g[base], s.g[idx])
        return
    m = re.fullmatch(r"\.imulMem \.(\w+) " + MEM, i)
    if m:
        a = s.ea(m.group(2))
        s.g[m.group(1)] = ("mul", s.g[m.group(1)], s.load(a))
        return
    m = re.fullmatch(r"\.alu \.add \.(\w+) \(\.reg \.(\w+)\)", i)
    if m:
        s.g[m.group(1)] = ("add", s.g[m.group(1)], s.g[m.group(2)])
        return
    m = re.fullmatch(r"\.alu \.add \.(\w+) \(\.mem " + MEM + r"\)", i)
    if m:
        a = s.ea(m.group(2))
        s.g[m.group(1)] = ("add", s.g[m.group(1)], s.load(a))
        return
    m = re.fullmatch(r"\.shift \.shr \.(\w+) 29", i)
    if m:
        s.g[m.group(1)] = ("shr", s.g[m.group(1)])
        return
    m = re.fullmatch(r"\.imul32 \.(\w+) \.rcx", i)
    if m:
        s.g[m.group(1)] = ("imul32", s.g[m.group(1)])
        return
    m = re.fullmatch(r"\.alu32 \.and \.(\w+) \(\.imm 0x1fffffff\)", i)
    if m:
        x = s.g[m.group(1)]
        assert x[0] == "imul32"
        s.g[m.group(1)] = ("q", x[1], "s.vg.gpr .rcx")
        return
    m = re.fullmatch(r"\.dec32 \.(\w+)", i)
    if m:
        c = s.g[m.group(1)]
        s.g[m.group(1)] = ("count", c[1] - 1)
        s.flags = c[1] - 1
        return
    if i in (".align 32", ".jmpAlign 32"):
        return
    raise Exception("unknown " + ins)
