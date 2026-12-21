import re
from pathlib import Path

# Symbolic lane emulator of RsazMul's model instructions, producing E-terms.
BA = 2**29 + 2**27  # a and b limb bound (inclusive)
BN = 2**29 - 1  # n limb bound


def block(name):
    model = Path("proofs/verified-garbage/RindIsa/X86_64/RsazMul.lean").read_text()
    body = model.split(f"def {name} : List Instr :=\n  [", 1)[1].split("]", 1)[0]
    return body.split(",\n   ")


# E: ('leaf', name, bound) | ('add',a,b) | ('mul',a,b) | ('mul32',a,b) | ('shr',a) | ('mask',a) | ('q',a,n)
def ub(e):
    t = e[0]
    if t == "leaf":
        return e[2]
    if t in ("add",):
        return ub(e[1]) + ub(e[2])
    if t in ("mul", "mul32"):
        return ub(e[1]) * ub(e[2])
    if t == "shr":
        return ub(e[1]) >> 29
    if t == "mask":
        return min(ub(e[1]), 2**29 - 1)
    if t == "q":
        return 2**29 - 1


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


def L(name, b):
    return ("leaf", name, b)


class St:
    def __init__(s):
        s.v = {}
        s.g = {}
        s.f = {}
        s.r13 = 0

    def rv(s, r):

        return s.v[r]

    def rg(s, r):

        return s.g[r]

    def wv(s, r, x):
        s.v[r] = x

    def wg(s, r, x):
        s.g[r] = x


def memword(s, base, d):
    if base == "rsi":
        c = 128 + d
        assert 0 <= c and c + 8 <= 320, (base, d)
        return L(f"aw {c}", BA)
    if base == "rcx":
        c = 128 + d
        assert 0 <= c and c + 8 <= 320, (base, d)
        return L(f"nw {c}", BN)
    if base == "r13":
        c = s.r13 + d
        return L(f"bw {c}", BA)
    if base == "rsp":
        return s.f[d]
    raise Exception(base)


def parse_m(t):
    m = re.fullmatch(r"\(m \.(\w+) \(?(-?\d+)\)?\)", t.strip())
    assert m, t
    return m.group(1), int(m.group(2))


def step(s, ins):
    m = re.fullmatch(r"vop \(\.vshift \.psrlq \.l256 \.(\w+) \.(\w+) 29\)", ins)
    if m:
        x = s.rv(m.group(2))
        s.wv(m.group(1), [("shr", e) for e in x])
        return
    m = re.fullmatch(r"vop \(\.vbin \.(vpaddq|vpmuludq|vpand) \.l256 \.(\w+) \.(\w+) \.(\w+)\)", ins)
    if m:
        op, d, a, b = m.groups()
        x = s.rv(a)
        y = s.rv(b)
        if op == "vpaddq":
            r = [(p if q == ("leaf", "0", 0) else ("add", p, q)) for p, q in zip(x, y)]
        elif op == "vpmuludq":
            r = [("mul32", p, q) for p, q in zip(x, y)]
        else:
            assert b == "xmm15"
            r = [("mask", p) for p in x]
        s.wv(d, r)
        return
    m = re.fullmatch(r"\.vg \(\.vbinLoad \.(vpmuludq|vpaddq) \.l256 \.(\w+) \.(\w+) (\(m .*\))\)", ins)
    if m:
        op, d, a, mm = m.groups()
        base, dd = parse_m(mm)
        x = s.rv(a)
        y = [memword(s, base, dd + 8 * i) for i in range(4)]
        s.wv(d, [("mul32" if op == "vpmuludq" else "add", p, q) for p, q in zip(x, y)])
        return
    m = re.fullmatch(r"\.vg \(\.vmovdquLoad \.l256 \.(\w+) (\(m .*\))\)", ins)
    if m:
        d, mm = m.groups()
        base, dd = parse_m(mm)
        s.wv(d, [memword(s, base, dd + 8 * i) for i in range(4)])
        return
    m = re.fullmatch(r"\.vg \(\.vmovdquStore \.l256 (\(m .*\)) \.(\w+)\)", ins)
    if m:
        mm, x = m.groups()
        base, dd = parse_m(mm)
        assert base == "rsp"
        v = s.rv(x)
        for i in range(4):
            s.f[dd + 8 * i] = v[i]
        return
    m = re.fullmatch(r"vop \(\.vpermq \.(\w+) \.(\w+) 0x93\)", ins)
    if m:
        x = s.rv(m.group(2))
        s.wv(m.group(1), [x[3], x[0], x[1], x[2]])
        return
    m = re.fullmatch(r"vop \(\.vpblendd \.l256 \.(\w+) \.(\w+) \.(\w+) (0x\w+)\)", ins)
    if m:
        d, a, b, imm = m.groups()
        imm = int(imm, 16)
        x = s.rv(a)
        y = s.rv(b)
        r = []
        for i in range(4):
            bits = (imm >> (2 * i)) & 3
            assert bits in (0, 3)
            r.append(y[i] if bits == 3 else x[i])
        s.wv(d, r)
        return
    m = re.fullmatch(r"vop \(\.vpbroadcastq \.l256 \.(\w+) \.(\w+)\)", ins)
    if m:
        x = s.rv(m.group(2))
        s.wv(m.group(1), [x[0]] * 4)
        return
    m = re.fullmatch(r"\.vg \(\.vpbroadcastqLoad \.(\w+) (\(m .*\))\)", ins)
    if m:
        base, dd = parse_m(m.group(2))
        s.wv(m.group(1), [memword(s, base, dd)] * 4)
        return
    m = re.fullmatch(r"\.vmovd \.(\w+) \.(\w+)", ins)
    if m:
        s.wv(m.group(1), [s.rg(m.group(2)), None, None, None])
        return
    m = re.fullmatch(r"vop \(\.vmovq \.(\w+) \.(\w+)\)", ins)
    if m:
        s.wv(m.group(1), [s.rg(m.group(2)), "zero", "zero", "zero"])
        return
    m = re.fullmatch(r"\.vmovqR \.(\w+) \.(\w+)", ins)
    if m:
        s.wg(m.group(1), s.rv(m.group(2))[0])
        return
    m = re.fullmatch(r"\.vg \(\.mov \.(\w+) \(\.reg \.(\w+)\)\)", ins)
    if m:
        s.wg(m.group(1), s.rg(m.group(2)))
        return
    m = re.fullmatch(r"\.imulMem \.(\w+) (\(m .*\))", ins)
    if m:
        base, dd = parse_m(m.group(2))
        x = s.rg(m.group(1))
        s.wg(m.group(1), ("mul", x, memword(s, base, dd)))
        return
    m = re.fullmatch(r"\.vg \(\.alu \.add \.(\w+) \(\.reg \.(\w+)\)\)", ins)
    if m:
        x = s.rg(m.group(1))
        y = s.rg(m.group(2))
        s.wg(m.group(1), ("add", x, y))
        return
    m = re.fullmatch(r"\.vg \(\.alu \.add \.(\w+) \(\.mem (\(m .*\))\)\)", ins)
    if m:
        base, dd = parse_m(m.group(2))
        x = s.rg(m.group(1))
        s.wg(m.group(1), ("add", x, memword(s, base, dd)))
        return
    m = re.fullmatch(r"\.vg \(\.alu \.add \.r13 \(\.imm \(?32\)?\)\)", ins)
    if m:
        s.r13 += 32
        return
    m = re.fullmatch(r"\.vg \(\.shift \.shr \.(\w+) 29\)", ins)
    if m:
        x = s.rg(m.group(1))
        s.wg(m.group(1), ("shr", x))
        return
    m = re.fullmatch(r"\.imul32 \.(\w+) \.r8", ins)
    if m:
        x = s.rg(m.group(1))
        s.wg(m.group(1), ("imul32", x))
        return
    m = re.fullmatch(r"\.vg \(\.alu32 \.and \.(\w+) \(\.imm 0x1fffffff\)\)", ins)
    if m:
        x = s.rg(m.group(1))
        assert x[0] == "imul32"
        s.wg(m.group(1), ("q", x[1], "s.vg.gpr .r8"))
        return
    m = re.fullmatch(r"\.dec32 \.r14", ins)
    if m:
        return
    raise Exception("unknown " + ins)
