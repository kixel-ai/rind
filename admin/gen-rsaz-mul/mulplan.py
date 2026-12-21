from mulsym import BA, L, St, block, fits, step, ub


# accumulator weights at each boundary j (0..3, 4 = next round's 0)
def acc_weights(j):
    w = {}
    if j in (0, 4):
        w[("g", "r9")] = 0
        w[("f", 8)] = 1
        w[("f", 16)] = 2
        w[("f", 24)] = 3
        for k in range(1, 9):
            for l in range(4):
                w[("v", f"xmm{k}", l)] = 4 * k + l
    elif j == 1:
        w[("g", "r10")] = 0
        w[("g", "r11")] = 1
        w[("g", "r12")] = 2
        for k in range(1, 9):
            for l in range(4):
                w[("v", f"xmm{k}", l)] = 4 * k + l - 1
        w[("v", "xmm9", 0)] = 15
    elif j == 2:
        w[("g", "r11")] = 0
        w[("g", "r12")] = 1
        for k in range(1, 10):
            for l in range(4):
                w[("v", f"xmm{k}", l)] = 4 * k + l - 2
    elif j == 3:
        w[("g", "r11")] = 0
        w[("g", "r12")] = 0
        for k in range(1, 10):
            for l in range(4):
                w[("v", f"xmm{k}", l)] = 4 * k + l - 3
    return w


def leafname(key):
    if key[0] == "g":
        return f"s.vg.gpr .{key[1]}"
    if key[0] == "f":
        return f"fw {key[1]}"
    return f"Y .{key[1]} {key[2]}"


def temps(j):
    """input temps at boundary j: key -> E (memory leaves relative to this round's r13 base)"""
    t = {("v", "xmm14", l): L("0", 0) for l in range(4)}
    t.update({("v", "xmm15", l): ("mask15",) for l in range(4)})
    b = 8 * j
    t.update({("v", "xmm10", l): L(f"bw {b}", BA) for l in range(4)})
    t[("g", "rbx")] = L(f"bw {b}", BA)
    if j == 3:
        for l in range(4):
            t[("v", "xmm0", l)] = L(f"aw {8 + 8 * l}", BA)
            t[("v", "xmm12", l)] = L(f"aw {40 + 8 * l}", BA)
    return t


def mkstate(j, B):
    s = St()
    w = acc_weights(j)
    t = temps(j)
    for k in range(16):
        s.v[f"xmm{k}"] = [L(f"Y .xmm{k} {i}", 2**64 - 1) for i in range(4)]
    for key, e in t.items():
        if key[0] == "v":
            s.v[key[1]][key[2]] = e
        else:
            s.g[key[1]] = e
    for key in w:
        e = L(leafname(key), B[j].get(key, 0))
        if key[0] == "v":
            s.v[key[1]][key[2]] = e
        elif key[0] == "g":
            s.g[key[1]] = e
        else:
            s.f[key[1]] = e
    return s


def run(j, B):
    s = mkstate(j, B)
    for ins in block(f"sub{j}"):
        step(s, ins)
    return s


def outputs(j, s):
    """accumulators at boundary j+1 as E (renamed for j==3)"""
    w = acc_weights(j + 1)
    out = {}
    for key in w:
        if key[0] == "v":
            out[key] = s.v[key[1]][key[2]]
        elif key[0] == "g":
            out[key] = s.g[key[1]]
        else:
            out[key] = s.f[key[1]]
    return out


def regmax(Bj):
    out = {}
    for key in Bj:
        out[key] = max(vv for kk, vv in Bj.items() if kk[:2] == key[:2])
    return out


def fixpoint():
    B = {j: {} for j in range(5)}
    while True:
        changed = False
        for j in range(4):
            s = run(j, B)
            out = outputs(j, s)
            tgt = B[(j + 1) % 4]
            for key, e in out.items():
                assert fits(e), (j, key)
                u = ub(e)
                if u > tgt.get(key, 0):
                    tgt[key] = u
                    changed = True
            B[(j + 1) % 4] = regmax(tgt)
        if not changed:
            return B
