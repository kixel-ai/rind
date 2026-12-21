import re

from mulplan import fixpoint
from mulsym import L, St, block, step

B = fixpoint()
B0 = B[0]


def tail_run():
    s = St()
    for k in range(1, 9):
        s.v[f"xmm{k}"] = [L(f"Y .xmm{k} {i}", B0[("v", f"xmm{k}", i)]) for i in range(4)]
    s.v["xmm14"] = [("leaf", "0", 0)] * 4
    s.v["xmm15"] = ["mask"] * 4
    s.v["xmm0"] = [L("g9", B0[("g", "r9")])] + [L(f"qword256 v {i}", B0[("f", 8 * i)]) for i in (1, 2, 3)]
    out = {}
    # The first instruction merges the low limbs into xmm0, as initialized above.
    for ins in block("tail")[1:104]:
        m = re.fullmatch(r"\.vg \(\.vmovdquStore \.l256 \(m \.rdi \(?(-?\d+)\)?\) \.(\w+)\)", ins)
        if m:
            d = int(m.group(1))
            x = s.rv(m.group(2))
            for i in range(4):
                out[(d + 128) // 8 + i] = x[i]
            continue
        step(s, ins)
    return s, out
