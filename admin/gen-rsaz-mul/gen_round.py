import re

from mulplan import acc_weights, fixpoint, leafname, run, temps
from mulsym import BA, BN, block, lean

B = fixpoint()


def addr(base, c):
    return base if c == 0 else f"{base} + {c}#64"


def trace(j):
    """addresses of memory operands, in order"""
    tr = []
    r13 = 0
    for ins in block(f"sub{j}"):
        mm = re.search(r"\(m \.(\w+) \(?(-?\d+)\)?\)", ins)
        if ".alu .add .r13" in ins:
            r13 += 32
            continue
        if not mm:
            continue
        base, d = mm.group(1), int(mm.group(2))
        if base == "rsi":
            tr.append(addr("A", 128 + d))
        elif base == "rcx":
            tr.append(addr("N", 128 + d))
        elif base == "r13":
            tr.append(addr("Bk", r13 + d))
        elif base == "rsp":
            tr.append(addr("F", d))
    return tr


def out_facts(j, s):
    """list of Lean propositions about s' after substep j"""
    facts = []
    w = acc_weights(j + 1) if j < 3 else None
    if j == 3:
        w = acc_weights(4)
        for key in w:
            if key[0] == "f":
                continue
            e = s.v[key[1]][key[2]] if key[0] == "v" else s.g[key[1]]
            if key[0] == "v":
                facts.append(f"qword256 (s'.vg.ymm .{key[1]}) {key[2]} = E.bv {lean(e)}")
            else:
                facts.append(f"s'.vg.gpr .{key[1]} = E.bv {lean(e)}")
        st = " ∧ ".join(f"qword256 v {d // 8} = E.bv {lean(s.f[d])}" for d in (8, 16, 24))
        facts.append(
            f"(∃ v : BitVec 256, s'.vg.mem = s.vg.mem.writeW F v ∧ {st} ∧\n        s'.vg.gpr .r9 = qword256 (s'.vg.ymm .xmm12) 0 + qword256 v 0)"
        )
        facts.append(f"qword256 (s'.vg.ymm .xmm12) 0 = E.bv {lean(s.v['xmm12'][0])}")
        for i in (1, 2, 3):
            facts.append(f"qword256 (s'.vg.ymm .xmm12) {i} = 0")
        for i in range(4):
            facts.append(f"qword256 (s'.vg.ymm .xmm10) {i} = bw 32")
        facts.append("s'.vg.gpr .rbx = bw 32")
        facts.append("s'.vg.gpr .r13 = Bk + 32#64")
        facts.append("s'.vg.gpr .r14 = BitVec.ofNat 64 (c - 1)")
        facts.append("s'.vg.zf = some (decide (c = 1))")
    if j < 3:
        for key in w:
            e = s.v[key[1]][key[2]] if key[0] == "v" else s.g[key[1]]
            if key[0] == "v":
                facts.append(f"qword256 (s'.vg.ymm .{key[1]}) {key[2]} = E.bv {lean(e)}")
            else:
                facts.append(f"s'.vg.gpr .{key[1]} = E.bv {lean(e)}")
        t = temps(j + 1)
        for key, e in t.items():
            if key[1] in ("xmm14", "xmm15"):
                continue
            if key[0] == "v":
                facts.append(f"qword256 (s'.vg.ymm .{key[1]}) {key[2]} = {e[1]}")
            else:
                facts.append(f"s'.vg.gpr .{key[1]} = {e[1]}")
    return facts


def stmt(j):
    s = run(j, B)
    t = temps(j)
    hyps = []
    hyps.append(" ".join(f"(h14_{i} : Y .xmm14 {i} = 0)" for i in range(4)))
    hyps.append(" ".join(f"(h15_{i} : Y .xmm15 {i} = 0x1fffffff)" for i in range(4)))
    tv = [(k, e) for k, e in t.items() if k[0] == "v" and k[1] not in ("xmm14", "xmm15")]
    regs = sorted(set(k[1] for k, e in tv))
    for r in regs:
        es = [t[("v", r, i)] for i in range(4)]
        for i in range(4):
            hyps.append(f"(h{r[3:]}_{i} : Y .{r} {i} = {es[i][1]})")
    for k, e in t.items():
        if k[0] == "g":
            hyps.append(f"(h{k[1]} : s.vg.gpr .{k[1]} = {e[1]})")
    if j == 3:
        hyps.append(
            "(hNw : ∀ (v : BitVec 256) c, c % 8 = 0 → c + 8 ≤ 320 → (s.vg.mem.writeW F v).readW (N + BitVec.ofNat 64 c) 64 = nw c)"
        )
    if j == 3:
        hyps.append("(c : Nat) (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc9 : c ≤ 9)")
    return s, hyps


HDR = """import RindIsa.X86_64.RsazMul
import Rind.X86_64.RsazProd
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

set_option hygiene false in
/-- The side conditions of a substep's run: regions, by the hypotheses naming them, and offsets' bounds. -/
macro "mul_disch" : tactic =>
  `(tactic| ((try simp only [wr_setReg, rd_setReg, wr_setMem, rd_setMem, wr_arithFlags, rd_arithFlags, wr_setFlags,
    rd_setFlags, rd_setV, wr_setV, rd_storeW, wr_storeW]) <;>
    first
    | assumption
    | exact Nat.le_of_ble_eq_true rfl
    | exact rA _ (Nat.le_of_ble_eq_true rfl)
    | exact rA8 _ (Nat.le_of_ble_eq_true rfl)
    | exact rN _ (Nat.le_of_ble_eq_true rfl)
    | exact rN8 _ (Nat.le_of_ble_eq_true rfl)
    | exact rB8 _ (Nat.le_of_ble_eq_true rfl)
    | exact rF8 _ (Nat.le_of_ble_eq_true rfl)
    | exact rfl))

theorem psrlq29 (x : BitVec 128) : XShiftOp.eval .psrlq x 29 = (qword x 1 >>> 29) ++ (qword x 0 >>> 29) := rfl

"""

COMMON_HYPS = """(s : S) (A N Bk F : Addr) (Y : XReg → Nat → BitVec 64) (aw nw bw fw : Nat → BitVec 64)
    (hrsi : s.vg.gpr .rsi = A + 128#64) (hrcx : s.vg.gpr .rcx = N + 128#64) (hr13 : s.vg.gpr .r13 = Bk)
    (hrsp : s.vg.gpr .rsp = F)
    (hy : ∀ r, s.vg.xmm r = Y r 1 ++ Y r 0) (hh : ∀ r, s.vg.ymmHi r = Y r 3 ++ Y r 2)
    (hA : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s.vg.mem.readW (A + BitVec.ofNat 64 c) 64 = aw c) (hA0 : s.vg.mem.readW A 64 = aw 0)
    (hN : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c) (hN0 : s.vg.mem.readW N 64 = nw 0)
    (hB : ∀ c, c % 8 = 0 → c + 8 ≤ 40 → s.vg.mem.readW (Bk + BitVec.ofNat 64 c) 64 = bw c) (hB0 : s.vg.mem.readW Bk 64 = bw 0)
    (hF : ∀ c, c + 8 ≤ 32 → s.vg.mem.readW (F + BitVec.ofNat 64 c) 64 = fw c) (hF0 : s.vg.mem.readW F 64 = fw 0)
    (rA : ∀ c, c + 32 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (A + BitVec.ofNat 64 c) 32)
    (rA8 : ∀ c, c + 8 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (A + BitVec.ofNat 64 c) 8)
    (rA0 : InRegions (s.vg.rd ++ s.vg.wr) A 8)
    (rN : ∀ c, c + 32 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (N + BitVec.ofNat 64 c) 32)
    (rN8 : ∀ c, c + 8 ≤ 320 → InRegions (s.vg.rd ++ s.vg.wr) (N + BitVec.ofNat 64 c) 8)
    (rN0 : InRegions (s.vg.rd ++ s.vg.wr) N 8)
    (rB8 : ∀ c, c + 8 ≤ 40 → InRegions (s.vg.rd ++ s.vg.wr) (Bk + BitVec.ofNat 64 c) 8)
    (rB0 : InRegions (s.vg.rd ++ s.vg.wr) Bk 8)
    (rF8 : ∀ c, c + 8 ≤ 32 → InRegions (s.vg.rd ++ s.vg.wr) (F + BitVec.ofNat 64 c) 8)
    (rF0 : InRegions (s.vg.rd ++ s.vg.wr) F 8) (wF : InRegions s.vg.wr F 32)"""

SIMP = """execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32, execAlu32,
      VG.X86_64.State.setReg32, Rind.X86_64.RsazMul.m, Rind.X86_64.RsazMul.vop,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, off_off,
      BitVec.reduceOfNat, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, load64_of, load256_of, store256W_of, reduceCtorEq, ↓reduceIte,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, List.map_nil, List.append_nil,
      gpr_setV, mem_setV, xmm_setV, ymmHi_setV_256, ymmHi_setV_128, xmm_setReg, ymmHi_setReg, xmm_setFlags',
      ymmHi_setFlags, xmm_arithFlags, ymmHi_arithFlags, gpr_storeW, mem_storeW, xmm_storeW, ymmHi_storeW,
      VOp.exec, XBinOp.eval, VBinOp.sse, psrlq29, VG.X86_64.State.lane, VG.X86_64.State.ymm, qword, dword,
      ext_lo, ext_hi, ext_lo32, ext_hi32, dword_app0, dword_app2, q256_0, q256_1, q256_2, q256_3, permQwords_93,
      ext4_lo, ext4_hi, readW_lane0, readW_lane1, readW128_words, hA, hA0, hB, hB0, hF, hF0, hN, hN0,
      BitVec.ofInt_mul, BitVec.ofInt_toInt, and_app128, lo32_fold, blend3, blend3_hi, blendFC, blendFC_hi,
      qOf_fold, bcast_qOf, readW_writeW256_0, Nat.reduceLeDiff, and_self, and_true, true_and"""

PROJ = """VG.X86_64.State.ymm, q256_0, q256_1, q256_2, q256_3, xmm_setV, ymmHi_setV_256, ymmHi_setV_128, xmm_setReg,
      ymmHi_setReg, xmm_setFlags', ymmHi_setFlags, xmm_arithFlags, ymmHi_arithFlags, gpr_setV, gpr_setReg,
      gpr_setFlags, gpr_arithFlags, mem_setV, mem_setReg, mem_setFlags, mem_arithFlags, rd_setV, rd_setReg,
      rd_setFlags, rd_arithFlags, wr_setV, wr_setReg, wr_setFlags, wr_arithFlags, gpr_storeW, mem_storeW, xmm_storeW,
      ymmHi_storeW, rd_storeW, wr_storeW, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd, q256_z0, q256_z1,
      q256_z2, q256_z3, zf_setReg, zf_setV, zf_storeW, zf_setFlags, zf_arithFlags"""


def gen_bv(j):
    s, hyps = stmt(j)
    tr = trace(j)
    facts = out_facts(j, s)
    written = ["rax", "rbx", "rdx", "r9", "r10", "r11", "r12"] + (["r13", "r14"] if j == 3 else [])
    frame = f"(∀ r, r ∉ [{', '.join('.' + r for r in written)}] → s'.vg.gpr r = s.vg.gpr r)"
    keep = [
        "s'.vg.xmm .xmm14 = s.vg.xmm .xmm14",
        "s'.vg.ymmHi .xmm14 = s.vg.ymmHi .xmm14",
        "s'.vg.xmm .xmm15 = s.vg.xmm .xmm15",
        "s'.vg.ymmHi .xmm15 = s.vg.ymmHi .xmm15",
        "s'.vg.rd = s.vg.rd",
        "s'.vg.wr = s.vg.wr",
        "s'.lo = s.lo",
    ]
    if j < 3:
        keep.append("s'.vg.mem = s.vg.mem")
    allf = facts + [frame] + keep
    # Only the fourth limb stores a vector and decrements the loop counter.
    last = "" if j < 3 else """
      | (refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [q256_0, q256_1, q256_2, q256_3] <;> rfl)
      | exact dec_count c hc1 hc9
      | rw [dec_zf c hc1 hc9]"""
    out = f"""/-- Substep {j}'s trace. -/
def tr{j} (A N Bk {"F" if any("F" in a for a in tr) else "_F"} : Addr) : List Leak :=
  [{", ".join(f".addr ({a})" for a in tr)}]

-- The four substeps share the same operand and memory hypotheses.
set_option linter.unusedVariables false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem sub{j}_bv {COMMON_HYPS}
    {" ".join(hyps)} :
    ∃ s', execBlock I Rind.X86_64.RsazMul.sub{j} s = some (s', tr{j} A N Bk F) ∧
      {(" ∧\n      ").join(allf)} := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (config := {{ maxSteps := 40000000 }}) (disch := mul_disch) only [Rind.X86_64.RsazMul.sub{j}, hrsi, hrcx,
      hr13, hrsp, hy, hh, {", ".join(x.split()[0].strip("(") for x in " ".join(hyps).split(") (") if not x.startswith(("c :", "(c :", "hc")))}, {SIMP}]
    rfl
  · simp only [tr{j}, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · simp only [{PROJ}, hy, hh, h14_0, h14_1, h14_2, h14_3, h15_0, h15_1, h15_2, h15_3]
    refine ⟨{", ".join(["?_"] * len(allf))}⟩
    all_goals first
      | trivial{last}
      | (intro r hr
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [hr])
"""
    return out


def key_in(key):
    if key[0] == "v":
        return f"(Y .{key[1]} {key[2]}).toNat"
    if key[0] == "g":
        return f"(g .{key[1]}).toNat"
    return f"(f {key[1]}).toNat"


def vdef(j):
    w = acc_weights(j)
    terms = []
    for key, wt in sorted(w.items(), key=lambda kv: (kv[1], str(kv[0]))):
        terms.append(key_in(key) + (f" * 2 ^ {29 * wt}" if wt else ""))
    sig = "(Y : XReg → Nat → BitVec 64) (g : Reg → BitVec 64)" + (" (f : Nat → BitVec 64)" if j == 0 else "")
    body = " +\n    ".join(terms)
    return f"/-- The accumulator's value before substep {j}: each lane, register, and stack word at its limb's weight. -/\ndef V{j} {sig} : Nat :=\n  {body}\n"


def bname(key):
    if key[0] == "v":
        return f"bx{key[1][3:]}_{key[2]}"
    if key[0] == "g":
        return f"bg_{key[1]}"
    return f"bf_{key[1]}"


def key_leaf(key):
    return leafname(key)


def find_nodes(e, pred, acc):
    if not isinstance(e, tuple):
        return acc
    if pred(e) and e not in acc:
        acc.append(e)
    for x in e[1:]:
        if isinstance(x, tuple):
            find_nodes(x, pred, acc)
    return acc


def gen_ok(j):
    s, hyps = stmt(j)
    w_in = acc_weights(j)
    nb = (j + 1) % 4
    w_out = acc_weights(j + 1) if j < 3 else acc_weights(4)
    # input bound hyps
    bh = []
    for key in w_in:
        bh.append(
            f"({bname(key)} : {key_in(key).replace('(g .', '(s.vg.gpr .').replace('(f ', '(fw ')} ≤ {B[j][key]})"
        )
    # outputs
    outs = []  # (lean lane accessor, E, bound)
    for key in w_out:
        if key[0] == "v":
            acc = f"qword256 (s'.vg.ymm .{key[1]}) {key[2]}"
            e = s.v[key[1]][key[2]]
        elif key[0] == "g":
            acc = f"s'.vg.gpr .{key[1]}"
            e = s.g[key[1]]
        else:
            acc = f"qword256 v {key[1] // 8}"
            e = s.f[key[1]]
        outs.append((key, acc, e, B[nb][key]))
    allE = [e for _, _, e, _ in outs]
    # scalar montgomery nodes: shr of add(X, mul(q(X,k), leaf nw0))
    monts = []
    for e in allE:
        find_nodes(
            e,
            lambda n: (
                n[0] == "shr"
                and n[1][0] == "add"
                and n[1][2][0] == "mul"
                and n[1][2][1][0] == "q"
                and n[1][2][1][1] == n[1][1]
            ),
            monts,
        )
    carries = []
    for e in allE:
        find_nodes(e, lambda n: n[0] == "shr" and n[1][0] == "leaf", carries)
    assert len(monts) == 1, (j, len(monts))
    X = monts[0][1][1]
    qE = ("q", X, "s.vg.gpr .r8")
    # all q nodes in outputs should be this one
    qs = []
    for e in allE:
        find_nodes(e, lambda n: n[0] == "q", qs)
    assert qs == [qE], (j, len(qs))
    # identity
    if j < 3:
        vout = f"V{j + 1} (lanes s'.vg) s'.vg.gpr"
    else:
        vout = "V0 (lanes s'.vg) s'.vg.gpr (fun c => qword256 v (c / 8))"
    vin = f"V{j} Y s.vg.gpr" + (" fw" if j == 0 else "")
    ident = f"∃ q, q < 2 ^ 29 ∧ {vout} * 2 ^ 29 = {vin} + limbs aw 36 * (bw {8 * j}).toNat + limbs nw 36 * q"
    bout = [f"({acc}).toNat ≤ {b}" for key, acc, e, b in outs if key[0] != "f"]
    temps_out = []
    if j < 3:
        t = temps(j + 1)
        for key, e in t.items():
            if key[1] in ("xmm14", "xmm15"):
                continue
            if key[0] == "v":
                temps_out.append(f"qword256 (s'.vg.ymm .{key[1]}) {key[2]} = {e[1]}")
            else:
                temps_out.append(f"s'.vg.gpr .{key[1]} = {e[1]}")
    else:
        temps_out = [f"qword256 (s'.vg.ymm .xmm12) 0 = E.bv {lean(s.v['xmm12'][0])}"] + [
            f"qword256 (s'.vg.ymm .xmm12) {i} = 0" for i in (1, 2, 3)
        ]
        temps_out += [f"qword256 (s'.vg.ymm .xmm10) {i} = bw 32" for i in range(4)] + [
            "s'.vg.gpr .rbx = bw 32",
            "s'.vg.gpr .r13 = Bk + 32#64",
            "s'.vg.gpr .r14 = BitVec.ofNat 64 (c - 1)",
            "s'.vg.zf = some (decide (c = 1))",
        ]
    written = ["rax", "rbx", "rdx", "r9", "r10", "r11", "r12"] + (["r13", "r14"] if j == 3 else [])
    frame = f"(∀ r, r ∉ [{', '.join('.' + r for r in written)}] → s'.vg.gpr r = s.vg.gpr r)"
    keep = [
        "s'.vg.xmm .xmm14 = s.vg.xmm .xmm14",
        "s'.vg.ymmHi .xmm14 = s.vg.ymmHi .xmm14",
        "s'.vg.xmm .xmm15 = s.vg.xmm .xmm15",
        "s'.vg.ymmHi .xmm15 = s.vg.ymmHi .xmm15",
        "s'.vg.rd = s.vg.rd",
        "s'.vg.wr = s.vg.wr",
        "s'.lo = s.lo",
    ]
    if j < 3:
        keep.append("s'.vg.mem = s.vg.mem")
    if j < 3:
        concl = bout + [f"({ident})"] + temps_out + [frame] + keep
    else:
        vb = " ∧ ".join(f"(qword256 v {d // 8}).toNat ≤ {B[0][('f', d)]}" for d in (8, 16, 24))
        concl = (
            bout
            + [
                f"(∃ v : BitVec 256, s'.vg.mem = s.vg.mem.writeW F v ∧ {vb} ∧\n        s'.vg.gpr .r9 = qword256 (s'.vg.ymm .xmm12) 0 + qword256 v 0 ∧\n        {ident})"
            ]
            + temps_out
            + [frame]
            + keep
        )
    # names for obtaining bv facts: bv lemma conj order = facts(out_facts) + frame + keep
    bvfacts = out_facts(j, s)
    nf = len(bvfacts)
    onames = [f"o{i}" for i in range(nf)]
    # bv lemma args
    hypnames = [x.split()[0].strip("(") for x in " ".join(hyps).split(") (")]
    args = " ".join(n for n in hypnames)
    common = [
        "hrsi",
        "hrcx",
        "hr13",
        "hrsp",
        "hy",
        "hh",
        "hA",
        "hA0",
        "hN",
        "hN0",
        "hB",
        "hB0",
        "hF",
        "hF0",
        "rA",
        "rA8",
        "rA0",
        "rN",
        "rN8",
        "rN0",
        "rB8",
        "rB0",
        "rF8",
        "rF0",
        "wF",
    ]
    pat = ", ".join(onames)
    if j == 3:
        # facts: accs (xmm,r9), mem exists, xmm12x4, xmm10x4, rbx, r13, r14, zf
        nacc = len([k for k in w_out if k[0] != "f"])
        accn = onames[:nacc]
        rest = onames[nacc + 1 :]
        pat = ", ".join(accn) + ", ⟨v, hv, ov1, ov2, ov3, or9⟩, " + ", ".join(rest)
    out = []
    out.append(f"""-- The four substeps share the same operand and memory hypotheses.
set_option linter.unusedVariables false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
set_option exponentiation.threshold 2000 in
theorem sub{j}_ok {COMMON_HYPS}
    {" ".join(hyps)}
    (bA : ∀ c, c % 8 = 0 → (aw c).toNat ≤ {BA}) (bN : ∀ c, c % 8 = 0 → (nw c).toNat ≤ {BN}) (bB : ∀ c, c % 8 = 0 → (bw c).toNat ≤ {BA})
    {" ".join(bh)}
    (za288 : aw 288 = 0) (za296 : aw 296 = 0) (za304 : aw 304 = 0) (za312 : aw 312 = 0)
    (zn288 : nw 288 = 0) (zn296 : nw 296 = 0) (zn304 : nw 304 = 0) (zn312 : nw 312 = 0)
    (hk : ((s.vg.gpr .r8).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0) :
    ∃ s', execBlock I Rind.X86_64.RsazMul.sub{j} s = some (s', tr{j} A N Bk F) ∧
      {(" ∧" + chr(10) + "      ").join(concl)} := by
  obtain ⟨s', hx, {pat}, hfr, k14x, k14h, k15x, k15h, hrd, hwr, hlo{", hmem" if j < 3 else ""}⟩ :=
    sub{j}_bv s A N Bk F Y aw nw bw fw {" ".join(common)} {args}
  refine ⟨s', hx, ?_⟩""")
    # bounds
    nb_out = [(k, a, e, b) for k, a, e, b in outs if k[0] != "f"]
    for i, (key, acc, e, b) in enumerate(nb_out):
        out.append(f"  refine ⟨by rw [o{i}]; exact E.bv_le _ _ (by e_ok) (by e_fits) (by e_ub), ?_⟩")
    # identity
    mont_s = f"E.mont {lean(X)} (s.vg.gpr .r8) (nw 0) {BN} hk"
    car = []
    for k, c in enumerate(carries):
        x = c[1]
        # input weight of leaf x
        nm = x[1]
        wt = None
        for key, wv in w_in.items():
            if leafname(key) == nm:
                wt = wv
        assert wt is not None, (j, nm)
        car.append((f"hc{k}", f"E.carry {lean(x)}", wt))
    lc = "hD" + "".join(f" + 2 ^ {29 * wt} * {n}" for n, _, wt in car)
    if j == 3:
        out.append(
            "  refine ⟨⟨v, hv, by rw [ov1]; exact E.bv_le _ _ (by e_ok) (by e_fits) (by e_ub),\n    by rw [ov2]; exact E.bv_le _ _ (by e_ok) (by e_fits) (by e_ub),\n    by rw [ov3]; exact E.bv_le _ _ (by e_ok) (by e_fits) (by e_ub), or9, ?_⟩, ?_⟩"
        )
    nacc = len(nb_out)
    out.append(f"""  refine {"⟨" if j < 3 else ""}⟨E.nat {lean(qE)}, by simp only [E.nat]; exact Nat.mod_lt _ (by norm_num), ?_⟩{", ?_⟩" if j < 3 else ""}
  have hD := {mont_s}""")
    for n, expr, _ in car:
        out.append(f"  have {n} := {expr}")
    accs = [a for k, a, e, b in nb_out] + ([f"qword256 v {i}" for i in (1, 2, 3)] if j == 3 else [])
    onm = onames[:nacc] + (["ov1", "ov2", "ov3"] if j == 3 else [])
    for i, (a, o) in enumerate(zip(accs, onm)):
        out.append(f"  have n{i} := E.toNat_of {o} (by e_ok) (by e_fits)")
    nl = ", ".join(f"n{i}" for i in range(len(accs)))
    out.append(f"""  simp only [V{j + 1 if j < 3 else 0}, V{j}, lanes, Nat.reduceDiv]
  simp only [{nl}]
  simp only [E.nat] at hD {" ".join(n for n, _, _ in car)} ⊢
  simp only [limbs, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, pow_zero, Nat.mul_one] at hD {" ".join(n for n, _, _ in car)} ⊢
  zero_limbs
  linear_combination {lc}""")
    # temps
    if j < 3:
        nt = len(temps_out)
        tn = onames[nacc : nacc + nt]
    else:
        tn = onames[nacc + 1 :]
    out.append(
        f"  exact ⟨{', '.join(tn)}, hfr, k14x, k14h, k15x, k15h, hrd, hwr, hlo{', hmem' if j < 3 else ''}⟩"
    )
    return "\n".join(out) + "\n"


EHDR = """set_option hygiene false in
/-- A lane's leaves within their bounds, from the hypotheses naming them. -/
macro "e_ok" : tactic =>
  `(tactic| ((simp only [E.ok]) <;> (repeat' apply And.intro) <;>
             first | assumption | exact bA _ (by decide) | exact bN _ (by decide) | exact bB _ (by decide) | decide))

/-- `E.fits` of a term, by evaluation. -/
macro "e_fits" : tactic => `(tactic| ((simp only [E.fits, E.ub]) <;> simp only [Nat.reduceAdd, Nat.reduceMul,
  Nat.reduceDiv, Nat.reduceLT, ite_true, ite_false, decide_true, decide_false, Bool.and_self, Bool.and_true,
  Bool.true_and]))

/-- A bound on `E.ub` of a term, by evaluation. -/
macro "e_ub" : tactic => `(tactic| (simp only [E.ub]; (try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv,
  Nat.reduceLT, ite_true, ite_false]); (try decide)))

set_option hygiene false in
/-- The arrays' four limbs past the 36, zero, out of a value identity: by `subst`, which, unlike rewriting, keeps
the kernel's check of the proof shallow. -/
macro "zero_limbs" : tactic => `(tactic| (
  generalize ha288 : (aw 288).toNat = a288 at *; generalize ha296 : (aw 296).toNat = a296 at *
  generalize ha304 : (aw 304).toNat = a304 at *; generalize ha312 : (aw 312).toNat = a312 at *
  generalize hn288 : (nw 288).toNat = n288 at *; generalize hn296 : (nw 296).toNat = n296 at *
  generalize hn304 : (nw 304).toNat = n304 at *; generalize hn312 : (nw 312).toNat = n312 at *
  rw [za288] at ha288; rw [za296] at ha296; rw [za304] at ha304; rw [za312] at ha312
  rw [zn288] at hn288; rw [zn296] at hn296; rw [zn304] at hn304; rw [zn312] at hn312
  simp only [E.toNat_zero64] at ha288 ha296 ha304 ha312 hn288 hn296 hn304 hn312
  subst ha288 ha296 ha304 ha312 hn288 hn296 hn304 hn312))

set_option hygiene false in
macro "e_disch" : tactic => `(tactic| first | e_fits | e_ok)

"""
