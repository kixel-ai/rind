from pathlib import Path

from gen_round import PROJ, SIMP, bname
from mulsym import lean
from tailsym import B0, tail_run

OB = 2**29 + 63


def tail_terms():
    s, out = tail_run()

    # rename leaves: g9 -> s.vg.gpr .r9, qword256 v i -> fw (8i)
    def ren(e):
        if e[0] == "leaf":
            n = e[1]
            if n == "g9":
                n = "s.vg.gpr .r9"
            elif n.startswith("qword256 v "):
                n = f"fw {8 * int(n.split()[-1])}"
            return ("leaf", n, e[2])
        return (e[0],) + tuple(ren(x) if isinstance(x, tuple) else x for x in e[1:])

    return {k: ren(e) for k, e in out.items()}


def lin(e, c, acc):
    """add c*e to acc, expanding add nodes"""
    if e[0] == "add":
        lin(e[1], c, acc)
        lin(e[2], c, acc)
        return
    acc[e] = acc.get(e, 0) + c


def carries(out):
    # T = sum_k 2^(29k) out_k - V_in ; eliminate mask atoms with carry facts
    acc = {}
    for k in range(36):
        lin(out[k], 2 ** (29 * k), acc)
    facts = {}
    while True:
        ms = [a for a, c in acc.items() if c != 0 and a[0] == "mask"]
        if not ms:
            break
        a = ms[0]
        c = acc[a]
        z = a[1]
        # mask z = z - 2^29 shr z
        facts[z] = facts.get(z, 0) + c
        acc[a] = 0
        lin(z, c, acc)
        acc[("shr", z)] = acc.get(("shr", z), 0) - c * 2**29
    rest = {a: c for a, c in acc.items() if c != 0}
    dropped = [a for a, c in rest.items() if a[0] == "shr"]
    for a in dropped:
        assert rest[a] == -(2**1044), rest[a]
    leaves = {a[1]: c for a, c in rest.items() if a[0] == "leaf"}
    return facts, dropped, leaves


def out_acc(k):
    return f"qword256 w{k // 4} {k % 4}"


HYPS = """(s : S) (R F : Addr) (Y : XReg → Nat → BitVec 64) (fw : Nat → BitVec 64)
    (hrdi : s.vg.gpr .rdi = R + 128#64) (hrsp : s.vg.gpr .rsp = F)
    (hy : ∀ r, s.vg.xmm r = Y r 1 ++ Y r 0) (hh : ∀ r, s.vg.ymmHi r = Y r 3 ++ Y r 2)
    (hF : ∀ c, c + 8 ≤ 32 → s.vg.mem.readW (F + BitVec.ofNat 64 c) 64 = fw c) (hF0 : s.vg.mem.readW F 64 = fw 0)
    (rF : InRegions (s.vg.rd ++ s.vg.wr) F 32)
    (wR : ∀ c, c + 32 ≤ 288 → InRegions s.vg.wr (R + BitVec.ofNat 64 c) 32) (wR0 : InRegions s.vg.wr R 32)
    (h14_0 : Y .xmm14 0 = 0) (h14_1 : Y .xmm14 1 = 0) (h14_2 : Y .xmm14 2 = 0) (h14_3 : Y .xmm14 3 = 0)
    (h15_0 : Y .xmm15 0 = 0x1fffffff) (h15_1 : Y .xmm15 1 = 0x1fffffff) (h15_2 : Y .xmm15 2 = 0x1fffffff)
    (h15_3 : Y .xmm15 3 = 0x1fffffff)
    (h12_1 : Y .xmm12 1 = 0) (h12_2 : Y .xmm12 2 = 0) (h12_3 : Y .xmm12 3 = 0)
    (h0 : Y .xmm12 0 + fw 0 = s.vg.gpr .r9)"""

ARGS = "s R F Y fw hrdi hrsp hy hh hF hF0 rF wR wR0 h14_0 h14_1 h14_2 h14_3 h15_0 h15_1 h15_2 h15_3 h12_1 h12_2 h12_3 h0"

CHAIN = "((((((((s.vg.mem.writeW R w0).writeW (R + 32#64) w1).writeW (R + 64#64) w2).writeW (R + 96#64) w3).writeW\n        (R + 128#64) w4).writeW (R + 160#64) w5).writeW (R + 192#64) w6).writeW (R + 224#64) w7).writeW (R + 256#64) w8"

KEEP = ["s'.vg.gpr = s.vg.gpr", "s'.vg.rd = s.vg.rd", "s'.vg.wr = s.vg.wr", "s'.lo = s.lo"]


def gen():
    out = tail_terms()
    tr = ["F", "R"] + [f"R + {32 * i}#64" for i in range(1, 9)]
    L = []
    L.append(
        """set_option hygiene false in
/-- The tail's side conditions: its stack load's and stores' regions, and offsets' bounds. -/
macro "tail_disch" : tactic =>
  `(tactic| ((try simp only [wr_setV, rd_setV, rd_storeW, wr_storeW]) <;>
    first
    | assumption
    | exact Nat.le_of_ble_eq_true rfl
    | exact wR _ (Nat.le_of_ble_eq_true rfl)))

/-- The tail's normalization: its instructions up to the epilogue. -/
def tailN : List Ins := Rind.X86_64.RsazMul.tail.take 104

/-- The tail's epilogue. -/
def tailE : List Ins := Rind.X86_64.RsazMul.tail.drop 104

theorem tail_split : Rind.X86_64.RsazMul.tail = tailN ++ tailE := (List.take_append_drop 104 _).symm

/-- The normalization's trace. -/
def trN (R F : Addr) : List Leak :=
  ["""
        + ", ".join(f".addr ({a})" for a in tr)
        + """]
"""
    )
    facts = [f"{out_acc(k)} = E.bv {lean(out[k])}" for k in range(36)]
    L.append(f"""set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
/-- The normalization, run: each of the 36 limbs it stores to `r`, as a term over the accumulator's lanes. -/
theorem tailN_bv {HYPS} :
    ∃ s', execBlock I tailN s = some (s', trN R F) ∧
      ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 256, s'.vg.mem =
        {CHAIN} ∧
      {(" ∧" + chr(10) + "      ").join(facts)} ∧
      {" ∧ ".join(KEEP)} := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (config := {{ maxSteps := 40000000 }}) (disch := tail_disch) only [tailN, Rind.X86_64.RsazMul.tail, List.take,
      hrdi, hrsp, hy, hh, h14_0, h14_1, h14_2, h14_3, h15_0, h15_1, h15_2, h15_3, h12_1, h12_2, h12_3,
      zero_add64, h0, {SIMP.replace("hA, hA0, hB, hB0, hF, hF0, hN, hN0", "hF, hF0")}]
    rfl
  · simp only [trN, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · simp only [{PROJ}, hy, hh]
    refine ⟨_, _, _, _, _, _, _, _, _, rfl, ?_⟩
    simp only [q256_0, q256_1, q256_2, q256_3]
    refine ⟨{", ".join(["?_"] * (36 + len(KEEP)))}⟩
    all_goals trivial
""")
    # ok lemma
    facts_c, dropped, leaves = carries(out)
    bh = []
    from mulplan import acc_weights

    for key in acc_weights(0):
        if key[0] == "g":
            bh.append(f"(bg_r9 : (s.vg.gpr .r9).toNat ≤ {B0[key]})")
        elif key[0] == "f":
            bh.append(f"({bname(key)} : (fw {key[1]}).toNat ≤ {B0[key]})")
        else:
            bh.append(f"({bname(key)} : (Y .{key[1]} {key[2]}).toNat ≤ {B0[key]})")
    bounds = [f"({out_acc(k)}).toNat ≤ {OB}" for k in range(36)]
    lhs = " +\n        ".join(
        f"({out_acc(k)}).toNat * 2 ^ {29 * k}" if k else f"({out_acc(k)}).toNat" for k in range(36)
    )
    L.append(f"""set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
set_option exponentiation.threshold 2000 in
/-- The normalization's limbs: each within `2^29 + 63`, and their value, with the two carries out of the top limb
it drops, the accumulator's. -/
theorem tailN_ok {HYPS}
    {" ".join(bh)} :
    ∃ s', execBlock I tailN s = some (s', trN R F) ∧
      ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 256, s'.vg.mem =
        {CHAIN} ∧
      {(" ∧" + chr(10) + "      ").join(bounds)} ∧
      (∃ D, {lhs} +
        2 ^ 1044 * D = V0 Y s.vg.gpr fw) ∧
      {" ∧ ".join(KEEP)} := by
  obtain ⟨s', hx, w0, w1, w2, w3, w4, w5, w6, w7, w8, hm, {", ".join(f"o{k}" for k in range(36))}, {", ".join(f"k{i}" for i in range(len(KEEP)))}⟩ :=
    tailN_bv {ARGS}
  refine ⟨s', hx, w0, w1, w2, w3, w4, w5, w6, w7, w8, hm, ?_⟩""")
    for k in range(36):
        L.append(f"  refine ⟨by rw [o{k}]; exact E.bv_le _ _ (by e_ok) (by e_fits) (by e_ub), ?_⟩")
    D = " + ".join(f"E.nat {lean(d)}" for d in dropped)
    L.append(f"  refine ⟨⟨{D}, ?_⟩, {', '.join(f'k{i}' for i in range(len(KEEP)))}⟩")
    fl = list(facts_c.items())
    for i, (z, c) in enumerate(fl):
        L.append(f"  have hc{i} := E.carry {lean(z)}")
    for k in range(36):
        L.append(f"  have n{k} := E.toNat_of o{k} (by e_ok) (by e_fits)")
    nl = ", ".join(f"n{k}" for k in range(36))
    hcs = " ".join(f"hc{i}" for i in range(len(fl)))
    lc = " + ".join(f"{c} * hc{i}" if c != 1 else f"hc{i}" for i, (z, c) in enumerate(fl))
    L.append(f"""  simp only [V0, {nl}]
  simp only [E.nat] at {hcs} ⊢
  linear_combination {lc}""")
    return "\n".join(L) + "\n"


MODHDR = """-- Generated by admin/gen-rsaz-mul from the routine's text; do not edit by hand.

module
public import Rind.X86_64.RsazMulLanes
@[expose] public section

/-!
# `rsaz_1024_mul_avx2`'s tail, symbolically

After its last round, `rsaz_1024_mul_avx2` adds the stack's four words to `ymm12` and normalizes the
accumulator's 36 lanes in two passes of carries, storing them to `r`. `tailN_bv` reads each stored limb as a term
(`E`) over the accumulator; `tailN_ok` bounds each by `2^29 + 63` and adds them up: with the two carries out of the
top limb, which the routine drops, their value is the accumulator's (`V0`).
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

"""

if __name__ == "__main__":
    Path("proofs/Rind/X86_64/RsazMulTail.lean").write_text(MODHDR + gen() + "\nend rind.x86_64.rsaz_mul\n")
