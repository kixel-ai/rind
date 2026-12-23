from pathlib import Path

from gen_round import COMMON_HYPS, EHDR, HDR, B, bname, gen_bv, gen_ok, key_in, vdef
from mulplan import acc_weights, temps
from mulsym import BA, BN

COMMON_NAMES = [
    "hrsi",
    "hrcx",
    "hr13",
    "hrsp",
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
ZS = ["za288", "za296", "za304", "za312", "zn288", "zn296", "zn304", "zn312"]


def tname(key):
    return f"h{key[1][3:]}_{key[2]}" if key[0] == "v" else f"h{key[1]}"


def bnd_struct():
    w = acc_weights(0)
    fields = []
    for key in w:
        fields.append(f"  {bname(key)} : {key_in(key)} ≤ {B[0][key]}")
    return (
        """/-- The accumulator's bounds at a round's start: each lane, register, and stack word below the most a round
leaves in it. -/
structure Bnd0 (Y : XReg → Nat → BitVec 64) (g : Reg → BitVec 64) (f : Nat → BitVec 64) : Prop where
"""
        + "\n".join(fields)
        + "\n"
    )


def out_names(j):
    """names in sub{j}_ok's conclusion, after s' and hx"""
    w_out = acc_weights(j + 1) if j < 3 else acc_weights(4)
    bn = [f"b{j}_{bname(k)}" for k in w_out if k[0] != "f"]
    keep = [f"k14x{j}", f"k14h{j}", f"k15x{j}", f"k15h{j}", f"rd{j}", f"wr{j}", f"lo{j}"]
    if j < 3:
        tn = [f"t{j}_{tname(k)}" for k in temps(j + 1) if k[1] not in ("xmm14", "xmm15")]
        return bn + [f"⟨q{j}, hq{j}, e{j}⟩"] + tn + [f"fr{j}"] + keep + [f"mem{j}"]
    tn = [
        "x12_0",
        "x12_1",
        "x12_2",
        "x12_3",
        "x10_0",
        "x10_1",
        "x10_2",
        "x10_3",
        "rbx3",
        "r13_3",
        "r14_3",
        "zf3",
    ]
    return bn + ["⟨v, hv, vb1, vb2, vb3, r9v, ⟨q3, hq3, e3⟩⟩"] + tn + ["fr3"] + keep


def gen_round():
    st = ["s", "s1", "s2", "s3"]
    L = []
    w0 = acc_weights(0)
    hyp_lane = lambda r, i, rhs: f"(h{r[3:]}_{i} : lanes s.vg .{r} {i} = {rhs})"
    stmt_hyps = (
        " ".join(hyp_lane("xmm14", i, "0") for i in range(4))
        + "\n    "
        + " ".join(hyp_lane("xmm15", i, "0x1fffffff") for i in range(4))
        + "\n    "
        + " ".join(hyp_lane("xmm10", i, "bw 0") for i in range(4))
        + " (hrbx : s.vg.gpr .rbx = bw 0)"
    )
    common = COMMON_HYPS.replace("(Y : XReg → Nat → BitVec 64) ", "").replace(
        "\n    (hy : ∀ r, s.vg.xmm r = Y r 1 ++ Y r 0) (hh : ∀ r, s.vg.ymmHi r = Y r 3 ++ Y r 2)", ""
    )
    assert "hy" not in common
    fw1 = "(fun c => qword256 v (c / 8))"
    L.append(f"""set_option maxHeartbeats 4000000 in
/-- A round: four limbs of `b`, each with its multiple of `m`, adding `a` times the four limbs and `m` times their
digits to the accumulator, over `2^116`. -/
theorem round_ok {common}
    {stmt_hyps}
    (bA : ∀ c, c % 8 = 0 → (aw c).toNat ≤ {BA}) (bN : ∀ c, c % 8 = 0 → (nw c).toNat ≤ {BN}) (bB : ∀ c, c % 8 = 0 → (bw c).toNat ≤ {BA})
    (hb : Bnd0 (lanes s.vg) s.vg.gpr fw)
    (za288 : aw 288 = 0) (za296 : aw 296 = 0) (za304 : aw 304 = 0) (za312 : aw 312 = 0)
    (zn288 : nw 288 = 0) (zn296 : nw 296 = 0) (zn304 : nw 304 = 0) (zn312 : nw 312 = 0)
    (hk : ((s.vg.gpr .r8).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0)
    (hNw : ∀ (v : BitVec 256) c, c % 8 = 0 → c + 8 ≤ 320 → (s.vg.mem.writeW F v).readW (N + BitVec.ofNat 64 c) 64 = nw c)
    (c : Nat) (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc9 : c ≤ 9) :
    ∃ s' v, execBlock I Rind.X86_64.RsazMul.body s =
        some (s', tr0 A N Bk F ++ tr1 A N Bk F ++ tr2 A N Bk F ++ tr3 A N Bk F) ∧
      s'.vg.mem = s.vg.mem.writeW F v ∧ Bnd0 (lanes s'.vg) s'.vg.gpr {fw1} ∧
      s'.vg.gpr .r9 = lanes s'.vg .xmm12 0 + qword256 v 0 ∧
      lanes s'.vg .xmm12 1 = 0 ∧ lanes s'.vg .xmm12 2 = 0 ∧ lanes s'.vg .xmm12 3 = 0 ∧
      lanes s'.vg .xmm10 0 = bw 32 ∧ lanes s'.vg .xmm10 1 = bw 32 ∧ lanes s'.vg .xmm10 2 = bw 32 ∧
      lanes s'.vg .xmm10 3 = bw 32 ∧ s'.vg.gpr .rbx = bw 32 ∧
      s'.vg.gpr .r13 = Bk + 32#64 ∧ s'.vg.gpr .r14 = BitVec.ofNat 64 (c - 1) ∧ s'.vg.zf = some (decide (c = 1)) ∧
      (∀ r, r ∉ [.rax, .rbx, .rdx, .r9, .r10, .r11, .r12, .r13, .r14] → s'.vg.gpr r = s.vg.gpr r) ∧
      s'.vg.xmm .xmm14 = s.vg.xmm .xmm14 ∧ s'.vg.ymmHi .xmm14 = s.vg.ymmHi .xmm14 ∧
      s'.vg.xmm .xmm15 = s.vg.xmm .xmm15 ∧ s'.vg.ymmHi .xmm15 = s.vg.ymmHi .xmm15 ∧
      s'.vg.rd = s.vg.rd ∧ s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo ∧
      ∃ Q, Q < 2 ^ 116 ∧ V0 (lanes s'.vg) s'.vg.gpr {fw1} * 2 ^ 116 =
        V0 (lanes s.vg) s.vg.gpr fw + limbs aw 36 * ((bw 0).toNat + (bw 8).toNat * 2 ^ 29 + (bw 16).toNat * 2 ^ 58 +
          (bw 24).toNat * 2 ^ 87) + limbs nw 36 * Q := by""")
    # facts available about state st[j]: names map hyp-name -> term
    facts = {n: n for n in COMMON_NAMES}
    lanefacts = {}  # (reg,i) -> term proving lanes st[j].vg reg i = ...
    for r, rhs in (("xmm14", "0"), ("xmm15", "0x1fffffff"), ("xmm10", "bw 0")):
        for i in range(4):
            lanefacts[(r, i)] = f"h{r[3:]}_{i}"
    gfacts = {"rbx": "hrbx", "r8": None}
    bfacts = {bname(k): f"hb.{bname(k)}" for k in w0}
    for j in range(4):
        sj = st[j]
        args = [
            f"(s := {sj})",
            "(A := A)",
            "(N := N)",
            "(Bk := Bk)",
            "(F := F)",
            f"(Y := lanes {sj}.vg)",
            "(aw := aw)",
            "(nw := nw)",
            "(bw := bw)",
            "(fw := fw)",
            f"(hy := xmm_lanes {sj}.vg)",
            f"(hh := ymmHi_lanes {sj}.vg)",
        ]
        args += [f"({n} := {facts[n]})" for n in COMMON_NAMES]
        for r in ("xmm14", "xmm15"):
            for i in range(4):
                args.append(f"(h{r[3:]}_{i} := {lanefacts[(r, i)]})")
        for k in temps(j):
            if k[1] in ("xmm14", "xmm15"):
                continue
            if k[0] == "v":
                args.append(f"({tname(k)} := {lanefacts[(k[1], k[2])]})")
            else:
                args.append(f"({tname(k)} := {gfacts[k[1]]})")
        args += ["(bA := bA)", "(bN := bN)", "(bB := bB)"]
        for k in acc_weights(j):
            args.append(f"({bname(k)} := {bfacts[bname(k)]})")
        args += [f"({z} := {z})" for z in ZS]
        args.append(f"(hk := {facts.get('hk', 'hk')})")
        if j == 3:
            args.append(f"(hNw := {facts.get('hNw', 'hNw')})")
            args += ["(c := c)", f"(hr14 := {facts.get('hr14', 'hr14')})", "(hc1 := hc1)", "(hc9 := hc9)"]
        nm = st[j + 1] if j < 3 else "s4"
        pat = ", ".join(out_names(j))
        L.append(f"  obtain ⟨{nm}, x{j}, {pat}⟩ :=\n    sub{j}_ok " + " ".join(args))
        if j == 3:
            break
        # facts for next state
        nf = {}
        for n, regn in (("hrsi", "rsi"), ("hrcx", "rcx"), ("hr13", "r13"), ("hrsp", "rsp")):
            L.append(f"  have {n}{j + 1} := (fr{j} .{regn} (by simp)).trans {facts[n]}")
            nf[n] = f"{n}{j + 1}"
        L.append(
            f"  have hk{j + 1} : (({nm}.vg.gpr .r8).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0 := by rw [fr{j} .r8 (by simp)]; exact {facts.get('hk', 'hk')}"
        )
        nf["hk"] = f"hk{j + 1}"
        L.append(f"  have hr14{j + 1} := (fr{j} .r14 (by simp)).trans {facts.get('hr14', 'hr14')}")
        nf["hr14"] = f"hr14{j + 1}"
        L.append(
            f"  have hNw{j + 1} : ∀ (v : BitVec 256) c, c % 8 = 0 → c + 8 ≤ 320 → ({nm}.vg.mem.writeW F v).readW (N + BitVec.ofNat 64 c) 64 = nw c := by rw [mem{j}]; exact {facts.get('hNw', 'hNw')}"
        )
        nf["hNw"] = f"hNw{j + 1}"
        mems = ", ".join(f"mem{i}" for i in range(j, -1, -1))
        rws = ", ".join(f"rd{i}, wr{i}" for i in range(j, -1, -1))
        wrs = ", ".join(f"wr{i}" for i in range(j, -1, -1))
        for n in ("hA", "hA0", "hN", "hN0", "hB", "hB0", "hF", "hF0"):
            nf[n] = f"(by rw [{mems}]; exact {n})"
        for n in ("rA", "rA8", "rA0", "rN", "rN8", "rN0", "rB8", "rB0", "rF8", "rF0"):
            nf[n] = f"(by rw [{rws}]; exact {n})"
        nf["wF"] = f"(by rw [{wrs}]; exact wF)"
        facts = nf
        nl = {}
        for r, x, h in (("xmm14", f"k14x{j}", f"k14h{j}"), ("xmm15", f"k15x{j}", f"k15h{j}")):
            for i in range(4):
                nl[(r, i)] = f"((lane_keep {x} {h} {i}).trans {lanefacts[(r, i)]})"
        for k in temps(j + 1):
            if k[1] in ("xmm14", "xmm15"):
                continue
            if k[0] == "v":
                nl[(k[1], k[2])] = f"t{j}_{tname(k)}"
            else:
                gfacts[k[1]] = f"t{j}_{tname(k)}"
        lanefacts = nl
        bfacts = {bname(k): f"b{j}_{bname(k)}" for k in acc_weights(j + 1) if k[0] != "f"}
    # conclusion
    bfields = []
    for k in w0:
        if k[0] == "f":
            bfields.append(f"{bname(k)} := vb{k[1] // 8}")
        else:
            bfields.append(f"{bname(k)} := b3_{bname(k)}")
    L.append(f"""  have m3 : s4.vg.mem = s.vg.mem.writeW F v := by rw [hv, mem2, mem1, mem0]
  have xb : execBlock I Rind.X86_64.RsazMul.body s =
      some (s4, tr0 A N Bk F ++ tr1 A N Bk F ++ tr2 A N Bk F ++ tr3 A N Bk F) := by
    rw [Rind.X86_64.RsazMul.body]
    exact execBlock_app (execBlock_app (execBlock_app x0 x1) x2) x3
  refine ⟨s4, v, xb, m3,
    {{ {", ".join(bfields)} }},
    r9v, x12_1, x12_2, x12_3, x10_0, x10_1, x10_2, x10_3, rbx3, r13_3, r14_3, zf3, ?_,
    k14x3.trans (k14x2.trans (k14x1.trans k14x0)), k14h3.trans (k14h2.trans (k14h1.trans k14h0)),
    k15x3.trans (k15x2.trans (k15x1.trans k15x0)), k15h3.trans (k15h2.trans (k15h1.trans k15h0)),
    rd3.trans (rd2.trans (rd1.trans rd0)), wr3.trans (wr2.trans (wr1.trans wr0)), lo3.trans (lo2.trans (lo1.trans lo0)),
    q0 + q1 * 2 ^ 29 + q2 * 2 ^ 58 + q3 * 2 ^ 87, by omega, ?_⟩
  · intro r hr
    have h' : r ∉ [.rax, .rbx, .rdx, .r9, .r10, .r11, .r12] := fun hm => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    exact (fr3 r hr).trans ((fr2 r h').trans ((fr1 r h').trans (fr0 r h')))
  · linear_combination 2 ^ 87 * e3 + 2 ^ 58 * e2 + 2 ^ 29 * e1 + e0""")
    return "\n".join(L) + "\n"


MODHDR = """-- Generated by admin/gen-rsaz-mul from the routine's text; do not edit by hand.

module
public import RindIsa.X86_64.RsazMul
public import Rind.X86_64.RsazProd
@[expose] public section

/-!
# `rsaz_1024_mul_avx2`'s round, symbolically

A round of `rsaz_1024_mul_avx2`'s loop is four substeps, each one limb of `b` (`sub0` to `sub3`). For each,
`subJ_bv` runs the substep symbolically and reads every lane, register, and stack word of the accumulator after it
as a term (`E`) over those before it and the limbs it loads; `subJ_ok` bounds each term, so no lane overflows, and
adds the terms up at their limbs' weights (`VJ`): the accumulator after, times `2^29`, is the one before plus `a`
times the limb and `m` times the limb's digit, which clears the lowest limb. `round_ok` chains the four.

The bounds (`Bnd0` at a round's start) are the least fixed point of the most each substep leaves in each lane, so
a round leaves the accumulator within those it starts from.
-/
"""


def module(name, imports, body):
    path = Path(f"proofs/Rind/X86_64/RsazMul{name}.lean")
    header = MODHDR.split("module\n")[0] + "module\n"
    header += "".join(f"public import Rind.X86_64.RsazMul{dep}\n" for dep in imports)
    header += "@[expose] public section\n"
    path.write_text(
        header
        + HDR[HDR.index("open VG") : HDR.index("set_option hygiene")]
        + body.rstrip()
        + "\n\nend rind.x86_64.rsaz_mul\n"
    )


if __name__ == "__main__":
    hdr = HDR[HDR.index("open VG") :]
    defs = MODHDR + hdr + EHDR + "".join(vdef(k) + "\n" for k in range(4)) + bnd_struct()
    Path("proofs/Rind/X86_64/RsazMulLanes.lean").write_text(defs + "\nend rind.x86_64.rsaz_mul\n")
    for j in range(4):
        module(f"Limb{j}", ["Lanes"], gen_bv(j) + "\n" + gen_ok(j))
    module("Round", [f"Limb{j}" for j in range(4)], gen_round())
