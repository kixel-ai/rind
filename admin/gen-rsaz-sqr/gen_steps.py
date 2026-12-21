"""The square passes' machine steps: each runs its blocks and reaches the next `Ready`.

`step<i>` (passes 1 to 3) runs `sqrBody` and `sqrEntry` from pass `i`'s
`Ready` state, applies `pass<i>_val` to the lanes and words they leave,
and assembles the next pass's `Ready`, whose column bounds `colBound`
tabulates from the emulator's.
"""

import re

from gen_sqr import FTR, HDR
from gen_val import bounds, pass_terms
from sqrsym import ub


def col_bounds():
    """`colBound i c`: column `c`'s bound once passes `0` to `i - 1` have run."""
    gbs = bounds()
    tab = {}
    prev = None
    for i in range(4):
        _, z = pass_terms(i, gbs[i])
        cur = [0] * 72 if prev is None else list(prev)
        for k in range(68):
            cur[i + k] = ub(z[k])
        if prev is None:
            for c in range(68, 72):
                cur[c] = 0
        tab[i + 1] = cur
        prev = cur
    # Consistency with the bounds each pass lemma assumes.
    for i in range(1, 4):
        for o, b in gbs[i].items():
            assert tab[i][i + o // 8] == b, (i, o)
    return tab


def table(tab):
    rows = ",\n  ".join("[" + ", ".join(str(b) for b in tab[i]) + "]" for i in range(1, 5))
    return f"""/-- Each column's bound after passes `0` to `i - 1` (`i` from 1 to 4). -/
def colBounds : List (List Nat) := [[],
  {rows}]

def colBound (i c : Nat) : Nat := (colBounds.getD i []).getD c 0

/-- Pass `i`'s trace (`i` from 1 to 3): `sqrBody`'s and `sqrEntry`'s addresses, from the pass's bases. -/
def passTr (A F : Addr) (i : Nat) : List Leak :=
  sqrBodyTr A (A + BitVec.ofNat 64 (8 * i)) (F + 576#64) (F + BitVec.ofNat 64 (8 * i)) ++
    sqrEntryTr A (A + BitVec.ofNat 64 (8 * i)) (F + 576#64) (F + BitVec.ofNat 64 (8 * i))

"""


def names(prefix, rs, js):
    return ", ".join(f"{prefix}{r}_{j}" for r in rs for j in js)


def step(i, tab):
    G = f"F + {8 * i}#64"
    P = f"A + {8 * i}#64"
    D = "F + 576#64"
    o8 = 8 * i
    gl = [8 * k for k in range(68)]
    bgs = " ".join(f"(bg {k} (by decide))" for k in range(68))
    hx = " ".join(f"b{r}_{j}" for r in range(9) for j in range(4))
    hz = " ".join(f"e{k}" for k in range(68))
    vz = ", ".join(f"z{k}" for k in range(68))
    cases = []
    for c in range(72):
        if i <= c < i + 68:
            k = c - i
            cases.append(f"    · have h := z{k}; beta_reduce at h; rw [off_off] at h; exact h")
        else:
            cases.append(
                f"    · rw [readW_of_writesRev emem rfl (room.col_out {i} (by decide) {c} (by decide) (by decide)), bmem]\n"
                f"      exact r.bnd {c} (by decide)"
            )
    return f"""set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Pass {i}: `sqrBody` then `sqrEntry`, from pass {i}'s columns to pass {i + 1}'s. -/
theorem step{i} {{s0 s : S}} {{A F : Addr}} {{aw : Nat → BitVec 64}} (room : Room s0 A F aw)
    (r : Ready s0 s A F aw {i} (colBound {i})) :
    ∃ s', Exec I (.seq (.block Rind.X86_64.RsazSqr.sqrBody) (.block Rind.X86_64.RsazSqr.sqrEntry)) s
      (passTr A F {i}) s' ∧
      Ready s0 s' A F aw {i + 1} (colBound {i + 1}) := by
  have hrsi : s.vg.gpr .rsi = A + 128#64 := (r.gpr .rsi (by decide)).trans room.rsi
  obtain ⟨s1, hx1, {names("b", range(12), range(4))}, bfr, bx12, bx13, bx14, bx15, bh12, bh13, bh14, bh15, bmem,
      brd, bwr, blo⟩ :=
    body_bv s A ({P}) ({D}) ({G}) (lanes s.vg) aw (fun c => aw ({o8} + c))
      (fun c => s.vg.mem.readW ({D} + BitVec.ofNat 64 c) 64) (fun c => s.vg.mem.readW ({G} + BitVec.ofNat 64 c) 64)
      hrsi (by rw [r.r9, off_off]) (by rw [r.rbx, off_off]) (by rw [r.r12, off_off]) (by rw [r.r15, off_off])
      (xmm_lanes s.vg) (ymmHi_lanes s.vg) r.input
      (fun c h1 h2 => by rw [off_off]; exact r.input _ (by omega) (by omega)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (by rw [r.rd, r.wr]; exact room.rA32) (by rw [r.rd, r.wr]; exact room.rP8 {i} (by decide))
      (by rw [r.rd, r.wr]; exact room.rD) (by rw [r.rd, r.wr]; exact room.rG {i} (by decide))
      (r.x10 0 (by decide)) (r.x10 1 (by decide)) (r.x10 2 (by decide)) (r.x10 3 (by decide))
  obtain ⟨s2, hx2, emem, {hz.replace(" ", ", ")}, e10_0, e10_1, e10_2, e10_3, erbx, er12, er15, er14, ezf, efr, ex15, eh15, erd,
      ewr, elo⟩ :=
    entry_bv s1 A ({P}) ({D}) ({G}) (lanes s1.vg) aw (fun c => aw ({o8} + c))
      (fun c => s.vg.mem.readW ({D} + BitVec.ofNat 64 c) 64) (fun c => s.vg.mem.readW ({G} + BitVec.ofNat 64 c) 64)
      (by rw [bfr .rsi (by simp), hrsi]) (by rw [bfr .r9 (by simp), r.r9, off_off])
      (by rw [bfr .rbx (by simp), r.rbx, off_off]) (by rw [bfr .r12 (by simp), r.r12, off_off])
      (by rw [bfr .r15 (by simp), r.r15, off_off]) (xmm_lanes s1.vg) (ymmHi_lanes s1.vg) (by rw [bmem]; exact r.input)
      (fun c h1 h2 => by rw [bmem, off_off]; exact r.input _ (by omega) (by omega))
      (fun _ _ _ => by rw [bmem]) (fun _ _ _ => by rw [bmem])
      (by rw [brd, bwr, r.rd, r.wr]; exact room.rA32) (by rw [brd, bwr, r.rd, r.wr]; exact room.rP8 {i} (by decide))
      (by rw [brd, bwr, r.rd, r.wr]; exact room.rD) (by rw [brd, bwr, r.rd, r.wr]; exact room.rG {i} (by decide))
      (by rw [bwr, r.wr]; exact room.wG {i} (by decide)) (room.sGA {i} (by decide)) (room.sGP {i} (by decide))
      (room.sGD {i} (by decide)) b10_0 b10_1 b10_2 b10_3 b11_0 b11_1 b11_2 b11_3 {4 - i}
      (by rw [bfr .r14 (by simp), r.r14]) (by decide) (by decide)
  have bg : ∀ k < 68, ((fun c => s.vg.mem.readW ({G} + BitVec.ofNat 64 c) 64) (8 * k)).toNat ≤ colBound {i} ({i} + k) := by
    intro k hk
    beta_reduce
    rw [off_off, show {o8} + 8 * k = 8 * ({i} + k) by ring]
    exact r.bnd _ (by omega)
  obtain ⟨vid, {vz}, c31⟩ :=
    pass{i}_val aw (fun c => aw ({o8} + c)) (fun c => s.vg.mem.readW ({D} + BitVec.ofNat 64 c) 64)
      (fun c => s.vg.mem.readW ({G} + BitVec.ofNat 64 c) 64) (fun c => s2.vg.mem.readW ({G} + BitVec.ofNat 64 c) 64)
      (lanes s1.vg) room.bA (fun _ => rfl)
      (fun c h1 h2 => by beta_reduce; rw [off_off]; exact r.dbl c h1 h2)
      {bgs}
      {hx}
      {hz}
  clear {names("b", range(12), range(4)).replace(",", "")} {hz} bg bx12 bx13 bx14 bh12 bh13 bh14
  refine ⟨s2, Exec.seq (Exec.block hx1) (Exec.block hx2), ?_⟩
  refine ⟨by rw [efr .r9 (by simp), bfr .r9 (by simp), r.r9], by rw [erbx, off_off], by rw [er12, off_off],
    by rw [er15, off_off], er14, ezf.trans (by decide), ?_, ?_, ex15.trans (bx15.trans r.x15),
    eh15.trans (bh15.trans r.h15), ?_, ?_, ?_, ?_, ?_, erd.trans (brd.trans r.rd), ewr.trans (bwr.trans r.wr),
    elo.trans (blo.trans r.lo), ?_, ?_⟩
  · intro g hg
    rw [efr g (fun h => hg (List.mem_cons_of_mem _ h)), bfr g (by simp), r.gpr g hg]
  · intro j hj
    interval_cases j
    exacts [e10_0, e10_1, e10_2, e10_3]
  · intro c h1 h2
    rw [readW_of_writesRev emem rfl (room.input_out {i} (by decide) c h2), bmem]
    exact r.input c h1 h2
  · intro c h1 h2
    rw [readW_of_writesRev emem rfl (room.dbl_out {i} (by decide) c h2), bmem]
    exact r.dbl c h1 h2
  · intro c hc
    interval_cases c
{chr(10).join(cases)}
  · rw [window_val (fun o => s.vg.mem.readW (F + BitVec.ofNat 64 o) 64)
      (fun o => s2.vg.mem.readW (F + BitVec.ofNat 64 o) 64) _ _ {i} (pass aw {i} 9) (by decide)
      (fun o => by beta_reduce; rw [off_off]) (fun o => by beta_reduce; rw [off_off])
      (fun c hc h => by
        beta_reduce
        rw [readW_of_writesRev emem rfl (room.col_out {i} (by decide) c hc h), bmem]) vid,
      r.val]
    simp only [Finset.sum_range_succ]
  · intro y hy
    rw [byte_of_writesRev emem rfl (room.far_out {i} (by decide) y hy), bmem]
    exact r.keep y hy
  · have h := readW_of_writesRev emem rfl (room.col_out {i} (by decide) 0 (by decide) (by decide))
    rw [bmem] at h
    exact (congrArg BitVec.toNat h).trans r.c0
  · have h := c31
    beta_reduce at h
    simp only [off_off] at h
    exact c31_step {i} h r.c31 (by decide)
"""


RD = "v4, rd_apart, rd_own, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, q256_0, q256_1, q256_2, q256_3"


def first(tab):
    gl = list(range(288, 544, 8))
    rowsargs = "\n      ".join(
        " ".join(
            f"(by rw [lanes, y{k}, mrow_lane s0 A {k} {j} (by decide) (by decide)]; exact hA _ (by decide) (by decide))"
            for j in range(4)
        )
        for k in range(1, 9)
    )
    bgs = "\n      ".join(
        f"(by beta_reduce; rw [off_off, show (0 : Nat) + {o} = 8 * {o // 8} from rfl, gzero {o // 8} (by decide) (by decide)]; simp)"
        for o in gl
    )
    hx = " ".join(f"g{r}_{j}" for r in range(9) for j in range(4))
    hz = " ".join(f"e{k}" for k in range(68))
    vz = ", ".join(f"z{k}" for k in range(68))
    cases = []
    for c in range(72):
        if c < 68:
            cases.append(f"    · have h := z{c}; beta_reduce at h; rw [off_off] at h; exact h")
        else:
            cases.append(
                f"    · rw [readW_of_writesRev emem rfl (room.col_out 0 (by decide) {c} (by decide) (by decide)),\n"
                f"        gzero {c} (by decide) (by decide)]\n      simp"
            )
    return f"""set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 2000 in
/-- `grande`, then pass 0's `sqrEntry`: from the setup's rows to pass 1's columns. -/
theorem first {{s0 : S}} {{A F : Addr}} {{aw : Nat → BitVec 64}} (room : Room s0 A F aw)
    (hrsp : s0.vg.gpr .rsp = F) (hrbx : s0.vg.gpr .rbx = F + 192#64) (hrows : rows s0 A)
    (hA : ∀ c, c % 8 = 0 → c + 8 ≤ 288 → s0.vg.mem.readW (A + BitVec.ofNat 64 c) 64 = aw c) :
    ∃ s1 s2, execBlock I Rind.X86_64.RsazSqr.grande s0 = some (s1, grandeTr A F) ∧
      execBlock I Rind.X86_64.RsazSqr.sqrEntry s1 = some (s2, sqrEntryTr A (A + 0#64) (F + 576#64) (F + 0#64)) ∧
      Ready s0 s2 A F aw 1 (colBound 1) := by
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hrows
  obtain ⟨s1, hx1, gmem, {names("g", range(12), range(4))}, gr9, gr12, gr15, gr14, gfr, gx12, gx13, gx14, gx15,
      gh12, gh13, gh14, gh15, grd, gwr, glo⟩ :=
    grande_bv s0 A F (lanes s0.vg) aw room.rsi (by rw [hrsp]; exact (BitVec.add_zero F).symm) hrbx
      (xmm_lanes s0.vg) (ymmHi_lanes s0.vg) hA room.rA32 room.rA8 room.wF' room.aligned room.sFA
      {rowsargs}
  have gA : ∀ c, c % 8 = 0 → c + 8 ≤ 288 → s1.vg.mem.readW (A + BitVec.ofNat 64 c) 64 = aw c := by
    intro c h1 h2
    rw [gmem]
    simp (disch := (apply room.sFA <;> omega)) only [rd_sep]
    exact hA c h1 h2
  have gdbl : ∀ c, c % 8 = 0 → c < 256 →
      s1.vg.mem.readW (F + BitVec.ofNat 64 (576 + c)) 64 = aw (32 + c) + aw (32 + c) := by
    intro c h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
    have hk : k < 32 := by omega
    rw [gmem]
    interval_cases k <;> (simp (disch := decide) only [{RD}]; rfl)
  have gzero : ∀ c, 36 ≤ c → c < 72 → s1.vg.mem.readW (F + BitVec.ofNat 64 (8 * c)) 64 = 0 := by
    intro c h1 h2
    rw [gmem]
    interval_cases c <;> (simp (disch := decide) only [{RD}]; rfl)
  have gkeep : ∀ y : Addr, 832 ≤ (y - F).toNat → s1.vg.mem y = s0.vg.mem y := by
    intro y hy
    rw [gmem]
    simp (disch := bv_omega) only [writeW_other]
  obtain ⟨s2, hx2, emem, {hz.replace(" ", ", ")}, e10_0, e10_1, e10_2, e10_3, erbx, er12, er15, er14, ezf, efr, ex15, eh15, erd,
      ewr, elo⟩ :=
    entry_bv s1 A (A + 0#64) (F + 576#64) (F + 0#64) (lanes s1.vg) aw (fun c => aw (0 + c))
      (fun c => s1.vg.mem.readW (F + 576#64 + BitVec.ofNat 64 c) 64) (fun c => s1.vg.mem.readW (F + 0#64 + BitVec.ofNat 64 c) 64)
      (by rw [gfr .rsi (by simp), room.rsi]) (by rw [gr9, off_off]) (by rw [gfr .rbx (by simp), hrbx, off_off])
      (by rw [gr12, off_off]) (by rw [gr15, off_off]) (xmm_lanes s1.vg) (ymmHi_lanes s1.vg) gA
      (fun c h1 h2 => by rw [off_off]; exact gA _ (by omega) (by omega)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (by rw [grd, gwr]; exact room.rA32) (by rw [grd, gwr]; exact room.rP8 0 (by decide))
      (by rw [grd, gwr]; exact room.rD) (by rw [grd, gwr]; exact room.rG 0 (by decide))
      (by rw [gwr]; exact room.wG 0 (by decide)) (room.sGA 0 (by decide)) (room.sGP 0 (by decide))
      (room.sGD 0 (by decide)) g10_0 g10_1 g10_2 g10_3 g11_0 g11_1 g11_2 g11_3 4 gr14 (by decide) (by decide)
  obtain ⟨vid, {vz}, c0, c31⟩ :=
    pass0_val aw (fun c => aw (0 + c)) (fun c => s1.vg.mem.readW (F + 576#64 + BitVec.ofNat 64 c) 64)
      (fun c => s1.vg.mem.readW (F + 0#64 + BitVec.ofNat 64 c) 64) (fun c => s2.vg.mem.readW (F + 0#64 + BitVec.ofNat 64 c) 64)
      (lanes s1.vg) room.bA (fun _ => rfl)
      (fun c h1 h2 => by beta_reduce; rw [off_off]; exact gdbl c h1 h2)
      {bgs}
      {hx}
      {hz}
  clear {names("g", range(12), range(4)).replace(",", "")} {hz} gx12 gx13 gx14 gh12 gh13 gh14
  refine ⟨s1, s2, hx1, hx2, ?_⟩
  refine ⟨by rw [efr .r9 (by simp), gr9], by rw [erbx, off_off], by rw [er12, off_off],
    by rw [er15, off_off], er14, ezf.trans (by decide), ?_, ?_, ex15.trans gx15, eh15.trans gh15, ?_, ?_, ?_, ?_, ?_,
    erd.trans grd, ewr.trans gwr, elo.trans glo, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [efr g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto),
      gfr g (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]
  · intro j hj
    interval_cases j
    exacts [e10_0, e10_1, e10_2, e10_3]
  · intro c h1 h2
    rw [readW_of_writesRev emem rfl (room.input_out 0 (by decide) c h2)]
    exact gA c h1 h2
  · intro c h1 h2
    rw [readW_of_writesRev emem rfl (room.dbl_out 0 (by decide) c h2)]
    exact gdbl c h1 h2
  · intro c hc
    interval_cases c
{chr(10).join(cases)}
  · have e1 : limbs (fun o => s2.vg.mem.readW (F + BitVec.ofNat 64 o) 64) 68 =
        limbs (fun c => s2.vg.mem.readW (F + 0#64 + BitVec.ofNat 64 c) 64) 68 :=
      limbs_congr 68 fun k _ => by beta_reduce; rw [off_off, Nat.zero_add]
    have e2 : limbs (fun o => s2.vg.mem.readW (F + BitVec.ofNat 64 (8 * 68 + o)) 64) 4 = 0 := by
      rw [limbs_congr (g := fun _ => 0) 4 fun k hk => by
        beta_reduce
        rw [show 8 * 68 + 8 * k = 8 * (68 + k) by ring,
          readW_of_writesRev emem rfl (room.col_out 0 (by decide) (68 + k) (by omega) (Or.inr (by omega))),
          gzero _ (by omega) (by omega)]]
      simp [limbs]
    rw [show 72 = 68 + 4 from rfl, limbs_add, e1, e2, vid]
    simp
  · intro y hy
    rw [byte_of_writesRev emem rfl (room.far_out 0 (by decide) y hy)]
    exact gkeep y hy
  · have h := c0
    beta_reduce at h
    rw [off_off] at h
    exact h
  · have h := c31
    beta_reduce at h
    rw [off_off] at h
    exact h

"""


SQUARES = """/-- The four passes' trace: their addresses and the loop's branches. -/
def squaresTr (A F : Addr) : List Leak :=
  sqrEntryTr A (A + 0#64) (F + 576#64) (F + 0#64) ++ .branch true :: (passTr A F 1 ++ .branch true ::
    (passTr A F 2 ++ .branch true :: (passTr A F 3 ++ [.branch false])))

/-- `grande` and the four passes: the columns sum to the input's square. -/
theorem squares {s0 : S} {A F : Addr} {aw : Nat → BitVec 64} (room : Room s0 A F aw)
    (hrsp : s0.vg.gpr .rsp = F) (hrbx : s0.vg.gpr .rbx = F + 192#64) (hrows : rows s0 A)
    (hA : ∀ c, c % 8 = 0 → c + 8 ≤ 288 → s0.vg.mem.readW (A + BitVec.ofNat 64 c) 64 = aw c) :
    ∃ s1 s4, execBlock I Rind.X86_64.RsazSqr.grande s0 = some (s1, grandeTr A F) ∧
      Exec I Rind.X86_64.RsazSqr.squarePasses s1 (squaresTr A F) s4 ∧ Ready s0 s4 A F aw 4 (colBound 4) := by
  obtain ⟨s1, s2, hx1, hx2, r1⟩ := first room hrsp hrbx hrows hA
  obtain ⟨s3, x3, r2⟩ := step1 room r1
  obtain ⟨s4, x4, r3⟩ := step2 room r2
  obtain ⟨s5, x5, r4⟩ := step3 room r3
  exact ⟨s1, s5, hx1, Exec.seq (Exec.block hx2) (Exec.iteT (rsaz_mul.eval_ne' r1.zf)
    (Exec.loopNext x3 (rsaz_mul.eval_ne' r2.zf) (Exec.loopNext x4 (rsaz_mul.eval_ne' r3.zf)
      (Exec.loopExit x5 (rsaz_mul.eval_ne' r4.zf))))), r4⟩

"""


AXIOMS = """
/-- info: 'rind.x86_64.rsaz_sqr.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.squares
"""


def main():
    tab = col_bounds()
    hdr = HDR.replace(
        "public import Rind.X86_64.RsazSqrSym",
        "public import Rind.X86_64.RsazSqrWindow\npublic import Rind.X86_64.RsazSqrBody\n"
        "public import Rind.X86_64.RsazSqrEntry\npublic import Rind.X86_64.RsazSqrPass1\n"
        "public import Rind.X86_64.RsazSqrPass2\npublic import Rind.X86_64.RsazSqrPass3",
    )
    hdr = hdr.replace("open VG VG.X86_64", "open Finset VG VG.X86_64")
    hdr = hdr.replace("open rind.x86_64.rsaz_mul (writesRev)", "open rind.x86_64.rsaz_mul (writesRev limbs_congr)")
    hdr = hdr.replace("set_option linter.unusedSimpArgs false", "set_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false")
    hdr = hdr.replace("public import Rind.X86_64.RsazSqrPass1", "public import Rind.X86_64.RsazSqrGrande\npublic import Rind.X86_64.RsazSqrPass0\npublic import Rind.X86_64.RsazSqrPass1")
    return hdr + table(tab) + first(tab) + "\n".join(step(i, tab) for i in (1, 2, 3)) + SQUARES + FTR + AXIOMS


if __name__ == "__main__":
    from pathlib import Path

    Path("proofs/Rind/X86_64/RsazSqrSteps.lean").write_text(main())
