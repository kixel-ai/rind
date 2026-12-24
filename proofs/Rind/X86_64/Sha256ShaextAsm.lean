module
public import Rind.S2nSha256
public import Rind.Asm
public import Mathlib.Tactic.IntervalCases
public import VerifiedGarbage.Proof.Framework.Mem
public import Rind.X86_64.Taint
public import RindIsa.X86_64.Sha256Shaext
@[expose] public section

/-! SHA-NI's packed rounds and message schedule, expressed in rind's
s2n-bignum SHA-256 specification. Lane indices start at the low dword. -/

namespace rind.x86_64.sha256shaext

open VG.X86_64 rind.spec

/-- The A, B, E, F half of the SHA-NI state. -/
def abef (h : List (BitVec 32)) : BitVec 128 :=
  ofDwords h[5]! h[4]! h[1]! h[0]!

/-- The C, D, G, H half of the SHA-NI state. -/
def cdgh (h : List (BitVec 32)) : BitVec 128 :=
  ofDwords h[7]! h[6]! h[3]! h[2]!

@[local simp] theorem dword_pack0 (a b c d : BitVec 32) :
    dword (ofDwords a b c d) 0 = a := by
  simp only [dword, ofDwords]; bv_decide

@[local simp] theorem dword_pack1 (a b c d : BitVec 32) :
    dword (ofDwords a b c d) 1 = b := by
  simp only [dword, ofDwords]; bv_decide

@[local simp] theorem dword_pack2 (a b c d : BitVec 32) :
    dword (ofDwords a b c d) 2 = c := by
  simp only [dword, ofDwords]; bv_decide

@[local simp] theorem dword_pack3 (a b c d : BitVec 32) :
    dword (ofDwords a b c d) 3 = d := by
  simp only [dword, ofDwords]; bv_decide

private theorem choose_eq (x y z : BitVec 32) : sha256Ch x y z = s2n.choose x y z := by
  unfold sha256Ch s2n.choose
  ext i hi
  simp
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

private theorem maj_eq (x y z : BitVec 32) : sha256Maj x y z = s2n.maj x y z := by
  unfold sha256Maj s2n.maj
  ext i hi
  simp
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

private theorem t1_eq (e f g wk h : BitVec 32) :
    sha256Ch e f g + sha256BigSigma1 e + wk + h =
    h + (s2n.hashSigma1 e + (s2n.choose e f g + wk)) := by
  rw [choose_eq, show sha256BigSigma1 e = s2n.hashSigma1 e by
    simp [sha256BigSigma1, s2n.hashSigma1, BitVec.xor_assoc]]
  ac_rfl

private theorem newA_eq (t a b c : BitVec 32) :
    t + sha256Maj a b c + sha256BigSigma0 a =
    t + (s2n.hashSigma0 a + s2n.maj a b c) := by
  rw [maj_eq, show sha256BigSigma0 a = s2n.hashSigma0 a by
    simp [sha256BigSigma0, s2n.hashSigma0, BitVec.xor_assoc]]
  ac_rfl

/-- SHA256RNDS2 advances ABEF by two rounds. The previous ABEF becomes
CDGH, so the assembly can alternate the physical registers. -/
theorem rnds2_eq (h : List (BitVec 32)) (k0 k1 w0 w1 u v : BitVec 32) :
    (sha256Rnds2 (cdgh h) (abef h) (ofDwords (k0 + w0) (k1 + w1) u v), abef h) =
    let h' := s2n.round (s2n.round h k0 w0) k1 w1
    (abef h', cdgh h') := by
  simp only [sha256Rnds2, cdgh, abef, s2n.round, dword_pack0, dword_pack1,
    dword_pack2, dword_pack3, List.getElem!_cons_zero, List.getElem!_cons_succ, newA_eq,
    t1_eq]
  simp only [BitVec.add_comm (y := h[3]!), BitVec.add_comm (y := h[2]!)]

/-- Words 4i through 4i+3 of a schedule, in SHA-NI lane order. -/
def quad (w : Nat → BitVec 32) (i : Nat) : BitVec 128 :=
  ofDwords (w (4 * i)) (w (4 * i + 1)) (w (4 * i + 2)) (w (4 * i + 3))

-- Numeric widths can already be reduced when `simp` matches an append.
private theorem append_bit {n m : Nat} (x : BitVec n) (y : BitVec m) (i : Nat) :
    @BitVec.getLsbD (no_index (n + m)) (@HAppend.hAppend _ _ (no_index _) _ x y) i =
      if i < m then y.getLsbD i else x.getLsbD (i - m) :=
  BitVec.getLsbD_append

private theorem align4 (a b c d e f g h : BitVec 32) :
    alignRight (ofDwords e f g h) (ofDwords a b c d) 4 = ofDwords b c d e := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp only [↓append_bit, alignRight, ofDwords, ↓BitVec.getLsbD_extractLsb', Nat.reduceAdd,
      Nat.reduceMul, Nat.reduceLT, BitVec.reduceToNat, decide_true, Bool.true_and,
      ↓BitVec.getLsbD_ushiftRight, ite_false, ite_true, Nat.reduceSub]

/-- SHA256MSG1, PALIGNR, PADDD and SHA256MSG2 together generate the next
four words from a window of sixteen schedule words. -/
theorem schedule_eq (m : List (BitVec 32)) (i : Nat) :
    let w := quad (s2n.msgSchedule m)
    XBinOp.sha256msg2.eval
      (XBinOp.paddd.eval (alignRight (w (i + 3)) (w (i + 2)) 4)
        (XBinOp.sha256msg1.eval (w i) (w (i + 1)))) (w (i + 3)) = w (i + 4) := by
  let W := s2n.msgSchedule m
  have step (t : Nat) : W (t + 16) =
      W (t + 9) + (W t + sha256Sigma0 (W (t + 1))) + sha256Sigma1 (W (t + 14)) := by
    change s2n.msgSchedule m (t + 16) = _
    rw [s2n.W_add16]
    simp only [W, sha256Sigma0, sha256Sigma1, sha256.smallSigma0, sha256.smallSigma1]
    ac_rfl
  have w0 := step (4 * i)
  have w1 := step (4 * i + 1)
  have w2 := step (4 * i + 2)
  have w3 := step (4 * i + 3)
  simp only [show 4 * (i + 4) = 4 * i + 16 by omega, quad, align4, XBinOp.eval,
    sha256Msg2, dword_pack0, dword_pack1, dword_pack2, dword_pack3]
  simp only [show 4 * i + 14 = 4 * (i + 3) + 2 by omega,
    show 4 * i + 1 + 14 = 4 * (i + 3) + 3 by omega,
    show 4 * i + 2 + 14 = 4 * i + 16 by omega,
    show 4 * i + 3 + 14 = 4 * i + 1 + 16 by omega,
    show 4 * i + 9 = 4 * (i + 2) + 1 by omega,
    show 4 * i + 1 + 9 = 4 * (i + 2) + 2 by omega,
    show 4 * i + 2 + 9 = 4 * (i + 2) + 3 by omega,
    show 4 * i + 3 + 9 = 4 * (i + 3) by omega,
    show 4 * i + 1 + 1 = 4 * i + 2 by omega,
    show 4 * i + 2 + 1 = 4 * i + 3 by omega,
    show 4 * i + 3 + 1 = 4 * (i + 1) by omega] at w0 w1 w2 w3
  simp only [W] at w0 w1 w2 w3
  rw [← w0, ← w1, ← w2, ← w3]

/-! ## Packed instruction composition -/

private abbrev R := s2n.compressRounds

private def wk (m : List (BitVec 32)) (i : Nat) : BitVec 128 :=
  quad (fun t => s2n.constants[t]! + s2n.msgSchedule m t) i

private theorem add_constants (m : List (BitVec 32)) (i : Nat) :
    XBinOp.paddd.eval (quad (s2n.msgSchedule m) i) (quad (fun t => s2n.constants[t]!) i) =
    wk m i := by
  simp only [XBinOp.eval, wk, quad, dword_pack0, dword_pack1, dword_pack2,
    dword_pack3]
  congr 1 <;> exact BitVec.add_comm _ _

private theorem shuffle14 (a b c d : BitVec 32) :
    shufDwords (ofDwords a b c d) 14 = ofDwords c d a a := by
  change ofDwords (dword _ 2) (dword _ 3) (dword _ 0) (dword _ 0) = _
  simp only [dword_pack2, dword_pack3, dword_pack0]

private theorem next_cdgh (m h : List (BitVec 32)) (n : Nat) :
    cdgh (R m h (n + 2)) = abef (R m h n) := by
  simp only [R, s2n.compressRounds, cdgh, abef, s2n.round, List.getElem!_cons_zero,
    List.getElem!_cons_succ]

private theorem first_pair (m h : List (BitVec 32)) :
    sha256Rnds2 (cdgh h) (abef h) (wk m 0) = abef (R m h 2) :=
  congrArg Prod.fst (rnds2_eq h _ _ _ _ _ _)

private theorem high_pair (m h : List (BitVec 32)) (i : Nat) :
    sha256Rnds2 (abef (R m h (4 * i))) (abef (R m h (4 * i + 2)))
      (shufDwords (wk m i) 14) = abef (R m h (4 * i + 4)) := by
  rw [← next_cdgh m h (4 * i), wk, quad, shuffle14]
  exact congrArg Prod.fst (rnds2_eq (R m h (4 * i + 2)) _ _ _ _ _ _)

private theorem low_pair (m h : List (BitVec 32)) (i : Nat) :
    sha256Rnds2 (abef (R m h (4 * i + 2))) (abef (R m h (4 * (i + 1))))
      (wk m (i + 1)) = abef (R m h (4 * (i + 1) + 2)) := by
  rw [show 4 * i + 2 = 4 * (i + 1) - 2 by omega,
    ← next_cdgh m h (4 * (i + 1) - 2), show 4 * (i + 1) - 2 + 2 = 4 * (i + 1) by omega]
  exact congrArg Prod.fst (rnds2_eq (R m h (4 * (i + 1))) _ _ _ _ _ _)

abbrev S := Rind.X86_64.State
private abbrev I := Rind.X86_64.isa

private theorem xmm_set (g : State) (r q : XReg) (x : BitVec 128) :
    (g.setXmm r x).xmm q = if q = r then x else g.xmm q := rfl

private theorem gpr_set (g : State) (r : XReg) (x : BitVec 128) :
    (g.setXmm r x).gpr = g.gpr := rfl

private theorem load_set (g : State) (r : XReg) (x : BitVec 128) (a : VG.Addr) :
    (g.setXmm r x).load128 a = g.load128 a := rfl

private def tableAligned (g : State) (off : Int) : Bool :=
  decide ((g.gpr .rcx + BitVec.ofInt 64 off).toNat % 16 = 0)

private theorem tableAligned_set (g : State) (r : XReg) (x : BitVec 128) (off : Int) :
    tableAligned (g.setXmm r x) off = tableAligned g off := rfl

private theorem read_k (s : S) (d : XReg) (off : Int) :
    Rind.X86_64.exec (.xload .paddd d (.op {base := .rcx, disp := off})) s =
      (if tableAligned s.vg off then
      (s.vg.load128 (s.vg.gpr .rcx + BitVec.ofInt 64 off)).map
        (fun w => { s with vg := s.vg.setXmm d (XBinOp.paddd.eval (s.vg.xmm d) w) })
      else none) := by
  unfold tableAligned
  split <;> simp_all [Rind.X86_64.exec, Rind.X86_64.Mem.ea, State.ea]

open Rind.X86_64.Sha256Shaext in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- Execute the shared instruction sequence with the original hash in XMM11/XMM10
and four raw message lanes in XMM14/XMM15/XMM1/XMM12. -/
theorem rounds_ok (s : Rind.X86_64.State) (m h : List (BitVec 32))
    (ha : s.vg.xmm .xmm11 = abef h) (hc : s.vg.xmm .xmm10 = cdgh h)
    (hm0 : XBinOp.pshufb.eval (s.vg.xmm .xmm14) (s.vg.xmm .xmm4) = quad (s2n.msgSchedule m) 0)
    (hm1 : XBinOp.pshufb.eval (s.vg.xmm .xmm15) (s.vg.xmm .xmm4) = quad (s2n.msgSchedule m) 1)
    (hm2 : XBinOp.pshufb.eval (s.vg.xmm .xmm1) (s.vg.xmm .xmm4) = quad (s2n.msgSchedule m) 2)
    (hm3 : XBinOp.pshufb.eval (s.vg.xmm .xmm12) (s.vg.xmm .xmm4) = quad (s2n.msgSchedule m) 3)
    (hk : ∀ d : Int, 0 ≤ d → d < 256 → d % 16 = 0 →
      let a := s.vg.gpr .rcx + BitVec.ofInt 64 d
      a.toNat % 16 = 0 ∧ s.vg.load128 a = some (quad (fun t => s2n.constants[t]!) (d.toNat / 16))) :
    ∃ s', VG.execBlock Rind.X86_64.isa rounds s = some (s',
      (List.range 16).map (fun i => .addr (s.vg.gpr .rcx + BitVec.ofNat 64 (16 * i)))) ∧
      s'.vg.xmm .xmm11 = XBinOp.paddd.eval (abef h) (abef (s2n.compressRounds m h 64)) ∧
      s'.vg.xmm .xmm10 = XBinOp.paddd.eval (cdgh h) (cdgh (s2n.compressRounds m h 64)) := by
  obtain ⟨g, sp, k⟩ := s
  dsimp only at hk ha hc hm0 hm1 hm2 hm3
  have k0 : tableAligned g 0 = true ∧
      g.load128 (g.gpr .rcx + 0#64) = some (quad (fun t => s2n.constants[t]!) 0) :=
    let h := hk 0 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k1 : tableAligned g 16 = true ∧
      g.load128 (g.gpr .rcx + 16#64) = some (quad (fun t => s2n.constants[t]!) 1) :=
    let h := hk 16 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k2 : tableAligned g 32 = true ∧
      g.load128 (g.gpr .rcx + 32#64) = some (quad (fun t => s2n.constants[t]!) 2) :=
    let h := hk 32 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k3 : tableAligned g 48 = true ∧
      g.load128 (g.gpr .rcx + 48#64) = some (quad (fun t => s2n.constants[t]!) 3) :=
    let h := hk 48 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k4 : tableAligned g 64 = true ∧
      g.load128 (g.gpr .rcx + 64#64) = some (quad (fun t => s2n.constants[t]!) 4) :=
    let h := hk 64 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k5 : tableAligned g 80 = true ∧
      g.load128 (g.gpr .rcx + 80#64) = some (quad (fun t => s2n.constants[t]!) 5) :=
    let h := hk 80 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k6 : tableAligned g 96 = true ∧
      g.load128 (g.gpr .rcx + 96#64) = some (quad (fun t => s2n.constants[t]!) 6) :=
    let h := hk 96 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k7 : tableAligned g 112 = true ∧
      g.load128 (g.gpr .rcx + 112#64) = some (quad (fun t => s2n.constants[t]!) 7) :=
    let h := hk 112 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k8 : tableAligned g 128 = true ∧
      g.load128 (g.gpr .rcx + 128#64) = some (quad (fun t => s2n.constants[t]!) 8) :=
    let h := hk 128 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k9 : tableAligned g 144 = true ∧
      g.load128 (g.gpr .rcx + 144#64) = some (quad (fun t => s2n.constants[t]!) 9) :=
    let h := hk 144 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k10 : tableAligned g 160 = true ∧
      g.load128 (g.gpr .rcx + 160#64) = some (quad (fun t => s2n.constants[t]!) 10) :=
    let h := hk 160 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k11 : tableAligned g 176 = true ∧
      g.load128 (g.gpr .rcx + 176#64) = some (quad (fun t => s2n.constants[t]!) 11) :=
    let h := hk 176 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k12 : tableAligned g 192 = true ∧
      g.load128 (g.gpr .rcx + 192#64) = some (quad (fun t => s2n.constants[t]!) 12) :=
    let h := hk 192 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k13 : tableAligned g 208 = true ∧
      g.load128 (g.gpr .rcx + 208#64) = some (quad (fun t => s2n.constants[t]!) 13) :=
    let h := hk 208 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k14 : tableAligned g 224 = true ∧
      g.load128 (g.gpr .rcx + 224#64) = some (quad (fun t => s2n.constants[t]!) 14) :=
    let h := hk 224 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have k15 : tableAligned g 240 = true ∧
      g.load128 (g.gpr .rcx + 240#64) = some (quad (fun t => s2n.constants[t]!) 15) :=
    let h := hk 240 (by decide) (by decide) (by decide)
    ⟨decide_eq_true h.1, h.2⟩
  have hi0 : sha256Rnds2 (abef h) (abef (R m h 2)) (shufDwords (wk m 0) 14) =
      abef (R m h 4) := high_pair m h 0
  have hi1 := high_pair m h 1
  have hi2 := high_pair m h 2
  have hi3 := high_pair m h 3
  have hi4 := high_pair m h 4
  have hi5 := high_pair m h 5
  have hi6 := high_pair m h 6
  have hi7 := high_pair m h 7
  have hi8 := high_pair m h 8
  have hi9 := high_pair m h 9
  have hi10 := high_pair m h 10
  have hi11 := high_pair m h 11
  have hi12 := high_pair m h 12
  have hi13 := high_pair m h 13
  have hi14 := high_pair m h 14
  have hi15 := high_pair m h 15
  have lo0 := low_pair m h 0
  have lo1 := low_pair m h 1
  have lo2 := low_pair m h 2
  have lo3 := low_pair m h 3
  have lo4 := low_pair m h 4
  have lo5 := low_pair m h 5
  have lo6 := low_pair m h 6
  have lo7 := low_pair m h 7
  have lo8 := low_pair m h 8
  have lo9 := low_pair m h 9
  have lo10 := low_pair m h 10
  have lo11 := low_pair m h 11
  have lo12 := low_pair m h 12
  have lo13 := low_pair m h 13
  have lo14 := low_pair m h 14
  simp only [Nat.reduceAdd, Nat.reduceMul] at hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13 hi14 hi15
  simp only [Nat.reduceAdd, Nat.reduceMul] at lo0 lo1 lo2 lo3 lo4 lo5 lo6 lo7 lo8 lo9 lo10 lo11 lo12 lo13 lo14
  have finish := next_cdgh m h 62
  simp only [Nat.reduceAdd] at finish
  simp (config := { decide := true }) only [↓read_k, rounds, VG.execBlock, Rind.X86_64.isa,
    Rind.X86_64.exec, VG.X86_64.exec, XOp.exec, Rind.X86_64.addrs, VG.X86_64.addrs,
    Rind.X86_64.Mem.ea, State.ea, xmm_set, gpr_set, load_set, tableAligned_set, Option.map_some, List.map_nil, List.nil_append,
    List.map_cons, List.cons_append, ↓reduceIte,
    ha, hc, hm0, hm1, hm2, hm3, XBinOp.eval.eq_1,
    first_pair,
    add_constants m 0, add_constants m 1, add_constants m 2, add_constants m 3,
    add_constants m 4, add_constants m 5, add_constants m 6, add_constants m 7,
    add_constants m 8, add_constants m 9, add_constants m 10, add_constants m 11,
    add_constants m 12, add_constants m 13, add_constants m 14, add_constants m 15,
    schedule_eq m 0, schedule_eq m 1, schedule_eq m 2, schedule_eq m 3,
    schedule_eq m 4, schedule_eq m 5, schedule_eq m 6, schedule_eq m 7,
    schedule_eq m 8, schedule_eq m 9, schedule_eq m 10, schedule_eq m 11,
    hi0, hi1, hi2, hi3,
    hi4, hi5, hi6, hi7,
    hi8, hi9, hi10, hi11,
    hi12, hi13, hi14, hi15,
    lo0, lo1, lo2, lo3,
    lo4, lo5, lo6, lo7,
    lo8, lo9, lo10, lo11,
    lo12, lo13, lo14,
    k0.1, k0.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2,
    k4.1, k4.2, k5.1, k5.2, k6.1, k6.2, k7.1, k7.2,
    k8.1, k8.2, k9.1, k9.2, k10.1, k10.2, k11.1, k11.2,
    k12.1, k12.2, k13.1, k13.2, k14.1, k14.2, k15.1, k15.2,
    Nat.reduceAdd, Nat.reduceMul, List.range_succ,
    List.range_zero, BitVec.ofInt_ofNat]
  simp (config := { decide := true }) only [Option.some.injEq, Prod.mk.injEq, and_true,
    exists_eq_left', xmm_set, ↓reduceIte, finish]

private def roundsDest : Rind.X86_64.Instr → Option XReg
  | .vg (.xop (.bin _ d _))
  | .vg (.xop (.pshufd d _ _))
  | .vg (.xop (.palignr d _ _))
  | .vg (.xop (.sha256rnds2 d _))
  | .xload _ d _ => some d
  | _ => none

private theorem vector_step {i : Rind.X86_64.Instr} {d : XReg} {s t : S}
    (hd : roundsDest i = some d) (h : Rind.X86_64.exec i s = some t) :
    ∃ v, t = { s with vg := s.vg.setXmm d v } := by
  cases i <;> try contradiction
  case vg i =>
    cases i <;> try contradiction
    case xop i =>
      cases i <;> try contradiction
      all_goals
        cases hd
        simp only [Rind.X86_64.exec, VG.X86_64.exec, XOp.exec, Option.map_some,
          Option.some.injEq] at h
        exact ⟨_, h.symm⟩
  case xload op r m =>
    cases hd
    simp only [Rind.X86_64.exec] at h
    split at h
    · cases hv : s.vg.load128 (m.ea s.vg) with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, Option.map_some, Option.some.injEq] at h
        exact ⟨_, h.symm⟩
    · contradiction

/-- The round program only changes the low lanes of its declared XMM registers. -/
def roundsClobbers : List XReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

private theorem vector_frame {xs : List Rind.X86_64.Instr} {s t : S} {trace : List VG.Leak}
    (hx : ∀ i ∈ xs, ∃ d ∈ roundsClobbers, roundsDest i = some d)
    (h : VG.execBlock I xs s = some (t, trace)) :
    t = { s with vg := { s.vg with xmm := t.vg.xmm } } ∧
      ∀ r ∉ roundsClobbers, t.vg.xmm r = s.vg.xmm r := by
  induction xs generalizing s trace with
  | nil =>
    cases h
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨d, hd, hdi⟩ := hx i (List.mem_cons_self)
    simp only [VG.execBlock, I, Rind.X86_64.isa] at h
    cases hi : Rind.X86_64.exec i s with
    | none => simp [hi] at h
    | some u =>
      simp only [hi] at h
      change (VG.execBlock I is u).map
        (fun p => (p.1, (Rind.X86_64.addrs i s).map VG.Leak.addr ++ p.2)) = some (t, trace) at h
      cases hu : VG.execBlock I is u with
      | none => simp [hu] at h
      | some pair =>
        obtain ⟨out, rest⟩ := pair
        simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        obtain ⟨hf, hr⟩ := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)) hu
        obtain ⟨v, rfl⟩ := vector_step hdi hi
        exact ⟨hf, fun r hn => (hr r hn).trans (by simp [xmm_set, show r ≠ d from fun e => hn (e ▸ hd)])⟩

open Rind.X86_64.Sha256Shaext in
/-- Shared rounds preserve memory, scalar registers, flags and all vectors
outside the SHA-NI clobber set. -/
theorem rounds_frame {s t : Rind.X86_64.State} {trace : List VG.Leak}
    (h : VG.execBlock Rind.X86_64.isa rounds s = some (t, trace)) :
    t = { s with vg := { s.vg with xmm := t.vg.xmm } } ∧
      ∀ r ∉ roundsClobbers, t.vg.xmm r = s.vg.xmm r := by
  apply vector_frame (xs := rounds) ?_ h
  have checked : rounds.all (fun i => (roundsDest i).any (roundsClobbers.contains ·)) = true := by
    decide +kernel
  intro i hi
  have hc := List.all_eq_true.mp checked i hi
  cases hd : roundsDest i with
  | none => simp [hd] at hc
  | some d => exact ⟨d, by simpa [hd] using hc, rfl⟩

/-- The words the emitted table starts with are the spec's round constants. -/
theorem table_constants : Rind.Sha256.table = s2n.constants := rfl

/-- Swap the four bytes within a dword. -/
def swapWord (x : BitVec 32) : BitVec 32 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8

set_option maxHeartbeats 1000000 in
/-- PSHUFB with the table mask swaps bytes within each message word. -/
theorem shuffle_words (a b c d : BitVec 32) :
    XBinOp.pshufb.eval (ofDwords a b c d) Rind.X86_64.Sha256Shaext.swapMask =
      ofDwords (swapWord a) (swapWord b) (swapWord c) (swapWord d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp only [↓append_bit, XBinOp.eval, Rind.X86_64.Sha256Shaext.swapMask, ofBytes, byte, ofDwords,
      swapWord, ↓BitVec.getLsbD_extractLsb', Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT,
      BitVec.reduceToNat, decide_true, Bool.true_and, Nat.reduceSub, ↓reduceIte, BitVec.reduceGetLsb,
      BitVec.reduceExtractLsb', BitVec.reduceAppend, BitVec.msb_eq_getLsbD_last, Bool.false_eq_true]

/-! ## One iteration of the counted loop -/

private def afterAdd (s : State) : State :=
  let p := s.gpr .rsi
  let q := p + 64
  (arithFlags s q (2 ^ 64 ≤ p.toNat + 64) (addOverflow p 64 q)).setReg .rsi q

private def afterSub (s : State) : State :=
  let n := s.gpr .rdx
  let q := n - 1
  (arithFlags s q (n.toNat < 1) (subOverflow n 1 q)).setReg .rdx q

private def withMsg (s : State) (x0 x1 x2 x3 : BitVec 128) : State :=
  (((s.setXmm .xmm14 x0).setXmm .xmm15 x1).setXmm .xmm1 x2).setXmm .xmm12 x3

open Rind.X86_64.Sha256Shaext in
private theorem loadBlock_ok (s : S) (x0 x1 x2 x3 : BitVec 128)
    (h0 : s.vg.load128 (s.vg.gpr .rsi + 0#64) = some x0)
    (h1 : s.vg.load128 (s.vg.gpr .rsi + 16#64) = some x1)
    (h2 : s.vg.load128 (s.vg.gpr .rsi + 32#64) = some x2)
    (h3 : s.vg.load128 (s.vg.gpr .rsi + 48#64) = some x3) :
    VG.execBlock I loadBlock s =
      some ({ s with vg := afterAdd (withMsg s.vg x0 x1 x2 x3) },
        [VG.Leak.addr (s.vg.gpr .rsi + 0#64), .addr (s.vg.gpr .rsi + 16#64),
          .addr (s.vg.gpr .rsi + 32#64), .addr (s.vg.gpr .rsi + 48#64)]) := by
  simp only [loadBlock, VG.execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec,
    VG.X86_64.addrs, Rind.X86_64.addrs, State.ea, BitVec.ofInt_ofNat, gpr_set, load_set,
    h0, h1, h2, h3, Option.map_some, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, srcAddrs]
  rfl

private theorem countdown_ok (s : S) :
    VG.execBlock I [.vg (.alu .sub .rdx (.imm 1))] s =
      some ({ s with vg := afterSub s.vg }, []) := rfl

private theorem countdown_branch (s : S) :
    I.eval (.vg .ne) { s with vg := afterSub s.vg } =
      some (decide (s.vg.gpr .rdx - 1 ≠ 0)) := by
  change some (!(s.vg.gpr .rdx - 1 == 0)) = _
  simp [Bool.beq_eq_decide_eq]

private theorem block_abef (m h : List (BitVec 32)) :
    XBinOp.paddd.eval (abef h) (abef (R m h 64)) = abef (s2n.block m h) := by
  simp only [XBinOp.eval, abef, s2n.block, dword_pack0, dword_pack1, dword_pack2,
    dword_pack3, List.getElem!_cons_zero, List.getElem!_cons_succ]
  congr 1 <;> exact BitVec.add_comm _ _

private theorem block_cdgh (m h : List (BitVec 32)) :
    XBinOp.paddd.eval (cdgh h) (cdgh (R m h 64)) = cdgh (s2n.block m h) := by
  simp only [XBinOp.eval, cdgh, s2n.block, dword_pack0, dword_pack1, dword_pack2,
    dword_pack3, List.getElem!_cons_zero, List.getElem!_cons_succ]
  congr 1 <;> exact BitVec.add_comm _ _

def KReady (s : S) : Prop :=
  ∀ d : Int, 0 ≤ d → d < 256 → d % 16 = 0 →
      let a := s.vg.gpr .rcx + BitVec.ofInt 64 d
      a.toNat % 16 = 0 ∧ s.vg.load128 a = some (quad (fun t => s2n.constants[t]!) (d.toNat / 16))

private def laneAt (s : S) (i : Nat) : VG.Addr := s.vg.gpr .rsi + BitVec.ofNat 64 (16 * i)

def message (x : Nat → BitVec 128) : List (BitVec 32) :=
  List.ofFn (fun i : Fin 16 => swapWord (dword (x (i.val / 4)) (i.val % 4)))

private theorem msg_lane (x : Nat → BitVec 128) (i : Nat) (hi : i < 4) :
    XBinOp.pshufb.eval (x i) Rind.X86_64.Sha256Shaext.swapMask =
      quad (s2n.msgSchedule (message x)) i := by
  have pack (v : BitVec 128) : v = ofDwords (dword v 0) (dword v 1) (dword v 2) (dword v 3) := by
    simp only [dword, ofDwords]; bv_decide
  conv_lhs => rw [pack (x i)]
  rw [shuffle_words]
  have hWord (j : Nat) (hj : j < 4) :
      s2n.msgSchedule (message x) (4 * i + j) = swapWord (dword (x i) j) := by
    have h : 4 * i + j < 16 := by omega
    rw [s2n.msgSchedule_lt _ h]
    unfold message
    rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using h), List.getElem_ofFn]
    simp only [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]
  have h0 := hWord 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [quad, h0, hWord 1 (by decide), hWord 2 (by decide), hWord 3 (by decide)]

open Rind.X86_64.Sha256Shaext in
private theorem body_ok (s : S) (x : Nat → BitVec 128) (h : List (BitVec 32))
    (hmsg : ∀ j < 4, s.vg.load128 (laneAt s j) = some (x j))
    (hk : KReady s) (hm : s.vg.xmm .xmm4 = swapMask)
    (ha : s.vg.xmm .xmm11 = abef h) (hc : s.vg.xmm .xmm10 = cdgh h) :
    ∃ trace t, VG.Exec I (.block (loadBlock ++ rounds ++ [.vg (.alu .sub .rdx (.imm 1))])) s trace t ∧
      t.vg.xmm .xmm11 = abef (s2n.block (message x) h) ∧
      t.vg.xmm .xmm10 = cdgh (s2n.block (message x) h) ∧
      I.eval (.vg .ne) t = some (decide (s.vg.gpr .rdx - 1 ≠ 0)) ∧
      t = { s with vg := { afterSub (afterAdd s.vg) with xmm := t.vg.xmm } } ∧
      ∀ q ∉ roundsClobbers, t.vg.xmm q = s.vg.xmm q := by
  let g := afterAdd (withMsg s.vg (x 0) (x 1) (x 2) (x 3))
  let u : S := { s with vg := g }
  have hload := loadBlock_ok s (x 0) (x 1) (x 2) (x 3)
    (hmsg 0 (by decide)) (hmsg 1 (by decide)) (hmsg 2 (by decide)) (hmsg 3 (by decide))
  have a : u.vg.xmm .xmm11 = abef h := ha
  have c : u.vg.xmm .xmm10 = cdgh h := hc
  have m4 : u.vg.xmm .xmm4 = swapMask := hm
  obtain ⟨v, hr, a', c'⟩ := rounds_ok u (message x) h a c
    (by rw [m4]; exact msg_lane x 0 (by decide))
    (by rw [m4]; exact msg_lane x 1 (by decide))
    (by rw [m4]; exact msg_lane x 2 (by decide))
    (by rw [m4]; exact msg_lane x 3 (by decide))
    hk
  obtain ⟨hf, hvc⟩ := rounds_frame hr
  have cnt : v.vg.gpr .rdx = s.vg.gpr .rdx := by rw [hf]; rfl
  let t : S := { v with vg := afterSub v.vg }
  let trace := [VG.Leak.addr (s.vg.gpr .rsi + 0#64), .addr (s.vg.gpr .rsi + 16#64),
    .addr (s.vg.gpr .rsi + 32#64), .addr (s.vg.gpr .rsi + 48#64)] ++
    (List.range 16).map (fun i => .addr (u.vg.gpr .rcx + BitVec.ofNat 64 (16 * i)))
  refine ⟨trace, t, VG.Exec.block ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, rind.asm.execBlock_append, hload]
    simp only [Option.bind_some]
    have hex := rind.asm.execBlock_append (M := I) rounds [.vg (.alu .sub .rdx (.imm 1))] u
    rw [hr, Option.bind_some, countdown_ok, Option.map_some, List.append_nil] at hex
    change (VG.execBlock I (rounds ++ [.vg (.alu .sub .rdx (.imm 1))]) u).map _ = _
    rw [hex]
    rfl
  · exact a'.trans (block_abef _ _)
  · exact c'.trans (block_cdgh _ _)
  · rw [← cnt]
    exact countdown_branch v
  · change { v with vg := afterSub v.vg } = _
    conv_lhs => rw [hf]
    conv_rhs => rw [show t.vg.xmm = v.vg.xmm from rfl]
    rfl
  · intro q hq
    change v.vg.xmm q = _
    rw [hvc q hq]
    have hn (r : XReg) (hm : r ∈ roundsClobbers) : q ≠ r := fun e => hq (e ▸ hm)
    change (withMsg s.vg (x 0) (x 1) (x 2) (x 3)).xmm q = s.vg.xmm q
    simp only [withMsg, xmm_set, ite_eq_right (hn .xmm14 (by decide)), ite_eq_right (hn .xmm15 (by decide)),
      ite_eq_right (hn .xmm1 (by decide)), ite_eq_right (hn .xmm12 (by decide))]

def stateWords (a b : BitVec 128) : List (BitVec 32) :=
  [dword a 0, dword a 1, dword a 2, dword a 3, dword b 0, dword b 1, dword b 2, dword b 3]

private def first4 (h : List (BitVec 32)) : BitVec 128 :=
  ofDwords h[0]! h[1]! h[2]! h[3]!

private def last4 (h : List (BitVec 32)) : BitVec 128 :=
  ofDwords h[4]! h[5]! h[6]! h[7]!

set_option maxHeartbeats 1000000 in
private theorem pack_abef (a b : BitVec 128) :
    alignRight (shufDwords a 177) (shufDwords b 27) 8 = abef (stateWords a b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp only [↓append_bit, alignRight, shufDwords, abef, stateWords, ofDwords, dword,
      ↓BitVec.getLsbD_extractLsb', Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, BitVec.reduceToNat,
      decide_true, Bool.true_and, ↓BitVec.getLsbD_ushiftRight, Nat.reduceSub, ↓reduceIte,
      BitVec.reduceExtractLsb', List.getElem!_cons_zero, List.getElem!_cons_succ]

set_option maxHeartbeats 1000000 in
private theorem pack_cdgh (a b : BitVec 128) :
    blendWords (shufDwords b 27) (shufDwords a 177) 240 = cdgh (stateWords a b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp only [↓append_bit, blendWords, shufDwords, cdgh, stateWords, ofDwords, dword, ofWords, word,
      ↓BitVec.getLsbD_extractLsb', Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, BitVec.reduceToNat,
      decide_true, Bool.true_and, Nat.reduceSub, ↓reduceIte, BitVec.reduceGetLsb,
      BitVec.reduceExtractLsb', List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.false_eq_true]

set_option maxHeartbeats 1000000 in
private theorem unpack_first (h : List (BitVec 32)) :
    blendWords (shufDwords (abef h) 27) (shufDwords (cdgh h) 177) 240 = first4 h := by
  unfold abef cdgh first4
  generalize h[0]! = a, h[1]! = b, h[2]! = c, h[3]! = d,
    h[4]! = e, h[5]! = f, h[6]! = g, h[7]! = k
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp only [↓append_bit, blendWords, shufDwords, ofDwords, dword, ofWords, word,
      ↓BitVec.getLsbD_extractLsb', Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, BitVec.reduceToNat,
      decide_true, Bool.true_and, Nat.reduceSub, ↓reduceIte, BitVec.reduceGetLsb,
      BitVec.reduceExtractLsb', Bool.false_eq_true]

set_option maxHeartbeats 1000000 in
private theorem unpack_last (h : List (BitVec 32)) :
    alignRight (shufDwords (cdgh h) 177) (shufDwords (abef h) 27) 8 = last4 h := by
  unfold abef cdgh last4
  generalize h[0]! = a, h[1]! = b, h[2]! = c, h[3]! = d,
    h[4]! = e, h[5]! = f, h[6]! = g, h[7]! = k
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp only [↓append_bit, alignRight, shufDwords, ofDwords, dword, ↓BitVec.getLsbD_extractLsb',
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, BitVec.reduceToNat, decide_true, Bool.true_and,
      ↓BitVec.getLsbD_ushiftRight, Nat.reduceSub, ↓reduceIte, BitVec.reduceExtractLsb']

private def withHash (s : State) (a b : BitVec 128) : State :=
  let h := stateWords a b
  let g := (s.setXmm .xmm0 a).setXmm .xmm1 b
  let g := (g.setXmm .xmm0 (shufDwords a 177)).setXmm .xmm10 (shufDwords b 27)
  ((g.setXmm .xmm11 (shufDwords a 177)).setXmm .xmm11 (abef h)).setXmm .xmm10 (cdgh h)

private def afterTest (s : State) : State := arithFlags s (s.gpr .rdx) false false

open Rind.X86_64.Sha256Shaext in
private theorem loadState_ok (s : S) (a b : BitVec 128)
    (ha : s.vg.load128 (s.vg.gpr .rdi + 0#64) = some a)
    (hb : s.vg.load128 (s.vg.gpr .rdi + 16#64) = some b) :
    VG.Exec I (.block loadState) s
      [.addr (s.vg.gpr .rdi + 0#64), .addr (s.vg.gpr .rdi + 16#64)]
      { s with vg := afterTest (withHash s.vg a b) } := by
  apply VG.Exec.block
  simp (config := { decide := true }) only [loadState, VG.execBlock, I, Rind.X86_64.isa,
    Rind.X86_64.exec, VG.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, State.ea,
    BitVec.ofInt_ofNat, ha, hb, gpr_set, load_set, xmm_set, ↓reduceIte, XOp.exec,
    Option.map_some, XBinOp.eval.eq_1, pack_abef, pack_cdgh, execAlu, readSrc, srcAddrs,
    Option.bind_some, BitVec.and_self, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rfl

open Rind.X86_64.Sha256Shaext in
private theorem loadMask_ok (s : S)
    (ha : tableAligned s.vg 256 = true)
    (hm : s.vg.load128 (s.vg.gpr .rcx + 256#64) = some swapMask) :
    VG.Exec I (.block [.xload .movdqa .xmm4 (.op { base := .rcx, disp := 256 })]) s
      [.addr (s.vg.gpr .rcx + 256#64)] { s with vg := s.vg.setXmm .xmm4 swapMask } := by
  have h : Rind.X86_64.exec (.xload .movdqa .xmm4 (.op { base := .rcx, disp := 256 })) s =
      (if tableAligned s.vg 256 then (s.vg.load128 (s.vg.gpr .rcx + 256#64)).map
        (fun w => { s with vg := s.vg.setXmm .xmm4 w }) else none) := by
    unfold tableAligned
    split <;> simp_all [Rind.X86_64.exec, Rind.X86_64.Mem.ea, State.ea, XBinOp.eval]
  apply VG.Exec.block
  simp only [VG.execBlock, I, Rind.X86_64.isa, h, ha, hm, ↓reduceIte, Option.map_some,
    Rind.X86_64.addrs, Rind.X86_64.Mem.ea, State.ea, BitVec.ofInt_ofNat, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]

private def withUnpacked (s : State) (h : List (BitVec 32)) : State :=
  let a := shufDwords (abef h) 27
  let g := (s.setXmm .xmm0 a).setXmm .xmm1 (shufDwords (cdgh h) 177)
  ((g.setXmm .xmm2 a).setXmm .xmm2 (first4 h)).setXmm .xmm1 (last4 h)

private def storeHash (s : State) (h : List (BitVec 32)) : VG.Mem :=
  (s.mem.writeW (s.gpr .rdi + 0#64) (first4 h)).writeW (s.gpr .rdi + 16#64) (last4 h)

open Rind.X86_64.Sha256Shaext in
private theorem storeState_ok (s : S) (h : List (BitVec 32))
    (ha : s.vg.xmm .xmm11 = abef h) (hc : s.vg.xmm .xmm10 = cdgh h)
    (h0 : VG.InRegions s.vg.wr (s.vg.gpr .rdi + 0#64) 16)
    (h1 : VG.InRegions s.vg.wr (s.vg.gpr .rdi + 16#64) 16) :
    VG.Exec I (.block storeState) s
      [.addr (s.vg.gpr .rdi + 0#64), .addr (s.vg.gpr .rdi + 16#64)]
      { s with vg := { withUnpacked s.vg h with mem := storeHash s.vg h } } := by
  apply VG.Exec.block
  simp (config := { decide := true }) only [storeState, VG.execBlock, I, Rind.X86_64.isa,
    Rind.X86_64.exec, VG.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, State.ea,
    BitVec.ofInt_ofNat, ↓reduceIte, XOp.exec, State.setXmm, State.store128,
    Option.map_some, XBinOp.eval.eq_1, ha, hc, unpack_first, unpack_last,
    h0, h1, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rfl

/-! ## The counted loop and wrapper contract -/

def count (s : S) : Nat := (s.vg.gpr .rdx).toNat

def blockAddr (s : S) (i j : Nat) : VG.Addr :=
  s.vg.gpr .rsi + BitVec.ofNat 64 (64 * i + 16 * j)

def rawLane (s : S) (i j : Nat) : BitVec 128 :=
  s.vg.mem.readW (blockAddr s i j) 128

def inputHash (s : S) : List (BitVec 32) :=
  stateWords (s.vg.mem.readW (s.vg.gpr .rdi + 0#64) 128)
    (s.vg.mem.readW (s.vg.gpr .rdi + 16#64) 128)

def inputBlocks (s : S) (i : Nat) : List (BitVec 32) :=
  message (rawLane s i)

def hashAfter (s : S) (j : Nat) : List (BitVec 32) :=
  s2n.hashBlocks (inputBlocks s) (inputHash s) j

def clobbers : List XReg := .xmm4 :: roundsClobbers

def kept (s : S) :=
  (s.lo, s.k, s.vg.ymmHi, s.vg.zmmHi, s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr,
    s.vg.rd, s.vg.wr, s.vg.unknowns, s.vg.syms)

private structure Live (entry s : S) (j : Nat) : Prop where
  ptr : s.vg.gpr .rsi = entry.vg.gpr .rsi + BitVec.ofNat 64 (64 * j)
  cnt : s.vg.gpr .rdx = BitVec.ofNat 64 (count entry - j)
  gpr : ∀ r, r ≠ .rsi → r ≠ .rdx → s.vg.gpr r = entry.vg.gpr r
  xmm : ∀ r ∉ clobbers, s.vg.xmm r = entry.vg.xmm r
  keep : kept s = kept entry
  mem : s.vg.mem = entry.vg.mem
  ab : s.vg.xmm .xmm11 = abef (hashAfter entry j)
  cd : s.vg.xmm .xmm10 = cdgh (hashAfter entry j)

private theorem Live.rd {e s j} (l : Live e s j) : s.vg.rd = e.vg.rd :=
  congrArg (fun x => x.2.2.2.2.2.2.2.1) l.keep

private theorem Live.wr {e s j} (l : Live e s j) : s.vg.wr = e.vg.wr :=
  congrArg (fun x => x.2.2.2.2.2.2.2.2.1) l.keep

open Rind.X86_64.Sha256Shaext in
private theorem Live.step {e s : S} {j : Nat} (l : Live e s j) (hn : j < count e)
    (hd : ∀ i < count e, ∀ k < 4, VG.InRegions (e.vg.rd ++ e.vg.wr) (blockAddr e i k) 16)
    (hk : KReady e) (hm : s.vg.xmm .xmm4 = swapMask) :
    ∃ trace t, VG.Exec I (.block (loadBlock ++ rounds ++ [.vg (.alu .sub .rdx (.imm 1))])) s trace t ∧
      I.eval (.vg .ne) t = some (decide (j + 1 < count e)) ∧
      Live e t (j + 1) ∧ t.vg.xmm .xmm4 = swapMask := by
  have hs (i : Nat) : laneAt s i = blockAddr e j i := by
    rw [laneAt, blockAddr, l.ptr, BitVec.add_assoc, BitVec.ofNat_add]
  have hread (i : Nat) (hi : i < 4) : s.vg.load128 (laneAt s i) = some (rawLane e j i) := by
    have h := hd j hn i hi
    simp only [State.load128, hs, l.rd, l.wr, l.mem, rawLane, ite_eq_left h]
  have hrcx := l.gpr .rcx (by decide) (by decide)
  have hkr : KReady s := by simpa only [KReady, State.load128, hrcx, l.rd, l.wr, l.mem] using hk
  obtain ⟨trace, t, hrun, ha, hc, hcnd, hf, hv⟩ :=
    body_ok s (rawLane e j) (hashAfter e j) hread hkr hm l.ab l.cd
  have hlt : count e < 2 ^ 64 := (e.vg.gpr .rdx).isLt
  have hsub : s.vg.gpr .rdx - 1 = BitVec.ofNat 64 (count e - (j + 1)) := by
    rw [l.cnt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    omega
  have hdlt : count e - (j + 1) < 2 ^ 64 := by omega
  have hz : (s.vg.gpr .rdx - 1 ≠ 0) = (j + 1 < count e) := by
    rw [hsub]
    have he : BitVec.ofNat 64 (count e - (j + 1)) = 0 ↔ count e - (j + 1) = 0 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdlt]
      rfl
    apply propext
    simp only [ne_eq, he]
    omega
  refine ⟨trace, t, hrun, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ha, hc⟩, ?_⟩
  · simpa only [hz] using hcnd
  · rw [hf]
    change s.vg.gpr .rsi + 64#64 = _
    rw [l.ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [hf]
    exact hsub
  · intro r hr hd
    rw [hf]
    simpa only [afterSub, afterAdd, VG.X86_64.State.setReg, arithFlags,
      VG.X86_64.State.setFlags, ite_eq_right hr, ite_eq_right hd] using l.gpr r hr hd
  · intro r hr
    have hr' : r ∉ roundsClobbers := fun h => hr (List.mem_cons_of_mem _ h)
    exact (hv r hr').trans (l.xmm r hr)
  · rw [hf]
    exact l.keep
  · rw [hf]
    exact l.mem
  · exact (hv _ (by decide)).trans hm

open Rind.X86_64.Sha256Shaext in
private theorem loop_ok (e : S)
    (hd : ∀ i < count e, ∀ k < 4, VG.InRegions (e.vg.rd ++ e.vg.wr) (blockAddr e i k) 16)
    (hk : KReady e) :
    ∀ m j (s : S), j + (m + 1) = count e → Live e s j → s.vg.xmm .xmm4 = swapMask →
      ∃ trace t, VG.Exec I
        (.loop (.block (loadBlock ++ rounds ++ [.vg (.alu .sub .rdx (.imm 1))])) (.vg .ne))
        s trace t ∧ Live e t (count e) := by
  intro m
  induction m with
  | zero =>
    intro j s hn hl hm
    obtain ⟨trace, t, hr, hb, ht, _⟩ := hl.step (by omega) hd hk hm
    refine ⟨_, t, VG.Exec.loopExit hr (by simpa [show ¬j + 1 < count e by omega] using hb), ?_⟩
    simpa only [show j + 1 = count e by omega] using ht
  | succ m ih =>
    intro j s hn hl hm
    obtain ⟨trace, t, hr, hb, ht, hmt⟩ := hl.step (by omega) hd hk hm
    obtain ⟨rest, u, hu, hlu⟩ := ih (j + 1) t (by omega) ht hmt
    exact ⟨_, u, VG.Exec.loopNext hr (by simpa [show j + 1 < count e by omega] using hb) hu, hlu⟩

/-- The two writable hash lanes, the padded table at RCX and the counted
message lanes. The count is the natural value of the 64-bit RDX. Code and
data are separate in the structured ISA. The Rust wrapper owns the state. -/
structure Pre (s : Rind.X86_64.State) : Prop where
  out0 : VG.InRegions s.vg.wr (s.vg.gpr .rdi + 0#64) 16
  out1 : VG.InRegions s.vg.wr (s.vg.gpr .rdi + 16#64) 16
  data : ∀ i < count s, ∀ j < 4, VG.InRegions (s.vg.rd ++ s.vg.wr) (blockAddr s i j) 16
  constants : KReady s
  alignMask : (s.vg.gpr .rcx + 256#64).toNat % 16 = 0
  mask : s.vg.load128 (s.vg.gpr .rcx + 256#64) = some Rind.X86_64.Sha256Shaext.swapMask

/-- The compressed state and the inline block's register and memory frame. -/
structure Post (s t : Rind.X86_64.State) : Prop where
  gpr : ∀ r, r ≠ .rsi → r ≠ .rdx → t.vg.gpr r = s.vg.gpr r
  xmm : ∀ r ∉ clobbers, t.vg.xmm r = s.vg.xmm r
  keep : kept t = kept s
  mem : ∀ a, ¬ VG.Region.Contains ⟨s.vg.gpr .rdi, 32⟩ a 1 → t.vg.mem a = s.vg.mem a
  result : inputHash t = (List.range 8).map
    (fun i => (s2n.hashBlocks (inputBlocks s) (inputHash s) (count s))[i]!)

private theorem write_frame (g : State) (h : List (BitVec 32)) (a : VG.Addr)
    (hOut : ¬ VG.Region.Contains ⟨g.gpr .rdi, 32⟩ a 1) : storeHash g h a = g.mem a := by
  simp only [VG.Region.Contains] at hOut
  have h0 : 16 ≤ (a - (g.gpr .rdi + 0#64)).toNat := by
    simp only [BitVec.add_zero]
    omega
  have h1 : 16 ≤ (a - (g.gpr .rdi + 16#64)).toNat := by
    have h : 32 ≤ (a - g.gpr .rdi).toNat := by omega
    bv_omega
  simp only [storeHash, VG.Mem.writeW]
  rw [rind.asm.write_other _ _ _ _ _ h1, rind.asm.write_other _ _ _ _ _ h0]

private theorem read_result (g : State) (h : List (BitVec 32)) :
    let s : S := ⟨{ g with mem := storeHash g h }, 0, fun _ => 0⟩
    inputHash s = (List.range 8).map (fun i => h[i]!) := by
  let p := g.gpr .rdi + 0#64
  let q := g.gpr .rdi + 16#64
  have apart : VG.Mem.Sep p 16 q 16 := by
    intro a ha hb
    simp only [q, p] at ha hb
    bv_omega
  change stateWords ((storeHash g h).readW p 128) ((storeHash g h).readW q 128) = _
  rw [storeHash, VG.Mem.readW_writeW_sep apart (by decide),
    VG.Mem.readW_writeW_self g.mem p 16 (first4 h) (by decide),
    VG.Mem.readW_writeW_self _ q 16 (last4 h) (by decide)]
  simp only [stateWords, first4, last4, dword_pack0, dword_pack1, dword_pack2, dword_pack3]
  rfl

private theorem head_branch (s : S) (a b : BitVec 128) :
    I.eval (.vg .e) { s with vg := afterTest (withHash s.vg a b) } =
      some (decide (count s = 0)) := by
  change some (s.vg.gpr .rdx == 0#64) = _
  simp only [Bool.beq_eq_decide_eq, count, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  rfl

private theorem headLive (s : S) (a b : BitVec 128) (hh : stateWords a b = inputHash s) :
    Live s { s with vg := afterTest (withHash s.vg a b) } 0 := by
  constructor
  · change s.vg.gpr .rsi = s.vg.gpr .rsi + 0#64
    rw [BitVec.add_zero]
  · change s.vg.gpr .rdx = BitVec.ofNat 64 (s.vg.gpr .rdx).toNat
    simp
  · exact fun _ _ _ => rfl
  · intro r hr
    have hn (q : XReg) (hq : q ∈ clobbers) : r ≠ q := fun e => hr (e ▸ hq)
    simp only [afterTest, withHash, arithFlags, VG.X86_64.State.setFlags, xmm_set,
      ite_eq_right (hn .xmm0 (by decide)), ite_eq_right (hn .xmm1 (by decide)),
      ite_eq_right (hn .xmm10 (by decide)), ite_eq_right (hn .xmm11 (by decide))]
  · simp only [kept, afterTest, withHash, arithFlags, VG.X86_64.State.setFlags, State.setXmm]
  · simp only [afterTest, withHash, arithFlags, VG.X86_64.State.setFlags, State.setXmm]
  · have hx : (withHash s.vg a b).xmm .xmm11 = abef (stateWords a b) := rfl
    exact hx.trans (congrArg abef hh)
  · have hx : (withHash s.vg a b).xmm .xmm10 = cdgh (stateWords a b) := rfl
    exact hx.trans (congrArg cdgh hh)

private theorem maskLive {s t : S} (h : Live s t 0) :
    Live s { t with vg := t.vg.setXmm .xmm4 Rind.X86_64.Sha256Shaext.swapMask } 0 := by
  refine ⟨h.ptr, h.cnt, h.gpr, ?_, h.keep, h.mem, h.ab, h.cd⟩
  intro r hr
  simp only [xmm_set, ite_eq_right (show r ≠ .xmm4 from fun e => hr (e ▸ (by decide : .xmm4 ∈ clobbers)))]
  exact h.xmm r hr

open Rind.X86_64.Sha256Shaext in
set_option maxHeartbeats 1200000 in
/-- Every block count, including zero, gives the SHA-256 compression result
and changes only the inline block's declared registers, flags and output. -/
theorem correct (s : Rind.X86_64.State) (p : Pre s) :
    ∃ trace t, VG.Exec Rind.X86_64.isa compress s trace t ∧ Post s t := by
  let a := s.vg.mem.readW (s.vg.gpr .rdi + 0#64) 128
  let b := s.vg.mem.readW (s.vg.gpr .rdi + 16#64) 128
  let u : S := { s with vg := afterTest (withHash s.vg a b) }
  have hread0 : s.vg.load128 (s.vg.gpr .rdi + 0#64) = some a := by
    have hr : VG.InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi + 0#64) 16 := by
      obtain ⟨r, hr, h⟩ := p.out0
      exact ⟨r, List.mem_append_right _ hr, h⟩
    simp only [State.load128, ite_eq_left hr, a]
  have hread1 : s.vg.load128 (s.vg.gpr .rdi + 16#64) = some b := by
    have hr : VG.InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi + 16#64) 16 := by
      obtain ⟨r, hr, h⟩ := p.out1
      exact ⟨r, List.mem_append_right _ hr, h⟩
    simp only [State.load128, ite_eq_left hr, b]
  have hhead := loadState_ok s a b hread0 hread1
  have hb := head_branch s a b
  have hl : Live s u 0 := headLive s a b rfl
  have middle : ∃ trace t, VG.Exec I
      (.ite (.vg .e) (.block []) (.seq
        (.block [.xload .movdqa .xmm4 (.op {base := .rcx, disp := 256})])
        (.loop (.block (loadBlock ++ rounds ++ [.vg (.alu .sub .rdx (.imm 1))])) (.vg .ne))))
      u trace t ∧ Live s t (count s) := by
    cases hn : count s with
    | zero =>
      refine ⟨_, u, VG.Exec.iteT ?_ (VG.Exec.block (is := []) rfl), ?_⟩
      · simpa only [hn, decide_true] using hb
      · simpa only [hn] using hl
    | succ n =>
      let v : S := { u with vg := u.vg.setXmm .xmm4 swapMask }
      have hrcx := hl.gpr .rcx (by decide) (by decide)
      have hAlign : tableAligned u.vg 256 = true := by
        simpa only [tableAligned, hrcx, BitVec.ofInt_ofNat] using (decide_eq_true p.alignMask)
      have hMask : u.vg.load128 (u.vg.gpr .rcx + 256#64) = some swapMask := by
        simpa only [State.load128, hrcx, hl.rd, hl.wr, hl.mem] using p.mask
      have hmask := loadMask_ok u hAlign hMask
      obtain ⟨trace, t, ht, hlt⟩ :=
        loop_ok s p.data p.constants n 0 v (by simp [hn]) (maskLive hl) rfl
      exact ⟨_, t, VG.Exec.iteF (by simpa [hn] using hb) (VG.Exec.seq hmask ht), by simpa only [hn] using hlt⟩
  obtain ⟨trace, t, hmid, hlt⟩ := middle
  have hp := hlt.gpr .rdi (by decide) (by decide)
  let h := hashAfter s (count s)
  let out : S := { t with vg := { withUnpacked t.vg h with mem := storeHash t.vg h } }
  have htail := storeState_ok t h hlt.ab hlt.cd (by simpa only [hlt.wr, hp] using p.out0)
    (by simpa only [hlt.wr, hp] using p.out1)
  refine ⟨_, out, VG.Exec.seq hhead (VG.Exec.seq hmid htail), ⟨hlt.gpr, ?_, hlt.keep, ?_, ?_⟩⟩
  · intro r hr
    have hn (q : XReg) (hq : q ∈ clobbers) : r ≠ q := fun e => hr (e ▸ hq)
    change (withUnpacked t.vg h).xmm r = _
    simp only [withUnpacked, xmm_set, ite_eq_right (hn .xmm0 (by decide)),
      ite_eq_right (hn .xmm1 (by decide)), ite_eq_right (hn .xmm2 (by decide))]
    exact hlt.xmm r hr
  · intro x hx
    change storeHash t.vg h x = s.vg.mem x
    rw [write_frame _ _ _ (by rwa [hp]), hlt.mem]
  · exact read_result t.vg h

/-- The state, message and table addresses and the block count determine
the branch and address trace. All memory and vector registers may differ. -/
theorem compress_constant_time :
    VG.ConstantTime Rind.X86_64.isa (fun _ => True)
      (taint.Agree [] (taint.entry [.rdi, .rsi, .rdx, .rcx]))
      Rind.X86_64.Sha256Shaext.compress :=
  taint.constantTime_of_regs (by decide +kernel)

/-- The four public assembly input registers. -/
def Pub (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
    s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx

open VG in
theorem constant_time :
    ConstantTime Rind.X86_64.isa Pre Pub Rind.X86_64.Sha256Shaext.compress := by
  intro s t tr tr' out out' _ _ hp hrun hrun'
  have agree : taint.Agree [] (taint.entry [.rdi, .rsi, .rdx, .rcx]) s t := by
    refine taint.Agree.of_agreeV ⟨?_, by intro h; contradiction, by intro h; contradiction, by simp⟩ rfl
    intro r hr
    obtain ⟨hdi, hsi, hdx, hcx⟩ := hp
    cases r <;> first | exact hdi | exact hsi | exact hdx | exact hcx | contradiction
  exact compress_constant_time s t tr tr' out out' trivial trivial agree hrun hrun'

open Rind.X86_64.Sha256Shaext in
/-- One block of zeros, beside the table at address 0. -/
def witness : S :=
  ⟨{ gpr := fun r => match r with | .rdi => 512 | .rsi => 1024 | .rdx => 1 | _ => 0,
      cf := none, zf := none, sf := none, of := none,
      mem := fun a => table[a.toNat / 8]!.extractLsb' (8 * (a.toNat % 8)) 8,
      rd := [⟨0, 272⟩, ⟨1024, 64⟩], wr := [⟨512, 32⟩] }, 0, fun _ => 0⟩

theorem pre_witness : Pre witness := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨512, 32⟩, by simp [witness], by decide⟩
  · exact ⟨⟨512, 32⟩, by simp [witness], by decide⟩
  · intro i hi j hj
    obtain rfl : i = 0 := by simp [count, witness] at hi; exact hi
    refine ⟨⟨1024, 64⟩, by simp [witness], ?_⟩
    interval_cases j <;> decide
  · intro d hlo hhi hal
    let j := d / 16
    have hj : d = 16 * j := by dsimp [j]; omega
    have hj0 : 0 ≤ j := by omega
    have hj1 : j ≤ 15 := by omega
    rw [hj]
    interval_cases j <;> decide +kernel
  · decide +kernel
  · decide +kernel

open VG Rind.X86_64.Sha256Shaext in
/-- The byte-checked compression block implements SHA-256, has a public
address and branch trace, and has a satisfiable entry contract. -/
theorem sha256_compress_blocks_shaext_correct :
    (∀ s, Pre s → ∃ trace t, Exec Rind.X86_64.isa compress s trace t ∧ Post s t) ∧
      ConstantTime Rind.X86_64.isa Pre Pub compress ∧ ∃ s, Pre s :=
  ⟨correct, constant_time, witness, pre_witness⟩

end rind.x86_64.sha256shaext

/-- info: 'rind.x86_64.sha256shaext.sha256_compress_blocks_shaext_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sha256shaext.sha256_compress_blocks_shaext_correct
