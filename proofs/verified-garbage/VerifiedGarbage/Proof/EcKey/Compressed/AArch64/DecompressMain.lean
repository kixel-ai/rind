module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.EcKey.Compressed.Decode
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Decompress
import VerifiedGarbage.Proof.EcKey.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Impl.EcKey.Compressed
public import VerifiedGarbage.Proof.EcKey.Compressed.Root
public import VerifiedGarbage.Impl.EcKey.Compressed.Root
public import VerifiedGarbage.Spec.EcKey.Compressed
public import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.Front
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Ecdsa.AArch64.Middle
import VerifiedGarbage.Proof.Mont.AArch64.Ops
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Ecdh.AArch64.Peer
import VerifiedGarbage.Proof.Ecdsa.AArch64.Scalar
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Pow
import VerifiedGarbage.Proof.Ecdsa.AArch64.Setup
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Impl.EcKey.Compressed.AArch64.Chain
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontFnG
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.EcKey.Compressed.Parity
public import VerifiedGarbage.Proof.Weierstrass.CheckPointContract
public import VerifiedGarbage.Proof.Weierstrass.InverseContract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Call
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Mont.AArch64.Blocks

/-! ### `EcKey.Compressed.AArch64.DecompressMiddle`, which this module and modules that import it used -/

section

/-! ### `EcKey.Compressed.AArch64.Parity`, which only this module used -/

section

/-! # The canonical root's parity mismatch mask -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)

 theorem parityMask_ok {c : Cfg} {s : State} {base : Addr}
    (hs : Scr s base size) (hn : 0 < c.n)
    (hy : c.sl Impl.Ecdh.AArch64.QY + 8 ≤ size) (ht : c.sl D + 8 ≤ size) :
    WP isa (.block (Impl.EcKey.Compressed.AArch64.parityMask c)) s fun t =>
      t.gpr .x3 = mask (sv c base s Impl.Ecdh.AArch64.QY % 2 ≠
        (word s.mem base (c.sl D)).toNat % 2) ∧ Keeps [.x1, .x2, .x3, .x7] s t := by
  change WP isa (.block ([ld .x1 (c.sl Impl.Ecdh.AArch64.QY)] ++
    ([ld .x2 (c.sl D)] ++ _))) s _
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok hs hy (sl_mod8 c _) .x1) fun s₁ ⟨y₁, k₁, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok (hs.of_keeps k₁ (by decide)) ht (sl_mod8 c D) .x2)
    fun s₂ ⟨tag₂, k₂, _⟩ => ?_
  have y₂ : s₂.gpr .x1 = word s.mem base (c.sl Impl.Ecdh.AArch64.QY) :=
    (k₂.gpr _ (by decide)).trans y₁
  rw [k₁.mem] at tag₂
  refine WP.mono (show WP isa (.block _) s₂ (fun t =>
    t.gpr .x3 = 0 - ((s₂.gpr .x1 ^^^ s₂.gpr .x2) &&& 1) ∧ Keeps [.x1, .x2, .x3, .x7] s₂ t) by
    apply WP.of_runBlock
    simp only [zero7, runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
      show 16 * 0 < Size.x.bits by decide, ite_true, RegUpd.gpr_write,
      BitVec.setWidth_eq, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · rw [BitVec.xor_comm]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false])
    fun t ⟨m, k₃⟩ => ?_
  refine ⟨?_, ((k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))).trans k₃⟩
  rw [m, y₂, tag₂, xor_low_mask, slot_parity _ _ _ _ hn]

 theorem invertMask_ok (s : State) (P : Prop) [Decidable P] (h : s.gpr .x3 = mask P) :
    WP isa (.block Impl.EcKey.Compressed.AArch64.invertMask) s fun t =>
      t.gpr .x2 = mask (¬ P) ∧ Keeps [.x2, .x7] s t := by
  apply WP.of_runBlock
  simp only [Impl.EcKey.Compressed.AArch64.invertMask, zero7,
    runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    show 16 * 0 < Size.x.bits by decide, show (1 : Nat) < 4096 by decide,
    ite_true, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [h]
    by_cases hp : P <;> simp [mask, hp] <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! ### `EcKey.Compressed.AArch64.Frame`, which this module and modules that import it used -/

section

/-! # Frames for the converter's scratch slots -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Ecdsa.AArch64
open VG.Impl.Ecdsa.AArch64

theorem unch_same {base : Addr} {W : List (Nat × Nat)} {a b c : Mem}
    (h₁ : Unch base W a b) (h₂ : Unch base W b c) : Unch base W a c :=
  fun x hx => (h₂ x hx).trans (h₁ x hx)

theorem slot_frame {c : Cfg} {base : Addr} {a b : Mem} {i len : Nat} {slots : List Nat}
    (hi : i ∈ slots) (hlen : len ≤ 8 * c.n) (h : Outside base (c.sl i) len a b) :
    Unch base (slW c slots) a b :=
  (h.mono (o' := c.sl i) (n' := 8 * c.n) (Nat.le_refl _) (by omega_using [hlen])).unch.mono fun w hw => by
    obtain rfl := List.mem_singleton.mp hw
    exact List.mem_map_of_mem hi

theorem slots_widen {c : Cfg} {base : Addr} {a b : Mem} {slots slots' : List Nat}
    (h : Unch base (slW c slots) a b) (hsub : ∀ i ∈ slots, i ∈ slots') :
    Unch base (slW c slots') a b := h.mono fun w hw => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact List.mem_map_of_mem (hsub i hi)

 theorem x0_not_powClob (n : Nat) : VG.AArch64.Reg.x0 ∉ VG.Proof.Weierstrass.AArch64.powClob n := by
  intro h
  rcases List.mem_cons.mp h with h | h
  · cases h
  · exact (by decide : VG.AArch64.Reg.x0 ∉ VG.Proof.Mont.AArch64.clobAll)
      (VG.Proof.Mont.AArch64.mem_clobAll h)

 theorem x20_not_powClob (n : Nat) : VG.AArch64.Reg.x20 ∉ VG.Proof.Weierstrass.AArch64.powClob n := by
  intro h
  rcases List.mem_cons.mp h with h | h
  · cases h
  · exact (by decide : VG.AArch64.Reg.x20 ∉ VG.Proof.Mont.AArch64.clobAll)
      (VG.Proof.Mont.AArch64.mem_clobAll h)

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! ### `EcKey.Compressed.AArch64.Candidate`, which this module and modules that import it used -/

section

/-! ### `EcKey.Compressed.AArch64.RootPow`, which this module and modules that import it used -/

section

section

/-! # Refinement of powers by lists of squarings and multiplications -/

@[expose] public section
namespace VG.Proof.EcKey.Compressed.AArch64.Chain
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.EcKey.Compressed.AArch64.Chain
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-! ## The function of the squarings and a product -/

/-- What the function of `M`'s products into `acc` needs: four or five words,
or a shared product of six or eight, a slot an immediate reaches, no vector
register written by its products, nor `v29` or the callee-saved ones by the
rest, and no frame. -/
structure StepOk (M : Mod) (acc : Nat) : Prop where
  n : (M.n = 4 ∨ M.n = 5) ∨ ∃ P, prodField? M = some P ∧ (P.n = 6 ∨ P.n = 8) ∧
    (stepLoopC P acc).allInstrs (fun i => (vdstOf i).isNone) = true
  imm : acc < 4096
  loop : (stepLoop M acc).allInstrs (fun i => (vdstOf i).isNone) = true
  fn : (stepFn M acc).allInstrs (fun i => !vclobbers i .v29 && keepsV i) = true
  nf : (stepFn M acc).noFrames = true

/-- `x^(2^k)`, by squarings. -/
def sqs {m : Nat} [NeZero m] (x : Fin m) : Nat → Fin m
  | 0 => x
  | k + 1 => sqs x k * sqs x k

theorem sqs_pow {m : Nat} [NeZero m] (X : Fin m) (v : Nat) : ∀ k, sqs (X ^ v) k = X ^ (v * 2 ^ k)
  | 0 => by rw [sqs, Nat.pow_zero, Nat.mul_one]
  | k + 1 => by
    rw [sqs, sqs_pow X v k, ← Lean.Grind.Semiring.pow_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]

/-- The second operand of the product with `j` to go. -/
theorem stepPick_ok {acc : Nat} (hacc : acc < 4096) (s : State) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 63)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block (stepPick acc)) s fun t =>
      t.gpr .x22 = s.gpr .x0 + BitVec.ofNat 64 acc + (if j = 1 then s.gpr .x21 else 0) ∧ Keeps [.x1, .x22] s t := by
  have hz : (s.gpr .x19 - BitVec.ofNat 64 2) >>> 63 = if j = 1 then 1#64 else 0#64 := by
    rw [h19]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    split
    · rename_i h; subst h; decide
    · rename_i h; simp only [BitVec.toNat_ofNat]; omega_using [hj, hj', h]
  apply WP.of_runBlock
  simp only [stepPick, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hacc,
    show (2 : Nat) < 4096 by decide, show (63 : Nat) < Size.x.bits by decide, ite_true, RegUpd.gpr_write,
    BitVec.setWidth_eq, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [show (s.gpr .x19 - BitVec.ofNat Size.x.bits 2) >>> 63 = if j = 1 then 1#64 else 0#64 from hz]
    congr 1
    split
    · exact BitVec.one_mul _
    · exact BitVec.zero_mul
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem step_regs {n : Nat} (h : n = 4 ∨ n = 5) :
    PtrOk n .x22 ∧ Reg.x19 ∉ clob n ∧ Reg.x21 ∉ clob n ∧ Reg.x22 ∉ clob n ∧ Reg.x1 ∈ clob n ∧ Reg.x2 ∈ clob n ∧
      (∀ r ∈ preserved, r ∉ clob n) ∧ ∀ r ∈ [Reg.x16, .x17], r ∈ clob n := by
  rcases h with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- The squarings and the last product. -/
theorem stepLoop_ok {M : Mod} {acc b k : Nat} (hO : StepOk M acc) (h45 : M.n = 4 ∨ M.n = 5) {base : Addr} {size m : Nat} [NeZero m]
    (hm : UnitMod m (2 ^ (64 * M.n))) {s : State} (hs : Scr s base size) (hM : ModOkA M size m s.mem base)
    (hA : ModA M) (hacc : acc + 8 * M.n ≤ size) (hacc8 : acc % 8 = 0) (hb : b + 8 * M.n ≤ size)
    (hmo : M.mo + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ M.mo) (hsep : b = acc ∨ b + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ b)
    (hk : k + 1 < 2 ^ 63) (h19 : s.gpr .x19 = BitVec.ofNat 64 (k + 1)) (h21 : s.gpr .x21 = BitVec.ofNat 64 b - BitVec.ofNat 64 acc)
    (hlt : 1 ≤ k → wordsVal s.mem base acc M.n < m) (hltb : wordsVal s.mem base b M.n < m) :
    WP isa (stepLoop M acc) s fun t => KeepRegs (.x19 :: .x22 :: clob M.n) s t ∧
      Outside base acc (8 * M.n) s.mem t.mem ∧ wordsVal t.mem base acc M.n < m ∧
      toM m (2 ^ (64 * M.n)) (wordsVal t.mem base acc M.n) =
        sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k
            else toM m (2 ^ (64 * M.n)) (wordsVal s.mem base b M.n)) := by
  obtain ⟨hP, n19, n21, n22, m1, -, -, -⟩ := step_regs h45
  have hn := hs.nowrap
  have henc := hs.enc
  generalize hAd : toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n) = A
  rw [stepLoop]
  refine countLoop_ok (n := k + 1) (by omega_arith) (Inv := fun j t => t.gpr .x19 = BitVec.ofNat 64 j ∧
      KeepRegs (.x19 :: .x22 :: clob M.n) s t ∧ Outside base acc (8 * M.n) s.mem t.mem ∧
      (j = k + 1 ∧ wordsVal t.mem base acc M.n = wordsVal s.mem base acc M.n ∨ wordsVal t.mem base acc M.n < m) ∧
      (1 ≤ j → toM m (2 ^ (64 * M.n)) (wordsVal t.mem base acc M.n) = sqs A (k + 1 - j)) ∧
      (j = 0 → toM m (2 ^ (64 * M.n)) (wordsVal t.mem base acc M.n) =
        sqs A k * (if b = acc then sqs A k else toM m (2 ^ (64 * M.n)) (wordsVal s.mem base b M.n))))
    (fun j t h1 h2 ⟨xt, Kt, Ot, lt, vt, _⟩ => ?_) (fun t ⟨_, Kt, Ot, lt, _, v0⟩ => ⟨Kt, Ot, lt.resolve_left (fun h => by omega_arith), v0 rfl⟩)
    (by omega_arith) ⟨h19, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _, .inl ⟨rfl, rfl⟩,
      fun _ => by rw [Nat.sub_self, sqs, hAd], fun h => absurd h (by omega_arith)⟩
  have hst := hs.of_keepRegs Kt (by simp [x0_not_clob])
  rw [WP.block_append_iff]
  refine WP.mono (stepPick_ok hO.imm t h1 (by omega_arith) xt) fun u ⟨x22, ku⟩ => ?_
  have hsu := hst.of_keeps ku (by decide)
  have mu : u.mem = t.mem := ku.mem
  have t21 : t.gpr .x21 = BitVec.ofNat 64 b - BitVec.ofNat 64 acc := (Kt.gpr _ (by simp [n21])).trans h21
  -- The operand.
  obtain ⟨d, hd⟩ : ∃ d, d = if j = 1 then b else acc := ⟨_, rfl⟩
  have e22 : u.gpr .x22 = off base d := by
    rw [x22, t21, hst.x0, hd]
    split
    · show base + _ + _ = base + BitVec.ofNat 64 b
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 acc), BitVec.sub_add_cancel]
    · exact BitVec.add_zero _
  have hdl : d + 8 * M.n ≤ size := by rw [hd]; split <;> with_reducible assumption
  have hp : Ptr u .x22 (off base d) (8 * M.n) := ⟨e22, fun e he => by
    show InRegions _ (off (off base d) e) 8
    rw [VG.Proof.Weierstrass.AArch64.Mont.off_off]
    have := hsu.ld (d := d + e) (by omega_arith)
    rwa [hsu.x0] at this, by omega_arith⟩
  have eb : wordsVal t.mem base b M.n = if b = acc then wordsVal t.mem base acc M.n else wordsVal s.mem base b M.n := by
    split
    · rename_i h; rw [h]
    · rename_i h; exact Ot.wordsVal ((hsep.resolve_left h)) (by omega_arith)
  have ltd : wordsVal t.mem base d M.n < m := by
    rw [hd]; split
    · rw [eb]; split
      · rename_i _ h
        rcases lt with ⟨_, e⟩ | lt
        · rw [e, ← h]; exact hltb
        · exact lt
      · exact hltb
    · rcases lt with ⟨hj, e⟩ | lt
      · rw [e]; exact hlt (by omega_arith)
      · exact lt
  have Mu : ModOkW M size m u.mem base := ModOkA.toW ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
    rw [mu, Ot.wordsVal hmo (by have := hM.mo; omega_arith)]; exact hM.val, hM.inv, hM.red, hM.call⟩
  rw [WP.block_append_iff]
  refine WP.mono (mulR_okW hsu Mu hM.n10 hA hsu.ptr hp hsu.ptrW (ptrOk_x0 hM.n10) hP (x0_not_clob M.n)
    (o := acc) (a := acc) (b := 0) hacc hacc (by omega_arith) hacc8 hacc8 rfl
    (by rw [mu, VG.Proof.Weierstrass.AArch64.Mont.wordsVal_off, Nat.add_zero]; exact ltd)) fun w ⟨kw, ltw, ew⟩ => ?_
  rw [mu, VG.Proof.Weierstrass.AArch64.Mont.wordsVal_off, Nat.add_zero] at ew
  have xw : w.gpr .x19 = BitVec.ofNat 64 j := by
    rw [kw.gpr _ n19, ku.gpr _ (by decide), xt]
  refine WP.mono (decCounter_ok w h1 (by omega_arith) xw) fun z ⟨xz, kz⟩ => ?_
  have Ow : Outside base acc (8 * M.n) t.mem w.mem := by rw [← mu]; exact kw.mem
  have vw := toM_mul hm ew
  refine ⟨⟨xz, ?_, ?_, .inr (by rw [kz.mem]; exact ltw), fun h => ?_, fun h => ?_⟩, xz⟩
  · refine Kt.trans ⟨fun r hr => ?_, by rw [kz.rd, kw.rd, ku.rd], by rw [kz.wr, kw.wr, ku.wr],
      by rw [kz.sp, kw.sp, ku.sp]⟩
    simp only [List.mem_cons, not_or] at hr
    rw [kz.gpr r (by simpa using hr.1), kw.gpr r hr.2.2, ku.gpr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hr.2.2 (e ▸ m1), hr.2.1⟩)]
  · rw [kz.mem]; exact fun x hx => by rw [Ow x hx, Ot x hx]
  · rw [kz.mem, vw, hd, ite_eq_right (by omega_arith), vt h1, show k + 1 - (j - 1) = k + 1 - j + 1 by omega_arith, sqs]
  · obtain rfl : j = 1 := by omega_arith
    rw [kz.mem, vw, hd, ite_eq_left rfl, eb, vt h1, Nat.add_sub_cancel]
    split
    · rw [vt h1, Nat.add_sub_cancel]
    · rfl

/-- The count and the operand's pointer. -/
theorem stepArgs_ok {acc : Nat} (hacc : acc < 4096) (s : State) :
    WP isa (.block [.addImm .x .x19 .x1 0, .subImm .x .x21 .x2 acc]) s fun t =>
      t.gpr .x19 = s.gpr .x1 ∧ t.gpr .x21 = s.gpr .x2 - BitVec.ofNat 64 acc ∧ Keeps [.x19, .x21] s t ∧ t.v = s.v := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (0 : Nat) < 4096 by decide, hacc, ite_true,
    RegUpd.gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨BitVec.add_zero _, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- The function with its products inline: the squarings and the product, the registers it counts with kept. -/
theorem stepFnI_ok {M : Mod} {acc b k : Nat} (hO : StepOk M acc) (h45 : M.n = 4 ∨ M.n = 5) {base : Addr} {size m : Nat} [NeZero m]
    (hm : UnitMod m (2 ^ (64 * M.n))) {s : State} (hs : Scr s base size) (hM : ModOkA M size m s.mem base)
    (hA : ModA M) (hacc : acc + 8 * M.n ≤ size) (hacc8 : acc % 8 = 0) (hb : b + 8 * M.n ≤ size)
    (hmo : M.mo + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ M.mo) (hsep : b = acc ∨ b + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ b)
    (hk : k + 1 < 2 ^ 63) (h1 : s.gpr .x1 = BitVec.ofNat 64 (k + 1)) (h2 : s.gpr .x2 = BitVec.ofNat 64 b)
    (hlt : 1 ≤ k → wordsVal s.mem base acc M.n < m) (hltb : wordsVal s.mem base b M.n < m) :
    WP isa (stepFnI M acc) s fun t => KeepRegs (clob M.n) s t ∧
      Outside base acc (8 * M.n) s.mem t.mem ∧ wordsVal t.mem base acc M.n < m ∧
      toM m (2 ^ (64 * M.n)) (wordsVal t.mem base acc M.n) =
        sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k
            else toM m (2 ^ (64 * M.n)) (wordsVal s.mem base b M.n)) := by
  obtain ⟨-, n19, n21, n22, -, -, -, -⟩ := step_regs h45
  rw [stepFnI]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (Mont.saves_ok stepKept 0 (s := s) (by decide)) fun s₁ ⟨K₁, L₁, _, _⟩ => ?_
  refine WP.mono (stepArgs_ok hO.imm s₁) fun s₂ ⟨x19, x21, k₂, v₂⟩ => ?_
  have mem₂ : s₂.mem = s.mem := by rw [k₂.mem, K₁.mem]
  have hs₂ : Scr s₂ base size := ⟨by rw [k₂.gpr _ (by decide), K₁.gpr, hs.x0],
    by rw [k₂.wr, K₁.wr]; exact hs.wr, hs.nowrap, hs.enc⟩
  refine WP.seq ?_
  obtain ⟨tr, s₃, he, K₃, O₃, lt₃, v₃⟩ := stepLoop_ok hO h45 hm hs₂ (by rw [mem₂]; exact hM) hA hacc hacc8 hb hmo hsep hk
    (by rw [x19, K₁.gpr, h1]) (by rw [x21, K₁.gpr, h2]) (fun h => by rw [mem₂]; exact hlt h) (by rw [mem₂]; exact hltb)
  have hv : s₃.v = s₂.v := funext fun r => Exec.vec (fun i hi =>
    vclobbers_of_isNone (List.all_eq_true.mp ((Code.allInstrs_eq _ _) ▸ hO.loop) i hi) r) he
  refine ⟨tr, s₃, he, ?_⟩
  refine WP.mono (Mont.restores_ok stepKept 0 (s := s₃) (by decide) (by decide)) fun t ⟨K₄, _, R₄⟩ => ?_
  rw [mem₂] at O₃ v₃
  refine ⟨⟨fun r hr => ?_, by rw [K₄.rd, K₃.rd, k₂.rd, K₁.rd], by rw [K₄.wr, K₃.wr, k₂.wr, K₁.wr],
    by rw [K₄.sp, K₃.sp, k₂.sp, K₁.sp]⟩, by rw [K₄.mem]; exact O₃, by rw [K₄.mem]; exact lt₃,
    by rw [K₄.mem]; exact v₃⟩
  by_cases hk : r ∈ stepKept
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    rw [R₄ i hi, Nat.zero_add, hv, v₂]
    have := L₁ i hi
    rw [Nat.zero_add] at this
    exact this
  · have hk' := hk
    simp only [stepKept, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
    rw [K₄.gpr r hk, K₃.gpr r (by simp [hk'.1, hk'.2.2, hr]), k₂.gpr r (by simp [hk'.1, hk'.2.1]), K₁.gpr]

/-- The registers of `stepFnC`'s products. -/
theorem stepC_regs {n : Nat} (h : n = 6 ∨ n = 8) :
    (Reg.x19 ∉ Reg.x30 :: prodM n ++ clob n ∧ Reg.x0 ∉ Reg.x30 :: prodM n ++ clob n) ∧
    (∀ r ∈ [Reg.x0, .x19], r ∉ [Reg.x1, .x2, prodO n, prodA n, prodB n]) ∧
    (∀ r ∈ [Reg.x19, .x1, .x2, prodO n, prodA n, prodB n] ++ (Reg.x30 :: prodM n ++ clob n),
      r ∈ preserved → r ∈ stepKeptC n) ∧
    (∀ r ∈ [Reg.x19, .x1, .x2, prodO n, prodA n, prodB n] ++ (Reg.x30 :: prodM n ++ clob n),
      r ∉ stepKeptC n → r ∈ clob n) ∧
    (stepKeptC n).length = 7 ∧ (stepKeptC n).Nodup := by
  rcases h with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The pointers of the product with `j` to go. -/
theorem stepPickC_ok {n acc : Nat} (hn : n = 6 ∨ n = 8) (hacc : acc < 4096) (s : State) {j : Nat} (hj : 1 ≤ j)
    (hj' : j < 2 ^ 63) (h1 : s.gpr .x1 = BitVec.ofNat 64 j) :
    WP isa (.block (stepPickC n acc)) s fun t =>
      t.gpr (prodO n) = s.gpr .x0 + BitVec.ofNat 64 acc ∧ t.gpr (prodA n) = s.gpr .x0 + BitVec.ofNat 64 acc ∧
      t.gpr (prodB n) = s.gpr .x0 + BitVec.ofNat 64 acc +
        (if j = 1 then s.gpr .x19 >>> 16 - BitVec.ofNat 64 acc else 0) ∧
      Keeps [.x1, .x2, prodO n, prodA n, prodB n] s t := by
  have hz : (s.gpr .x1 - BitVec.ofNat 64 2) >>> 63 = if j = 1 then 1#64 else 0#64 := by
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    split
    · rename_i h; subst h; decide
    · rename_i h; simp only [BitVec.toNat_ofNat]; omega_using [hj, hj', h]
  have hz' : ∀ v : BitVec 64, (s.gpr .x1 - BitVec.ofNat Size.x.bits 2) >>> 63 * v = if j = 1 then v else 0 := fun v => by
    rw [show (s.gpr .x1 - BitVec.ofNat Size.x.bits 2) >>> 63 = if j = 1 then 1#64 else 0#64 from hz]
    split
    · exact BitVec.one_mul _
    · exact BitVec.zero_mul
  apply WP.of_runBlock
  rcases hn with rfl | rfl <;>
  · simp only [stepPickC, show prodO 6 = .x21 from rfl, show prodA 6 = .x22 from rfl, show prodB 6 = .x23 from rfl,
      show prodO 8 = .x23 from rfl, show prodA 8 = .x25 from rfl, show prodB 8 = .x24 from rfl,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hacc,
      show (2 : Nat) < 4096 by decide, show (63 : Nat) < Size.x.bits by decide, show (16 : Nat) < Size.x.bits by decide,
      ite_true, RegUpd.gpr_write,
      BitVec.setWidth_eq, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · rw [hz']
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ite_false]

/-- The counter's low 16 bits. -/
theorem low16 {j b : Nat} (hj : j < 2 ^ 16) (hb : b < 2 ^ 16) :
    (65535#64 : BitVec 64) &&& BitVec.ofNat 64 (j + 65536 * b) = BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_comm,
    show (65535 % 2 ^ 64 : Nat) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega_using [hj, hb]

theorem stepCountC_ok (s : State) {j b : Nat} (h1 : 1 ≤ j) (hj : j < 2 ^ 16) (hb : b < 2 ^ 16)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 (j + 65536 * b)) :
    WP isa (.block stepCountC) s fun t => t.gpr .x19 = BitVec.ofNat 64 (j - 1 + 65536 * b) ∧
      t.gpr .x1 = BitVec.ofNat 64 (j - 1) ∧ Keeps [.x19, .x1] s t := by
  have hd : s.gpr .x19 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1 + 65536 * b) := by
    rw [h19]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [h1, hj, hb]
  apply WP.of_runBlock
  simp only [stepCountC, decCounter, runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    show (1 : Nat) < 4096 by decide, show 16 * 0 < Size.x.bits by decide, ite_true, RegUpd.gpr_write,
    BitVec.setWidth_eq, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨hd, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [show s.gpr .x19 - BitVec.ofNat Size.x.bits 1 = BitVec.ofNat 64 (j - 1 + 65536 * b) from hd]
    exact low16 (by omega_using [hj]) hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- The squarings and the last product, by calls of the shared product. -/
theorem stepLoopC_ok {P : ProdField} (hPf : P ∈ prodFields) {tmp acc b k : Nat} (hn6 : P.n = 6 ∨ P.n = 8) (himm : acc < 4096)
    {base : Addr} {size m : Nat} [NeZero m]
    (hm : UnitMod m (2 ^ (64 * P.n))) {s : State} (hs : Scr s base size) (hM : ModOkA (prodMod P tmp) size m s.mem base)
    (hA : ModA (prodMod P tmp)) (hacc : acc + 8 * P.n ≤ size) (hb : b + 8 * P.n ≤ size)
    (hmo : P.mo + 8 * P.n ≤ acc ∨ acc + 8 * P.n ≤ P.mo) (hsep : b = acc ∨ b + 8 * P.n ≤ acc ∨ acc + 8 * P.n ≤ b)
    (hk : k + 1 < 2 ^ 16) (h1 : s.gpr .x1 = BitVec.ofNat 64 (k + 1)) (h19 : s.gpr .x19 = BitVec.ofNat 64 (k + 1 + 65536 * b))
    (hlt : 1 ≤ k → wordsVal s.mem base acc P.n < m) (hltb : wordsVal s.mem base b P.n < m) :
    WP isa (stepLoopC P acc) s fun t =>
      KeepRegs (([.x19, .x1, .x2, prodO P.n, prodA P.n, prodB P.n] : List Reg) ++ (.x30 :: prodM P.n ++ clob P.n)) s t ∧
      Outside base acc (8 * P.n) s.mem t.mem ∧ wordsVal t.mem base acc P.n < m ∧
      toM m (2 ^ (64 * P.n)) (wordsVal t.mem base acc P.n) =
        sqs (toM m (2 ^ (64 * P.n)) (wordsVal s.mem base acc P.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * P.n)) (wordsVal s.mem base acc P.n)) k
            else toM m (2 ^ (64 * P.n)) (wordsVal s.mem base b P.n)) := by
  obtain ⟨⟨n19, n0⟩, pk, -, -, -, -⟩ := stepC_regs hn6
  have hb16 : b < 2 ^ 16 := by have := hs.enc; omega_arith
  have hn := hs.nowrap
  have henc := hs.enc
  have p19 := pk .x19 (by simp)
  have p0 := pk .x0 (by simp)
  generalize hC : [Reg.x19, .x1, .x2, prodO P.n, prodA P.n, prodB P.n] ++ (.x30 :: prodM P.n ++ clob P.n) = C
  have c0 : Reg.x0 ∉ C := by
    rw [← hC]; simp only [List.mem_append, List.mem_cons, not_or] at p0 n0 ⊢; simp_all
  have hc19 : ∀ r, r ∉ C → r ≠ .x19 := fun r hr h => hr (by rw [← hC, h]; simp)
  have hcp : ∀ r, r ∉ C → r ∉ [Reg.x1, .x2, prodO P.n, prodA P.n, prodB P.n] := fun r hr h => hr (by
    rw [← hC]; exact List.mem_append_left _ (List.mem_cons_of_mem _ h))
  have hcc : ∀ r, r ∉ C → r ∉ Reg.x30 :: prodM P.n ++ clob P.n := fun r hr h => hr (by
    rw [← hC]; exact List.mem_append_right _ h)
  generalize hAd : toM m (2 ^ (64 * P.n)) (wordsVal s.mem base acc P.n) = A
  rw [stepLoopC]
  refine countLoopR_ok (n := k + 1) (by omega_arith) (Inv := fun j t => (t.gpr .x1 = BitVec.ofNat 64 j ∧ t.gpr .x19 = BitVec.ofNat 64 (j + 65536 * b)) ∧
      KeepRegs C s t ∧ Outside base acc (8 * P.n) s.mem t.mem ∧
      (j = k + 1 ∧ wordsVal t.mem base acc P.n = wordsVal s.mem base acc P.n ∨ wordsVal t.mem base acc P.n < m) ∧
      (1 ≤ j → toM m (2 ^ (64 * P.n)) (wordsVal t.mem base acc P.n) = sqs A (k + 1 - j)) ∧
      (j = 0 → toM m (2 ^ (64 * P.n)) (wordsVal t.mem base acc P.n) =
        sqs A k * (if b = acc then sqs A k else toM m (2 ^ (64 * P.n)) (wordsVal s.mem base b P.n))))
    (fun j t h1 h2 ⟨⟨x1t, xt⟩, Kt, Ot, lt, vt, _⟩ => ?_) (fun t ⟨_, Kt, Ot, lt, _, v0⟩ => ⟨Kt, Ot, lt.resolve_left (fun h => by omega_arith), v0 rfl⟩)
    (by omega_arith) ⟨⟨h1, h19⟩, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _, .inl ⟨rfl, rfl⟩,
      fun _ => by rw [Nat.sub_self, sqs, hAd], fun h => absurd h (by omega_arith)⟩
  have hst := hs.of_keepRegs Kt c0
  refine WP.seq (WP.mono (stepPickC_ok hn6 himm t h1 (by omega_arith) x1t) fun u ⟨uo, ua, ub, ku⟩ => ?_)
  have hsu := hst.of_keeps ku p0
  have mu : u.mem = t.mem := ku.mem
  have t20 : t.gpr .x19 >>> 16 - BitVec.ofNat 64 acc = BitVec.ofNat 64 b - BitVec.ofNat 64 acc := by
    congr 1
    rw [xt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_arith
  rw [hst.x0] at uo ua ub
  -- The operand.
  obtain ⟨d, hd⟩ : ∃ d, d = if j = 1 then b else acc := ⟨_, rfl⟩
  have e22 : u.gpr (prodB P.n) = off base d := by
    rw [ub, t20, hd]
    split
    · show base + _ + _ = base + BitVec.ofNat 64 b
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 acc), BitVec.sub_add_cancel]
    · exact BitVec.add_zero _
  have hdl : d + 8 * P.n ≤ size := by rw [hd]; split <;> with_reducible assumption
  have eb : wordsVal t.mem base b P.n = if b = acc then wordsVal t.mem base acc P.n else wordsVal s.mem base b P.n := by
    split
    · rename_i h; rw [h]
    · rename_i h; exact Ot.wordsVal ((hsep.resolve_left h)) (by omega_arith)
  have ltd : wordsVal t.mem base d P.n < m := by
    rw [hd]; split
    · rw [eb]; split
      · rename_i _ h
        rcases lt with ⟨_, e⟩ | lt
        · rw [e, ← h]; exact hltb
        · exact lt
      · exact hltb
    · rcases lt with ⟨hj, e⟩ | lt
      · rw [e]; exact hlt (by omega_arith)
      · exact lt
  have Mu : ModOkA (prodMod P tmp) size m u.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
    have := hM.mo
    simp only [prodMod] at this
    show wordsVal u.mem base P.mo P.n = m
    rw [mu, Ot.wordsVal hmo (by omega_arith)]; exact hM.val, hM.inv, hM.red, hM.call⟩
  refine WP.seq (WP.mono (prodCallAt_ok hPf (by omega_arith) hsu Mu hA uo ua e22 hacc hacc hdl
    (by rw [mu]; exact ltd)) fun w ⟨kw, _, Ow, ltw, ew⟩ => ?_)
  rw [mu] at ew Ow
  have xw : w.gpr .x19 = BitVec.ofNat 64 (j + 65536 * b) := by
    rw [kw.gpr _ n19, ku.gpr _ p19, xt]
  refine WP.mono (stepCountC_ok w h1 (by omega_arith) hb16 xw) fun z ⟨x19z, xz, kz⟩ => ?_
  have vw := toM_mul hm ew
  refine ⟨⟨⟨xz, x19z⟩, ?_, ?_, .inr (by rw [kz.mem]; exact ltw), fun h => ?_, fun h => ?_⟩, xz⟩
  · exact Kt.trans ⟨fun r hr => by
      rw [kz.gpr r (fun h => (List.mem_cons.1 h).elim (hc19 r hr) fun h => hcp r hr (List.mem_singleton.1 h ▸ List.mem_cons_self ..)), kw.gpr r (hcc r hr), ku.gpr r (hcp r hr)],
      by rw [kz.rd, kw.rd, ku.rd], by rw [kz.wr, kw.wr, ku.wr], by rw [kz.sp, kw.sp, ku.sp]⟩
  · rw [kz.mem]; exact fun x hx => by rw [Ow x hx, Ot x hx]
  · rw [kz.mem, vw, hd, ite_eq_right (by omega_arith), vt h1, show k + 1 - (j - 1) = k + 1 - j + 1 by omega_arith, sqs]
  · obtain rfl : j = 1 := by omega_arith
    rw [kz.mem, vw, hd, ite_eq_left rfl, eb, vt h1, Nat.add_sub_cancel]
    split
    · rw [vt h1, Nat.add_sub_cancel]
    · rfl

theorem stepArgsC_ok (s : State) {k b : Nat} (hk : k < 2 ^ 16) (hb : b < 2 ^ 16)
    (h1 : s.gpr .x1 = BitVec.ofNat 64 k) (h2 : s.gpr .x2 = BitVec.ofNat 64 b) :
    WP isa (.block [.lsl .x .x19 .x2 16, .add .x .x19 .x19 .x1]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (k + 65536 * b) ∧ Keeps [.x19] s t ∧ t.v = s.v := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (16 : Nat) < Size.x.bits by decide, ite_true,
    RegUpd.gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · show s.gpr .x2 <<< (16 : Nat) + s.gpr .x1 = BitVec.ofNat 64 (k + 65536 * b)
    rw [h1, h2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega_using [hk, hb]
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

/-- The registers the function changes: `clob`'s, but the callee-saved ones. -/
def stepClob (n : Nat) : List Reg := (clob n).filter fun r => r ∉ preserved

theorem stepClob_clob {n : Nat} : ∀ r ∈ stepClob n, r ∈ clob n := fun _ h => (List.mem_filter.mp h).1

/-- The function with its products calls. -/
theorem stepFnC_ok {P : ProdField} (hPf : P ∈ prodFields) {tmp acc b k : Nat} (hn6 : P.n = 6 ∨ P.n = 8) (himm : acc < 4096)
    (hl : (stepLoopC P acc).allInstrs (fun i => (vdstOf i).isNone) = true) {base : Addr} {size m : Nat} [NeZero m]
    (hm : UnitMod m (2 ^ (64 * P.n))) {s : State} (hs : Scr s base size) (hM : ModOkA (prodMod P tmp) size m s.mem base)
    (hA : ModA (prodMod P tmp)) (hacc : acc + 8 * P.n ≤ size) (hb : b + 8 * P.n ≤ size)
    (hmo : P.mo + 8 * P.n ≤ acc ∨ acc + 8 * P.n ≤ P.mo) (hsep : b = acc ∨ b + 8 * P.n ≤ acc ∨ acc + 8 * P.n ≤ b)
    (hk : k + 1 < 2 ^ 16) (h1 : s.gpr .x1 = BitVec.ofNat 64 (k + 1)) (h2 : s.gpr .x2 = BitVec.ofNat 64 b)
    (hlt : 1 ≤ k → wordsVal s.mem base acc P.n < m) (hltb : wordsVal s.mem base b P.n < m) :
    WP isa (stepFnC P acc) s fun t => KeepRegs (stepClob P.n) s t ∧
      Outside base acc (8 * P.n) s.mem t.mem ∧ wordsVal t.mem base acc P.n < m ∧
      toM m (2 ^ (64 * P.n)) (wordsVal t.mem base acc P.n) =
        sqs (toM m (2 ^ (64 * P.n)) (wordsVal s.mem base acc P.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * P.n)) (wordsVal s.mem base acc P.n)) k
            else toM m (2 ^ (64 * P.n)) (wordsVal s.mem base b P.n)) := by
  obtain ⟨-, -, hp, hc, len, nd⟩ := stepC_regs hn6
  have hb16 : b < 2 ^ 16 := by have := hs.enc; omega_arith
  rw [stepFnC]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (Mont.saves_ok (stepKeptC P.n) 0 (s := s) (by rw [len]; decide)) fun s₁ ⟨K₁, L₁, _, _⟩ => ?_
  refine WP.mono (stepArgsC_ok s₁ hk hb16 (by rw [K₁.gpr, h1]) (by rw [K₁.gpr, h2])) fun s₂ ⟨x19, k₂, v₂⟩ => ?_
  have mem₂ : s₂.mem = s.mem := by rw [k₂.mem, K₁.mem]
  have hs₂ : Scr s₂ base size := ⟨by rw [k₂.gpr _ (by decide), K₁.gpr, hs.x0],
    by rw [k₂.wr, K₁.wr]; exact hs.wr, hs.nowrap, hs.enc⟩
  refine WP.seq ?_
  obtain ⟨tr, s₃, he, K₃, O₃, lt₃, v₃⟩ := stepLoopC_ok hPf hn6 himm hm hs₂ (by rw [mem₂]; exact hM) hA hacc hb hmo hsep hk
    (by rw [k₂.gpr _ (by decide), K₁.gpr, h1]) x19 (fun h => by rw [mem₂]; exact hlt h) (by rw [mem₂]; exact hltb)
  have hv : s₃.v = s₂.v := funext fun r => Exec.vec (fun i hi =>
    vclobbers_of_isNone (List.all_eq_true.mp ((Code.allInstrs_eq _ _) ▸ hl) i hi) r) he
  refine ⟨tr, s₃, he, ?_⟩
  refine WP.mono (Mont.restores_ok (stepKeptC P.n) 0 (s := s₃) (by rw [len]; decide) nd) fun t ⟨K₄, _, R₄⟩ => ?_
  rw [mem₂] at O₃ v₃
  refine ⟨⟨fun r hr => ?_, by rw [K₄.rd, K₃.rd, k₂.rd, K₁.rd], by rw [K₄.wr, K₃.wr, k₂.wr, K₁.wr],
    by rw [K₄.sp, K₃.sp, k₂.sp, K₁.sp]⟩, by rw [K₄.mem]; exact O₃, by rw [K₄.mem]; exact lt₃,
    by rw [K₄.mem]; exact v₃⟩
  by_cases hk : r ∈ stepKeptC P.n
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    rw [R₄ i hi, Nat.zero_add, hv, v₂]
    have := L₁ i hi
    rw [Nat.zero_add] at this
    exact this
  · have hnc : r ∉ [Reg.x19, .x1, .x2, prodO P.n, prodA P.n, prodB P.n] ++ (Reg.x30 :: prodM P.n ++ clob P.n) := fun h => by
      have hcl := hc r h hk
      refine hr (List.mem_filter.mpr ⟨hcl, ?_⟩)
      simpa using fun hpr => hk (hp r h hpr)
    rw [List.mem_append, not_or] at hnc
    obtain ⟨na, nb⟩ := hnc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at na
    rw [K₄.gpr r hk, K₃.gpr r (by rw [List.mem_append, not_or]; exact ⟨by simp [na], nb⟩), k₂.gpr r (by simp [na]), K₁.gpr]

/-- The function: the squarings and the product, the registers it counts with kept. -/
theorem stepFn_ok {M : Mod} {acc b k : Nat} (hO : StepOk M acc) {base : Addr} {size m : Nat} [NeZero m]
    (hm : UnitMod m (2 ^ (64 * M.n))) {s : State} (hs : Scr s base size) (hM : ModOkA M size m s.mem base)
    (hA : ModA M) (hacc : acc + 8 * M.n ≤ size) (hacc8 : acc % 8 = 0) (hb : b + 8 * M.n ≤ size)
    (hmo : M.mo + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ M.mo) (hsep : b = acc ∨ b + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ b)
    (hk : k + 1 < 2 ^ 16) (h1 : s.gpr .x1 = BitVec.ofNat 64 (k + 1)) (h2 : s.gpr .x2 = BitVec.ofNat 64 b)
    (hlt : 1 ≤ k → wordsVal s.mem base acc M.n < m) (hltb : wordsVal s.mem base b M.n < m) :
    WP isa (stepFn M acc) s fun t => KeepRegs (stepClob M.n) s t ∧
      Outside base acc (8 * M.n) s.mem t.mem ∧ wordsVal t.mem base acc M.n < m ∧
      toM m (2 ^ (64 * M.n)) (wordsVal t.mem base acc M.n) =
        sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k
            else toM m (2 ^ (64 * M.n)) (wordsVal s.mem base b M.n)) := by
  rcases hO.n with h45 | ⟨P, hP, h68, hl⟩
  · have hfn : stepFn M acc = stepFnI M acc := by
      rw [stepFn]
      split
      · next P h =>
        obtain ⟨-, t, e⟩ := prodField_eq h
        have hn : P.n = M.n := by rw [e]; rfl
        exact ite_eq_right (by rw [hn]; omega_arith)
      · rfl
    rw [hfn]
    refine WP.mono (stepFnI_ok hO h45 hm hs hM hA hacc hacc8 hb hmo hsep (by omega_arith) h1 h2 hlt hltb) fun t ⟨K, p⟩ =>
      ⟨⟨fun r hr => K.gpr r fun hc => ?_, K.rd, K.wr, K.sp⟩, p⟩
    obtain ⟨-, -, -, -, -, -, hpres, -⟩ := step_regs h45
    exact hr (List.mem_filter.mpr ⟨hc, by simpa using fun hp => hpres r hp hc⟩)
  · obtain ⟨hPf, tmp, rfl⟩ := prodField_eq hP
    have hfn : stepFn (prodMod P tmp) acc = stepFnC P acc := by
      rw [stepFn, hP]; exact ite_eq_left h68
    rw [hfn]
    exact stepFnC_ok hPf h68 hO.imm hl hm hs hM hA hacc hb hmo hsep hk h1 h2 hlt hltb

/-- The arguments of a call: `x30` into lane 0 of `v29`, the count of products and the operand's offset. -/
theorem stepCallArgs_ok (s : State) {k b : Nat} (hk : k < 2 ^ 16) (hb : b < 2 ^ 16) :
    WP isa (.block [.vop (.ins .d2 .v29 0 .x30), .movz .x .x1 (BitVec.ofNat 16 k) 0,
      .movz .x .x2 (BitVec.ofNat 16 b) 0]) s fun t =>
      t.gpr .x1 = BitVec.ofNat 64 k ∧ t.gpr .x2 = BitVec.ofNat 64 b ∧ Keeps [.x1, .x2] s t ∧
      (t.v .v29).extractLsb' 0 64 = s.gpr .x30 := by
  apply WP.of_runBlock
  simp only [runBlock_cons, Mont.exec_ins (show 0 < 2 by decide), runStep_some]
  simp only [runBlock_cons, exec, show 16 * 0 < Size.x.bits by decide, ite_true, runStep_some, runBlock_nil,
    Option.some.injEq, exists_eq_left']
  have v : ∀ x, x < 2 ^ 16 → (BitVec.setWidth Size.x.bits (BitVec.ofNat 16 x) <<< (16 * 0) : BitVec 64) =
      BitVec.ofNat 64 x := by
    intro x hx
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Size.bits]; omega_arith
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, BitVec.setWidth_eq]
    exact v _ hk
  · simp only [RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]
    exact v _ hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false, RegUpd.gpr_setV]
  · simp only [RegUpd.v_write, RegUpd.v_setV_self]
    have := Mont.extract_setLane (s.v .v29) (s.gpr .x30) (i := 0) (j := 0) (by decide) (by decide)
    simpa using this

/-- What a call of the function needs and gives. -/
def stepK (M : Mod) (acc k b : Nat) (base : Addr) (size : Nat) (mem : Mem) (R : Mem → Prop) : Contract isa where
  pre t := Scr t base size ∧ t.mem = mem ∧ t.gpr .x1 = BitVec.ofNat 64 (k + 1) ∧ t.gpr .x2 = BitVec.ofNat 64 b
  post t t' := KeepRegs (stepClob M.n) t t' ∧ Outside base acc (8 * M.n) t.mem t'.mem ∧ t'.v .v29 = t.v .v29 ∧ R t'.mem
  pub _ _ := True

/-- `acc = acc^(2^k) [b]` by a call of the function. -/
theorem stepCall_ok {f : String} {M : Mod} {acc b k : Nat} (hO : StepOk M acc) {base : Addr} {size m : Nat} [NeZero m]
    (hm : UnitMod m (2 ^ (64 * M.n))) {s : State} (hs : Scr s base size) (hM : ModOkA M size m s.mem base)
    (hA : ModA M) (hacc : acc + 8 * M.n ≤ size) (hacc8 : acc % 8 = 0) (hb : b + 8 * M.n ≤ size)
    (hmo : M.mo + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ M.mo) (hsep : b = acc ∨ b + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ b)
    (hk : k + 1 < 2 ^ 16)
    (hlt : 1 ≤ k → wordsVal s.mem base acc M.n < m) (hltb : wordsVal s.mem base b M.n < m) :
    WP isa (stepCall f M acc k b) s fun t => OpKeep M base acc s t ∧ wordsVal t.mem base acc M.n < m ∧
      toM m (2 ^ (64 * M.n)) (wordsVal t.mem base acc M.n) =
        sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k
            else toM m (2 ^ (64 * M.n)) (wordsVal s.mem base b M.n)) := by
  obtain ⟨m1, m2, hlink⟩ : Reg.x1 ∈ clob M.n ∧ Reg.x2 ∈ clob M.n ∧ ∀ r ∈ [Reg.x16, .x17], r ∈ clob M.n := by
    simp [clob]
  have hpres : ∀ r ∈ preserved, r ∉ stepClob M.n := fun r hr h => by
    have := (List.mem_filter.mp h).2
    simp_all
  have hn := hs.nowrap
  have henc := hs.enc
  have hn4 : 1 ≤ M.n := hM.n0
  have hb64 : b < 2 ^ 16 := by omega_arith
  rw [stepCall]
  refine WP.seq (WP.mono (stepCallArgs_ok s hk hb64) fun s₁ ⟨x1, x2, k₁, l₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  have hcov : Covers [⟨base, size⟩] s₁.wr := Covers.one ⟨_, hs₁.wr, by
    have := hs.contains (d := 0) (n := size) (by omega_arith) (by omega_arith)
    simpa [off] using this⟩
  let R : Mem → Prop := fun m' => wordsVal m' base acc M.n < m ∧
      toM m (2 ^ (64 * M.n)) (wordsVal m' base acc M.n) =
        sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k
            else toM m (2 ^ (64 * M.n)) (wordsVal s.mem base b M.n))
  refine WP.seq (WP.callV (k := stepK M acc k b base size s.mem R)
    (fun t ⟨ht, hmem, h1, h2⟩ => by
      obtain ⟨tr, t', he, K, O, lt, v⟩ := stepFn_ok hO hm ht (by rw [hmem]; exact hM) hA hacc hacc8 hb hmo hsep
        (by omega_arith) h1 h2 (fun h => by rw [hmem]; exact hlt h) (by rw [hmem]; exact hltb)
      have hfn := List.all_eq_true.mp ((Code.allInstrs_eq _ _) ▸ hO.fn)
      refine ⟨tr, t', he, ⟨fun r hr => K.gpr r (hpres r hr), K.sp, Exec.preservedV he (by
        rw [Code.allInstrs_eq]; exact List.all_eq_true.mpr fun i hi => by
          have := hfn i hi
          simp only [Bool.and_eq_true] at this
          exact this.2)⟩, K, O, Exec.vec (fun i hi => by
          have := hfn i hi
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.1) he, lt, by rw [v, hmem]⟩)
    (rd := []) (wr := [⟨base, size⟩]) ⟨⟨by
        rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hs₁.x0], by simp, hs.nowrap, hs.enc⟩,
        by rw [State.withRegions_mem, State.callEntry_mem, k₁.mem],
        by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), x1],
        by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), x2]⟩
      (Covers.right hcov) hcov ?_ hO.nf)
  intro s₂ r₂ w₂ p₂ _ _ _ _ ⟨K, O, V, Rr⟩
  simp only [State.withRegions_mem, State.callEntry_mem] at O
  rw [k₁.mem] at O
  have V' : s₂.v .v29 = s₁.v .v29 := V
  refine WP.mono (Mont.lr_ok s₂) fun s₃ ⟨l₃, k₃⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [k₃.rd, r₂, k₁.rd], by rw [k₃.wr, w₂, k₁.wr], by rw [k₃.sp, p₂, k₁.sp],
    fun x hx _ => by rw [k₃.mem]; exact O x hx⟩, by rw [k₃.mem]; exact Rr.1, by rw [k₃.mem]; exact Rr.2⟩
  by_cases h30 : r = .x30
  · subst h30; rw [l₃, V', l₁]
  · refine (k₃.gpr _ (by simpa using h30)).trans ((K.gpr r (fun h => hr (stepClob_clob r h))).trans ?_)
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hr (e ▸ hlink _ (by simp)), fun e => hr (e ▸ hlink _ (by simp)), h30⟩), k₁.gpr _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hr (e ▸ m1), fun e => hr (e ▸ m2)⟩)]

theorem x30_not_clob (n : Nat) : Reg.x30 ∉ clob n := fun h => absurd (mem_clobAll h) (by decide)

/-- A call of a function that keeps the link. -/
private theorem callRet_ok {f : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun t => t.gpr .x30 = s.callEntry.gpr .x30 ∧ Q t) : WP isa (.call f c) s Q := by
  obtain ⟨tr, t, et, h30, q⟩ := h
  exact ⟨_, t, Exec.call (call_callEntry s) et (by simp only [isa, VG.AArch64.ret, h30, ite_true]), q⟩

/-- A call of the function, its arguments set. -/
theorem stepAt_ok {f : String} {M : Mod} {acc b k : Nat} (hO : StepOk M acc) {base : Addr} {size m : Nat} [NeZero m]
    (hm : UnitMod m (2 ^ (64 * M.n))) {s : State} (hs : Scr s base size) (hM : ModOkA M size m s.mem base)
    (hA : ModA M) (hacc : acc + 8 * M.n ≤ size) (hacc8 : acc % 8 = 0) (hb : b + 8 * M.n ≤ size)
    (hmo : M.mo + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ M.mo) (hsep : b = acc ∨ b + 8 * M.n ≤ acc ∨ acc + 8 * M.n ≤ b)
    (hk : k + 1 < 2 ^ 16) (h1 : s.gpr .x1 = BitVec.ofNat 64 (k + 1)) (h2 : s.gpr .x2 = BitVec.ofNat 64 b)
    (hlt : 1 ≤ k → wordsVal s.mem base acc M.n < m) (hltb : wordsVal s.mem base b M.n < m) :
    WP isa (.call f (stepFn M acc)) s fun t => KeepRegs (.x30 :: clob M.n) s t ∧ t.v .v29 = s.v .v29 ∧
      Outside base acc (8 * M.n) s.mem t.mem ∧ wordsVal t.mem base acc M.n < m ∧
      toM m (2 ^ (64 * M.n)) (wordsVal t.mem base acc M.n) =
        sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k *
          (if b = acc then sqs (toM m (2 ^ (64 * M.n)) (wordsVal s.mem base acc M.n)) k
            else toM m (2 ^ (64 * M.n)) (wordsVal s.mem base b M.n)) := by
  obtain hlink : ∀ r ∈ [Reg.x16, .x17], r ∈ clob M.n := by simp [clob]
  have hs' : Scr s.callEntry base size :=
    ⟨(State.callEntry_gpr _ (by decide)).trans hs.x0, hs.wr, hs.nowrap, hs.enc⟩
  refine callRet_ok ?_
  obtain ⟨tr, t, he, K, O, lt, v⟩ := stepFn_ok hO hm hs' (by rw [State.callEntry_mem]; exact hM) hA hacc hacc8 hb hmo hsep
    (by omega_arith) ((State.callEntry_gpr _ (by decide)).trans h1) ((State.callEntry_gpr _ (by decide)).trans h2)
    (fun h => by rw [State.callEntry_mem]; exact hlt h) (by rw [State.callEntry_mem]; exact hltb)
  have hfn := List.all_eq_true.mp ((Code.allInstrs_eq _ _) ▸ hO.fn)
  refine ⟨tr, t, he, K.gpr _ (fun h => absurd (stepClob_clob _ h) (x30_not_clob _)), ⟨fun r hr => ?_, K.rd, K.wr, K.sp⟩, ?_, O, lt, v⟩
  · simp only [List.mem_cons, not_or] at hr
    rw [K.gpr r (fun h => hr.2 (stepClob_clob r h)), State.callEntry_gpr _ (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hr.2 (e ▸ hlink _ (by simp)), fun e => hr.2 (e ▸ hlink _ (by simp)), hr.1⟩)]
  · rw [Exec.vec (fun i hi => by
      have := hfn i hi
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1) he, State.callEntry_v]

/-! ## Products of larger fields -/

/-- What the power's products need: of the function of four and five words, or of
those they call, that they compute modulo `m`, and that the power's slots are
below their working space. -/
structure Backend (P : ChainCfg) (m : Nat) : Prop where
  step : ∀ f, stepName P.M = some f → StepOk P.M P.acc
  sound : ∀ f m', Mont.callOf P.M = some (f, m') → m' = m ∧ VG.Proof.Weierstrass.AArch64.Mont.ModOk P.M.n m'
  low : stepName P.M = none → Mont.callOf P.M = none ∨
    P.acc + 8 * P.M.n ≤ Mont.own P.M.n ∧ P.base + 8 * P.M.n ≤ Mont.own P.M.n ∧
      P.tbl + 9 * (8 * P.M.n) ≤ Mont.own P.M.n

theorem mul_ok {P : ChainCfg} {m : Nat} [NeZero m] (B : Backend P m) (hst : stepName P.M = none)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {base : Addr} {size : Nat} {s : State}
    (hs : Scr s base size) (hM : ModOkA P.M size m s.mem base) (hA : ModA P.M)
    {o a b : Nat} (ho : o + 8 * P.M.n ≤ size) (ha : a + 8 * P.M.n ≤ size)
    (hb : b + 8 * P.M.n ≤ size) (ho8 : o % 8 = 0) (ha8 : a % 8 = 0) (hb8 : b % 8 = 0)
    (hA' : wordsVal s.mem base a P.M.n < m) (hB : wordsVal s.mem base b P.M.n < m)
    (hslots : ∀ x ∈ [o, a, b], x = P.acc ∨ x = P.base ∨
      (P.tbl ≤ x ∧ x + 8 * P.M.n ≤ P.tbl + 9 * (8 * P.M.n))) :
    WP isa (prod P o a b) s fun t => OpKeep P.M base o s t ∧
      wordsVal t.mem base o P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal t.mem base o P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base a P.M.n) * toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base b P.M.n) := by
  unfold prod opProg
  cases hc : Mont.callOf P.M with
  | none =>
    simp only [opCode]
    exact WP.mono (mulOp_ok hs hM hA ho ha hb ho8 ha8 hb8 hB) fun t ⟨k, l, e⟩ => ⟨k, l, toM_mul hm e⟩
  | some fm =>
    obtain ⟨f, m'⟩ := fm
    obtain ⟨rfl, hH⟩ := B.sound f m' hc
    have ht : P.M.tmp = Mont.moAt P.M.n := by
      unfold Mont.callOf at hc
      split at hc
      · assumption
      · cases hc
    have hl := (B.low hst).resolve_left (by rw [hc]; simp)
    have hx : ∀ x ∈ [o, a, b], x + 8 * P.M.n ≤ Mont.own P.M.n := by
      intro x h
      rcases hslots x h with rfl | rfl | h
      · exact hl.1
      · exact hl.2.1
      · omega_arith
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    dsimp only
    by_cases hsq : (a == b && sparseOk P.M.n m') = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hsq
      obtain ⟨rfl, hsp⟩ := hsq
      obtain ⟨hn6, hm'⟩ := Mont.sparseOk_eq hsp
      subst hm'
      simp only [hsp, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact WP.mono (Mont.sqrCall_ok hs hM hn6 ht hx.1 hx.2.1 hA') fun t ⟨k, l, e⟩ => ⟨k, l, toM_mul hm e⟩
    · simp only [Bool.not_eq_true] at hsq
      simp only [hsq, Bool.false_eq_true, ↓reduceIte]
      by_cases hf : P521.isField P.M.n m' = true
      · simp only [hf, ↓reduceIte]
        exact WP.mono (Mont.fieldCall521_ok hs hM hf ht hx.1 hx.2.1 hx.2.2 hA' hB)
          fun t ⟨k, l, e⟩ => ⟨k, l, toM_mul hm e⟩
      · simp only [Bool.not_eq_true] at hf
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact WP.mono (Mont.mulCall_ok hs hM hH ht hx.1 hx.2.1 hx.2.2 hB) fun t ⟨k, l, e⟩ => ⟨k, l, toM_mul hm e⟩

/-! ## Operations -/

/-- The values of `acc` and the slots, as exponents of the base. -/
structure OpsSt (P : ChainCfg) (base : Addr) (size m : Nat) [NeZero m] (s₀ s : State) (acc : Option Nat)
    (env : List (Option Nat)) : Prop where
  st : ChainSt P base size m s₀ s
  acc : ∀ v, acc = some v → wordsVal s.mem base P.acc P.M.n < m ∧
    toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.acc P.M.n) = bv P base m s₀ ^ v
  env : ∀ i v, i < 10 → env.getD i none = some v → wordsVal s.mem base (at' P i) P.M.n < m ∧
    toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base (at' P i) P.M.n) = bv P base m s₀ ^ v

/-- The exponent in `acc`, `a`, after the operations `l`, if a word can hold each. -/
def evalMuls (a : Nat) (env : List (Option Nat)) : List (Nat × Nat) → Option Nat
  | [] => some a
  | (k, i) :: l => match env.getD i none with
    | some b => if i < 8 ∧ k < 31 then evalMuls (a * 2 ^ k + b) env l else none
    | none => none

/-- The exponent in `acc` after the operations, if they are the code's: their slots
hold values, and their counts fit. -/
def evalOps : Option Nat → List (Option Nat) → List Op → Option Nat
  | acc, _, [] => acc
  | _, env, .load i :: r => match env.getD i none with
    | some v => if i < 10 then evalOps (some v) env r else none
    | none => none
  | acc, env, .save i :: r => match acc with
    | some a => if i < 9 then evalOps (some a) (env.set i (some a)) r else none
    | none => none
  | acc, env, .sq k :: r => match acc with
    | some a => if 1 ≤ k ∧ k < 32768 then evalOps (some (a * 2 ^ k)) env r else none
    | none => none
  | acc, env, .mul k i :: r => match acc, env.getD i none with
    | some a, some b => if i < 10 ∧ k < 32768 then evalOps (some (a * 2 ^ k + b)) env r else none
    | _, _ => none
  | acc, env, .muls l :: r => match acc with
    | some a => if l ≠ [] ∧ l.length ≤ 8 then
        match evalMuls a env l with
        | some b => evalOps (some b) env r
        | none => none
      else none
    | none => none

theorem evalOps_load (acc : Option Nat) (env : List (Option Nat)) (i : Nat) (r : List Op) :
    evalOps acc env (.load i :: r) = match env.getD i none with
      | some v => if i < 10 then evalOps (some v) env r else none
      | none => none := by
  cases acc <;> rfl

/-- The operations compute `x^e`. -/
abbrev OpsOk (ops : List Op) (e : Nat) : Prop :=
  evalOps none [none, none, none, none, none, none, none, none, none, some 1] ops = some e

theorem at_in {P : ChainCfg} {size : Nat} (hL : ChainLay P size) {i : Nat} (hi : i < 10) :
    at' P i + 8 * P.M.n ≤ size ∧ at' P i % 8 = 0 ∧
      (at' P i + 8 * P.M.n ≤ P.acc ∨ P.acc + 8 * P.M.n ≤ at' P i) ∧
      (at' P i + 8 * P.M.n ≤ P.M.tmp ∨ P.M.tmp + 8 * P.M.n ≤ at' P i) ∧
      (at' P i = P.base ∨ (P.tbl ≤ at' P i ∧ at' P i + 8 * P.M.n ≤ P.tbl + 9 * (8 * P.M.n))) := by
  unfold at'
  split
  · exact ⟨hL.base, hL.base8, hL.acc_base.symm, hL.base_tmp, .inl rfl⟩
  · have hi' : i ≤ 8 := by omega_arith
    have h := slot_le P hi'
    exact ⟨by have := hL.tbl; omega_arith, slot_mod8 P hL.tbl8 i, slot_acc hL hi', slot_tmp hL hi', .inr h⟩

/-- A write of `acc` (and of the temporary area) keeps the slots. -/
theorem OpsSt.write {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size) {s₀ s t : State}
    {acc : Option Nat} {env : List (Option Nat)} (h : OpsSt P base size m s₀ s acc env)
    (hk : ChainSt P base size m s₀ t) (U : Unch base [(P.acc, 8 * P.M.n), (P.M.tmp, 8 * P.M.n)] s.mem t.mem) {v : Nat}
    (hlt : wordsVal t.mem base P.acc P.M.n < m)
    (hv : toM m (2 ^ (64 * P.M.n)) (wordsVal t.mem base P.acc P.M.n) = bv P base m s₀ ^ v) :
    OpsSt P base size m s₀ t (some v) env := by
  refine ⟨hk, fun w e => ?_, fun i w hi e => ?_⟩
  · obtain rfl := Option.some.inj e
    exact ⟨hlt, hv⟩
  · obtain ⟨h1, -, h3, h4, -⟩ := at_in hL hi
    have hn := h.st.scr.nowrap
    rw [U.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h3
      · exact h4) (by omega_arith)]
    exact h.env i w hi e

/-- `acc` squared `k` times, by calls. -/
theorem squares_ok {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size) (B : Backend P m)
    (hst : stepName P.M = none) (hm : UnitMod m (2 ^ (64 * P.M.n))) {s₀ s : State} {k v : Nat} (hs1 : 1 ≤ k)
    (hs : k < 2 ^ 16) {env : List (Option Nat)} (h : OpsSt P base size m s₀ s (some v) env) :
    WP isa (squares P k) s fun t => OpsSt P base size m s₀ t (some (v * 2 ^ k)) env := by
  rw [squares]
  refine WP.seq (WP.mono (setCounter_ok s hs) fun s₁ ⟨c₁, k₁⟩ => ?_)
  have S₁ : OpsSt P base size m s₀ s₁ (some v) env := ⟨⟨h.st.scr.of_keeps k₁ (by decide),
      h.st.keep.trans ((Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; simp [powClob]), by rw [k₁.mem]; exact h.st.unch,
      by rw [k₁.mem]; exact h.st.mod⟩, by rw [k₁.mem]; exact h.acc, by rw [k₁.mem]; exact h.env⟩
  refine countLoop_ok (n := k) (by omega_arith) (Inv := fun j t => t.gpr .x19 = BitVec.ofNat 64 j ∧
      OpsSt P base size m s₀ t (some (v * 2 ^ (k - j))) env)
    (fun j t h1 h2 ⟨xt, St⟩ => ?_) (fun t ⟨_, St⟩ => by rw [Nat.sub_zero] at St; exact St) hs1
    ⟨c₁, by rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]; exact S₁⟩
  refine WP.seq (WP.mono (decCounter_ok t h1 (by omega_arith) xt) fun u ⟨xu, ku⟩ => ?_)
  have Su : ChainSt P base size m s₀ u :=
    ⟨St.st.scr.of_keeps ku (by decide), St.st.keep.trans ((Keeps.regs ku).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; simp [powClob]), by rw [ku.mem]; exact St.st.unch,
      by rw [ku.mem]; exact St.st.mod⟩
  have mu : u.mem = t.mem := ku.mem
  obtain ⟨lt, vt⟩ := St.acc _ rfl
  refine WP.mono (mul_ok B hst hm Su.scr Su.mod hL.mod hL.acc hL.acc hL.acc hL.acc8 hL.acc8 hL.acc8
    (by rw [mu]; exact lt) (by rw [mu]; exact lt) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact .inl rfl)) fun w ⟨kw, ltw, ew⟩ => ?_
  have hx : w.gpr .x19 = BitVec.ofNat 64 (j - 1) := by rw [kw.gpr _ (x19_not_clob _), xu]
  have Uw := kw.unch
  rw [mu] at Uw ew
  refine ⟨⟨hx, St.write hL (Su.op hL (Or.inl rfl) kw) Uw ltw ?_⟩, hx⟩
  rw [ew, vt, ← Lean.Grind.Semiring.pow_add]
  congr 1
  rw [← Nat.mul_add, ← Nat.two_mul, show k - (j - 1) = k - j + 1 by omega_arith, Nat.pow_succ, Nat.mul_comm 2]

/-- `acc` squared `k` times. -/
theorem sqN_ok {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size) (B : Backend P m)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {s₀ s : State} {k v : Nat} (hs1 : 1 ≤ k)
    (hs : k < 32768) {env : List (Option Nat)} (h : OpsSt P base size m s₀ s (some v) env) :
    WP isa (sqN P k) s fun t => OpsSt P base size m s₀ t (some (v * 2 ^ k)) env := by
  unfold sqN
  cases hst : stepName P.M with
  | none => exact squares_ok hL B hst hm hs1 (by omega_arith) h
  | some f =>
    obtain ⟨lt, hv⟩ := h.acc _ rfl
    refine WP.mono (stepCall_ok (B.step f hst) hm h.st.scr h.st.mod hL.mod hL.acc hL.acc8 hL.acc
      (hL.mo_w _ (List.mem_cons_self ..)) (.inl rfl) (by omega_arith) (fun _ => lt) lt) fun t ⟨kt, ltt, et⟩ => ?_
    refine h.write hL (h.st.op hL (Or.inl rfl) kt) kt.unch ltt ?_
    rw [et, ite_eq_left rfl, hv, sqs_pow, ← Lean.Grind.Semiring.pow_add]
    congr 1
    rw [← Nat.mul_add, ← Nat.two_mul, show 2 * 2 ^ (k - 1) = 2 ^ k by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega_arith]

/-- `acc` squared `k` times and multiplied by a slot. -/
theorem sqMul_ok {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size) (B : Backend P m)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {s₀ s : State} {k v i w : Nat} (hi : i < 10)
    (hs : k < 32768) {env : List (Option Nat)} (h : OpsSt P base size m s₀ s (some v) env)
    (hw : env.getD i none = some w) :
    WP isa (sqMul P k (at' P i)) s fun t => OpsSt P base size m s₀ t (some (v * 2 ^ k + w)) env := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := at_in hL hi
  unfold sqMul
  cases hst : stepName P.M with
  | none =>
    have hsq : WP isa (if k = 0 then .block [] else squares P k) s fun t =>
        OpsSt P base size m s₀ t (some (v * 2 ^ k)) env := by
      split
      · rename_i h0; subst h0
        exact WP.block_nil (by rw [Nat.pow_zero, Nat.mul_one]; exact h)
      · exact squares_ok hL B hst hm (by omega_arith) (by omega_arith) h
    refine WP.seq (WP.mono hsq fun u hu => ?_)
    obtain ⟨lt, hv⟩ := hu.acc _ rfl
    obtain ⟨lti, hvi⟩ := hu.env i w hi hw
    refine WP.mono (mul_ok B hst hm hu.st.scr hu.st.mod hL.mod hL.acc hL.acc h1 hL.acc8 hL.acc8 h2 lt lti (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inl rfl
        · exact .inr h5)) fun t ⟨kt, ltt, et⟩ => ?_
    refine hu.write hL (hu.st.op hL (Or.inl rfl) kt) kt.unch ltt ?_
    rw [et, hv, hvi, ← Lean.Grind.Semiring.pow_add]
  | some f =>
    obtain ⟨lt, hv⟩ := h.acc _ rfl
    obtain ⟨lti, hvi⟩ := h.env i w hi hw
    have hn0 := hL.n0
    refine WP.mono (stepCall_ok (B.step f hst) hm h.st.scr h.st.mod hL.mod hL.acc hL.acc8 h1
      (hL.mo_w _ (List.mem_cons_self ..)) (.inr h3) (by omega_arith) (fun _ => lt) lti) fun t ⟨kt, ltt, et⟩ => ?_
    refine h.write hL (h.st.op hL (Or.inl rfl) kt) kt.unch ltt ?_
    rw [et, ite_eq_right (by omega_arith), hv, hvi, sqs_pow, ← Lean.Grind.Semiring.pow_add]

theorem packOps_lt {e : Nat} {env : List (Option Nat)} : ∀ {l : List (Nat × Nat)} {a : Nat}, evalMuls a env l = some e →
    packOps l < 256 ^ l.length
  | [], _, _ => by decide
  | (k, i) :: l, a, h => by
    simp only [evalMuls] at h
    split at h
    · split at h
      · rename_i hk
        have := packOps_lt h
        rw [packOps, List.length_cons, Nat.pow_succ]
        omega_arith
      · cases h
    · cases h

/-- The fields of the low byte. -/
theorem pack_fields {k i w : Nat} (hk : k < 31) (hi : i < 8) (hw : k + 1 + 32 * i + 256 * w < 2 ^ 64) :
    31#64 &&& BitVec.ofNat 64 (k + 1 + 32 * i + 256 * w) = BitVec.ofNat 64 (k + 1) ∧
    BitVec.ofNat 64 (k + 1 + 32 * i + 256 * w) >>> 5 &&& 7#64 = BitVec.ofNat 64 i ∧
    BitVec.ofNat 64 (k + 1 + 32 * i + 256 * w) >>> 8 = BitVec.ofNat 64 w := by
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_comm,
      show (31 % 2 ^ 64 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega_using [hk, hw]
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (7 % 2 ^ 64 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    omega_using [hk, hi, hw]
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_using [hk, hi, hw]

/-- The arguments of the operation in the low byte. -/
theorem mulsArgs_ok {P : ChainCfg} (hn : 8 * P.M.n < 2 ^ 16) (ht : P.slot 8 < 2 ^ 16) (s : State) {k i w : Nat} (hk : k < 31) (hi : i < 8)
    (hw : k + 1 + 32 * i + 256 * w < 2 ^ 64) (h19 : s.gpr .x19 = BitVec.ofNat 64 (k + 1 + 32 * i + 256 * w)) :
    WP isa (.block (mulsArgs P)) s fun t => t.gpr .x1 = BitVec.ofNat 64 (k + 1) ∧
      t.gpr .x2 = BitVec.ofNat 64 (P.slot i) ∧ Keeps [.x1, .x2, .x3] s t ∧ t.v = s.v := by
  obtain ⟨f1, f2, -⟩ := pack_fields hk hi hw
  apply WP.of_runBlock
  simp only [mulsArgs, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 16 * 0 < Size.x.bits by decide,
    show (5 : Nat) < Size.x.bits by decide, ite_true, RegUpd.gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_false,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [h19]; exact f1
  · rw [h19]
    have v : ∀ x, x < 2 ^ 16 → (BitVec.setWidth Size.x.bits (BitVec.ofNat 16 x) <<< (16 * 0) : BitVec 64) =
        BitVec.ofNat 64 x := by
      intro x hx
      apply BitVec.eq_of_toNat_eq
      simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Size.bits]; omega_arith
    have htbl : P.tbl < 2 ^ 16 := by unfold ChainCfg.slot at ht; omega_arith
    show (BitVec.ofNat 64 (k + 1 + 32 * i + 256 * w) >>> 5 &&& 7#64) * _ + _ = _
    rw [f2, v _ hn, v _ htbl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    rw [ChainCfg.slot, Nat.mul_comm i, Nat.add_comm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- One operation of `x19`. -/
theorem mulsBody_ok {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size)
    {f : String} (hO : StepOk P.M P.acc)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {s₀ u t : State} {k i v b w : Nat} (hk : k < 31) (hi : i < 8)
    {env : List (Option Nat)} (hx0 : Scr t base size)
    (h : OpsSt P base size m s₀ { u with mem := t.mem } (some v) env) (hb : env.getD i none = some b)
    (hw : k + 1 + 32 * i + 256 * w < 2 ^ 64) (h19 : t.gpr .x19 = BitVec.ofNat 64 (k + 1 + 32 * i + 256 * w)) :
    WP isa (.seq (.block (mulsArgs P)) (.seq (.call f (stepFn P.M P.acc)) (.block [.lsr .x .x19 .x19 8]))) t fun z =>
      z.gpr .x19 = BitVec.ofNat 64 w ∧ KeepRegs (.x30 :: powClob P.M.n) t z ∧ z.v .v29 = t.v .v29 ∧
      OpsSt P base size m s₀ { u with mem := z.mem } (some (v * 2 ^ k + b)) env := by
  have hn9 : P.M.n < 10 := by rcases hO.n with h | ⟨Q, hQ, h, -⟩
                              · omega_arith
                              · obtain ⟨-, tq, e⟩ := prodField_eq hQ
                                have : Q.n = P.M.n := by rw [e]; rfl
                                omega_arith
  have henc := hx0.enc
  have hsl := slot_le P (i := 8) (by decide)
  have htb := hL.tbl
  obtain ⟨h1, h2, h3, h4, h5⟩ := at_in hL (show i < 10 by omega_arith)
  have hat : at' P i = P.slot i := by unfold at'; exact ite_eq_right (by omega_arith)
  rw [hat] at h1 h2 h3 h4 h5
  obtain ⟨lt, hv⟩ := h.acc _ rfl
  obtain ⟨lti, hvi⟩ := h.env i b (by omega_arith) hb
  rw [hat] at lti hvi
  refine WP.seq (WP.mono (mulsArgs_ok (by omega_arith) (by have := hL.n0; omega_arith) t hk hi hw h19) fun q ⟨q1, q2, kq, vq⟩ => ?_)
  have hq := hx0.of_keeps kq (by decide)
  have qm : q.mem = t.mem := kq.mem
  refine WP.seq (WP.mono (stepAt_ok hO hm hq (by rw [qm]; exact h.st.mod) hL.mod hL.acc hL.acc8 h1
    (hL.mo_w _ (List.mem_cons_self ..)) (.inr h3) (by omega_arith) q1 q2 (fun _ => by rw [qm]; exact lt) (by rw [qm]; exact lti))
    fun c ⟨kc, vc, Oc, ltc, ec⟩ => ?_)
  rw [qm] at Oc ec
  have c19 : c.gpr .x19 = BitVec.ofNat 64 (k + 1 + 32 * i + 256 * w) := by
    rw [kc.gpr _ (by
      simp only [List.mem_cons, reduceCtorEq, false_or]; exact x19_not_clob _), kq.gpr _ (by decide), h19]
  refine WP.mono (show WP isa (.block [.lsr .x .x19 .x19 8]) c fun z => z.gpr .x19 = c.gpr .x19 >>> 8 ∧
      Keeps [.x19] c z ∧ z.v = c.v from by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (8 : Nat) < Size.x.bits by decide, ite_true,
      RegUpd.gpr_write, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
    simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]) fun z ⟨z19, kz, vz⟩ => ?_
  have zm : z.mem = c.mem := kz.mem
  refine ⟨?_, ⟨fun r hr => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [z19, c19]; exact (pack_fields hk hi hw).2.2
  · simp only [powClob, List.mem_cons, not_or] at hr
    have hc : ∀ x ∈ [Reg.x1, .x2, .x3], x ∈ clob P.M.n := by simp [clob]
    rw [kz.gpr r (by simpa using hr.2.1), kc.gpr r (by simp [hr.1, hr.2.2]), kq.gpr r fun h => hr.2.2 (hc r h)]
  · rw [kz.rd, kc.rd, kq.rd]
  · rw [kz.wr, kc.wr, kq.wr]
  · rw [kz.sp, kc.sp, kq.sp]
  · rw [vz, vc, vq]
  · have kt : OpKeep P.M base P.acc { u with mem := t.mem } { u with mem := z.mem } :=
      ⟨fun _ _ => rfl, rfl, rfl, rfl, fun x hx _ => by
        show z.mem x = t.mem x
        rw [zm]; exact Oc x hx⟩
    refine h.write hL (h.st.op hL (Or.inl rfl) kt) kt.unch (by show wordsVal z.mem base P.acc P.M.n < m; rw [zm]; exact ltc) ?_
    show toM m (2 ^ (64 * P.M.n)) (wordsVal z.mem base P.acc P.M.n) = _
    change toM m (2 ^ (64 * P.M.n)) (wordsVal t.mem base P.acc P.M.n) = _ at hv
    change toM m (2 ^ (64 * P.M.n)) (wordsVal t.mem base (P.slot i) P.M.n) = _ at hvi
    have hn0 := hL.n0
    rw [zm, ec, ite_eq_right (by omega_arith), hv, hvi, sqs_pow, ← Lean.Grind.Semiring.pow_add]

/-- The function of several operations. -/
theorem mulsFn_ok {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size)
    {f : String} (hO : StepOk P.M P.acc)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {s₀ u s : State} {v e : Nat} {env : List (Option Nat)} {l : List (Nat × Nat)}
    (hs : Scr s base size) (h : OpsSt P base size m s₀ { u with mem := s.mem } (some v) env) (hl : l ≠ []) (hl8 : l.length ≤ 8)
    (he : evalMuls v env l = some e) (h19 : s.gpr .x19 = BitVec.ofNat 64 (packOps l)) :
    WP isa (mulsFn f P) s fun t => KeepRegs (powClob P.M.n) s t ∧ laneOf t .v29 0 = laneOf s .v29 0 ∧
      OpsSt P base size m s₀ { u with mem := t.mem } (some e) env := by
  have h0 : Reg.x0 ∉ Reg.x30 :: powClob P.M.n := by
    simp only [powClob, List.mem_cons, reduceCtorEq, false_or]; exact x0_not_clob _
  rw [mulsFn]
  refine WP.seq (WP.mono (insOf_ok [(.x30, .v29, 1)] s (by simp) (by simp)) fun a ⟨ag, am, ard, awr, asp, al, ao⟩ => ?_)
  have ka : KeepRegs (.x30 :: powClob P.M.n) s a := ⟨fun r _ => congrFun ag r, ard, awr, asp⟩
  refine WP.seq (WP.mono (Q := fun t : State => KeepRegs (.x30 :: powClob P.M.n) a t ∧ t.v .v29 = a.v .v29 ∧
      OpsSt P base size m s₀ { u with mem := t.mem } (some e) env) ?_ fun t ⟨kt, vt, ot⟩ => ?_)
  · refine WP.loop (M := isa) (fun j (t : State) => ∃ (l : List (Nat × Nat)) (v : Nat), l.length = j ∧ 1 ≤ j ∧ j ≤ 8 ∧
      evalMuls v env l = some e ∧ t.gpr .x19 = BitVec.ofNat 64 (packOps l) ∧ KeepRegs (.x30 :: powClob P.M.n) a t ∧
      t.v .v29 = a.v .v29 ∧ OpsSt P base size m s₀ { u with mem := t.mem } (some v) env)
      (fun j t ⟨l, v, lj, j1, j8, he, h19, kt, vt, ot⟩ => ?_) l.length a
      ⟨l, v, rfl, List.length_pos_iff.mpr hl, hl8, he, by rw [ag, h19], ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, am ▸ h⟩
    cases l with
    | nil => rw [← lj] at j1; exact absurd j1 (by decide)
    | cons p l =>
      obtain ⟨k, i⟩ := p
      have hlt := packOps_lt he
      have h64 : packOps ((k, i) :: l) < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (by
        rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by decide) (by rw [lj]; exact j8))
      simp only [evalMuls] at he
      split at he
      · rename_i b hb
        split at he
        · rename_i hk
          have hst := (hs.of_keepRegs ka h0).of_keepRegs kt h0
          refine WP.mono (mulsBody_ok hL hO hm hk.2 hk.1 hst ot hb h64 h19) fun z ⟨z19, kz, vz, oz⟩ => ?_
          have hw : packOps l < 2 ^ 64 := by rw [packOps] at h64; omega_arith
          have hz : (z.read .x .x19 != 0) = decide (packOps l ≠ 0) := by
            rw [read_x, z19]
            by_cases hj : packOps l = 0
            · rw [hj]; rfl
            · rw [decide_eq_true hj, bne_iff_ne, ne_eq]
              intro hc
              have := congrArg BitVec.toNat hc
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
              exact hj this
          cases l with
          | nil =>
            refine Or.inl ⟨by show some (z.read .x .x19 != 0) = some false; rw [hz]; rfl, kt.trans kz, vz.trans vt, ?_⟩
            obtain rfl := Option.some.inj he
            exact oz
          | cons p' l' =>
            refine Or.inr ⟨?_, l'.length + 1, by simp at lj; omega_arith, p' :: l', _, rfl, by omega_arith, by simp at lj; omega_arith,
              he, z19, kt.trans kz, vz.trans vt, oz⟩
            show some (z.read .x .x19 != 0) = some true
            rw [hz, decide_eq_true]
            obtain ⟨k', i'⟩ := p'
            rw [packOps]; omega_arith
        · cases he
      · cases he
  · refine WP.mono (Mont.WP.block_novec (by simp [vdstOf]) (umovOf_ok [(.x30, .v29, 1)] t (by simp) (by simp)))
      fun z ⟨⟨zm, zrd, zwr, zsp, zl, zg⟩, zv⟩ => ?_
    refine ⟨⟨fun r hr => ?_, zrd.trans (kt.rd.trans ard), zwr.trans (kt.wr.trans awr), zsp.trans (kt.sp.trans asp)⟩, ?_, zm ▸ ot⟩
    · by_cases hx : r = .x30
      · rw [hx, zl (.x30, .v29, 1) (by simp)]
        show laneOf t .v29 1 = _
        rw [laneOf, vt]
        exact al (.x30, .v29, 1) (by simp)
      · rw [zg r (by simpa using hx), kt.gpr r (by simp [hx, hr]), ag]
    · rw [laneOf, zv, vt]
      exact ao .v29 0 (by decide) (by simp)

/-- Several operations. -/
theorem mulsN_ok {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size) (B : Backend P m)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {s₀ : State} {e : Nat} {env : List (Option Nat)} (l : List (Nat × Nat)) {s : State} {v : Nat}
    (hl : l ≠ []) (hl8 : l.length ≤ 8) (h : OpsSt P base size m s₀ s (some v) env) (he : evalMuls v env l = some e) :
    WP isa (mulsN P l) s fun t => OpsSt P base size m s₀ t (some e) env := by
  unfold mulsN
  cases hst : stepName P.M with
  | none =>
    clear hl8
    dsimp only
    have seq : ∀ (l : List (Nat × Nat)) {s : State} {v : Nat}, OpsSt P base size m s₀ s (some v) env → evalMuls v env l = some e →
        WP isa (progs (l.map fun (k, i) => sqMul P k (at' P i))) s fun t => OpsSt P base size m s₀ t (some e) env := by
      intro l
      induction l with
      | nil =>
        intro s v h he
        obtain rfl := Option.some.inj he
        exact WP.block_nil h
      | cons p l ih =>
        intro s v h he
        obtain ⟨k, i⟩ := p
        simp only [evalMuls] at he
        split at he
        · rename_i b hb
          split at he
          · rename_i hk
            have one := sqMul_ok hL B hm (k := k) (i := i) (by omega_arith) (by omega_arith) h hb
            cases l with
            | nil =>
              obtain rfl := Option.some.inj he
              exact one
            | cons p' l' => exact WP.seq (WP.mono one fun t ht => ih ht he)
          · cases he
        · cases he
    exact seq l h he
  | some f =>
    have hO := B.step f hst
    dsimp only
    rw [mulsCall]
    refine WP.seq ?_
    rw [show ∀ c : List Instr, .vop (.ins .d2 .v29 0 .x30) :: c = insOf [(.x30, .v29, 0)] ++ c from fun _ => rfl,
      WP.block_append_iff]
    refine WP.mono (insOf_ok [(.x30, .v29, 0)] s (by simp) (by simp)) fun a ⟨ag, am, ard, awr, asp, al, _⟩ => ?_
    refine WP.mono (Mont.WP.block_novec (Mont.const64_novec _ _) (const64_ok a .x19 _)) fun q ⟨⟨q19, kq⟩, vq⟩ => ?_
    have Kq : KeepRegs (powClob P.M.n) s q := ⟨fun r hr => by
      simp only [powClob, List.mem_cons, not_or] at hr
      rw [kq.gpr r (by simpa using hr.1), ag], kq.rd.trans ard, kq.wr.trans awr, kq.sp.trans asp⟩
    have h0 : Reg.x0 ∉ powClob P.M.n := by
      simp only [powClob, List.mem_cons, reduceCtorEq, false_or]; exact x0_not_clob _
    have hq := h.st.scr.of_keepRegs Kq h0
    have qm : q.mem = s.mem := kq.mem.trans am
    have hq' : Scr q.callEntry base size :=
      ⟨(State.callEntry_gpr _ (by decide)).trans hq.x0, hq.wr, hq.nowrap, hq.enc⟩
    refine WP.seq (WP.mono (callRet_ok (Q := fun t : State => KeepRegs (.x30 :: powClob P.M.n) q t ∧ laneOf t .v29 0 = laneOf q .v29 0 ∧
        OpsSt P base size m s₀ { s with mem := t.mem } (some e) env)
      (WP.mono (mulsFn_ok hL hO hm (u := s) hq' (by rw [State.callEntry_mem, qm]; exact h) hl hl8 he
        ((State.callEntry_gpr _ (by decide)).trans q19)) fun t ⟨kt, vt, ot⟩ => ⟨kt.gpr _ (by
          simp only [powClob, List.mem_cons, reduceCtorEq, false_or]; exact x30_not_clob _),
          ⟨fun r hr => ?_, kt.rd, kt.wr, kt.sp⟩, vt, ot⟩)) fun t ⟨kt, vt, ot⟩ => ?_)
    · simp only [List.mem_cons, not_or] at hr
      rw [kt.gpr r hr.2, State.callEntry_gpr _ (by
        have hlink : ∀ r ∈ [Reg.x16, .x17], r ∈ powClob P.M.n := by simp [powClob, clob]
        simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hr.2 (e ▸ hlink _ (by simp)), fun e => hr.2 (e ▸ hlink _ (by simp)), hr.1⟩)]
    · refine WP.mono (umovOf_ok [(.x30, .v29, 0)] t (by simp) (by simp)) fun z ⟨zm, zrd, zwr, zsp, zl, zg⟩ => ?_
      have kz : KeepRegs (powClob P.M.n) s z := by
        refine ⟨fun r hr => ?_, zrd.trans (kt.rd.trans Kq.rd), zwr.trans (kt.wr.trans Kq.wr), zsp.trans (kt.sp.trans Kq.sp)⟩
        by_cases hx : r = .x30
        · rw [hx, zl (.x30, .v29, 0) (by simp)]
          show laneOf t .v29 0 = _
          rw [vt, laneOf, vq]
          exact al (.x30, .v29, 0) (by simp)
        · rw [zg r (by simpa using hx), kt.gpr r (by simp [hx, hr]), Kq.gpr r hr]
      exact ⟨⟨h.st.scr.of_keepRegs kz h0, h.st.keep.trans kz, by rw [zm]; exact ot.st.unch, by rw [zm]; exact ot.st.mod⟩,
        by rw [zm]; exact ot.acc, by rw [zm]; exact ot.env⟩

theorem run_ok {P : ChainCfg} {base : Addr} {size m : Nat} [NeZero m] (hL : ChainLay P size) (B : Backend P m)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {s₀ : State} {e : Nat} :
    ∀ (ops : List Op) {s : State} {acc : Option Nat} {env : List (Option Nat)}, env.length = 10 →
      OpsSt P base size m s₀ s acc env → evalOps acc env ops = some e →
      WP isa (run P ops) s fun t => ChainSt P base size m s₀ t ∧ wordsVal t.mem base P.acc P.M.n < m ∧
        toM m (2 ^ (64 * P.M.n)) (wordsVal t.mem base P.acc P.M.n) = bv P base m s₀ ^ e
  | [], s, acc, env, _, h, he => WP.block_nil ⟨h.st, h.acc e he⟩
  | .load i :: r, s, acc, env, hl, h, he => by
    rw [evalOps_load] at he
    split at he
    · rename_i v hv
      split at he
      · rename_i hi
        obtain ⟨h1, h2, h3, h4, h5⟩ := at_in hL hi
        obtain ⟨lti, hvi⟩ := h.env i v hi hv
        have hn := h.st.scr.nowrap
        refine WP.seq (WP.mono (copy_ok P.M.n h.st.scr hL.acc h1 hL.acc8 h2 (by omega_arith))
          fun t ⟨et, kt, Ot⟩ => run_ok hL B hm r hl (?_ : OpsSt P base size m s₀ t (some v) env) he)
        exact h.write hL (h.st.copy (Or.inl rfl) kt Ot hL) (Ot.unch.mono fun w hw => by simp at hw; simp [hw])
          (by rw [et]; exact lti) (by rw [et]; exact hvi)
      · cases he
    · cases he
  | .save i :: r, s, acc, env, hl, h, he => by
    cases acc with
    | none => cases he
    | some a =>
      simp only [evalOps] at he
      split at he
      · rename_i hi
        obtain ⟨lt, hv⟩ := h.acc a rfl
        have hs := slot_le P (i := i) (by omega_arith)
        have hn := h.st.scr.nowrap
        have ha := slot_acc hL (i := i) (by omega_arith)
        have hacc := hL.acc
        have htbl := hL.tbl
        refine WP.seq (WP.mono (copy_ok P.M.n h.st.scr (by omega_arith) hL.acc (slot_mod8 P hL.tbl8 i) hL.acc8
          (by omega_arith)) fun t ⟨et, kt, Ot⟩ => run_ok hL B hm r (by rw [List.length_set]; exact hl)
            (?_ : OpsSt P base size m s₀ t (some a) (env.set i (some a))) he)
        refine ⟨h.st.copy (Or.inr hs) kt Ot hL, fun w e => ?_, fun j w hj e => ?_⟩
        · obtain rfl := Option.some.inj e
          rw [Ot.wordsVal ha.symm (by omega_arith)]; exact ⟨lt, hv⟩
        · by_cases hij : i = j
          · subst hij
            have e' : a = w := by
              simpa [List.getD_eq_getElem?_getD, List.getElem?_set_self (show i < env.length by omega_arith)] using e
            subst e'
            rw [at', ite_eq_right (by omega_arith), et]; exact ⟨lt, hv⟩
          · have e' : env.getD j none = some w := by
              simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij] using e
            obtain ⟨j1, -, -, -, -⟩ := at_in hL hj
            rw [Ot.wordsVal (by
              unfold at'
              split
              · have := hL.base_tbl; omega_arith
              · exact slot_apart P (Ne.symm hij)) (by omega_arith)]
            exact h.env j w hj e'
      · cases he
  | .sq k :: r, s, acc, env, hl, h, he => by
    cases acc with
    | none => cases he
    | some a =>
      simp only [evalOps] at he
      split at he
      · rename_i hk
        exact WP.seq (WP.mono (sqN_ok hL B hm hk.1 hk.2 h) fun t ht => run_ok hL B hm r hl ht he)
      · cases he
  | .mul k i :: r, s, acc, env, hl, h, he => by
    cases acc with
    | none => cases he
    | some a =>
      cases hb : env.getD i none with
      | none => simp only [evalOps, hb] at he; cases he
      | some b =>
        simp only [evalOps, hb] at he
        split at he
        · rename_i hk
          exact WP.seq (WP.mono (sqMul_ok hL B hm hk.1 hk.2 h hb) fun t ht => run_ok hL B hm r hl ht he)
        · cases he
  | .muls l :: r, s, acc, env, hl, h, he => by
    cases acc with
    | none => cases he
    | some a =>
      simp only [evalOps] at he
      split at he
      · rename_i hk
        split at he
        · rename_i b hb
          exact WP.seq (WP.mono (mulsN_ok hL B hm l hk.1 hk.2 h hb) fun t ht => run_ok hL B hm r hl ht he)
        · cases he
      · cases he

/-- `[acc] = [base]^e` in Montgomery form, for operations that compute `e`;
only `powClob` and `chainW` change. -/
theorem pow_ok {P : ChainCfg} {base : Addr} {size m e : Nat} [NeZero m] (hL : ChainLay P size) (B : Backend P m)
    (hm : UnitMod m (2 ^ (64 * P.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hB : wordsVal s.mem base P.base P.M.n < m) (hC : OpsOk (rootOps P e) e) :
    WP isa (pow P e) s fun s' => KeepRegs (powClob P.M.n) s s' ∧ Unch base (chainW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ e := by
  have S₀ : ChainSt P base size m s s := ⟨hs, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _, hM⟩
  refine WP.mono (run_ok hL B hm (rootOps P e) (env := [none, none, none, none, none, none, none, none, none, some 1])
    rfl (⟨S₀, nofun, fun i v hi h => ?_⟩ : OpsSt P base size m s s none _) hC)
    fun t ⟨S, lt, v⟩ => ⟨S.keep, S.unch, lt, v⟩
  by_cases h9 : i = 9
  · subst h9
    obtain rfl : 1 = v := by simpa using h
    exact ⟨hB, by rw [Lean.Grind.Semiring.pow_one]; rfl⟩
  · exfalso
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega_arith
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h

end VG.Proof.EcKey.Compressed.AArch64.Chain

end

end

/-! # Root exponentiation reuses the existing field multiplication backend -/

@[expose] public section
namespace VG.Proof.EcKey.Compressed.AArch64
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Ecdsa.AArch64
open VG.Impl.EcKey.Compressed.AArch64
open VG.Impl.Ecdh.AArch64 (W2)
open VG.Impl.Weierstrass.AArch64 (copy)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

 def rootSlots : List Nat := [ACC, TMP, RX, RY, RZ, DX, DY, DZ, TX, TY, TZ]
 def rootWrites (c : Cfg) : List (Nat × Nat) :=
  [(c.sl ACC, 8 * c.n), (c.sl RX, 9 * (8 * c.n)), (c.sl TMP, 8 * c.n)]

/-- If the power calls a function (`Chain.stepName`), it is one that can be called. -/
 def StepCall (c : Cfg) : Prop := ∀ f, Chain.stepName c.MP' = some f → Chain.StepOk c.MP' (c.sl ACC)

 theorem stepCall_none {c : Cfg} (h : Chain.stepName c.MP' = none) : StepCall c := by
  intro f hf; rw [h] at hf; cases hf

 theorem rootTable_end (c : Cfg) : c.sl RX + 9 * (8 * c.n) = c.sl T0 := by
  rw [sl_eq c RX (by decide), sl_eq c T0 (by decide)]
  simp only [RX, T0]
  omega_using []

 theorem fixedOk_rootWrites {c : Cfg} (_hc : BaseCfgOk c) : FixedOk c (rootWrites c) := by
  intro w hw
  simp only [rootWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (by decide : 12 < ACC)))
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (by decide : 12 < RX)))
  · exact fixedOk_slW (l := [TMP]) (by decide) _ (by simp [slW])

 theorem apart_rootWrites {c : Cfg} (_hc : BaseCfgOk c) {i : Nat} (_hi : i < 45)
    (hw : i ∉ rootSlots) :
    ∀ w ∈ rootWrites c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  have ha : i ≠ ACC := fun h => hw (h ▸ (by simp [rootSlots]))
  have ht : i ≠ TMP := fun h => hw (h ▸ (by simp [rootSlots]))
  have htable : i < RX ∨ T0 ≤ i := by
    simp only [rootSlots, ACC, TMP, RX, RY, RZ, DX, DY, DZ, TX, TY, TZ,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    change i < 14 ∨ 23 ≤ i
    omega_using [hw]
  intro w h
  simp only [rootWrites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact sl_apart c ha
  · rw [rootTable_end]
    rcases htable with h | h
    · exact .inl (sl_lt c h ht (by decide))
    · exact .inr (by
        rw [sl_eq c T0 (by decide), sl_eq c i ht]
        have := Nat.mul_le_mul_left (8 * c.n) h
        omega_using [this])
  · exact sl_apart c ht (.inl ht) (.inr (by omega_using [_hi]))

 theorem rootChain_lay {c : Cfg} (hc : BaseCfgOk c) (e : Nat) :
    ChainLay (rootChain c e) size := by
  change ChainLay (ChainCfg.ofExp c.MP' (c.sl ACC) (c.sl W2) (c.sl RX) e) size
  dsimp only [ChainCfg.ofExp]
  refine ⟨hc.n0, sl_le c hc.n10 (i := ACC) (by decide), sl_le c hc.n10 (i := W2) (by decide), ?_,
    sl_mod8 c ACC, sl_mod8 c W2, sl_mod8 c RX, MP'_A c, sl_apart c (i := ACC) (j := W2) (by decide),
    ?_, ?_, sl_apart c (i := ACC) (j := TMP) (by decide),
    sl_apart c (i := W2) (j := TMP) (by decide),
    ?_, ?_, sl_apart c (i := W2) (j := MP) (by decide)⟩
  · change c.sl RX + 9 * (8 * c.n) ≤ size
    rw [rootTable_end]; have := sl_le c hc.n10 (i := T0) (by decide); omega_using [this]
  · exact .inr (by change c.sl RX + 9 * (8 * c.n) ≤ c.sl ACC; rw [rootTable_end]; exact Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (by decide : T0 < ACC)))
  · exact .inr (by change c.sl RX + 9 * (8 * c.n) ≤ c.sl W2; rw [rootTable_end]; exact Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (by decide : T0 < W2)))
  · change c.sl RX + 9 * (8 * c.n) ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl RX
    by_cases h : c.n = 6 ∨ c.n = 8 ∨ c.n = 9
    · left
      rw [rootTable_end, sl_tmp c h, sl_eq c T0 (by decide)]
      simp only [VG.Impl.Weierstrass.AArch64.Mont.moAt, T0]
      rcases h with h | h | h <;> rw [h] <;> omega_arith
    · right
      rw [sl_aff c h, sl_aff c h]
      simp only [TMP, RX]
      omega_arith
  · intro w hw
    change w ∈ rootWrites c at hw
    exact apart_rootWrites hc (i := MP) (by decide) (by decide) w hw

 theorem rootChain_backend {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) (e : Nat) :
    Chain.Backend (rootChain c e) c.C.p := by
  refine ⟨hst, hc.call_p, fun _ => .inr ⟨?_, ?_, ?_⟩⟩
  · exact sl_own_fn c hc.n10 (i := ACC) (by decide) (by decide)
  · exact sl_own_fn c hc.n10 (i := W2) (by decide) (by decide)
  · change c.sl RX + 9 * (8 * c.n) ≤ VG.Proof.Weierstrass.AArch64.Mont.own c.n
    rw [rootTable_end]
    exact Nat.le_trans (Nat.le_add_right _ _) (sl_own_fn c hc.n10 (i := T0) (by decide) (by decide))

/-- The operations of the root's power compute it. -/
 abbrev RootOk (c : Cfg) (e : Nat) : Prop := Chain.OpsOk (Chain.rootOps (rootChain c e) e) e

 theorem rootPower_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {e : Nat}
    (he : RootOk c e) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkA c.MP' size c.C.p s.mem base)
    (hB : sv c base s W2 < c.C.p) :
    WP isa (rootPower c e) s fun t => KeepRegs (powClob c.n) s t ∧
      Unch base (rootWrites c) s.mem t.mem ∧ sv c base t ACC < c.C.p ∧
      toM c.C.p (2 ^ (64 * c.n)) (sv c base t ACC) =
        toM c.C.p (2 ^ (64 * c.n)) (sv c base s W2) ^ e :=
  Chain.pow_ok (rootChain_lay hc e) (rootChain_backend hc hst e)
    (unitMod_pow_two hc.p_odd _) hs hM hB he

/-! ## Products outside the power -/

/-- What products through `ACC` and additions writing the slots `W` keep. -/
structure KeepA (c : Cfg) (base : Addr) (W : List Nat) (s s' : State) : Prop where
  keep : KeepRegs (clob c.n) s s'
  unch : Unch base (slW c (W ++ [ACC, TMP])) s.mem s'.mem

 theorem KeepA.of_op {c : Cfg} {base : Addr} {o : Nat} {s s' : State} (h : OpKeep c.MP' base (c.sl o) s s') :
    KeepA c base [o] s s' :=
  ⟨⟨h.gpr, h.rd, h.wr, h.sp⟩, unch_slots (MP'_n c) rfl h.unch (by simp) (by simp)⟩

 theorem KeepA.trans {c : Cfg} {base : Addr} {W W' : List Nat} {s t u : State} (h : KeepA c base W s t)
    (h' : KeepA c base W' t u) : KeepA c base (W ++ W') s u := by
  refine ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono fun w hw => ?_⟩
  simp only [slW, List.map_append, List.mem_append] at hw ⊢
  rcases hw with (hw | hw) | hw | hw
  · exact .inl (.inl hw)
  · exact .inr hw
  · exact .inl (.inr hw)
  · exact .inr hw

 theorem KeepA.scr {c : Cfg} {base : Addr} {W : List Nat} {s s' : State} (h : KeepA c base W s s')
    (hs : Scr s base size) : Scr s' base size := hs.of_keepRegs h.keep (x0_not_clob' _)

 theorem KeepA.sv {c : Cfg} {base : Addr} {W : List Nat} {s s' : State} (h : KeepA c base W s s')
    (h7 : c.n < 10) (hn : base.toNat + size ≤ 2 ^ 64) {i : Nat} (hi : i < 45) (hw : i ∉ W ++ [ACC, TMP]) :
    VG.Proof.Ecdsa.AArch64.sv c base s' i = VG.Proof.Ecdsa.AArch64.sv c base s i := by
  refine sv_unch h.unch h7 hn hi fun w hm => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have hi2 : i ≠ TMP := fun e => hw (e ▸ by simp)
  exact sl_apart c (fun e => hw (e ▸ hj)) (.inl hi2) (.inr (by omega_using [hi]))

/-- `[o] = [a] [b] R⁻¹ mod p`, by a call or inline (`mulA`). -/
 theorem mulA_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkA c.MP' size c.C.p s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hoT : o ≠ TMP) (haT : a ≠ TMP) (hbT : b ≠ TMP) (hoA : o ≠ ACC) (hbA : b ≠ ACC)
    (hB : sv c base s b < c.C.p) :
    WP isa (mulA c (c.sl o) (c.sl a) (c.sl b)) s fun t => KeepA c base [o] s t ∧ sv c base t o < c.C.p ∧
      toM c.C.p (2 ^ (64 * c.n)) (sv c base t o) =
        toM c.C.p (2 ^ (64 * c.n)) (sv c base s a) * toM c.C.p (2 ^ (64 * c.n)) (sv c base s b) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hm := unitMod_pow_two hc.p_odd (64 * c.n)
  have hA : ACC < 45 := by decide
  have hAT : ACC ≠ TMP := by decide
  unfold mulA
  cases h : Chain.stepName c.MP' with
  | none =>
    exact WP.mono (slMulP_ok hc hs hM ho ha hb hoT haT hbT hB) fun t ⟨k, lt, e⟩ =>
      ⟨KeepA.of_op k, lt, toM_mul hm e⟩
  | some f =>
    have hS := hst f h
    have hcp : WP isa (.block (if c.sl a = c.sl ACC then [] else copy c.n (c.sl ACC) (c.sl a))) s fun u =>
        KeepRegs (clob c.n) s u ∧ Outside base (c.sl ACC) (8 * c.n) s.mem u.mem ∧
        sv c base u ACC = sv c base s a := by
      split
      · rename_i e
        refine WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _, ?_⟩
        simp only [sv, e]
      · rename_i e
        have hne : ACC ≠ a := fun h => e (h ▸ rfl)
        refine WP.mono (copy_ok c.n hs (sl_le c h7 hA) (sl_le c h7 ha) (sl_mod8 c _) (sl_mod8 c _)
          (by have := sl_apart c hne (.inl hAT) (.inl haT); omega_arith)) fun u ⟨e, k, O⟩ => ⟨?_, O, e⟩
        exact k.mono (by simp [clob])
    refine WP.seq (WP.mono hcp fun u ⟨ku, Ou, eu⟩ => ?_)
    have hu := hs.of_keepRegs ku (x0_not_clob' _)
    have hmp : sv c base u MP = sv c base s MP :=
      Ou.wordsVal (sl_apart c (by decide)) (by have := sl_le c h7 (i := MP) (by decide); omega_arith)
    have hMu : ModOkA c.MP' size c.C.p u.mem base := modP_of hc (hmp.trans hM.val)
    have ebu : sv c base u b = sv c base s b :=
      Ou.wordsVal (sl_apart c hbA (.inl hbT) (.inl hAT)) (by have := sl_le c h7 hb; omega_arith)
    have hn16 : (0 : Nat) + 1 < 2 ^ 16 := by decide
    refine WP.seq (WP.mono (Chain.stepCall_ok (M := c.MP') hS hm hu hMu (MP'_A c) (sl_le c h7 hA) (sl_mod8 c _)
      (sl_le c h7 hb) (sl_apart c (i := MP) (j := ACC) (by decide)) (.inr (sl_apart c hbA (.inl hbT) (.inl hAT)))
      hn16 (fun h => absurd h (by decide)) (by change sv c base u b < _; rw [ebu]; exact hB)) fun v ⟨kv, ltv, ev⟩ => ?_)
    have hv := kv.scr hu
    refine WP.mono (copy_ok c.n hv (sl_le c h7 ho) (sl_le c h7 hA) (sl_mod8 c _) (sl_mod8 c _)
      (by have := sl_apart c hoA (.inl hoT) (.inl hAT); omega_arith)) fun t ⟨et, kt, Ot⟩ => ?_
    have eto : sv c base t o = sv c base v ACC := et
    refine ⟨⟨(ku.trans ⟨kv.gpr, kv.rd, kv.wr, kv.sp⟩).trans (kt.mono (by simp [clob])), ?_⟩, by rw [eto]; exact ltv, ?_⟩
    · exact unch_same (unch_same (slot_frame (by simp) (Nat.le_refl _) Ou)
        (unch_slots (MP'_n c) rfl kv.unch (by simp) (by simp))) (slot_frame (by simp) (Nat.le_refl _) Ot)
    · rw [ite_eq_right (fun e => hbA (sl_inj c hc.n0 e (.inr (by decide)) (.inl (by decide))))] at ev
      change toM c.C.p (2 ^ (64 * c.n)) (sv c base v ACC) = toM c.C.p (2 ^ (64 * c.n)) (sv c base u ACC) *
        toM c.C.p (2 ^ (64 * c.n)) (sv c base u b) at ev
      rw [eto, ev, eu, ebu]

/-- An operation writing only `o` and `ACC` or the temporary area keeps the invariant. -/
 theorem inv_updateA {c : Cfg} (hc : BaseCfgOk c) {L : List Nat} (hL : Lay c.MP' size (· ∈ L.map c.sl))
    (hLs : ∀ i ∈ L, i < 45 ∧ i ≠ TMP ∧ i ≠ ACC) {base : Addr} {V : List Nat} {E : Nat → Fin c.C.p} {s t : State}
    (hI : Inv c.MP' base size c.C.p (· ∈ L.map c.sl) V E s) {o : Nat} (ho : o ∈ L) (hk : KeepA c base [o] s t)
    (hr : sv c base t o < c.C.p) {v : Fin c.C.p} (hv : toM c.C.p (2 ^ (64 * c.n)) (sv c base t o) = v) :
    Inv c.MP' base size c.C.p (· ∈ L.map c.sl) (c.sl o :: V) (Fun.update E (c.sl o) v) t := by
  have h7 := hc.n10
  have hn := hI.scr.nowrap
  have keep : ∀ x ∈ V, x ≠ c.sl o → wordsVal t.mem base x c.n = wordsVal s.mem base x c.n := fun x hx hxo => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hI.sl x hx)
    obtain ⟨h45, hT, hA⟩ := hLs i hi
    have hio : i ≠ o := fun h => hxo (h ▸ rfl)
    exact hk.sv h7 hn h45 (by simp [hio, hT, hA])
  refine ⟨hk.scr hI.scr, modP_of hc ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hm : sv c base t MP = sv c base s MP := hk.sv h7 hn (by decide) (by
      have : MP ≠ o := fun h => by
        have := hL.mo _ (List.mem_map_of_mem ho)
        rw [← h] at this
        change c.sl MP + 8 * c.n ≤ c.sl MP ∨ c.sl MP + 8 * c.n ≤ c.sl MP at this
        have := hc.n0
        omega_arith
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨this, by decide, by decide⟩)
    exact hm.trans hI.mod.val
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_map_of_mem ho
    · exact hI.sl x hx
  · by_cases hxo : x = c.sl o
    · subst hxo; exact hr
    · have hx' := List.mem_of_ne_of_mem hxo hx
      show wordsVal t.mem base x c.n < _
      rw [keep x hx' hxo]; exact hI.lt x hx'
  · by_cases hxo : x = c.sl o
    · subst hxo; rw [Fun.update_self]; exact hv
    · have hx' := List.mem_of_ne_of_mem hxo hx
      show toM c.C.p (2 ^ (64 * c.n)) (wordsVal t.mem base x c.n) = _
      rw [keep x hx' hxo, Fun.update_of_ne hxo]; exact hI.val x hx'

/-- One operation (`opA`). -/
 theorem opA_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {L : List Nat}
    (hL : Lay c.MP' size (· ∈ L.map c.sl)) (hLs : ∀ i ∈ L, i < 45 ∧ i ≠ TMP ∧ i ≠ ACC) {base : Addr}
    {V : List Nat} {E : Nat → Fin c.C.p} {s : State} (hI : Inv c.MP' base size c.C.p (· ∈ L.map c.sl) V E s) {op : FOp}
    (hS : ∀ x ∈ op.out :: op.ins, x ∈ L) (hR : ∀ x ∈ (op.rename c.sl).ins, x ∈ V) :
    WP isa (opA c (op.rename c.sl)) s fun t => KeepA c base [op.out] s t ∧
      Inv c.MP' base size c.C.p (· ∈ L.map c.sl) ((op.rename c.sl).out :: V) ((op.rename c.sl).run E) t := by
  have hS' : ∀ x ∈ (op.rename c.sl).out :: (op.rename c.sl).ins, ∃ i ∈ L, x = c.sl i := fun x hx => by
    have hx' : x ∈ (op.out :: op.ins).map c.sl := by
      cases op <;> simpa [FOp.rename, FOp.out, FOp.ins] using hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
    exact ⟨i, hS i hi, rfl⟩
  have direct : WP isa (Impl.Weierstrass.AArch64.opProg c.MP' (op.rename c.sl)) s fun t => KeepA c base [op.out] s t ∧
      Inv c.MP' base size c.C.p (· ∈ L.map c.sl) ((op.rename c.sl).out :: V) ((op.rename c.sl).run E) t := by
    refine WP.mono (opProg_ok hL ⟨fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact sl_mod8 c i, MP'_A c, fun f m h => (hc.call_p f m h).2⟩ (unitMod_pow_two hc.p_odd (64 * c.n)) hI
      (fun x hx => by obtain ⟨i, hi, rfl⟩ := hS' x hx; exact List.mem_map_of_mem hi)
      (Low.of_call fun f m h x hx => by
        obtain ⟨i, hi, rfl⟩ := hS' x hx
        exact sl_own_fn c hc.n10 (hLs i hi).1 (hLs i hi).2.1) hR) fun t ⟨k, I⟩ => ⟨?_, I⟩
    rw [FOp.out_rename] at k
    exact KeepA.of_op k
  cases op with
  | add o a b => exact direct
  | sub o a b => exact direct
  | mul o a b =>
    simp only [FOp.rename, opA] at direct ⊢
    cases h : Chain.stepName c.MP' with
    | none => exact direct
    | some f =>
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS
      simp only [FOp.rename, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hR
      obtain ⟨ho, ha, hb⟩ := hS
      refine WP.mono (mulA_ok hc hst hI.scr hI.mod (hLs o ho).1 (hLs a ha).1 (hLs b hb).1 (hLs o ho).2.1 (hLs a ha).2.1
        (hLs b hb).2.1 (hLs o ho).2.2 (hLs b hb).2.2 (hI.lt _ hR.2)) fun t ⟨k, lt, e⟩ =>
        ⟨k, inv_updateA hc hL hLs hI ho k lt ?_⟩
      rw [e]
      have va := hI.val _ hR.1
      have vb := hI.val _ hR.2
      change toM c.C.p (2 ^ (64 * c.n)) (sv c base s a) = _ at va
      change toM c.C.p (2 ^ (64 * c.n)) (sv c base s b) = _ at vb
      rw [va, vb]

/-- A field program (`fprogA`). -/
 theorem fprogA_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {L : List Nat}
    (hL : Lay c.MP' size (· ∈ L.map c.sl)) (hLs : ∀ i ∈ L, i < 45 ∧ i ≠ TMP ∧ i ≠ ACC) {base : Addr} :
    ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin c.C.p} {s : State},
      Inv c.MP' base size c.C.p (· ∈ L.map c.sl) V E s → (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ L) →
      readsOk (ops.map (FOp.rename c.sl)) V = true →
      WP isa (fprogA c (ops.map (FOp.rename c.sl))) s fun t => KeepA c base (ops.map FOp.out) s t ∧
        Inv c.MP' base size c.C.p (· ∈ L.map c.sl) (validAfter (ops.map (FOp.rename c.sl)) V)
          (runOps (ops.map (FOp.rename c.sl)) E) t
  | [], _, _, s, hI, _, _ => WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _⟩, hI⟩
  | [op], V, E, s, hI, hS, hR => by
    simp only [List.map_cons, List.map_nil, readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    exact opA_ok hc hst hL hLs hI (hS op (List.mem_cons_self ..)) hR.1
  | op :: op' :: ops, V, E, s, hI, hS, hR => by
    rw [List.map_cons, readsOk, Bool.and_eq_true, List.all_eq_true] at hR
    simp only [decide_eq_true_eq] at hR
    show WP isa (.seq (opA c (op.rename c.sl)) (fprogA c ((op' :: ops).map (FOp.rename c.sl)))) s _
    refine WP.seq (WP.mono (opA_ok hc hst hL hLs hI (hS op (List.mem_cons_self ..)) hR.1) fun s₁ ⟨k₁, I₁⟩ => ?_)
    exact WP.mono (fprogA_ok hc hst hL hLs (op' :: ops) I₁ (fun op'' h => hS op'' (List.mem_cons_of_mem _ h)) hR.2)
      fun t ⟨k₂, I₂⟩ => ⟨k₁.trans k₂, I₂⟩

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! # Shared refinement interface for coordinate-recovery algorithms -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Impl.Ecdh.AArch64 (W0 W2)
open VG.Impl.EcKey.Compressed.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

 def candidateSlots : List Nat := [ACC, T0, T1, T2, T3, T4, T5, W0, TMP, RX, RY, RZ, DX, DY, DZ, TX, TY, TZ]
 def candidateWrites (c : Cfg) : List (Nat × Nat) := rootWrites c ++ slW c candidateSlots

 structure CandidatePost (c : Cfg) (root : Spec.Weierstrass.Fe c.C → Spec.Weierstrass.Fe c.C)
    (base : Addr) (s t : State) : Prop where
  keep : KeepRegs (powClob c.n) s t
  unch : Unch base (candidateWrites c) s.mem t.mem
  lt : sv c base t ACC < c.C.p
  val : toM c.C.p (2 ^ (64 * c.n)) (sv c base t ACC) =
    root (toM c.C.p (2 ^ (64 * c.n)) (sv c base s W2))

 def CandidateCorrect (c : Cfg) (root : Spec.Weierstrass.Fe c.C → Spec.Weierstrass.Fe c.C) : Prop :=
  ∀ (base : Addr) (s : State), Scr s base size →
    ModOkA c.MP' size c.C.p s.mem base → sv c base s W2 < c.C.p →
    sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p →
    WP isa (rootCandidate c) s (CandidatePost c root base s)

 theorem candidate_fixed {c : Cfg} (hc : BaseCfgOk c) : FixedOk c (candidateWrites c) :=
  (fixedOk_rootWrites hc).append (fixedOk_slW (l := candidateSlots) (by decide))

 theorem candidate_apart {c : Cfg} (hc : BaseCfgOk c) {i : Nat}
    (hi : i < 45) (hw : i ∉ ACC :: candidateSlots) :
    ∀ w ∈ candidateWrites c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  apply apart_append
  · exact apart_rootWrites hc hi (fun h => hw
      ((by decide : ∀ i ∈ rootSlots, i ∈ ACC :: candidateSlots) i h))
  · exact apart_slW (fun h => hw (List.mem_cons_of_mem _ h))
      (by omega_using [hi]) (by decide)

 theorem candidateThree_correct {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) (hp : c.C.p % 4 = 3)
    (he : RootOk c ((c.C.p + 1) / 4)) :
    CandidateCorrect c Impl.EcKey.Compressed.rootThreeModFour := by
  intro base s hs hM hB _
  rw [rootCandidate, ite_eq_left hp]
  refine WP.mono (rootPower_ok hc hst he hs
    hM hB) fun t ⟨K, U, lt, v⟩ => ?_
  refine ⟨K, U.mono (by intro w hw; exact List.mem_append_left _ hw), lt, ?_⟩
  simpa only [Impl.EcKey.Compressed.rootThreeModFour, pow_eq_npow] using v

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! ### `EcKey.Compressed.AArch64.Select`, which only this module used -/

section

/-! # Leave Montgomery form and choose between the two canonical roots -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdh.AArch64 (QY W0)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

theorem toM_mul_toM_one {m R q a : Nat} [NeZero m] (hR : UnitMod m R) (h : toM m R q = toM m R a * toM m R 1) :
    Fin.ofNat m q = toM m R a := by
  have hu := mul_rinv hR
  have one : (Fin.ofNat m 1 : Fin m) = 1 := rfl
  have e : toM m R q * Fin.ofNat m R = toM m R a * toM m R 1 * Fin.ofNat m R := by rw [h]
  have u : ∀ x : Fin m, x * rinv m R * Fin.ofNat m R = x := fun x => by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommRing.mul_comm (rinv m R), hu, Lean.Grind.Semiring.mul_one]
  rw [Lean.Grind.Semiring.mul_assoc (toM m R a)] at e
  simpa only [toM, u, one, Lean.Grind.Semiring.mul_one] using e

structure SelectPost (c : Cfg) (base : Addr) (s s' : State) : Prop where
  scr : Scr s' base size
  mod : ModOkA c.MP' size c.C.p s'.mem base
  keep : KeepRegs (clob c.n) s s'
  unch : Unch base (slW c [QY, W0, ACC, TMP]) s.mem s'.mem
  lt : sv c base s' QY < c.C.p
  val : Fin.ofNat c.C.p (sv c base s' QY) =
    let y := toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC)
    if y.val % 2 = (word s.mem base (c.sl D)).toNat % 2 then y else -y

theorem selectRoot_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkA c.MP' size c.C.p s.mem base)
    (hOne : sv c base s ONE = 1) (hZero : sv c base s ZERO = 0) :
    WP isa (Impl.EcKey.Compressed.AArch64.selectRoot c) s (SelectPost c base s) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hY := sl_le c h7 (i := QY) (by decide)
  obtain hZ := sl_le c h7 (i := ZERO) (by decide)
  obtain hW := sl_le c h7 (i := W0) (by decide)
  obtain hD := sl_le c h7 (i := D) (by decide)
  obtain hMP := sl_le c h7 (i := MP) (by decide)
  change WP isa (.seq (Impl.EcKey.Compressed.AArch64.mulA c (c.sl QY) (c.sl ACC) (c.sl ONE))
    (.block (opCode c.MP' (.sub (c.sl W0) (c.sl ZERO) (c.sl QY)) ++
      Impl.EcKey.Compressed.AArch64.parityMask c ++ sel c.n (c.sl QY) (c.sl QY) (c.sl W0)))) s _
  refine WP.seq (WP.mono (mulA_ok hc hst hs hM (o := QY) (a := ACC) (b := ONE)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hOne]; omega_using [hp3])) fun s₁ ⟨k₁, lt₁, e₁⟩ => ?_)
  obtain hs₁ := k₁.scr hs
  have hM₁ : ModOkA c.MP' size c.C.p s₁.mem base := modP_of hc
    ((k₁.sv h7 hn (i := MP) (by decide) (by decide)).trans hM.val)
  obtain normal : Fin.ofNat c.C.p (sv c base s₁ QY) =
      toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC) :=
    toM_mul_toM_one (unitMod_pow_two hc.p_odd (64 * c.n)) (by rw [e₁, hOne])
  obtain normalVal : sv c base s₁ QY =
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC)).val := by
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt lt₁] using congrArg Fin.val normal
  obtain zero₁ : sv c base s₁ ZERO = 0 :=
    (k₁.sv h7 hn (by decide) (by decide)).trans hZero
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (subOp_ok hs₁ hM₁ (MP'_A c) hW hZ hY (sl_mod8 c W0) (sl_mod8 c ZERO) (sl_mod8 c QY)
    (by change sv c base s₁ ZERO < c.C.p; rw [zero₁]; omega_using [hp3])
    lt₁) fun s₂ ⟨k₂, e₂⟩ => ?_
  change sv c base s₂ W0 = (sv c base s₁ ZERO + c.C.p - sv c base s₁ QY) % c.C.p at e₂
  obtain hs₂ := k₂.scr hs₁
  obtain hM₂ := hM₁.keepA64 (j := MP) (by decide) rfl rfl rfl rfl h7 hn k₂ (by decide) (by decide)
  obtain y₂ : sv c base s₂ QY = sv c base s₁ QY :=
    sv_keep (MP'_n c) rfl h7 hn k₂ (by decide) (by decide) (by decide)
  obtain negLt : sv c base s₂ W0 < c.C.p := by
    rw [e₂]
    exact Nat.mod_lt _ (by omega_using [hp3])
  obtain negVal : Fin.ofNat c.C.p (sv c base s₂ W0) = -(Fin.ofNat c.C.p (sv c base s₁ QY)) := by
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.neg_def]
    rw [show sv c base s₂ W0 = (sv c base s₁ ZERO + c.C.p - sv c base s₁ QY) % c.C.p from e₂,
      zero₁, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt lt₁]
  obtain U₁₂ : Unch base (slW c [QY, W0, ACC, TMP]) s.mem s₂.mem :=
    unch_same (slots_widen k₁.unch (by simp))
      (unch_slots (MP'_n c) rfl k₂.unch (by simp) (by simp))
  obtain tag₂ : word s₂.mem base (c.sl D) = word s.mem base (c.sl D) :=
    U₁₂.word (fun w hw => by
      have := (apart_slW (c := c) (by decide : D ∉ [QY, W0, ACC, TMP])) w hw
      omega_using [h0, this]) (by have := hs.nowrap; omega_using [h0, hn, hD])
  rw [WP.block_append_iff]
  refine WP.mono (parityMask_ok hs₂ h0 (by omega_using [h0, hY]) (by omega_using [h0, hD])) fun s₃ ⟨mask₃, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  refine WP.mono (sel_ok (decide (sv c base s₂ QY % 2 ≠ (word s₂.mem base (c.sl D)).toNat % 2)) c.n hs₃
    (by simpa only [mask, decide_eq_true_eq] using mask₃)
    hY hY hW (sl_mod8 c QY) (sl_mod8 c QY) (sl_mod8 c W0) (Or.inl (Nat.le_refl _))
    (by have := sl_apart c (i := QY) (j := W0) (by decide); omega_using [this])) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain hM₄ : ModOkA c.MP' size c.C.p s₄.mem base := modP_of hc (by
    rw [O₄.wordsVal (d := c.sl MP) (k := c.n)
      (sl_apart c (i := MP) (j := QY) (by decide)) (by omega_using [hn, hMP]), k₃.mem]
    exact hM₂.val)
  obtain e₄' : sv c base s₄ QY =
      if sv c base s₂ QY % 2 ≠ (word s₂.mem base (c.sl D)).toNat % 2 then
        sv c base s₂ W0 else sv c base s₂ QY := by
    simpa only [sv, k₃.mem, decide_eq_true_eq] using e₄
  refine ⟨hs₄, hM₄, ?_, ?_, ?_, ?_⟩
  · have k₁' := k₁.keep
    obtain k₂' : KeepRegs (clob c.n) s₁ s₂ := ⟨k₂.gpr, k₂.rd, k₂.wr, k₂.sp⟩
    exact ((k₁'.trans k₂').trans ((Keeps.regs k₃).mono (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [clob]))).trans
        (k₄.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                     rcases hr with rfl | rfl <;> simp [clob]))
  · apply unch_same U₁₂
    rw [← k₃.mem]
    exact slot_frame (by simp) (Nat.le_refl _) O₄
  · rw [e₄']
    split
    · exact negLt
    · rw [y₂]
      exact lt₁
  · change Fin.ofNat c.C.p (sv c base s₄ QY) =
      if (toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC)).val % 2 =
        (word s.mem base (c.sl D)).toNat % 2 then _ else _
    rw [y₂, tag₂, normalVal] at e₄'
    by_cases hm : (toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC)).val % 2 =
        (word s.mem base (c.sl D)).toNat % 2
    · rw [ite_eq_left hm]
      rw [ite_eq_right (not_not_intro hm)] at e₄'
      rw [e₄']
      exact Fin.ext (Nat.mod_eq_of_lt (toM _ _ _).isLt)
    · rw [ite_eq_right hm]
      rw [ite_eq_left hm] at e₄'
      rw [e₄', negVal, normal]

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! ### `EcKey.Compressed.AArch64.Check`, which only this module used -/

section

/-! # Check the recovered root's square and parity -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdh.AArch64 (QY QYM R2P W1 W2 W3)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ecdh.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps)

def checkN : List FOp := [.mul QYM QY R2P, .mul W1 QYM QYM, .sub W3 W1 W2]
abbrev checkSlots : List Nat := [QY, R2P, W2, QYM, W1, W3]

theorem checkOps_eq (c : Cfg) : Impl.EcKey.Compressed.AArch64.checkRootOps c =
    checkN.map (FOp.rename c.sl) := rfl

theorem checkN_run {F : Type} [Lean.Grind.CommRing F] (e : Nat → F) :
    runOps checkN e W3 = (e QY * e R2P) * (e QY * e R2P) - e W2 := by
  simp only [checkN, runOps_cons, runOps_nil, FOp.run, Fun.update_apply]
  simp only [QYM, QY, R2P, W1, W2, X, RR, DM, TT, SM, Nat.reduceEqDiff, ↓reduceIte]

theorem checkN_reads : readsOk checkN [QY, R2P, W2] = true := by decide
theorem checkN_slots : ∀ op ∈ checkN, ∀ x ∈ op.out :: op.ins, x ∈ checkSlots := by decide

theorem raw_r2_mul {c : Cfg} (hc : BaseCfgOk c) (a : Nat) :
    toM c.C.p (2 ^ (64 * c.n)) a *
      toM c.C.p (2 ^ (64 * c.n)) (c.R * c.R % c.C.p) = Fin.ofNat c.C.p a := by
  change toM c.C.p (2 ^ (64 * c.n)) a * toM c.C.p (2 ^ (64 * c.n)) (c.mont c.R) = _
  rw [toM_cmont hc]
  unfold toM
  obtain hu := mul_rinv (unitMod_pow_two hc.p_odd (64 * c.n))
  change Fin.ofNat c.C.p c.R * rinv c.C.p (2 ^ (64 * c.n)) = 1 at hu
  grind

structure CheckPolyPost (c : Cfg) (base : Addr) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob c.n) s s'
  unch : Unch base (slW c [QYM, W1, W3, ACC, TMP]) s.mem s'.mem
  lt : sv c base s' W3 < c.C.p
  val : toM c.C.p (2 ^ (64 * c.n)) (sv c base s' W3) =
    Fin.ofNat c.C.p (sv c base s QY) * Fin.ofNat c.C.p (sv c base s QY) -
      toM c.C.p (2 ^ (64 * c.n)) (sv c base s W2)

theorem checkPoly_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkA c.MP' size c.C.p s.mem base)
    (hy : sv c base s QY < c.C.p) (hr : sv c base s W2 < c.C.p)
    (hr2 : sv c base s R2P = c.R * c.R % c.C.p) :
    WP isa (Impl.EcKey.Compressed.AArch64.fprogA c
      (Impl.EcKey.Compressed.AArch64.checkRootOps c)) s (CheckPolyPost c base s) := by
  have h7 := hc.n10
  obtain hL : Lay c.MP' size (· ∈ checkSlots.map c.sl) := lay_map hc rfl rfl rfl (by decide)
  obtain I : Inv c.MP' base size c.C.p (· ∈ checkSlots.map c.sl) ([QY, R2P, W2].map c.sl)
      (fun o => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base o c.n)) s := by
    refine ⟨hs, hM, ?_, ?_, fun _ _ => rfl⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain sub : ∀ i ∈ [QY, R2P, W2], i ∈ checkSlots := by decide
      exact List.mem_map_of_mem (sub i hi)
    · intro x hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hy
      · show sv c base s R2P < _
        rw [hr2]
        exact Nat.mod_lt _ (by have := hc.p_ge; omega_arith)
      · exact hr
  rw [checkOps_eq]
  refine WP.mono (fprogA_ok hc hst hL (by decide) _ I checkN_slots
    (readsOk_rename c.sl checkN_reads)) fun t ⟨PK, IT⟩ => ?_
  obtain hw : c.sl W3 ∈ validAfter (checkN.map (FOp.rename c.sl)) ([QY, R2P, W2].map c.sl) :=
    (mem_validAfter _ _).mpr (Or.inr (by simp [checkN, FOp.rename, FOp.out]))
  obtain vt := IT.val _ hw
  obtain H : ∀ op ∈ checkN, op.out ≠ TMP ∧ op.out ≠ 54 ∧ op.out ≠ 61 ∧ op.out ≠ 82 := by decide
  rw [congrFun (runOps_rename c.sl checkN _ fun op hop y h =>
    sl_inj c hc.n0 h (.inr (H op hop).2) (.inl (H op hop).1)) W3, checkN_run] at vt
  refine ⟨PK.scr hs, PK.keep, slots_widen PK.unch (by decide), IT.lt _ hw, ?_⟩
  · change toM c.C.p (2 ^ (64 * c.n)) (sv c base t W3) =
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base s QY) *
        toM c.C.p (2 ^ (64 * c.n)) (sv c base s R2P)) *
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base s QY) *
        toM c.C.p (2 ^ (64 * c.n)) (sv c base s R2P)) -
      toM c.C.p (2 ^ (64 * c.n)) (sv c base s W2) at vt
    simpa only [hr2, raw_r2_mul hc] using vt

structure CheckRootPost (c : Cfg) (base : Addr) (P : Prop) [Decidable P] (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob c.n) s s'
  unch : Unch base (slW c [QYM, W1, W3, ACC, TMP, FLAG]) s.mem s'.mem
  flag : word s'.mem base (c.sl FLAG) = mask
    ((P ∧ Fin.ofNat c.C.p (sv c base s QY) * Fin.ofNat c.C.p (sv c base s QY) =
      toM c.C.p (2 ^ (64 * c.n)) (sv c base s W2)) ∧
      sv c base s QY % 2 = (word s.mem base (c.sl D)).toNat % 2)

theorem checkRoot_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkA c.MP' size c.C.p s.mem base)
    (hy : sv c base s QY < c.C.p) (hr : sv c base s W2 < c.C.p)
    (hr2 : sv c base s R2P = c.R * c.R % c.C.p) {P : Prop} [Decidable P]
    (hf : word s.mem base (c.sl FLAG) = mask P) :
    WP isa (Impl.EcKey.Compressed.AArch64.checkRoot c) s (CheckRootPost c base P s) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  obtain hW := sl_le c h7 (i := W3) (by decide)
  obtain hY := sl_le c h7 (i := QY) (by decide)
  obtain hD := sl_le c h7 (i := D) (by decide)
  change WP isa (.seq
    (Impl.EcKey.Compressed.AArch64.fprogA c (Impl.EcKey.Compressed.AArch64.checkRootOps c))
    (.block (Impl.EcKey.Compressed.AArch64.checkRootChecks c))) s _
  refine WP.seq (WP.mono (checkPoly_ok hc hst hs hM hy hr hr2) fun s₁ I => ?_)
  obtain flag₁ : word s₁.mem base (c.sl FLAG) = mask P := by
    rw [flag_unch I.unch h7 h0 hn (by decide), hf]
  obtain hz : sv c base s₁ W3 = 0 ↔
      Fin.ofNat c.C.p (sv c base s QY) * Fin.ofNat c.C.p (sv c base s QY) =
        toM c.C.p (2 ^ (64 * c.n)) (sv c base s W2) := by
    rw [← toM_eq_zero_iff (unitMod_pow_two hc.p_odd (64 * c.n)) I.lt, I.val]
    constructor <;> intro h <;> grind
  rw [Impl.EcKey.Compressed.AArch64.checkRootChecks, WP.block_append_iff]
  refine WP.mono (checkZero_ok c I.scr h0 hW (by omega_arith) (sl_mod8 c W3) (sl_mod8 c FLAG)) fun s₂ ⟨f₂, k₂, O₂⟩ => ?_
  obtain hs₂ := I.scr.of_keepRegs k₂ (by decide)
  obtain flag₂ : word s₂.mem base (c.sl FLAG) = mask
      (P ∧ Fin.ofNat c.C.p (sv c base s QY) * Fin.ofNat c.C.p (sv c base s QY) =
        toM c.C.p (2 ^ (64 * c.n)) (sv c base s W2)) := by
    rw [f₂, flag₁, show wordsVal s₁.mem base (c.sl W3) c.n = sv c base s₁ W3 from rfl, mask_and]
    simp only [mask, hz]
  obtain y₂ : sv c base s₂ QY = sv c base s QY := by
    rw [sv, sv_flag O₂ h0 h7 hn (by decide) (by decide)]
    exact sv_unch I.unch h7 hn (by decide) (apart_slW (by decide))
  obtain tag₂ : word s₂.mem base (c.sl D) = word s.mem base (c.sl D) := by
    rw [O₂.word (by have := sl_apart c (i := D) (j := FLAG) (by decide); omega_arith) (by omega_arith)]
    exact I.unch.word (fun w hw => by
      have := (apart_slW (c := c) (by decide : D ∉ [QYM, W1, W3, ACC, TMP])) w hw
      omega_arith) (by omega_arith)
  rw [WP.block_append_iff]
  refine WP.mono (parityMask_ok hs₂ h0 (by omega_arith) (by omega_arith)) fun s₃ ⟨mask₃, k₃⟩ => ?_
  rw [y₂, tag₂] at mask₃
  rw [WP.block_append_iff]
  refine WP.mono (invertMask_ok s₃ _ mask₃) fun s₄ ⟨mask₄, k₄⟩ => ?_
  obtain hs₄ := (hs₂.of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  refine WP.mono (andFlag_ok c hs₄ (by omega_arith) (sl_mod8 c FLAG)) fun s₅ ⟨flag₅, k₅, O₅⟩ => ?_
  refine ⟨hs₄.of_keepRegs k₅ (by decide), ?_, ?_, ?_⟩
  · exact (((I.keep.trans (k₂.mono (by simp [clob]))).trans
      ((Keeps.regs k₃).mono (by simp [clob]))).trans
      ((Keeps.regs k₄).mono (by simp [clob]))).trans (k₅.mono (by simp [clob]))
  · have U₁ : Unch base (slW c [QYM, W1, W3, ACC, TMP, FLAG]) s.mem s₁.mem := I.unch.mono (by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact List.mem_map_of_mem (List.mem_append_left [FLAG] hi))
    obtain U₂ : Unch base (slW c [QYM, W1, W3, ACC, TMP, FLAG]) s₁.mem s₄.mem := by
      rw [k₄.mem, k₃.mem]
      exact slot_frame (by simp) (by omega_arith) O₂
    exact unch_same (unch_same U₁ U₂) (slot_frame (by simp) (by omega_arith) O₅)
  · rw [flag₅, k₄.mem, k₃.mem, flag₂, mask₄]
    simp only [Classical.not_not]
    exact mask_and _ _

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! ### `EcKey.Compressed.AArch64.Peer`, which only this module used -/

section

/-! # Compressed tag, canonical x and curve constants -/

-- Formerly `VerifiedGarbage/Proof/EcKey/Compressed/AArch64/TagCheck.lean`, which only this module imported.
section

/-! # Accept precisely 02 and 03 and preserve their parity bit -/

section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdh.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)

 theorem tagRead_ok {s : State} {q : Addr} (hq : s.gpr .x6 = q)
    (hin : InRegions (s.rd ++ s.wr) q 1) :
    WP isa (.block [zero7, .ldrb .x1 .x6 0]) s fun t =>
      t.gpr .x1 = (s.mem q).setWidth 64 ∧ t.gpr .x7 = 0 ∧ Keeps [.x1, .x7] s t := by
  obtain ha : s.gpr .x6 + BitVec.ofNat 64 0 = q := by rw [hq, BitVec.add_zero]
  apply WP.of_runBlock
  simp only [zero7, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Nat.mod_one,
    show 0 < 4096 * 1 by decide, show 16 * 0 < Size.x.bits by decide, and_self, ite_true, Option.bind_some, State.load,
    RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, BitVec.setWidth_eq,
    reduceCtorEq, ite_false, ha, hin, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨by rw [read1_zext, RegUpd.mem_write], rfl, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

 theorem tagBits_ok (s : State) :
    WP isa (.block [.movz .x .x5 1 0, .logic .orr .x .x1 .x1 .x5,
      .movz .x .x5 3 0, .logic .eor .x .x1 .x1 .x5]) s fun t =>
      t.gpr .x1 = (s.gpr .x1 ||| 1) ^^^ 3 ∧ Keeps [.x1, .x5] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    show 16 * 0 < Size.x.bits by decide, ite_true, RegUpd.gpr_write,
    BitVec.setWidth_eq, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

 theorem decompressTag_ok {c : Cfg} {s : State} {base q : Addr}
    (hs : Scr s base size) (hq : s.gpr .x6 = q)
    (hin : InRegions (s.rd ++ s.wr) q 1) (hD : c.sl D + 8 ≤ size) :
    WP isa (.block (Impl.EcKey.Compressed.AArch64.decompressTag c)) s fun t =>
      t.gpr .x2 = mask (s.mem q = 2 ∨ s.mem q = 3) ∧
      word t.mem base (c.sl D) = (s.mem q).setWidth 64 ∧
      KeepRegs [.x1, .x2, .x5, .x7, .x16] s t ∧ Outside base (c.sl D) 8 s.mem t.mem := by
  change WP isa (.block ([zero7, .ldrb .x1 .x6 0] ++ ([st .x1 (c.sl D)] ++
    ([.movz .x .x5 1 0, .logic .orr .x .x1 .x1 .x5, .movz .x .x5 3 0,
      .logic .eor .x .x1 .x1 .x5] ++ Impl.Ecdh.AArch64.Cfg.isZero)))) s _
  rw [WP.block_append_iff]
  refine WP.mono (tagRead_ok hq hin) fun s₁ ⟨v₁, z₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (st_out (hs.of_keeps k₁ (by decide)) hD (sl_mod8 c D) .x1)
    fun s₂ ⟨m₂, k₂, g₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (tagBits_ok s₂) fun s₃ ⟨v₃, k₃⟩ => ?_
  refine WP.mono (isZero_ok s₃ (by rw [k₃.gpr _ (by decide), g₂, z₁]))
    fun s₄ ⟨v₄, k₄⟩ => ?_
  obtain m₄ : s₄.mem = s.mem.writeW (off base (c.sl D)) ((s.mem q).setWidth 64) := by
    rw [k₄.mem, k₃.mem, m₂, k₁.mem, v₁]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v₄, v₃, g₂, v₁]
    obtain key : ∀ b : Byte, ((b.setWidth 64 ||| 1) ^^^ 3 = 0) = (b = 2 ∨ b = 3) := by decide
    simp only [mask, key]
  · rw [m₄, word_writeW_self]
  · exact (((Keeps.regs k₁).mono (by sub_regs)).trans (k₂.mono (by sub_regs))).trans
      (((Keeps.regs k₃).mono (by sub_regs)).trans ((Keeps.regs k₄).mono (by sub_regs)))
  · rw [m₄]
    exact writeW_outside _ _ _ (by have := hs.nowrap; omega)

end VG.Proof.EcKey.Compressed.AArch64
end

end

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdh.AArch64 (R2P BP)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdh.AArch64

theorem decompressPeer_eq (c : Cfg) : Impl.EcKey.Compressed.AArch64.decompressPeer c =
    setConst c.n (c.sl R2P) (c.R * c.R % c.C.p) ++
    (setConst c.n (c.sl BP) (c.mont c.C.b) ++
    (Impl.EcKey.Compressed.AArch64.decompressTag c ++
    (c.andFlag ++ Impl.Ecdh.AArch64.Cfg.checkLtP c (c.sl E)))) := by
  simp only [Impl.EcKey.Compressed.AArch64.decompressPeer, Impl.Ecdh.AArch64.Cfg.consts,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem decompressPeer_ok {c : Cfg} (hc : BaseCfgOk c) {base q : Addr} {s : State}
    (hs : Scr s base size) (hq : s.gpr .x6 = q)
    (hin : (⟨q, c.C.len + 1⟩ : Region) ∈ s.rd ++ s.wr)
    (hd : Region.Disjoint ⟨q, c.C.len + 1⟩ ⟨base, size⟩)
    (hmp : sv c base s MP = c.C.p) (hf : word s.mem base (c.sl FLAG) = BitVec.allOnes 64) :
    WP isa (.block (Impl.EcKey.Compressed.AArch64.decompressPeer c)) s fun s' =>
      Scr s' base size ∧ KeepRegs [.x1, .x2, .x5, .x7, .x16] s s' ∧
      Unch base (slW c [R2P, BP, D, FLAG]) s.mem s'.mem ∧
      sv c base s' R2P = c.R * c.R % c.C.p ∧ sv c base s' BP = c.mont c.C.b ∧
      word s'.mem base (c.sl D) = (s.mem q).setWidth 64 ∧
      word s'.mem base (c.sl FLAG) = mask ((s.mem q = 2 ∨ s.mem q = 3) ∧ sv c base s E < c.C.p) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hR := sl_le c h7 (i := R2P) (by decide)
  obtain hB := sl_le c h7 (i := BP) (by decide)
  obtain hD := sl_le c h7 (i := D) (by decide)
  obtain hE := sl_le c h7 (i := E) (by decide)
  obtain hM := sl_le c h7 (i := MP) (by decide)
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  rw [decompressPeer_eq, WP.block_append_iff]
  refine WP.mono (setConst_ok hs hR (sl_mod8 c R2P) (Nat.lt_trans (Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])) hc.p_lt))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₁ hB (sl_mod8 c BP) (show c.mont c.C.b < 2 ^ (64 * c.n) from
    Nat.lt_trans (Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])) hc.p_lt)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain W₂ : Outside base 0 size s.mem s₂.mem :=
    (O₁.mono (Nat.zero_le _) hR).trans (O₂.mono (Nat.zero_le _) hB)
  obtain q₂ : s₂.mem q = s.mem q := by
    obtain h := keep_of_disjoint' W₂ hd (by omega_using [hn]) (i := 0) (by omega_using []) (by have := hc.len_hi; omega_using [h7, this])
    simpa only [BitVec.add_zero] using h
  rw [WP.block_append_iff]
  refine WP.mono (decompressTag_ok (c := c) (q := q) hs₂
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hq])
    (by
      exact ⟨_, by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]; exact hin, by
        simpa using Offset.contains_base q (d := 0) (n := 1)
          (by omega_using [] : 0 + 1 ≤ c.C.len + 1) (by decide)⟩) (by omega_using [h0, hD])) fun s₃ ⟨mask₃, tag₃, k₃, O₃⟩ => ?_
  rw [q₂] at mask₃ tag₃
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain U₃ : Unch base (slW c [R2P, BP, D]) s.mem s₃.mem :=
    unch_same (unch_same (slot_frame (by simp) (Nat.le_refl _) O₁)
      (slot_frame (by simp) (Nat.le_refl _) O₂)) (slot_frame (by simp) (by omega_using [h0]) O₃)
  obtain flag₃ : word s₃.mem base (c.sl FLAG) = BitVec.allOnes 64 := by
    rw [U₃.word (fun w hw => by have := (apart_slW (c := c) (by decide : FLAG ∉ [R2P, BP, D])) w hw; omega_using [h0, this])
      (by omega_using [h0, hn, hF]), hf]
  rw [WP.block_append_iff]
  refine WP.mono (andFlag_ok c hs₃ (by omega_using [h0, hF]) (sl_mod8 c FLAG)) fun s₄ ⟨flag₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain U₄ : Unch base (slW c [R2P, BP, D, FLAG]) s.mem s₄.mem :=
    unch_same (U₃.mono (by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact List.mem_map_of_mem (List.mem_append_left [FLAG] hi)))
      (slot_frame (by simp) (by omega_using [h0]) O₄)
  have keep₄ {i : Nat} (hi : i < 45) (hm : i ∉ [R2P, BP, D, FLAG]) :
      sv c base s₄ i = sv c base s i := sv_unch U₄ h7 hn hi (apart_slW hm)
  refine WP.mono (checkLtP_ok c hs₄ h0 hE hM (by omega_using [h0, hF]) (sl_mod8 c E) (sl_mod8 c MP) (sl_mod8 c FLAG)) fun s₅ ⟨flag₅, k₅, O₅⟩ => ?_
  refine ⟨hs₄.of_keepRegs k₅ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((k₁.mono (by simp)).trans (k₂.mono (by simp))).trans (k₃.mono (by simp))).trans
      (k₄.mono (by simp))).trans (k₅.mono (by sub_regs))
  · exact unch_same U₄ (slot_frame (by simp) (by omega_using [h0]) O₅)
  · rw [sv, sv_flag O₅ h0 h7 hn (by decide) (by decide), sv_flag O₄ h0 h7 hn (by decide) (by decide),
      sv_out (O₃.mono (Nat.le_refl _) (by omega_using [h0] : c.sl D + 8 ≤ c.sl D + 8 * c.n)) h7 hn (by decide) (by decide),
      sv_out O₂ h7 hn (by decide) (by decide)]
    exact e₁
  · rw [sv, sv_flag O₅ h0 h7 hn (by decide) (by decide), sv_flag O₄ h0 h7 hn (by decide) (by decide),
      sv_out (O₃.mono (Nat.le_refl _) (by omega_using [h0] : c.sl D + 8 ≤ c.sl D + 8 * c.n)) h7 hn (by decide) (by decide)]
    exact e₂
  · rw [O₅.word (by have := sl_apart c (i := D) (j := FLAG) (by decide); omega_using [h0, this]) (by omega_using [h0, hn, hD]),
      O₄.word (by have := sl_apart c (i := D) (j := FLAG) (by decide); omega_using [h0, this]) (by omega_using [h0, hn, hD])]
    exact tag₃
  · rw [flag₅, flag₄, flag₃, mask₃, BitVec.allOnes_and,
      show wordsVal s₄.mem base (c.sl E) c.n = sv c base s₄ E from rfl,
      show wordsVal s₄.mem base (c.sl MP) c.n = sv c base s₄ MP from rfl,
      keep₄ (by decide) (by decide), keep₄ (by decide) (by decide), hmp, mask_and]

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! # Coordinate recovery and final checks preserve the parsed encoding -/

-- Formerly `VerifiedGarbage/Proof/EcKey/Compressed/AArch64/Start.lean`, which only this module imported.
section

/-! # Decode the compressed x coordinate with the existing EC setup -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

structure DecompressPre (c : Cfg) (s : State) : Prop where
  pk : (⟨s.gpr .x1, c.C.len + 1⟩ : Region) ∈ s.rd ++ s.wr
  ws : (⟨s.gpr .x2, size⟩ : Region) ∈ s.wr
  disjoint : Region.Disjoint ⟨s.gpr .x1, c.C.len + 1⟩ ⟨s.gpr .x2, size⟩
  fit : (s.gpr .x2).toNat + size ≤ 2 ^ 64

structure DecompressStart (c : Cfg) (s₀ : State) (g : Reg → BitVec 64) (s : State) : Prop where
  scr : Scr s (s₀.gpr .x2) size
  fixed : Fixed c (s₀.gpr .x2) g s.mem
  original : ∀ r ∈ Cfg.saved.map Prod.fst, g r = s₀.gpr r
  out : s.gpr .x20 = s₀.gpr .x0
  pk : s.gpr .x6 = s₀.gpr .x1
  x : sv c (s₀.gpr .x2) s E = keyX c s₀
  flag : word s.mem (s₀.gpr .x2) (c.sl FLAG) = BitVec.allOnes 64
  outside : Outside (s₀.gpr .x2) 0 size s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem decompressStart_ok {c : Cfg} (hc : BaseCfgOk c) {s₀ : State} (hp : DecompressPre c s₀)
    {rest : Prog isa} {Q : State → Prop}
    (h : ∀ g s, DecompressStart c s₀ g s → WP isa rest s Q) :
    WP isa (.seq (.block Impl.EcKey.Compressed.AArch64.args)
      (.seq (c.setupP none) rest)) s₀ Q := by
  have hsz : size = 8192 := rfl
  have := hc.len8
  have := hc.len_hi
  have := hc.n10
  refine WP.seq (WP.mono (args_ok s₀) fun s₁ ⟨r8, r9, rcx, rsi, rdx, k₁⟩ => ?_)
  obtain rw₁ : s₁.rd ++ s₁.wr = s₀.rd ++ s₀.wr := by rw [k₁.rd, k₁.wr]
  obtain hsp : SetupPre c s₁ := by
    obtain hin : ∀ e, e + 8 ≤ c.C.len →
        InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .x1 + 1 + BitVec.ofNat 64 e) 8 := by
      intro e he
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
      exact ⟨_, hp.pk, Offset.contains_base _ (by omega_using [he]) (by omega_arith)⟩
    obtain hd : Region.Disjoint ⟨s₀.gpr .x1 + 1, c.C.len⟩ ⟨s₀.gpr .x2, size⟩ :=
      hp.disjoint.sub_left (Offset.sub_base _ (d := 1) (by omega_using []))
    exact ⟨by rw [k₁.wr, r8]; exact hp.ws,
      by rw [rcx, rw₁]; exact hin, by rw [rsi, rw₁]; exact hin,
      by rw [rdx, rw₁]; exact hin, by rw [rsi, r8]; exact hd,
      by rw [rdx, r8]; exact hd, by rw [rcx, r8]; exact hd, by rw [r8]; exact hp.fit⟩
  refine WP.seq (WP.mono (setup_ok hc (hs := none) (.inl rfl) hsp) fun s₂ S => ?_)
  rw [r8] at S
  apply h s₁.gpr s₂
  refine ⟨S.scr, setup_fixed S,
    fun r hr => k₁.gpr r (by revert r; decide), S.x20.trans (k₁.gpr _ (by decide)),
    (S.keep.gpr _ (by decide)).trans r9, ?_, S.flag, ?_, ?_, ?_⟩
  · rw [S.e, shAt_none, Nat.shiftRight_zero, rdx, k₁.mem]
  · rw [← k₁.mem]
    exact S.unch.outside (by simp)
  · rw [S.keep.rd, k₁.rd]
  · rw [S.keep.wr, k₁.wr]

end VG.Proof.EcKey.Compressed.AArch64
end

end

-- Formerly `VerifiedGarbage/Proof/EcKey/Compressed/AArch64/Rhs.lean`, which only this module imported.
section

/-! # The curve polynomial used by coordinate recovery -/

section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdh.AArch64 (R2P BP QXM QYM QY W0 W1 W2 W3)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdh.AArch64

abbrev rhsSlots : List Nat := [QXM, AP, BP, W1, W2, W3]

def rhsTail : List FOp :=
  [.mul W1 QXM QXM, .mul W2 W1 QXM, .mul W1 AP QXM,
    .add W3 W2 W1, .add W2 W3 BP]

theorem rhsTail_run {F : Type} [Lean.Grind.CommRing F] (e : Nat → F) :
    runOps rhsTail e W2 = e QXM * e QXM * e QXM + e AP * e QXM + e BP := by
  simp only [rhsTail, runOps_cons, runOps_nil, FOp.run, Fun.update_apply]
  simp only [W1, W2, W3, QXM, AP, BP, TT, SM, RM, XM, EM, Nat.reduceEqDiff, ↓reduceIte]

theorem rhsTail_reads : readsOk rhsTail [QXM, AP, BP] = true := by decide
theorem rhsTail_slots : ∀ op ∈ rhsTail, ∀ x ∈ op.out :: op.ins, x ∈ rhsSlots := by decide

structure RhsPost (c : Cfg) (base : Addr) (s s' : State) : Prop where
  scr : Scr s' base size
  mod : ModOkA c.MP' size c.C.p s'.mem base
  gpr : ∀ r, r ∉ clob c.n → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  unch : Unch base (slW c [QXM, W1, W2, W3, ACC, TMP]) s.mem s'.mem
  lt : sv c base s' W2 < c.C.p
  val : toM c.C.p (2 ^ (64 * c.n)) (sv c base s' W2) =
    let x := Fin.ofNat c.C.p (sv c base s E)
    x * x * x + Fin.ofNat c.C.p c.C.a * x + Fin.ofNat c.C.p c.C.b

theorem rhs_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkA c.MP' size c.C.p s.mem base)
    (hr2 : sv c base s R2P = c.R * c.R % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hbp : sv c base s BP = c.mont c.C.b) :
    WP isa (Impl.EcKey.Compressed.AArch64.rhs c) s (RhsPost c base s) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  change WP isa (.seq (Impl.EcKey.Compressed.AArch64.mulA c (c.sl QXM) (c.sl E) (c.sl R2P))
    (Impl.EcKey.Compressed.AArch64.fprogA c (rhsTail.map (FOp.rename c.sl)))) s _
  refine WP.seq (WP.mono (mulA_ok hc hst hs hM (o := QXM) (a := E) (b := R2P)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hr2]; exact Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])))
    fun s₁ ⟨k₁, lt₁, e₁⟩ => ?_)
  obtain hs₁ := k₁.scr hs
  have hM₁ : ModOkA c.MP' size c.C.p s₁.mem base := modP_of hc
    ((k₁.sv h7 hn (i := MP) (by decide) (by decide)).trans hM.val)
  obtain v₁ : toM c.C.p (2 ^ (64 * c.n)) (sv c base s₁ QXM) = Fin.ofNat c.C.p (sv c base s E) := by
    rw [e₁, hr2, raw_r2_mul hc]
  obtain a₁ : sv c base s₁ AP = c.mont c.C.a :=
    (k₁.sv h7 hn (by decide) (by decide)).trans hap
  obtain b₁ : sv c base s₁ BP = c.mont c.C.b :=
    (k₁.sv h7 hn (by decide) (by decide)).trans hbp
  obtain hL : Lay c.MP' size (· ∈ rhsSlots.map c.sl) := lay_map hc rfl rfl rfl (by decide)
  obtain I : Inv c.MP' base size c.C.p (· ∈ rhsSlots.map c.sl) ([QXM, AP, BP].map c.sl)
      (fun o => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₁.mem base o c.n)) s₁ := by
    refine ⟨hs₁, hM₁, ?_, ?_, fun _ _ => rfl⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain sub : ∀ i ∈ [QXM, AP, BP], i ∈ rhsSlots := by decide
      exact List.mem_map_of_mem (sub i hi)
    · intro x hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt₁
      · show sv c base s₁ AP < _
        rw [a₁]
        exact Nat.mod_lt _ (by have := hc.p_ge; omega_using [lt₁])
      · show sv c base s₁ BP < _
        rw [b₁]
        exact Nat.mod_lt _ (by have := hc.p_ge; omega_using [lt₁])
  refine WP.mono (fprogA_ok hc hst hL (by decide) _ I rhsTail_slots
    (readsOk_rename c.sl rhsTail_reads)) fun s₂ ⟨PK, I₂⟩ => ?_
  obtain hw : c.sl W2 ∈ validAfter (rhsTail.map (FOp.rename c.sl)) ([QXM, AP, BP].map c.sl) :=
    (mem_validAfter _ _).mpr (Or.inr (by simp [rhsTail, FOp.rename, FOp.out]))
  obtain v₂ := I₂.val _ hw
  obtain H : ∀ op ∈ rhsTail, op.out ≠ TMP ∧ op.out ≠ 54 ∧ op.out ≠ 61 ∧ op.out ≠ 82 := by decide
  rw [congrFun (runOps_rename c.sl rhsTail _ fun op hop y h =>
    sl_inj c hc.n0 h (.inr (H op hop).2) (.inl (H op hop).1)) W2, rhsTail_run] at v₂
  obtain U₁ : Unch base (slW c [QXM, W1, W2, W3, ACC, TMP]) s.mem s₁.mem :=
    slots_widen k₁.unch (by decide)
  obtain U₂ : Unch base (slW c [QXM, W1, W2, W3, ACC, TMP]) s₁.mem s₂.mem := slots_widen PK.unch (by decide)
  refine ⟨PK.scr hs₁, I₂.mod, fun r hr => (PK.keep.gpr r hr).trans (k₁.keep.gpr r hr),
    PK.keep.rd.trans k₁.keep.rd, PK.keep.wr.trans k₁.keep.wr,
    (U₁.trans U₂).mono (by intro w hw; simpa only [List.mem_append, or_self] using hw), I₂.lt _ hw, ?_⟩
  simpa only [sv, MP'_n, a₁, b₁, toM_cmont hc, v₁] using v₂

end VG.Proof.EcKey.Compressed.AArch64
end

end

-- Formerly `VerifiedGarbage/Proof/EcKey/Compressed/AArch64/DecompressFront.lean`, which only this module imported.
section

/-! # Prepare the polynomial and retain the compressed input's checks -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Impl.Ecdh.AArch64 (R2P BP QXM W1 W2 W3)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdh.AArch64

abbrev CompressedPrefix (c : Cfg) (s : State) : Prop :=
  (s.mem (s.gpr .x1) = 2 ∨ s.mem (s.gpr .x1) = 3) ∧ keyX c s < c.C.p

structure DecompressFront (c : Cfg) (s₀ : State) (g : Reg → BitVec 64) (s : State) : Prop where
  scr : Scr s (s₀.gpr .x2) size
  fixed : Fixed c (s₀.gpr .x2) g s.mem
  original : ∀ r ∈ Cfg.saved.map Prod.fst, g r = s₀.gpr r
  out : s.gpr .x20 = s₀.gpr .x0
  x : sv c (s₀.gpr .x2) s E = keyX c s₀
  tag : word s.mem (s₀.gpr .x2) (c.sl D) = (s₀.mem (s₀.gpr .x1)).setWidth 64
  r2 : sv c (s₀.gpr .x2) s R2P = c.R * c.R % c.C.p
  rhs_lt : sv c (s₀.gpr .x2) s W2 < c.C.p
  rhs : toM c.C.p (2 ^ (64 * c.n)) (sv c (s₀.gpr .x2) s W2) =
    let x := Fin.ofNat c.C.p (keyX c s₀)
    x * x * x + Fin.ofNat c.C.p c.C.a * x + Fin.ofNat c.C.p c.C.b
  flag : word s.mem (s₀.gpr .x2) (c.sl FLAG) = mask (CompressedPrefix c s₀)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- Keep the input checks while a field-arithmetic phase writes other slots. -/
theorem DecompressFront.frame {c : Cfg} (hc : BaseCfgOk c) {s₀ s t : State}
    {g : Reg → BitVec 64} (F : DecompressFront c s₀ g s)
    (K : KeepRegs (powClob c.n) s t) {W : List (Nat × Nat)}
    (U : Unch (s₀.gpr .x2) W s.mem t.mem) (hW : FixedOk c W)
    (ha : ∀ i ∈ [E, D, R2P, W2, FLAG], ∀ w ∈ W,
      c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i) : DecompressFront c s₀ g t := by
  have hn := F.scr.nowrap
  have h0 := hc.n0
  have h7 := hc.n10
  have e {i : Nat} (hi : i < 45) (hm : i ∈ [E, D, R2P, W2, FLAG]) :
      sv c (s₀.gpr .x2) t i = sv c (s₀.gpr .x2) s i := sv_unch U h7 hn hi (ha i hm)
  have ew {i : Nat} (hi : i < 45) (hm : i ∈ [E, D, R2P, W2, FLAG]) :
      word t.mem (s₀.gpr .x2) (c.sl i) = word s.mem (s₀.gpr .x2) (c.sl i) :=
    U.word (fun w hw => by have := ha i hm w hw; omega_using [h0, this])
      (by have := sl_le c h7 hi; omega_using [hn, h0, this])
  refine ⟨F.scr.of_keepRegs K (x0_not_powClob _), F.fixed.unch h7 hn hW U, F.original,
    (K.gpr _ (x20_not_powClob _)).trans F.out,
    (e (by decide) (by simp)).trans F.x, (ew (by decide) (by simp)).trans F.tag,
    (e (by decide) (by simp)).trans F.r2, ?_, ?_, (ew (by decide) (by simp)).trans F.flag,
    K.rd.trans F.rd, K.wr.trans F.wr⟩
  · rw [e (by decide) (by simp)]; exact F.rhs_lt
  · rw [e (by decide) (by simp)]; exact F.rhs

theorem decompressFront_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c) {s₀ : State} (hp : DecompressPre c s₀)
    {rest : Prog isa} {Q : State → Prop}
    (h : ∀ g s, DecompressFront c s₀ g s → WP isa rest s Q) :
    WP isa (.seq (.block Impl.EcKey.Compressed.AArch64.args)
      (.seq (c.setupP none)
      (.seq (.block (Impl.EcKey.Compressed.AArch64.decompressPeer c))
      (.seq (Impl.EcKey.Compressed.AArch64.rhs c) rest)))) s₀ Q := by
  apply decompressStart_ok hc hp
  intro g s S
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := S.scr.nowrap
  refine WP.seq (WP.mono (decompressPeer_ok hc S.scr S.pk
    (by rw [S.rd, S.wr]; exact hp.pk) hp.disjoint S.fixed.mp S.flag)
    fun s₁ ⟨hs₁, k₁, U₁, r2₁, bp₁, tag₁, flag₁⟩ => ?_)
  obtain F₁ := S.fixed.unch h7 hn (fixedOk_slW (l := [R2P, BP, D, FLAG]) (by decide)) U₁
  obtain x₁ : sv c (s₀.gpr .x2) s₁ E = keyX c s₀ :=
    (sv_unch U₁ h7 hn (by decide) (apart_slW (by decide))).trans S.x
  obtain lead : s.mem (s₀.gpr .x1) = s₀.mem (s₀.gpr .x1) := by
    obtain e := keep_of_disjoint' S.outside hp.disjoint (by omega_using [hn]) (i := 0) (by omega_using [])
      (by have := hc.len_hi; omega_using [h7, this])
    simpa only [BitVec.add_zero] using e
  rw [lead, S.x] at flag₁
  rw [lead] at tag₁
  refine WP.seq (WP.mono (rhs_ok hc hst hs₁ (modP_of hc F₁.mp) r2₁ F₁.ap bp₁) fun s₂ R => ?_)
  obtain F₂ := F₁.unch h7 hn (fixedOk_slW (l := [QXM, W1, W2, W3, ACC, TMP]) (by decide)) R.unch
  have eq₂ {i : Nat} (hi : i < 45) (hw : i ∉ [QXM, W1, W2, W3, ACC, TMP]) :
      sv c (s₀.gpr .x2) s₂ i = sv c (s₀.gpr .x2) s₁ i :=
    sv_unch R.unch h7 hn hi (apart_slW hw)
  apply h g s₂
  refine ⟨R.scr, F₂, S.original, ?_, (eq₂ (by decide) (by decide)).trans x₁,
    ?_, (eq₂ (by decide) (by decide)).trans r2₁, R.lt, ?_, ?_, ?_, ?_⟩
  · rw [R.gpr _ (by intro h; exact (by decide : VG.AArch64.Reg.x20 ∉ VG.Proof.Mont.AArch64.clobAll) (VG.Proof.Mont.AArch64.mem_clobAll h)), k₁.gpr _ (by decide), S.out]
  · exact (R.unch.word (fun w hw => by
      have := (apart_slW (c := c) (by decide : D ∉ [QXM, W1, W2, W3, ACC, TMP])) w hw
      have := hc.n0
      omega_arith) (by have := sl_le c h7 (i := D) (by decide); omega_using [h0, hn, this])).trans tag₁
  · simpa only [x₁] using R.val
  · rw [flag_unch R.unch h7 hc.n0 hn (by decide), flag₁]
  · rw [R.rd, k₁.rd, S.rd]
  · rw [R.wr, k₁.wr, S.wr]

end VG.Proof.EcKey.Compressed.AArch64
end

end

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Impl.Ecdh.AArch64 (QY QYM R2P W0 W1 W2 W3)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Impl.EcKey.Compressed (chooseRoot)

def keyRhs (c : Cfg) (s : State) : Spec.Weierstrass.Fe c.C :=
  let x := Fin.ofNat c.C.p (keyX c s)
  x * x * x + Fin.ofNat c.C.p c.C.a * x + Fin.ofNat c.C.p c.C.b

def keyRoot (c : Cfg) (root : Spec.Weierstrass.Fe c.C → Spec.Weierstrass.Fe c.C) (s : State) :=
  chooseRoot (root (keyRhs c s)) ((s.mem (s.gpr .x1)).toNat % 2)

def CompressedAccept (c : Cfg) (root : Spec.Weierstrass.Fe c.C → Spec.Weierstrass.Fe c.C)
    (s : State) : Prop := CompressedPrefix c s ∧
  (keyRoot c root s * keyRoot c root s = keyRhs c s ∧
    (keyRoot c root s).val % 2 = (s.mem (s.gpr .x1)).toNat % 2)

instance (c : Cfg) (root : Spec.Weierstrass.Fe c.C → Spec.Weierstrass.Fe c.C) (s : State) :
    Decidable (CompressedAccept c root s) := inferInstanceAs (Decidable (_ ∧ (_ ∧ _)))

structure DecompressChecked (c : Cfg)
    (root : Spec.Weierstrass.Fe c.C → Spec.Weierstrass.Fe c.C)
    (s₀ : State) (g : Reg → BitVec 64) (s : State) : Prop where
  scr : Scr s (s₀.gpr .x2) size
  saved : Spill.Saved (s₀.gpr .x2) g Cfg.saved s.mem
  original : ∀ r ∈ Cfg.saved.map Prod.fst, g r = s₀.gpr r
  out : s.gpr .x20 = s₀.gpr .x0
  x : sv c (s₀.gpr .x2) s E = keyX c s₀
  y : sv c (s₀.gpr .x2) s QY = (keyRoot c root s₀).val
  flag : word s.mem (s₀.gpr .x2) (c.sl FLAG) = mask (CompressedAccept c root s₀)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem decompressMiddle_ok {c : Cfg} (hc : BaseCfgOk c) (hst : StepCall c)
    {root : Spec.Weierstrass.Fe c.C → Spec.Weierstrass.Fe c.C} (hroot : CandidateCorrect c root)
    {s₀ s : State} {g : Reg → BitVec 64} (F : DecompressFront c s₀ g s) :
    WP isa (.seq (Impl.EcKey.Compressed.AArch64.rootCandidate c)
      (.seq (Impl.EcKey.Compressed.AArch64.selectRoot c)
        (Impl.EcKey.Compressed.AArch64.checkRoot c))) s (DecompressChecked c root s₀ g) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := F.scr.nowrap
  refine WP.seq (WP.mono (hroot _ s F.scr (modP_of hc F.fixed.mp) F.rhs_lt F.fixed.onep)
    fun s₁ C => ?_)
  obtain F₁ := F.frame hc C.keep C.unch (candidate_fixed hc) (by
    intro i hi
    obtain h : ∀ i ∈ [E, D, R2P, W2, FLAG], i < 45 ∧ i ∉ ACC :: candidateSlots := by decide
    exact candidate_apart hc (h i hi).1 (h i hi).2)
  obtain root₁ : toM c.C.p (2 ^ (64 * c.n)) (sv c (s₀.gpr .x2) s₁ ACC) = root (keyRhs c s₀) := by
    rw [C.val, F.rhs]; rfl
  refine WP.seq (WP.mono (selectRoot_ok hc hst F₁.scr (modP_of hc F₁.fixed.mp)
    F₁.fixed.one F₁.fixed.zero) fun s₂ S => ?_)
  obtain F₂ := F₁.frame hc (S.keep.mono (fun _ hr => List.mem_cons_of_mem _ hr)) S.unch
    (fixedOk_slW (l := [QY, W0, ACC, TMP]) (by decide)) (by
      intro i hi
      obtain h : ∀ i ∈ [E, D, R2P, W2, FLAG], i ∉ [QY, W0, ACC, TMP] := by decide
      exact apart_slW (h i hi) (by
        obtain H : ∀ i ∈ [E, D, R2P, W2, FLAG], i < 45 := by decide
        have := H i hi
        omega_using [this]) (by decide))
  obtain y₂ : Fin.ofNat c.C.p (sv c (s₀.gpr .x2) s₂ QY) = keyRoot c root s₀ := by
    rw [S.val, root₁, F₁.tag]
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show
      (s₀.mem (s₀.gpr .x1)).toNat < 2 ^ 64 from Nat.lt_trans (BitVec.isLt _) (by decide))]
    rfl
  obtain yval₂ : sv c (s₀.gpr .x2) s₂ QY = (keyRoot c root s₀).val := by
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt S.lt] using congrArg Fin.val y₂
  refine WP.mono (checkRoot_ok hc hst F₂.scr (modP_of hc F₂.fixed.mp) S.lt
    F₂.rhs_lt F₂.r2 F₂.flag) fun s₃ K => ?_
  obtain F₃ := F₂.fixed.unch h7 hn
    (fixedOk_slW (l := [QYM, W1, W3, ACC, TMP, FLAG]) (by decide)) K.unch
  have e₃ {i : Nat} (hi : i < 45) (hw : i ∉ [QYM, W1, W3, ACC, TMP, FLAG]) :
      sv c (s₀.gpr .x2) s₃ i = sv c (s₀.gpr .x2) s₂ i :=
    sv_unch K.unch h7 hn hi (apart_slW hw)
  refine ⟨K.scr, F₃.saved, F.original, (K.keep.gpr _ (by intro h; exact (by decide : VG.AArch64.Reg.x20 ∉ VG.Proof.Mont.AArch64.clobAll) (VG.Proof.Mont.AArch64.mem_clobAll h))).trans F₂.out,
    (e₃ (by decide) (by decide)).trans F₂.x,
    (e₃ (by decide) (by decide)).trans yval₂, ?_, K.keep.rd.trans F₂.rd, K.keep.wr.trans F₂.wr⟩
  rw [K.flag, y₂, yval₂, F₂.rhs, F₂.tag]
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show
    (s₀.mem (s₀.gpr .x1)).toNat < 2 ^ 64 from Nat.lt_trans (BitVec.isLt _) (by decide))]
  simp only [mask, CompressedAccept, keyRhs, and_assoc]

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! ### `EcKey.Compressed.AArch64.DecompressContract`, which this module and modules that import it used -/

section

/-! # Decompression's signature obligations on AArch64 -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64

def decompressContract (C : Spec.Weierstrass.Curve)
    (root : Spec.Weierstrass.Fe C → Spec.Weierstrass.Fe C) : Contract isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 2 * C.len + 1⟩
    let pk : Region := ⟨s.gpr .x1, C.len + 1⟩
    let ws : Region := ⟨s.gpr .x2, 8192⟩
    s.rd = [pk] ∧ s.wr = [out, ws] ∧
      pk.Disjoint out ∧ pk.Disjoint ws ∧ out.Disjoint ws ∧
      (s.gpr .x0).toNat + 2 * C.len + 1 ≤ 2 ^ 64 ∧
      (s.gpr .x2).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match Impl.EcKey.Compressed.decode C root (Spec.EcKey.bytesAt s.mem (s.gpr .x1) (C.len + 1)) with
    | some Q => (s'.gpr .x0).setWidth 32 = 1 ∧
        Spec.EcKey.bytesAt s'.mem (s.gpr .x0) (2 * C.len + 1) = Spec.EcKey.encodePoint Q
    | none => (s'.gpr .x0).setWidth 32 = 0 ∧
        Spec.EcKey.bytesAt s'.mem (s.gpr .x0) (2 * C.len + 1) = List.replicate (2 * C.len + 1) 0
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .x0 = s₂.gpr .x0 ∧
    s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2

theorem decompress_implies (I : Spec.EcKey.Instance)
    (root : Spec.Weierstrass.Fe I.curve → Spec.Weierstrass.Fe I.curve)
    (hf : RootFacts root)
    (hsat : ∃ s, (I.decompressPublicKeyContract abi 0).pre s) :
    (decompressContract I.curve root).Implies (I.decompressPublicKeyContract abi 0) where
  pre := by
    sig_implies_pre [Spec.EcKey.Instance.decompressPublicKeyContract,
      Spec.EcKey.Instance.decompressPublicKeySig, Spec.EcKey.scratchWords,
      abi, argRegs, decompressContract]
  post := by
    intro s s' _ h
    sig_post [Spec.EcKey.Instance.decompressPublicKeyContract,
      Spec.EcKey.Instance.decompressPublicKeySig, Spec.EcKey.scratchWords,
      abi, argRegs, decompressContract]
    cases he : Impl.EcKey.Compressed.decode I.curve root
        (Spec.EcKey.bytesAt s.mem (s.gpr .x1) (I.curve.len + 1)) with
    | none =>
      simp only [decompressContract, he] at h
      exact Or.inr ⟨h.1, (decode_none_iff hf _).mp he, h.2⟩
    | some Q =>
      simp only [decompressContract, he] at h
      exact Or.inl ⟨h.1, Q, decode_sound he, h.2⟩
  pub := by
    sig_implies_pub [Spec.EcKey.Instance.decompressPublicKeyContract,
      Spec.EcKey.Instance.decompressPublicKeySig, Spec.EcKey.scratchWords,
      abi, argRegs, decompressContract]
  sat := hsat

def decompressSatState (len : Nat) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x8000 | _ => 0
  sp := 0x20000
  c := false
  mem _ := 0
  rd := [⟨0x2000, len + 1⟩]
  wr := [⟨0x1000, 2 * len + 1⟩, ⟨0x8000, 8192⟩]

end VG.Proof.EcKey.Compressed.AArch64

end

end

/-! # Decompression meets the merged API contract -/

-- Formerly `VerifiedGarbage/Proof/EcKey/Compressed/AArch64/DecompressFinish.lean`, which only this module imported.
section

/-! # Reuse public-key derivation's verified output encoder -/

section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

 theorem decompressFinish_ok {c : Cfg} (hc : BaseCfgOk c) {base : Addr} {s : State}
    (hs : Scr s base size) {out : Addr} (hout : s.gpr .x20 = out)
    (hw : (⟨out, 1 + 2 * c.C.len⟩ : Region) ∈ s.wr)
    (hd : Region.Disjoint ⟨out, 1 + 2 * c.C.len⟩ ⟨base, size⟩)
    (hfit : out.toNat + (1 + 2 * c.C.len) ≤ 2 ^ 64)
    {g : Reg → BitVec 64} (hsv : Spill.Saved base g Cfg.saved s.mem) (b : Bool)
    (hf : word s.mem base (c.sl FLAG) = if b then BitVec.allOnes 64 else 0) :
    WP isa (.block (Impl.EcKey.Compressed.AArch64.decompressFinish c)) s fun t =>
      Spec.Ecdsa.bytesAt t.mem out (1 + 2 * c.C.len) =
        (if b then 4 :: (toBytes c.C.len (sv c base s E) ++
          toBytes c.C.len (sv c base s Impl.Ecdh.AArch64.QY))
          else List.replicate (1 + 2 * c.C.len) 0) ∧
      (t.gpr .x0).setWidth 32 = (if b then 1 else 0) ∧
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = g r) :=
  VG.Proof.EcKey.AArch64.pointFinish_ok hc (by decide) (by decide) hs hout hfit hw hd hsv b hf

end VG.Proof.EcKey.Compressed.AArch64
end

end

@[expose] public section

namespace VG.Proof.EcKey.Compressed.AArch64

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

theorem decompress_key (c : Cfg) (root : Fe c.C → Fe c.C) (s : State) :
    Impl.EcKey.Compressed.decode c.C root
      (Spec.EcKey.bytesAt s.mem (s.gpr .x1) (c.C.len + 1)) =
    if CompressedAccept c root s then
      some (.affine (Fin.ofNat c.C.p (keyX c s)) (keyRoot c root s)) else none := by
  have hb : Spec.Ecdsa.bytesAt s.mem (s.gpr .x1) (c.C.len + 1) =
      s.mem (s.gpr .x1) :: Spec.Ecdsa.bytesAt s.mem (s.gpr .x1 + 1) c.C.len := by
    rw [Nat.add_comm c.C.len 1, bytesAt_add]
    simp only [Spec.Ecdsa.bytesAt, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
      List.cons_append, List.nil_append]
    rfl
  apply decode_checked_eq root (length_bytesAt _ _ _)
    (by change (Spec.Ecdsa.bytesAt _ _ _).head? = _; rw [hb]; rfl)
    (by change ofBytes ((Spec.Ecdsa.bytesAt _ _ _).drop 1) = _; rw [hb]; rfl)

theorem decompress_correct (c : Cfg) (hc : BaseCfgOk c) (hst : StepCall c)
    (root : Fe c.C → Fe c.C) (hroot : CandidateCorrect c root)
    (ha : abiK (Impl.EcKey.Compressed.AArch64.decompress c) = true)
    (s : State) (hs : (decompressContract c.C root).pre s) :
    ∃ t s', Exec isa (Impl.EcKey.Compressed.AArch64.decompress c) s t s' ∧
      abiPreserved s s' ∧ (decompressContract c.C root).post s s' := by
  obtain ⟨hrd, hwr, hpo, hpw, how, hfit, hwfit⟩ := hs
  have hp : DecompressPre c s :=
    ⟨by rw [hrd]; simp, by rw [hwr]; simp, hpw, hwfit⟩
  have hrun : WP isa (Impl.EcKey.Compressed.AArch64.decompress c) s fun s' =>
      (decompressContract c.C root).post s s' ∧ ∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r := by
    apply decompressFront_ok hc hst hp
    intro g t F
    refine WP.seq (WP.mono (decompressMiddle_ok hc hst hroot F) fun u U => ?_)
    refine WP.mono (decompressFinish_ok hc U.scr U.out
      (by rw [U.wr, hwr, show 1 + 2 * c.C.len = 2 * c.C.len + 1 by omega_using []]; simp)
      (by simpa only [Nat.add_comm] using how)
      (by omega_using [hfit]) U.saved
      (decide (CompressedAccept c root s)) (by simp only [U.flag, mask, decide_eq_true_eq]))
      fun s' ⟨hout, hret, hsave⟩ => ?_
    refine ⟨?_, fun r hr => (hsave r hr).trans (U.original r hr)⟩
    dsimp only [decompressContract]
    rw [decompress_key]
    rw [U.x, U.y] at hout
    change Spec.EcKey.bytesAt s'.mem (s.gpr .x0) (1 + 2 * c.C.len) = _ at hout
    simp only [decide_eq_true_eq] at hret hout
    by_cases hk : CompressedAccept c root s
    · rw [ite_eq_left hk] at hret hout ⊢
      refine ⟨hret, ?_⟩
      change Spec.EcKey.bytesAt s'.mem (s.gpr .x0) (2 * c.C.len + 1) =
        4 :: (toBytes c.C.len (Fin.ofNat c.C.p (keyX c s)).val ++ toBytes c.C.len (keyRoot c root s).val)
      simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hk.1.2, Nat.add_comm] using hout
    · rw [ite_eq_right hk] at hret hout ⊢
      exact ⟨hret, by simpa only [Nat.add_comm] using hout⟩
  obtain ⟨t, s', he, hpost, hsave⟩ := hrun
  exact ⟨t, s', he, abiPreserved_ofK he ha hsave, hpost⟩

end VG.Proof.EcKey.Compressed.AArch64
