module

import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Mont.X86_64.Ops
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout

/-! ### `Ecdsa.X86_64.SlotOps`, which this module and modules that import it used -/

section

/-!
# ECDSA on x86-64: field operations on numbered slots

The Montgomery operations of `Proof/Mont/X86_64/Ops.lean` on the slots
`c.sl i` of the working space, modulo `p` (`c.MP'`) or `n` (`c.MN'`): an
operation writing slot `o` keeps every other slot but the temporary area's
(`sv_keep`) and the moduli (`ModOkW.keep`); and what a slot stands for after
a multiplication by `1` or by `R² mod m` (`toM_one_mul`, `toM_r2`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

theorem MP'_n (c : Cfg) : c.MP'.n = c.n := rfl
theorem MN'_n (c : Cfg) : c.MN'.n = c.n := rfl
theorem MP'_tmp (c : Cfg) : c.MP'.tmp = c.sl TMP := rfl
theorem MN'_tmp (c : Cfg) : c.MN'.tmp = c.sl TMP := rfl
theorem MP'_mo (c : Cfg) : c.MP'.mo = c.sl MP := rfl
theorem MN'_mo (c : Cfg) : c.MN'.mo = c.sl MN := rfl

/-- A slot apart from what an operation writes keeps its number. -/
theorem sv_keep {M : Mod} (hMn : M.n = c.n) (hMt : M.tmp = c.sl TMP) (h7 : c.n < 10)
    {base : Addr} (hn : base.toNat + size ≤ 2 ^ 64) {o : Nat} {s s' : State}
    (h : OpKeep M base (c.sl o) s s') {i : Nat} (hi : i < 45) (hio : i ≠ o) (hit : i ≠ TMP) :
    sv c base s' i = sv c base s i := by
  have hl := sl_le c h7 hi
  refine h.unch.wordsVal (fun w hw => ?_) (by omega_using [hn, hl])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · rw [hMn]; exact sl_apart c hio
  · rw [hMn, hMt]; exact sl_apart c hit

/-- The modulus in slot `j` survives an operation writing another slot. -/
theorem _root_.VG.Proof.Mont.ModOkW.keep {M M' : Mod} {m : Nat} {base : Addr} {s s' : State}
    (hM : ModOkW M size m s.mem base) {j : Nat} (hj : j < 45) (hmo : M.mo = c.sl j) (hMn : M.n = c.n)
    (hM'n : M'.n = c.n) (hM't : M'.tmp = c.sl TMP) (h7 : c.n < 10) (hn : base.toNat + size ≤ 2 ^ 64)
    {o : Nat} (h : OpKeep M' base (c.sl o) s s') (hjo : j ≠ o) (hjt : j ≠ TMP) :
    ModOkW M size m s'.mem base :=
  ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by
    have := sv_keep hM'n hM't h7 hn h hj hjo hjt
    simp only [sv] at this
    rw [hmo, hMn, this, ← hMn, ← hmo]; exact hM.val, hM.inv, hM.red⟩

/-- What an operation on slots needs of them: none is the temporary area,
and the result is not the modulus (slot `jm`). -/
abbrev SlotsOk (o a b jm : Nat) : Prop := o ≠ TMP ∧ a ≠ TMP ∧ b ≠ TMP ∧ o ≠ jm

/-- The facts the operations take, on slots. -/
theorem slots_apart {M : Mod} (hMn : M.n = c.n) (hMt : M.tmp = c.sl TMP) {jm : Nat}
    (hMo : M.mo = c.sl jm) {o a b : Nat} (hS : SlotsOk o a b jm) :
    (c.sl o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ c.sl o) ∧
    (c.sl a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ c.sl a) ∧
    (c.sl b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ c.sl b) ∧
    (c.sl o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ c.sl o) := by
  rw [hMn, hMt, hMo]
  exact ⟨sl_apart c hS.1, sl_apart c hS.2.1, sl_apart c hS.2.2.1, sl_apart c hS.2.2.2⟩

/-- `[o] = [a] [b] R⁻¹ mod m`, on slots. -/
theorem slMul_ok {M : Mod} {m : Nat} (hMn : M.n = c.n) (hMt : M.tmp = c.sl TMP) {jm : Nat}
    (hMo : M.mo = c.sl jm) (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b jm) (hB : sv c base s b < m) :
    WP isa (.block (mul M (c.sl o) (c.sl a) (c.sl b))) s fun s' => OpKeep M base (c.sl o) s s' ∧
      sv c base s' o < m ∧ sv c base s' o * 2 ^ (64 * c.n) % m = sv c base s a * sv c base s b % m := by
  have hA := slots_apart hMn hMt hMo hS
  have := mul_ok hs hM (o := c.sl o) (a := c.sl a) (b := c.sl b) (by rw [hMn]; exact sl_le c h7 ho)
    (by rw [hMn]; exact sl_le c h7 ha) (by rw [hMn]; exact sl_le c h7 hb) hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
    (by rw [hMn]; exact hB)
  rw [hMn] at this
  exact this

/-- A product modulo `n` on numbered slots, a call of P-521's `n`'s function
or inline (`opProg`). -/
theorem slMulN_ok (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW c.MN' size c.C.n s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b MN) (hB : sv c base s b < c.C.n) :
    WP isa (opProgN c.MN' (.mul (c.sl o) (c.sl a) (c.sl b))).inline s fun s' => OpKeep c.MN' base (c.sl o) s s' ∧
      sv c base s' o < c.C.n ∧ sv c base s' o * 2 ^ (64 * c.n) % c.C.n = sv c base s a * sv c base s b % c.C.n :=
  opMulNF_ok hs hM rfl rfl (sl_le c h7 ho) (sl_le c h7 ha) (sl_le c h7 hb) hB (slMul_ok (MN'_n c) (MN'_tmp c) (MN'_mo c) h7 hs hM ho ha hb hS hB)

/-- A product modulo `p` on numbered slots, a call of P-521's or P-384's
`p`'s function or inline (`opProg`). -/
theorem slMulP_ok (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW c.MP' size c.C.p s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b MP) (hB : sv c base s b < c.C.p) :
    WP isa (opProg c.MP' (.mul (c.sl o) (c.sl a) (c.sl b))).inline s fun s' => OpKeep c.MP' base (c.sl o) s s' ∧
      sv c base s' o < c.C.p ∧ sv c base s' o * 2 ^ (64 * c.n) % c.C.p = sv c base s a * sv c base s b % c.C.p :=
  opMulP_ok hs hM rfl (sl_le c h7 ho) (sl_le c h7 ha) (sl_le c h7 hb) hB
    (slMul_ok (MP'_n c) (MP'_tmp c) (MP'_mo c) h7 hs hM ho ha hb hS hB)

/-- A product modulo `p` of code that runs once (`coldFB`), on numbered slots. -/
theorem slMulC_ok {fn : Option String} (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW c.MP' size c.C.p s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b MP) (hB : sv c base s b < c.C.p) :
    WP isa (coldFB fn c.MP' [.mul (c.sl o) (c.sl a) (c.sl b)]).inline s fun s' => OpKeep c.MP' base (c.sl o) s s' ∧
      sv c base s' o < c.C.p ∧ sv c base s' o * 2 ^ (64 * c.n) % c.C.p = sv c base s a * sv c base s b % c.C.p := by
  cases fn with
  | none => exact slMulP_ok h7 hs hM ho ha hb hS hB
  | some f =>
    have hM' := hM.coldMod f
    exact WP.mono (opMulP_ok (M := coldMod f c.MP') hs hM' rfl (sl_le c h7 ho) (sl_le c h7 ha) (sl_le c h7 hb) hB
      (slMul_ok (M := coldMod f c.MP') (MP'_n c) (MP'_tmp c) (MP'_mo c) h7 hs hM' ho ha hb hS hB))
      fun t ⟨k, l, e⟩ => ⟨⟨k.gpr, k.rd, k.wr, k.mem⟩, l, e⟩

/-- A product modulo `p` of the finish (`Cfg.mulPF`): inline for P-521, else
`opProg`'s, inlined. -/
theorem slMulPF_ok (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW c.MP' size c.C.p s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b MP) (hB : sv c base s b < c.C.p) :
    WP isa (c.mulPF (c.sl o) (c.sl a) (c.sl b)).inline s fun s' => OpKeep c.MP' base (c.sl o) s s' ∧
      sv c base s' o < c.C.p ∧ sv c base s' o * 2 ^ (64 * c.n) % c.C.p = sv c base s a * sv c base s b % c.C.p := by
  unfold Cfg.mulPF
  split
  · exact slMul_ok (MP'_n c) (MP'_tmp c) (MP'_mo c) h7 hs hM ho ha hb hS hB
  · exact slMulP_ok h7 hs hM ho ha hb hS hB

/-- A product modulo `p` of the public key's finish (`Cfg.mulPK`), `opProg`'s, inlined. -/
theorem slMulPK_ok (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW c.MP' size c.C.p s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b MP) (hB : sv c base s b < c.C.p) :
    WP isa (c.mulPK (c.sl o) (c.sl a) (c.sl b)).inline s fun s' => OpKeep c.MP' base (c.sl o) s s' ∧
      sv c base s' o < c.C.p ∧ sv c base s' o * 2 ^ (64 * c.n) % c.C.p = sv c base s a * sv c base s b % c.C.p :=
  slMulP_ok h7 hs hM ho ha hb hS hB

/-- `[o] = ([a] + [b]) mod m`, on slots. -/
theorem slAdd_ok {M : Mod} {m : Nat} (hMn : M.n = c.n) (hMt : M.tmp = c.sl TMP) {jm : Nat}
    (hMo : M.mo = c.sl jm) (h7 : c.n < 10) {base : Addr} {s : State}
    (hs : Scr s base size) (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o < 45)
    (ha : a < 45) (hb : b < 45) (hS : SlotsOk o a b jm) (hAB : sv c base s a + sv c base s b < 2 * m) :
    WP isa (.block (add M (c.sl o) (c.sl a) (c.sl b))) s fun s' => OpKeep M base (c.sl o) s s' ∧
      sv c base s' o = (sv c base s a + sv c base s b) % m := by
  have hA := slots_apart hMn hMt hMo hS
  have := add_ok hs hM (o := c.sl o) (a := c.sl a) (b := c.sl b) (by rw [hMn]; exact sl_le c h7 ho)
    (by rw [hMn]; exact sl_le c h7 ha) (by rw [hMn]; exact sl_le c h7 hb) hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
    (by rw [hMn]; exact hAB)
  rw [hMn] at this
  exact this

end VG.Proof.Ecdsa.X86_64

end

end
