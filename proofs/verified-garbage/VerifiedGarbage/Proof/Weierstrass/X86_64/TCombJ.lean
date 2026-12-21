module

import VerifiedGarbage.Proof.Mont.X86_64.Blocks
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Proof.Weierstrass.Jac
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.Booth
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Mont.X86_64.Ops
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Impl.X86_64Scal
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Fprog

/-!
# The fixed-base comb with Booth's digits and Jacobian mixed additions on x86-64

`TCombCfg.combJ` (`Impl/Weierstrass/X86_64/TCombJ.lean`). Iteration `j`
selects the entry of Booth's digit `d_j`'s magnitude (`bdigit_ok`,
`select_ok`) and negates `y` for a negative digit (`tentryJ_ok`), so that `E`
represents `[d_j 2^(wj)]G` (`bentry_eq`), affine unless the digit is zero.
`A` holds a Jacobian triple (`InvJ`) of `[Σ_{i<j} d_i 2^(wi)]G` (`bpart`):
window `0` puts its entry there (`firstJ_ok`); each later one adds its entry
with the mixed addition (`maddJ_ok`, `InvJ.madd`), which needs `A` other than
`O` (else the sum is the entry, which the code takes where `A`'s `Z` is zero)
and other than the entry, which `booth_ne` proves from the order of `G`;
for a zero digit `A` is kept (`stepJ_ok`). After the `J` digits, `[k]G`
(`bpart_top`), in projective coordinates (`InvJ.out`, `tcombJ_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- After the selection and negation: `E` represents Booth's entry `i`, and
only `E`, `-y` and the temporary area changed. -/
structure TEntryPostJ (K : TCombCfg) (C : Curve) (base : Addr) (size k i : Nat) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n) s s'
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s'.mem
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.E.x) (tmv C K.M.n base s' K.E.y) (tmv C K.M.n base s' K.E.z)
    (bentry C K.w k i)
  /-- The entry is affine (`Z = 1`) unless the digit is zero. -/
  z : tmv C K.M.n base s' K.E.z = if 1 ≤ bmag K.w k i then 1 else 0

/-! ### Scalar code -/

theorem sel_scal : ∀ (n o a b : Nat), (sel n o a b).all scalarI = true
  | 0, _, _, _ => rfl
  | n + 1, o, a, b => by
    simp only [sel, List.cons_append, List.all_cons, scalarI, Bool.true_and]; exact sel_scal n _ _ _

theorem selPt_scal (n : Nat) (o a b : Pt) : (selPt n o a b).all scalarI = true := by
  simp only [selPt, List.all_append, sel_scal, Bool.and_self]

theorem nzMask_scal (n z : Nat) : (nzMask n z).all scalarI = true := by
  simp only [nzMask, List.cons_append, List.all_cons, List.all_append, List.all_map, Function.comp_def,
    scalarI, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, implies_true]

theorem hornerBits_scal : ∀ (d k : Nat), (hornerBits d k).all scalarI = true
  | _, 0 => rfl
  | d, k + 1 => by
    simp only [hornerBits, List.all_append, hornerBits_scal (d + 1) k, Bool.true_and]; rfl

theorem bdigit_scal (K : TCombCfg) (c : Bool) : (K.bdigit c).all scalarI = true := by
  unfold TCombCfg.bdigit winIndex
  cases c <;> simp only [List.all_append, hornerBits_scal, Bool.and_true, ite_true,
    Bool.false_eq_true, ite_false] <;> rfl

theorem eqMask_scal (v : Nat) : (eqMask v).all scalarI = true := by
  unfold eqMask; split <;> rfl

/-- The negation of the selected entry `i` (`bnegY`), from a state `s₂` whose
`E` holds what the selection leaves (`SelPostM`'s values, of the tables in
`sp`'s memory): `E` represents Booth's entry `i`, and only `E`, `-y` and
the temporary area changed. -/
theorem negEntryJ_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k i : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : TCombVals K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {sp s₂ : State}
    (hTM : TblMem sp T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (hi : i < K.J)
    (hs₂ : Scr s₂ base size) (hM₂ : ModOkW K.M size C.p s₂.mem base) (hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0)
    (hx₂ : s₂.gpr .rbx = BitVec.ofNat 64 i)
    (hbits₂ : ∀ t < K.w * K.J, s₂.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0)
    (ex₂ : wordsVal s₂.mem base K.E.x K.M.n = if 1 ≤ bmag K.w k i then
      wordsVal sp.mem (T + BitVec.ofNat 64 (i * K.tblBytes)) (16 * K.M.n * (bmag K.w k i - 1)) K.M.n else 0)
    (ey₂ : wordsVal s₂.mem base K.E.y K.M.n = if 1 ≤ bmag K.w k i then
      wordsVal sp.mem (T + BitVec.ofNat 64 (i * K.tblBytes)) (16 * K.M.n * (bmag K.w k i - 1) + 8 * K.M.n) K.M.n
      else K.one)
    (ez₂ : wordsVal s₂.mem base K.E.z K.M.n = if 1 ≤ bmag K.w k i then K.one else 0) :
    WP isa (.block K.bnegY) s₂ (TEntryPostJ K C base size k i s₂) := by
  have hs := hs₂
  have hn := hs.nowrap
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  have hw := hL.w
  have hnn := hL.n
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain hmo : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.mo ∨ K.M.mo + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.mo x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  -- Apart slots as a function, not as facts in the context: `omega` would split every
  -- disjunction in the context at each of its calls.
  obtain ap : ∀ {x y : Nat}, x ∈ combWs K.toComb → y ∈ combWs K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy h => hL.comb.apart₂ hx hy h
  have hexy := hL.exy
  obtain hEx := hle K.E.x (by tcomb_mem)
  obtain hEy := hle K.E.y (by tcomb_mem)
  obtain hEz := hle K.E.z (by tcomb_mem)
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  obtain hwi : K.w * i + K.w ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left K.w (show i + 1 ≤ K.J from hi); rwa [Nat.mul_succ] at this
  obtain hmag : bmag K.w k i ≤ K.H := bmag_le hw.1 k i
  generalize ha : bmag K.w k i = a at ex₂ ey₂ ez₂ hmag
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  -- The selected coordinates.
  obtain hent : 1 ≤ a → wordsVal sp.mem (T + BitVec.ofNat 64 (i * K.tblBytes)) (16 * K.M.n * (a - 1)) K.M.n =
        (combAt tbl i (a - 1)).1 * 2 ^ (64 * K.M.n) % C.p ∧
      wordsVal sp.mem (T + BitVec.ofNat 64 (i * K.tblBytes)) (16 * K.M.n * (a - 1) + 8 * K.M.n) K.M.n =
        (combAt tbl i (a - 1)).2 * 2 ^ (64 * K.M.n) % C.p := fun h1 => by
    rw [TCombCfg.tblBytes]
    exact tbl_entry hTM hV.len hV.lenH hi (by omega_using [hmag, h1]) (Nat.lt_trans (Nat.mod_lt _ hp0) hpn)
      (Nat.lt_trans (Nat.mod_lt _ hp0) hpn)
  obtain hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by
    rw [ey₂]; split
    · rw [(hent ‹_›).2]; exact Nat.mod_lt _ hp0
    · exact hV.one_lt
  rw [TCombCfg.bnegY, List.append_assoc, WP.block_append_iff]
  refine WP.mono (sub_ok hs₂ hM₂ (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl hEy
    (htmp _ (by tcomb_mem)) (htmp _ (by tcomb_mem)) (htmp _ (by tcomb_mem)) (hmo _ (by tcomb_mem))
    (by rw [hz₂]; exact hp0) hEy₂) fun s₃ ⟨k₃, e₃⟩ => ?_
  obtain hs₃ : Scr s₃ base size := k₃.scr hs₂
  have U₃ := k₃.unch
  obtain hx₃ : s₃.gpr .rbx = BitVec.ofNat 64 i := by
    rw [k₃.gpr _ (rbx_not_clob _), hx₂]
  obtain hbits₃ : ∀ t < K.w * K.J, s₃.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 := by
    intro t ht
    have hbw := hL.bits_w
    rw [U₃.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := hbw (K.neg, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.M.tmp, 8 * K.M.n) (by simp [combW, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]) (by omega_using [hn, hzw, hbits', ht])]
    exact hbits₂ t ht
  rw [WP.block_append_iff]
  refine WP.mono (bsignMask_ok K hs₃ (k := k) (j := i) (N := K.w * K.J) hw.1 (by omega_using [hw]) hwi (by omega_using [hzw, hbits'])
    hx₃ hbits₃) fun s₄ ⟨x₄, k₄⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  refine WP.mono (sel_ok (decide (bcar K.w k (i + 1) = 1)) K.M.n hs₄ x₄ (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy hEy hneg (Or.inl (Nat.le_refl _)) 
      (by have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_using [this])) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.2.1
  obtain vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (by omega_using [hexy]) (by omega_using [hn, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.x (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEx])]
  obtain vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.z) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hn, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.z (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEz])]
  obtain vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.y (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEy])
  obtain vy : wordsVal s₅.mem base K.E.y K.M.n = if decide (bcar K.w k (i + 1) = 1) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  -- The point the selected entry represents.
  obtain hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (combPtW C K.w i a) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂]
    by_cases h1 : 1 ≤ a
    · obtain ⟨hx, hy⟩ := hent h1
      simp only [h1, ↓reduceIte, hx, hy, toM_mont hV.unit, hV.one]
      have := hV.entry i hi (a - 1) (by omega_using [hmag, h1])
      rwa [Nat.sub_add_cancel h1] at this
    · have h0 : a = 0 := by omega_using [h1]
      subst h0
      simp only [show ¬ 1 ≤ 0 by omega_using [], ↓reduceIte, toM_zero, hV.one]
      rw [show combPtW C K.w i 0 = .infinity by simp [combPtW, Spec.Weierstrass.mul]]
      exact rep_infinity' hC
  obtain hcl : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8], r ∈ clob K.M.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · exact r8_mem_clob _
  refine ⟨hs₄.of_keepRegs k₅ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((⟨k₃.gpr, k₃.rd, k₃.wr⟩ : KeepRegs (clob K.M.n) s₂ s₃).trans ((Keeps.regs k₄).mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      (k₅.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]))
  · refine ((U₃.trans (m₄ ▸ O₅.unch)).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw ⊢
    (repeat' (obtain rfl | hw := hw)) <;> simp only [true_or, or_true]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂]; split
      · rw [(hent ‹_›).1]; exact Nat.mod_lt _ hp0
      · exact hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; split
      · exact hV.one_lt
      · exact hp0
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    obtain ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez]
    unfold bentry
    rw [ha]
    by_cases h1 : bcar K.w k (i + 1) = 1
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, decide_eq_true h1]
        simp only [↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        grind
      rw [hy]
      simp only [h1, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, decide_eq_false h1]; rfl
      rw [hy]
      simp only [h1, ↓reduceIte]
      exact hR
  · show toM _ _ _ = _
    rw [vz, ez₂, ha]
    split
    · exact hV.one
    · exact toM_zero _ _

/-! ## The loop -/


/-- Booth's entry `i`, selected (from `rbx = i`) and negated for a negative
digit; `c` for `i ≥ 1`. -/
theorem tentryJ_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k i : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : TCombVals K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hi : i < K.J) (hx : s.gpr .rbx = BitVec.ofNat 64 i)
    (hb1 : 1 ≤ K.bits) {c : Bool} (hc : (c = true ∧ 1 ≤ i) ∨ (c = false ∧ i = 0))
    (hbits : ∀ t < K.w * K.J, s.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WP isa (.block (K.bdigit c ++ K.select)) s fun s₂ =>
      WP isa (.block K.bnegY) s₂ (TEntryPostJ K C base size k i s) := by
  have hn := hs.nowrap
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  have hw := hL.w
  have hnn := hL.n
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain hmo : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.mo ∨ K.M.mo + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.mo x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  -- Apart slots as a function, not as facts in the context: `omega` would split every
  -- disjunction in the context at each of its calls.
  obtain ap : ∀ {x y : Nat}, x ∈ combWs K.toComb → y ∈ combWs K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy h => hL.comb.apart₂ hx hy h
  have hexy := hL.exy
  obtain hEx := hle K.E.x (by tcomb_mem)
  obtain hEy := hle K.E.y (by tcomb_mem)
  obtain hEz := hle K.E.z (by tcomb_mem)
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  obtain hwi : K.w * i + K.w ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left K.w (show i + 1 ≤ K.J from hi); rwa [Nat.mul_succ] at this
  rw [WP.block_append_iff]
  refine WP.mono_syms (bdigit_ok K hs (k := k) (j := i) (N := K.w * K.J) hw.1 hw.2 hwi (by omega_using [hzw, hbits']) hb1 hx
    hbits hc) fun s₁ ⟨a₁, m₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  obtain hx₁ : s₁.gpr .rbx = BitVec.ofNat 64 i := by rw [k₁.1 _ (by decide), hx]
  obtain hmag : bmag K.w k i ≤ K.H := bmag_le hw.1 k i
  obtain hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) hV.len hV.lenH
  obtain hreg : InRegions (s₁.rd ++ s₁.wr) (T + BitVec.ofNat 64 (i * K.tblBytes)) K.tblBytes := by
    obtain ⟨r, hr, hc⟩ := hTM.rd
    refine ⟨r, by rw [k₁.2.2.1, k₁.2.2.2]; exact hr, Region.contains_off hc ?_⟩
    rw [hlen, TCombCfg.tblBytes]
    obtain h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show i + 1 ≤ K.J from hi)
    rw [Nat.succ_mul] at h2
    obtain e : 16 * K.M.n * K.H = 8 * (K.H * (2 * K.M.n)) := by
      rw [Nat.mul_comm K.H, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [Nat.mul_left_comm 8 K.J, ← e]
    omega_using [h2]
  refine WP.mono (select_ok K hs₁ hnn (by omega_using [hHle]) hL.tbl hexy hEy hEz (by
      have := ap (x := K.E.x) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
      have := ap (x := K.E.y) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_arith)
    (Nat.lt_trans hV.one_lt hpn) hx₁ m₁ hmag (by rw [sy₁]; exact hT) hreg) fun s₂ S₂ => ?_
  obtain ⟨ex₂, ey₂, ez₂, k₂, U₂⟩ := S₂
  rw [k₁.2.1] at ex₂ ey₂ U₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain hmoE : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have := hmo K.E.x (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.y (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.z (by tcomb_mem); dsimp only; omega_using [this]
  obtain hM₂ : ModOkW K.M size C.p s₂.mem base := hM.unch U₂ hmoE hn
  obtain hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    obtain hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    rw [U₂.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])) (by omega_using [hn, hzl]), hz]
  obtain hx₂ : s₂.gpr .rbx = BitVec.ofNat 64 i := by rw [k₂.gpr _ (by decide), hx₁]
  obtain hbits₂ : ∀ t < K.w * K.J, s₂.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 := by
    intro t ht
    have hbw := hL.bits_w
    rw [U₂.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · have := hbw (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]) (by omega_using [hn, hzw, hbits', ht])]
    exact hbits t ht
  refine WP.mono (negEntryJ_ok hL hC hV hpn hTM hi hs₂ hM₂ hz₂ hx₂ hbits₂ ex₂ ey₂ ez₂) fun s₅ P => ?_
  obtain hcl : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8], r ∈ clob K.M.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · exact r8_mem_clob _
  refine ⟨P.scr, ?_, ?_, P.lt, P.rep, P.z⟩
  · exact (((Keeps.regs k₁).mono hcl).trans (k₂.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      P.keep
  · refine ((U₂.trans P.unch).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw ⊢
    (repeat' (obtain rfl | hw := hw)) <;> simp only [true_or, or_true]

/-- `rbx = j + 1`, and `ZF` for `j + 1 = J`. -/
theorem incCmpRbx_ok (s : State) {j J : Nat} (hj : j + 1 ≤ J) (hJ : J < 2 ^ 31)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 J))]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 (j + 1) ∧ s'.zf = some (decide (j + 1 = J)) ∧ Keeps [.rbx] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hb, inc_eq,
    ite_true, RegUpd.zf_arithFlags, cmp_eq hj hJ]
  refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- The loop's invariant at window `j`, with `rbx = r`: `A` is a Jacobian
triple of `[Σ_{i<j} d_i 2^(wi)]G`, and the table of bits (all `w J` bytes)
and the tables are where the digits and the selection read them. -/
structure TCombJAt (K : TCombCfg) (C : Curve) (base : Addr) (size k : Nat) (T : Addr)
    (ws : List (BitVec 64)) (s₀ s : State) (j r : Nat) : Prop where
  scr : Scr s base size
  rbx : s.gpr .rbx = BitVec.ofNat 64 r
  keep : KeepRegs (powClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkW K.M size C.p s.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s.mem base x K.M.n < C.p
  rep : InvJ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
    (zmul (bpart K.w k j) (G C))
  bits : ∀ t < K.w * K.J, s.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0
  tbl : TblMem s T ws
  tsym : s.syms K.tsym = T

/-- `TCombJAt` with `rbx = j`. -/
abbrev TCombJInv (K : TCombCfg) (C : Curve) (base : Addr) (size k : Nat) (T : Addr)
    (ws : List (BitVec 64)) (s₀ s : State) (j : Nat) : Prop :=
  TCombJAt K C base size k T ws s₀ s j j

/-- `[Σ_{i≤j} d_i 2^(wi)]G` from the sum below `j` and the entry `j`. -/
theorem bpart_succ_pt {C : Curve} (hC : Law C) (hG : onCurve C (G C) = true) {w : Nat} (hw : 1 ≤ w)
    (k j : Nat) :
    zmul (bpart w k (j + 1)) (G C) = Spec.Weierstrass.add (zmul (bpart w k j) (G C)) (bentry C w k j) := by
  rw [bentry_eq hw, hC.add_zmul hG, bpart_succ]

/-- Window `j`'s addition and selections (`tailJ`), `1 ≤ j < J`, from `s₃`,
where `E` holds Booth's entry `j` (`TEntryPostJ` from `s`, where the
invariant holds): by `madd`, which computes what `maddJ` does, and keeps
what `X` says (as code that keeps the vector registers, the registers but
`powClob` and the memory past the working space keeps it, `hX`), then `fin`
from the invariant at `j + 1` with `rbx = j`. -/
theorem tailJ_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hV : TCombVals K C tbl)
    (hb1 : 1 ≤ K.bits) {kmax : Nat} (hB : BoothOk C K.w K.J kmax) (hk : k < kmax) {s₀ : State}
    (hF : TCombFixed K C base size s₀ k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {j : Nat} {s s₃ : State} (hj : 1 ≤ j) (hjn : j < K.J)
    (hI : TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s j)
    (E₃ : TEntryPostJ K C base size k j s s₃) (hsy : s₃.syms = s.syms)
    {madd : Prog isa} {fin : List Instr} {X : State → Prop} {Q : State → Prop}
    (hmadd : ∀ {V : List Nat} {E : Nat → Fin C.p},
      Inv K.M base size C.p (· ∈ combSlots K.toComb) V E s₃ → (∀ x ∈ rcbR K.S K.A K.E, x ∈ V) →
      WP isa madd.inline s₃ fun s' => ProgKeep K.M base (rcbW K.S K.D) s₃ s' ∧
        Inv K.M base size C.p (· ∈ combSlots K.toComb) ([K.D.x, K.D.y, K.D.z] ++ V)
          (runOps (maddJ K.S K.A K.E K.D) E) s' ∧
        (runOps (maddJ K.S K.A K.E K.D) E K.D.x, runOps (maddJ K.S K.A K.E K.D) E K.D.y,
          runOps (maddJ K.S K.A K.E K.D) E K.D.z) = maddJF (E K.A.x) (E K.A.y) (E K.A.z) (E K.E.x) (E K.E.y) ∧
        X s')
    (hX : ∀ t t', X t → t'.xmm = t.xmm → t'.ymmHi = t.ymmHi → KeepRegs (powClob K.M.n) t t' →
      (∀ x, size ≤ ofs base x → t'.mem x = t.mem x) → X t')
    (hfin : ∀ s', TCombJAt K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s' (j + 1) j →
      X s' → WP isa (.block fin) s' Q) :
    WP isa (K.tailJ madd fin).inline s₃ Q := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  unfold TCombCfg.tailJ
  simp only [Code.inline]
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  -- What `A` and the read-only slots hold at `s₃`.
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    hL.comb.wordsVal_entry hsz E₃.unch
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hSl : ∀ x ∈ rcbR K.S K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  obtain hlt₃ : ∀ x ∈ rcbR K.S K.A K.E, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.S K.A K.E) (tmv C K.M.n base s₃) s₃ :=
    ⟨E₃.scr, hM₃, hSl, hlt₃, fun _ _ => rfl⟩
  refine WP.seq ((WP.mono_syms (hmadd I₃ (fun _ h => h)) fun s₄ ⟨P₄, I₄, t₄, X₄⟩ sy₄ => ?_))
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 j := by
    rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), hI.rbx]
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := P₄.unch.mono fun w hw => by
    simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h
    · exact Or.inl ⟨y, by simp only [combWs, List.mem_append, TCombCfg.toComb]; exact Or.inr hy, rfl⟩
    · exact Or.inr (by rw [h]; rfl)
  -- `A` and `E` are not written by the addition.
  obtain hAE₄ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z],
      wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := hL.comb.wordsVal_add hsz P₄.unch
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hw := hL.w
  have hnn := hL.n
  -- `D = E` where `A` is `O`.
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (WP.vecKeep (by simp only [scalCode]; exact nzMask_scal _ _)
    (nzMask_ok hs₄ hnn.1 (hle K.A.z (by tcomb_mem)))) fun s₅ ⟨⟨c₅, k₅⟩, x₅, y₅⟩ sy₅ => ?_
  obtain hs₅ := hs₄.of_keeps k₅ (by decide)
  obtain hsel := fun (x : Nat) (hx : x ∈ [K.D.x, K.D.y, K.D.z, K.E.x, K.E.y, K.E.z]) =>
    hle x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem)
  refine WP.mono_syms (WP.vecKeep (by simp only [scalCode]; exact selPt_scal _ _ _ _)
    (selPtKeep_ok hs₅ (decide (wordsVal s₄.mem base K.A.z K.M.n ≠ 0)) (by rw [c₅])
    (n := K.M.n) (o := K.D) (a := K.E) hsel
    hL.comb.apart_D hL.comb.apart_DE)) fun s₆ ⟨⟨dx₆, dy₆, dz₆, k₆, O₆⟩, x₆, y₆⟩ sy₆ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  have m₅ : s₅.mem = s₄.mem := k₅.2.1
  rw [m₅] at dx₆ dy₆ dz₆ O₆
  obtain UD₆ : Unch base [(K.D.x, 8 * K.M.n), (K.D.y, 8 * K.M.n), (K.D.z, 8 * K.M.n)] s₄.mem s₆.mem :=
    fun x hx => O₆ x (hx (K.D.x, 8 * K.M.n) (by simp)) (hx (K.D.y, 8 * K.M.n) (by simp))
      (hx (K.D.z, 8 * K.M.n) (by simp))
  obtain U₆ : Unch base (combW K.toComb) s₄.mem s₆.mem := UD₆.mono (combSelW_D_sub (K := K.toComb))
  obtain hA₆ : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₆.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => ((hL.comb.wordsVal_selD hsz UD₆ x hx : wordsVal s₆.mem base x K.M.n = wordsVal s₄.mem base x K.M.n).trans
      (hAE₄ x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h]))).trans
      (hAx x hx)
  obtain hb₆ : s₆.gpr .rbx = BitVec.ofNat 64 j := by
    rw [k₆.gpr _ (by decide), k₅.1 _ (by decide), hb₄]
  obtain hbits₆ : ∀ t < K.w * K.J, s₆.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 := by
    intro t ht
    rw [(U₁₃.trans (U₄.trans U₆)).byte (fun w hw => by
      simp only [List.mem_append] at hw
      rcases hw with h | h | h <;> exact combW_bits hL ht w h)
      (by omega_using [hbl, hz', ht, hn])]
    exact hI.bits t ht
  obtain hwi : K.w * j + K.w ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left K.w (show j + 1 ≤ K.J by omega_using [hjn]); rwa [Nat.mul_succ] at this
  -- The digit again, and `A = D` unless it is zero.
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono_syms (WP.vecKeep (by simp only [scalCode]; exact bdigit_scal _ _)
    (bdigit_ok K hs₆ (k := k) (j := j) (N := K.w * K.J) hw.1 hw.2 hwi
    (by omega_using [hbl, hz', hn]) hb1 hb₆ hbits₆ (Or.inl ⟨rfl, hj⟩))) fun s₇ ⟨⟨_, r₇, k₇⟩, x₇, y₇⟩ sy₇ => ?_
  obtain hs₇ := hs₆.of_keeps k₇ (by decide)
  obtain hmag : bmag K.w k j ≤ 128 := by
    have := bmag_le hw.1 k j
    exact Nat.le_trans this (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide))
  rw [WP.block_append_iff]
  refine WP.mono_syms (WP.vecKeep (by simp only [scalCode]; exact eqMask_scal _)
    (eqMask_ok s₇ (v := 0) (a := bmag K.w k j) (by decide) (by omega_using [hmag]) r₇))
    fun s₈ ⟨⟨c₈, k₈, _⟩, x₈, y₈⟩ sy₈ => ?_
  obtain hs₈ := hs₇.of_keeps k₈ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (WP.vecKeep (by simp only [scalCode]; exact selPt_scal _ _ _ _)
    (selPtKeep_ok hs₈ (decide (bmag K.w k j = 0)) (by rw [c₈]) (n := K.M.n) (o := K.A) (a := K.D)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    hL.comb.apart_A hL.comb.apart_AD)) fun s₉ ⟨⟨ex₉, ey₉, ez₉, k₉, O₉⟩, x₉, y₉⟩ sy₉ => ?_
  obtain hs₉ := hs₈.of_keepRegs k₉ (by decide)
  obtain hb₉ : s₉.gpr .rbx = BitVec.ofNat 64 j := by
    rw [k₉.gpr _ (by decide), k₈.1 _ (by decide), k₇.1 _ (by decide), hb₆]
  obtain m₈ : s₈.mem = s₆.mem := by rw [k₈.2.1, k₇.2.1]
  rw [m₈] at ex₉ ey₉ ez₉ O₉
  obtain U₁₀ : Unch base (combW K.toComb) s₆.mem s₉.mem :=
    Unch.mono (W := [(K.A.x, 8 * K.M.n), (K.A.y, 8 * K.M.n), (K.A.z, 8 * K.M.n)])
      (fun x hx => O₉ x (hx (K.A.x, 8 * K.M.n) (by simp)) (hx (K.A.y, 8 * K.M.n) (by simp))
        (hx (K.A.z, 8 * K.M.n) (by simp))) (combSelW_A_sub (K := K.toComb))
  obtain U : Unch base (combW K.toComb) s.mem s₉.mem :=
    (U₁₃.trans (U₄.trans (U₆.trans U₁₀))).mono fun w hw => by
      simp only [List.mem_append] at hw; rcases hw with h | h | h | h <;> exact h
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR K.S K.A K.E :=
    fun _ hx => List.mem_append_left _ hx
  obtain hDlt : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₄.mem base x K.M.n < C.p := fun x hx => I₄.lt x (hDv x hx)
  obtain c₃ : KeepRegs (powClob K.M.n) s s₃ := E₃.keep.mono clob_powClob
  obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
  obtain hcl : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8], r ∈ powClob K.M.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact clob_powClob _ (by simp [clob])
    · exact clob_powClob _ (by simp [clob])
    · exact clob_powClob _ (by simp [clob])
    · exact clob_powClob _ (r8_mem_clob _)
  obtain c₅ : KeepRegs (powClob K.M.n) s₄ s₅ := (Keeps.regs k₅).mono fun r hr => hcl r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h])
  obtain c₆ : KeepRegs (powClob K.M.n) s₅ s₆ := k₆.mono fun r hr => hcl r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h])
  obtain c₇ : KeepRegs (powClob K.M.n) s₆ s₇ := (Keeps.regs k₇).mono hcl
  obtain c₈ : KeepRegs (powClob K.M.n) s₇ s₈ := (Keeps.regs k₈).mono fun r hr => hcl r (by
    simp only [List.mem_singleton] at hr; subst hr; simp)
  obtain c₉ : KeepRegs (powClob K.M.n) s₈ s₉ := k₉.mono fun r hr => hcl r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h])
  obtain hX₉ : X s₉ := hX s₄ s₉ X₄ (by rw [x₉, x₈, x₇, x₆, x₅]) (by rw [y₉, y₈, y₇, y₆, y₅])
    (c₅.trans (c₆.trans (c₇.trans (c₈.trans c₉)))) fun x hx => by
      obtain hU : Unch base (combW K.toComb) s₄.mem s₉.mem := U₆.trans U₁₀ |>.mono fun w hw => by
        simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h
      exact hU x fun w hw => Or.inr (by
        have := tcombW_size hL hI.mod w (List.mem_append_left _ hw); omega_using [this, hx])
  refine hfin s₉ ⟨hs₉, hb₉, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [sy₉, sy₈, sy₇, sy₆, sy₅, sy₄, hsy]; exact hI.tsym⟩ hX₉
  · exact hI.keep.trans (c₃.trans (c₄.trans (c₅.trans (c₆.trans (c₇.trans (c₈.trans c₉))))))
  · exact (hI.unch.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hI.mod.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · have hA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₆.mem base x K.M.n < C.p := fun x hx => by
      rw [hA₆ x hx]; exact hI.lt x hx
    obtain hE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₄.mem base x K.M.n < C.p := fun x hx => by
      rw [hAE₄ x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h])]
      exact E₃.lt x hx
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₉]; split
      · exact hA _ (by simp)
      · rw [dx₆]; split
        · exact hDlt _ (by simp)
        · exact hE _ (by simp)
    · rw [ey₉]; split
      · exact hA _ (by simp)
      · rw [dy₆]; split
        · exact hDlt _ (by simp)
        · exact hE _ (by simp)
    · rw [ez₉]; split
      · exact hA _ (by simp)
      · rw [dz₆]; split
        · exact hDlt _ (by simp)
        · exact hE _ (by simp)
  · -- The point.
    obtain e : ∀ {x y : Nat} {t : State}, wordsVal s₉.mem base x K.M.n = wordsVal t.mem base y K.M.n →
        tmv C K.M.n base s₉ x = tmv C K.M.n base t y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    obtain eA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
      fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
    obtain eE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ x :=
      fun x hx => by
        show toM _ _ _ = toM _ _ _
        rw [hAE₄ x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h])]
    rw [bpart_succ_pt hC hG hw.1]
    have hErep := E₃.rep
    have hEz := E₃.z
    by_cases h0 : bmag K.w k j = 0
    · simp only [decide_eq_true h0, ↓reduceIte] at ex₉ ey₉ ez₉
      rw [e (t := s) (by rw [ex₉, hA₆ _ (by simp)]), e (t := s) (by rw [ey₉, hA₆ _ (by simp)]),
        e (t := s) (by rw [ez₉, hA₆ _ (by simp)])]
      obtain hQ : bentry C K.w k j = .infinity := by
        unfold bentry
        rw [h0, show combPtW C K.w j 0 = .infinity by simp [combPtW, Spec.Weierstrass.mul]]
        split <;> rfl
      rw [hQ, add_infinity]
      exact hI.rep
    · have h1 : 1 ≤ bmag K.w k j := by omega_using [h0]
      simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte] at ex₉ ey₉ ez₉
      simp only [h1, ↓reduceIte] at hEz
      rw [hEz] at hErep
      obtain hQa := Rep.eq_affine hC hErep
      obtain hZiff : wordsVal s₄.mem base K.A.z K.M.n = 0 ↔ tmv C K.M.n base s K.A.z = 0 := by
        rw [hAE₄ _ (by simp), hAx _ (by simp)]
        exact (toM_eq_zero_iff hV.unit (hI.lt _ (by simp))).symm
      by_cases hz0 : wordsVal s₄.mem base K.A.z K.M.n = 0
      · simp only [hz0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          at dx₆ dy₆ dz₆
        rw [e (t := s₄) (by rw [ex₉, dx₆]), e (t := s₄) (by rw [ey₉, dy₆]),
          e (t := s₄) (by rw [ez₉, dz₆]), eE _ (by simp), eE _ (by simp), eE _ (by simp)]
        obtain hP : zmul (bpart K.w k j) (G C) = .infinity := by
          have h := hI.rep
          rw [hZiff.mp hz0] at h
          exact InvJ.eq_infinity h
        rw [hP, infinity_add']
        rw [← hEz] at hErep
        exact InvJ.of_rep01 hErep (Or.inl hEz)
      · simp only [hz0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at dx₆ dy₆ dz₆
        rw [e (t := s₄) (by rw [ex₉, dx₆]), e (t := s₄) (by rw [ey₉, dy₆]),
          e (t := s₄) (by rw [ez₉, dz₆])]
        obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z) =
            maddJF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
              (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) := by
          rw [← t₄]
          show (toM _ _ _, toM _ _ _, toM _ _ _) = _
          rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp))]
        obtain hrepA : InvJ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
            (tmv C K.M.n base s₃ K.A.z) (zmul (bpart K.w k j) (G C)) := by
          rw [eA _ (by simp), eA _ (by simp), eA _ (by simp)]; exact hI.rep
        obtain hZ : tmv C K.M.n base s₃ K.A.z ≠ 0 := by
          rw [eA _ (by simp)]; exact fun h => hz0 (hZiff.mpr h)
        obtain hon : onCurve C (bentry C K.w k j) = true := by
          rw [bentry_eq hw.1]; exact hC.onCurve_zmul hG _
        obtain hne : zmul (bpart K.w k j) (G C) ≠ bentry C K.w k j := by
          rw [bentry_eq hw.1]
          exact booth_ne hC hG hB.n hB.n0 hB.cop hB.safe hw.1 hB.J2 hB.kmax hk hj hjn h0
        rw [hQa] at hon hne ⊢
        obtain h := InvJ.madd hC hM3 (hC.onCurve_zmul hG _) hon hrepA hZ hne
        rw [← hD] at h
        exact h
  · intro t ht
    rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hI.bits t ht
  · exact TblMem.of_unch hI.tbl (by rw [k₉.rd, k₉.wr, k₈.2.2.1, k₈.2.2.2, k₇.2.2.1,
      k₇.2.2.2, k₆.rd, k₆.wr, k₅.2.2.1, k₅.2.2.2, P₄.rd, P₄.wr, E₃.keep.rd, E₃.keep.wr]) U
      (fun w hw => tcombW_size hL hI.mod w (List.mem_append_left _ hw)) hF.out

/-- The mixed addition in the arithmetic of what the comb runs once (`cold`). -/
theorem coldMaddJ_ok {K : TCombCfg} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay K.M size Sl) (hm : UnitMod m (2 ^ (64 * K.M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv K.M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB K.cold (maddJ S p q o)).inline s fun s' => ProgKeep K.M base (rcbW S o) s s' ∧
      Inv K.M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (maddJ S p q o) E) s' ∧
      (runOps (maddJ S p q o) E o.x, runOps (maddJ S p q o) E o.y, runOps (maddJ S p q o) E o.z) =
        maddJF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) := by
  unfold TCombCfg.cold
  split
  · exact WP.mono (maddJ_ok (hL.inl false) hm hA hSl (hI.inl false) hV) fun s' ⟨P, I, t⟩ => ⟨P.of_inl, I.of_inl, t⟩
  · rename_i f _
    exact WP.mono (maddJ_ok (M := coldMod f K.M) ⟨hL.le, hL.apart, hL.mo, hL.tmp⟩ hm hA hSl (hI.coldMod f) hV)
      fun s' ⟨P, I, t⟩ => ⟨⟨P.gpr, P.rd, P.wr, P.mem⟩, I.of_coldMod hI.mod, t⟩

/-- Window `j`'s addition (`madd`, what `maddJ` does) and selections, from `s₃`, where
`E` holds Booth's entry `j` (`TEntryPostJ` from `s`), then `rbx = j + 1`
and `ZF` for `j + 1 = J`. -/
theorem stepJTail_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hV : TCombVals K C tbl)
    (hb1 : 1 ≤ K.bits) {kmax : Nat} (hB : BoothOk C K.w K.J kmax) (hk : k < kmax) {s₀ : State}
    (hF : TCombFixed K C base size s₀ k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {j : Nat} {s s₃ : State} (hj : 1 ≤ j) (hjn : j < K.J)
    (hI : TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s j)
    (E₃ : TEntryPostJ K C base size k j s s₃) (hsy : s₃.syms = s.syms) {madd : Prog isa}
    (hmadd : ∀ [NeZero C.p] {V : List Nat} {E : Nat → Fin C.p},
      (∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.A K.E, x ∈ combSlots K.toComb) →
      Inv K.M base size C.p (· ∈ combSlots K.toComb) V E s₃ → (∀ x ∈ rcbR K.S K.A K.E, x ∈ V) →
      WP isa madd.inline s₃ fun s' => ProgKeep K.M base (rcbW K.S K.D) s₃ s' ∧
        Inv K.M base size C.p (· ∈ combSlots K.toComb) ([K.D.x, K.D.y, K.D.z] ++ V)
          (runOps (maddJ K.S K.A K.E K.D) E) s' ∧
        (runOps (maddJ K.S K.A K.E K.D) E K.D.x, runOps (maddJ K.S K.A K.E K.D) E K.D.y,
          runOps (maddJ K.S K.A K.E K.D) E K.D.z) = maddJF (E K.A.x) (E K.A.y) (E K.A.z) (E K.E.x) (E K.E.y)) :
    WP isa (K.tailJ madd (TCombCfg.incCmp K.J)).inline s₃ fun s' =>
      TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s' (j + 1) ∧
        s'.zf = some (decide (j + 1 = K.J)) := by
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  obtain hSl : ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [combSlots, List.mem_append, TCombCfg.toComb]; exact Or.inr hx
    · simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  refine tailJ_ok hL hC hM3 hG hV hb1 hB hk hF hj hjn hI E₃ hsy (X := fun _ => True)
    (fun hI₃ hV₃ => WP.mono (hmadd hSl hI₃ hV₃) fun s' ⟨P, I, t⟩ => ⟨P, I, t, trivial⟩)
    (fun _ _ _ _ _ _ _ => trivial) fun s₉ I₉ _ => ?_
  refine WP.mono_syms (incCmpRbx_ok s₉ (j := j) (J := K.J) (by omega_using [hjn]) (by omega_using [hJ]) I₉.rbx)
    fun s₁₀ ⟨b₁₀, z₁₀, k₁₀⟩ sy₁₀ => ⟨⟨I₉.scr.of_keeps k₁₀ (by decide), b₁₀,
      I₉.keep.trans ((Keeps.regs k₁₀).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..),
      by rw [k₁₀.2.1]; exact I₉.unch, by rw [k₁₀.2.1]; exact I₉.mod, by rw [k₁₀.2.1]; exact I₉.lt,
      by unfold tmv; rw [k₁₀.2.1]; exact I₉.rep, by rw [k₁₀.2.1]; exact I₉.bits,
      TblMem.of_unch I₉.tbl (by rw [k₁₀.2.2.1, k₁₀.2.2.2]) (fun x _ => by rw [k₁₀.2.1])
        (fun w hw => tcombW_size hL I₉.mod w (List.mem_append_left _ hw)) hF.out,
      by rw [sy₁₀]; exact I₉.tsym⟩, z₁₀⟩

/-- The selection as a call of `selFn` runs, inlined, as written out. -/
theorem withSel_wp {K : TCombCfg} {pre : List Instr} {s : State} {Q : State → Prop}
    (h : WP isa (.block (pre ++ K.select)) s Q) : WP isa (K.withSel pre).inline s Q := by
  unfold TCombCfg.withSel
  cases K.selFn with
  | none => exact h
  | some f =>
    simp only [Code.inline]
    exact WP.seq_iff.mpr (WP.block_append_iff.mp h)

/-- An iteration, `1 ≤ j < J`. -/
theorem stepJ_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hV : TCombVals K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n))
    (hb1 : 1 ≤ K.bits) {kmax : Nat} (hB : BoothOk C K.w K.J kmax) (hk : k < kmax) {s₀ : State}
    (hF : TCombFixed K C base size s₀ k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {j : Nat} {s : State} (hj : 1 ≤ j) (hjn : j < K.J)
    (hI : TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s j) :
    WP isa K.stepJ.inline s fun s' =>
      TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ s' (j + 1) ∧
        s'.zf = some (decide (j + 1 = K.J)) := by
  have hn := hI.scr.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  unfold TCombCfg.stepJ
  simp only [Code.inline]
  refine WP.seq (withSel_wp ?_)
  obtain hz : wordsVal s.mem base K.zero K.M.n = 0 := by
    rw [hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  exact WP.mono_syms (tentryJ_ok hL hC hV hpn hI.scr hI.mod hjn hI.rbx hb1 (c := true) (Or.inl ⟨rfl, hj⟩)
    hI.bits hz hI.tsym hI.tbl) fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ =>
      stepJTail_ok hL hC hM3 hG hV hb1 hB hk hF hj hjn hI E₃ (by rw [sy₃, sy₂])
        fun hSl hI₃ hV₃ => maddJ_ok hL.comb.lay hV.unit hL.comb.add hSl hI₃ hV₃)

/-- Window `0`: the table of bits cleared past the scalar, and `A` its entry. -/
theorem firstJ_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hG : onCurve C (G C) = true) (hV : TCombVals K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n))
    (hb1 : 1 ≤ K.bits) {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WP isa K.first.inline s fun s' =>
      TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s s' 1 := by
  have hn := hs.nowrap
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  have hw := hL.w
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hle x hx; omega_using [this, hn]
  obtain hsl : ∀ x ∈ combSlots K.toComb, K.bits + K.kbytes + 8 * K.zw ≤ x ∨ x + 8 * K.M.n ≤ K.bits + K.kbytes :=
    fun x hx => hL.bits_sl x (List.mem_cons_of_mem _ hx)
  have hbz := hL.bits
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hk : k < 2 ^ (K.w * K.J) :=
    Nat.lt_of_lt_of_le hF.k_lt (Nat.pow_le_pow_right (by decide) hL.kbytes)
  obtain hmo := tcombW_mo hL hM
  refine WP.of_syms ?_
  unfold TCombCfg.first
  simp only [Code.inline]
  refine WP.seq (withSel_wp ?_)
  obtain e : K.clearBits ++ [.alu32 .xor .rbx (.reg .rbx)] ++ K.bdigit false ++ K.select = [.alu32 .xor .rax (.reg .rax)] ++
      ((List.range K.zw).map (fun i => .store (sc (K.bits + K.kbytes + 8 * i)) .rax) ++
        ([.alu32 .xor .rbx (.reg .rbx)] ++ (K.bdigit false ++ K.select))) := by
    unfold TCombCfg.clearBits
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e, WP.block_append_iff]
  refine WP.mono_syms (zeroRax_ok s) fun s₁ ⟨z₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (zstores_ok hs₁ z₁ K.zw hL.bits) fun s₂ ⟨k₂, O₂, z₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by simp)
  rw [WP.block_append_iff]
  refine WP.mono_syms (xorzero_ok s₂ .rbx) fun s₃ ⟨b₃, k₃⟩ sy₃ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  have m₃ : s₃.mem = s₂.mem := k₃.2.1
  obtain U₃ : Unch base [(K.bits + K.kbytes, 8 * K.zw)] s.mem s₃.mem := by
    rw [m₃, ← k₁.2.1]; exact O₂.unch
  obtain U₃' : Unch base (tcombW K) s.mem s₃.mem := U₃.mono fun w hw => List.mem_append_right _ hw
  obtain hro : ∀ x ∈ combSlots K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [m₃, O₂.wordsVal (by have := hsl x hx; omega_using [this]) (b64 x hx), k₁.2.1]
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base := hM.unch U₃' hmo hn
  obtain hz₃ : wordsVal s₃.mem base K.zero K.M.n = 0 := by rw [hro _ (by tcomb_mem)]; exact hF.zero
  obtain hbits₃ : ∀ t < K.w * K.J, s₃.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 := by
    intro t ht
    by_cases htk : t < K.kbytes
    · rw [U₃.byte (fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega_using [htk])
        (by omega_using [hbz, hzw, ht, hn])]
      exact hF.bits t htk
    · have := z₂ (t - K.kbytes) (by omega_using [hzw, ht, htk])
      rw [show K.bits + K.kbytes + (t - K.kbytes) = K.bits + t by omega_using [htk]] at this
      rw [m₃, this, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hF.k_lt
        (Nat.pow_le_pow_right (by decide) (by omega_using [htk])))]
      rfl
  obtain hT₃ : s₃.syms K.tsym = T := by rw [sy₃, sy₂, sy₁]; exact hF.tsym
  obtain hTM₃ : TblMem s₃ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    TblMem.of_unch hF.tbl (by rw [k₃.2.2.1, k₃.2.2.2, k₂.rd, k₂.wr, k₁.2.2.1, k₁.2.2.2]) U₃'
      (tcombW_size hL hM) hF.out
  refine WP.mono (tentryJ_ok hL hC hV hpn hs₃ hM₃ (i := 0) (by omega_using [hJ]) b₃ hb1 (c := false)
    (Or.inr ⟨rfl, rfl⟩) hbits₃ hz₃ hT₃ hTM₃) fun s₄ h₄ => WP.seq (WP.mono h₄ fun s₅ E₅ => ?_)
  rw [WP.block_append_iff]
  obtain hAE : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z], x ∈ combWs K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  refine WP.mono (copyPt_ok E₅.scr (o := K.A) (a := K.E) (n := K.M.n)
    (fun x hx => hle x (combWs_slots _ x (hAE x hx)))
    (fun x hx y hy hxy => hL.comb.apart₂ (hAE x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      (hAE y hy) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₆ ⟨ex₆, ey₆, ez₆, k₆, U₆⟩ => ?_
  refine WP.mono (mov32Rbx_ok s₆ (j := 1) (by decide)) fun s₇ ⟨b₇, k₇⟩ sy₇ => ?_
  have m₇ : s₇.mem = s₆.mem := k₇.2.1
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, TCombCfg.toComb]
    rcases hw with h | h | h | h | h <;> subst h <;> simp
  obtain hAW : ∀ w ∈ [(K.A.x, 8 * K.M.n), (K.A.y, 8 * K.M.n), (K.A.z, 8 * K.M.n)], w ∈ combW K.toComb := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, TCombCfg.toComb]
    rcases hw with h | h | h <;> subst h <;> simp
  obtain U : Unch base (combW K.toComb) s₃.mem s₇.mem := by
    rw [m₇]; exact (E₅.unch.trans U₆).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact hEW w h
      · exact hAW w h
  obtain UT : Unch base (tcombW K) s.mem s₇.mem := (U₃'.trans U).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · exact List.mem_append_left _ h
  refine ⟨E₅.scr.of_keepRegs k₆ (by decide) |>.of_keeps k₇ (by decide), b₇, ?_, UT, hM.unch UT hmo hn,
    ?_, ?_, fun t ht => ?_, ?_, by rw [sy₇]; exact hF.tsym⟩
  · have c : ∀ r ∈ [Reg.rax], r ∈ powClob K.M.n := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [powClob, clob]
    obtain cb : ∀ r ∈ [Reg.rbx], r ∈ powClob K.M.n := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
    exact (((((Keeps.regs k₁).mono c).trans (k₂.mono fun r hr => absurd hr List.not_mem_nil)).trans
      ((Keeps.regs k₃).mono cb)).trans (E₅.keep.mono clob_powClob)).trans
      ((k₆.mono c).trans ((Keeps.regs k₇).mono cb))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [m₇, ex₆]; exact E₅.lt _ (by simp)
    · rw [m₇, ey₆]; exact E₅.lt _ (by simp)
    · rw [m₇, ez₆]; exact E₅.lt _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₇.mem base x K.M.n = wordsVal s₅.mem base y K.M.n →
        tmv C K.M.n base s₇ x = tmv C K.M.n base s₅ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e (by rw [m₇, ex₆]), e (by rw [m₇, ey₆]), e (by rw [m₇, ez₆])]
    rw [show (1 : Nat) = 0 + 1 from rfl, bpart_succ_pt hC hG hw.1, bpart_zero,
      show zmul (0 : Int) (G C) = .infinity by simp [zmul, Spec.Weierstrass.mul], infinity_add']
    refine InvJ.of_rep01 E₅.rep ?_
    rw [E₅.z]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [U.byte (combW_bits hL ht) (by omega_using [hbz, hzw, ht, hn])]
    exact hbits₃ t ht
  · exact TblMem.of_unch hF.tbl (by rw [k₇.2.2.1, k₇.2.2.2, k₆.rd, k₆.wr, E₅.keep.rd, E₅.keep.wr,
      k₃.2.2.1, k₃.2.2.2, k₂.rd, k₂.wr, k₁.2.2.1, k₁.2.2.2]) UT (tcombW_size hL hM) hF.out

/-- After the `J` windows: `A = (XZ : Y : Z³)` (`outFix`, `outOps`), `[k]G`
in projective coordinates. -/
theorem outJ_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : TCombVals K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n))
    {kmax : Nat} (hB : BoothOk C K.w K.J kmax) (hk : k < kmax) {s s₂ : State}
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (I₂ : TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s s₂ K.J) :
    WP isa (Code.seq (.block K.outFix) (fprogB K.cold K.outOps).inline) s₂ fun s' => KeepRegs (powClob K.M.n) s s' ∧ Unch base (tcombW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (mul k (G C)) := by
  have hn := hs.nowrap
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  have hJ2 := hB.J2
  have hw := hL.w
  have hnn := hL.n
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  -- `Y = 1` where `Z = 0`.
  obtain hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    rw [I₂.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain ayz : K.A.y + 8 * K.M.n ≤ K.zero ∨ K.zero + 8 * K.M.n ≤ K.A.y := by
    have := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.A.y, 8 * K.M.n)
      (by simp [combW, combWs, TCombCfg.toComb])
    dsimp only [TCombCfg.toComb] at this; omega_using [this]
  refine WP.seq (WP.mono (outFix_ok K I₂.scr hnn.1 (Nat.lt_trans hV.one_lt hpn) (hle _ (by tcomb_mem))
    (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem)) ayz hz₂) fun s₃ ⟨ey₃, k₃, O₃⟩ => ?_)
  obtain hs₃ := I₂.scr.of_keepRegs k₃ (by decide)
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hle x hx; omega_using [this, hn]
  obtain ex₃ : wordsVal s₃.mem base K.A.x K.M.n = wordsVal s₂.mem base K.A.x K.M.n :=
    O₃.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (b64 _ (by tcomb_mem))
  obtain ez₃ : wordsVal s₃.mem base K.A.z K.M.n = wordsVal s₂.mem base K.A.z K.M.n :=
    O₃.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (b64 _ (by tcomb_mem))
  have UA : Unch base [(K.A.y, 8 * K.M.n)] s₂.mem s₃.mem := O₃.unch
  obtain hmoW := tcombW_mo hL hM
  obtain hAyW : (K.A.y, 8 * K.M.n) ∈ tcombW K := List.mem_append_left _ (by
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      TCombCfg.toComb]; simp)
  obtain U₃ : Unch base (tcombW K) s.mem s₃.mem := (I₂.unch.trans UA).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hAyW
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base := hM.unch U₃ hmoW hn
  obtain hlt₃ : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₃]; exact I₂.lt _ (by simp)
    · rw [ey₃]; split
      · exact hV.one_lt
      · exact I₂.lt _ (by simp)
    · rw [ez₃]; exact I₂.lt _ (by simp)
  obtain hSlA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], x ∈ combSlots K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> tcomb_mem
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z] (tmv C K.M.n base s₃) s₃ :=
    ⟨hs₃, hM₃, hSlA, hlt₃, fun _ _ => rfl⟩
  obtain hS : ∀ op ∈ K.outOps, ∀ x ∈ op.out :: op.ins, x ∈ combSlots K.toComb := by
    intro op hop x hx
    simp only [TCombCfg.outOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;>
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl <;> tcomb_mem
  obtain hR : readsOk K.outOps [K.A.x, K.A.y, K.A.z] = true := by
    simp [readsOk, TCombCfg.outOps, FOp.ins, FOp.out]
  have hout : WP isa (fprogB K.cold K.outOps).inline s₃ fun s' => ProgKeep K.M base (K.outOps.map FOp.out) s₃ s' ∧
      Inv K.M base size C.p (· ∈ combSlots K.toComb) (validAfter K.outOps [K.A.x, K.A.y, K.A.z])
        (runOps K.outOps (tmv C K.M.n base s₃)) s' := by
    unfold TCombCfg.cold
    split
    · exact WP.mono (fprogB_ok (hL.comb.lay.inl false) hV.unit K.outOps (I₃.inl false) hS hR) fun _ h =>
        ⟨h.1.of_inl, h.2.of_inl⟩
    · rename_i f _
      exact WP.mono (fprogB_ok (M := coldMod f K.M) ⟨hL.comb.lay.le, hL.comb.lay.apart, hL.comb.lay.mo, hL.comb.lay.tmp⟩
        hV.unit K.outOps (I₃.coldMod f) hS hR) fun _ ⟨P, I⟩ => ⟨⟨P.gpr, P.rd, P.wr, P.mem⟩, I.of_coldMod hM₃⟩
  refine (WP.mono hout fun s₄ ⟨P₄, I₄⟩ => ?_)
  obtain hval : ∀ x ∈ [K.A.x, K.A.y, K.A.z], toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base x K.M.n) =
      runOps K.outOps (tmv C K.M.n base s₃) x ∧ wordsVal s₄.mem base x K.M.n < C.p := fun x hx => by
    obtain hm : x ∈ validAfter K.outOps [K.A.x, K.A.y, K.A.z] := (mem_validAfter _ _).mpr (Or.inl hx)
    exact ⟨I₄.val x hm, I₄.lt x hm⟩
  obtain U₄ : Unch base (tcombW K) s₃.mem s₄.mem := P₄.unch.mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      simp only [TCombCfg.outOps, FOp.out, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      refine List.mem_append_left _ ?_
      simp only [combW, combWs, rcbW, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false, TCombCfg.toComb]
      rcases hy with rfl | rfl | rfl <;> simp
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_left _ (by simp [combW, TCombCfg.toComb])
  refine ⟨?_, U₃.trans U₄ |>.mono fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h,
    hM.unch (U₃.trans U₄ |>.mono fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h)
      hmoW hn, fun x hx => (hval x hx).2, ?_⟩
  · exact (I₂.keep.trans (k₃.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob])).trans
      ((⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob)
  · -- The values.
    obtain e : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₄ x = runOps K.outOps (tmv C K.M.n base s₃) x :=
      fun x hx => (hval x hx).1
    rw [e _ (by simp), e _ (by simp), e _ (by simp)]
    obtain hxt : K.A.x ≠ K.S.t0 := by nd_ne hnd
    obtain hzt : K.A.z ≠ K.S.t0 := by nd_ne hnd
    obtain hxz : K.A.x ≠ K.A.z := by nd_ne hnd
    obtain hxy : K.A.x ≠ K.A.y := by nd_ne hnd
    obtain hyt : K.A.y ≠ K.S.t0 := by nd_ne hnd
    obtain hyz : K.A.y ≠ K.A.z := by nd_ne hnd
    simp only [TCombCfg.outOps, runOps, List.foldl_cons, List.foldl_nil, FOp.run, Fun.update_apply,
      hxt, hzt, hxz, hyt, hyz, hxz.symm, hxt.symm, hxy.symm, ite_true, ite_false]
    obtain hy : tmv C K.M.n base s₃ K.A.y = if tmv C K.M.n base s₂ K.A.z = 0 then 1
        else tmv C K.M.n base s₂ K.A.y := by
      show toM _ _ _ = _
      rw [ey₃]
      by_cases h : wordsVal s₂.mem base K.A.z K.M.n = 0
      · have h' : tmv C K.M.n base s₂ K.A.z = 0 := by show toM _ _ _ = 0; rw [h]; exact toM_zero _ _
        simp only [h, h', ↓reduceIte]; exact hV.one
      · have h' : tmv C K.M.n base s₂ K.A.z ≠ 0 := fun h0 =>
          h ((toM_eq_zero_iff hV.unit (I₂.lt _ (by simp))).mp h0)
        simp only [h, h', ↓reduceIte]
    obtain ex : tmv C K.M.n base s₃ K.A.x = tmv C K.M.n base s₂ K.A.x := by
      show toM _ _ _ = toM _ _ _; rw [ex₃]
    obtain ez : tmv C K.M.n base s₃ K.A.z = tmv C K.M.n base s₂ K.A.z := by
      show toM _ _ _ = toM _ _ _; rw [ez₃]
    rw [hy, ex, ez]
    obtain h := InvJ.out hC I₂.rep
    rwa [bpart_top (by omega_using [hJ2]) (Nat.lt_of_lt_of_le hk hB.kmax), zmul_natCast] at h


/-- `combJ0`: `[k]G` into `A`, in projective coordinates, for `k < kmax` (`BoothOk`)
whose bits are the table at `K.bits`; only `powClob` and `tcombW` change. -/
theorem combJ0_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hV : TCombVals K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n))
    (hb1 : 1 ≤ K.bits) {kmax : Nat} (hB : BoothOk C K.w K.J kmax) (hk : k < kmax) {s : State}
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WP isa K.combJ0.inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧ Unch base (tcombW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (mul k (G C)) := by
  have hn := hs.nowrap
  have hJ := hL.comb.J
  rw [TCombCfg.toComb_J] at hJ
  have hJ2 := hB.J2
  have hw := hL.w
  have hnn := hL.n
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  unfold TCombCfg.combJ0
  refine WP.seq (WP.mono (firstJ_ok hL hC hG hV hpn hb1 hs hM hF) fun s₁ I₁ => ?_)
  refine WP.seq (WP.mono (countLoop_ok (Q := fun s' =>
      TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s s' K.J)
    (Inv := fun r s' => TCombJInv K C base size k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s s'
      (K.J - r)) (n := K.J - 1)
    (fun r s' h1 h2 hi => WP.mono (stepJ_ok hL hC hM3 hG hV hpn hb1 hB hk hF (j := K.J - r) (by omega_using [h1, h2])
      (by omega_using [h1, h2]) hi) fun s'' ⟨h, z⟩ => ⟨by rw [show K.J - (r - 1) = K.J - r + 1 by omega_using [h1, h2]]; exact h, by
        rw [z]; congr 1; exact decide_eq_decide.mpr (by omega_using [h1, h2])⟩)
    (fun s' hi => by rw [Nat.sub_zero] at hi; exact hi) (by omega_using [hJ2])
    (by rw [show K.J - (K.J - 1) = 1 by omega_using [hJ2]]; exact I₁)) fun s₂ I₂ => ?_)
  exact outJ_ok hL hC hV hpn hB hk hs hM hF I₂


end VG.Proof.Weierstrass.X86_64
