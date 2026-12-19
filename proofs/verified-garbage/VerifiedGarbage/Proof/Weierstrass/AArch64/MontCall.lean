module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontFnG
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontFn384
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Mont.AArch64.Chain
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Mont.AArch64.Blocks

/-!
# Calls of the Montgomery products, on AArch64

`mulCall f n m o a b` (`Impl/Weierstrass/AArch64.lean`) calls the function
`f`, whose code is `Mont.mulFn n m`, on the working space at `x0` and the
offsets `o`, `a` and `b`, keeping `x30` in `v29` (`mulCall_ok`): for a
modulus whose products are calls (`callOf`), with the temporary area in the
function's own working space (`moAt`), it does what the inline product
does (`Proof/Mont/AArch64/Ops.lean`'s `mul_ok`): it changes only the
registers `clob`, the number at `o` and the temporary area (`OpKeep`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Mont

open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Impl.Weierstrass.AArch64.Mont
open VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps)

/-- Every register. -/
def allRegs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13,
  .x14, .x15, .x16, .x17, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x30]

theorem mem_allRegs (r : Reg) : r ∈ allRegs := by cases r <;> decide

/-- The registers a product keeps are `x0`, `x30` and the callee-saved ones. -/
theorem not_clob {n : Nat} (hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 9) {r : Reg} (h : r ∉ clob n) :
    r = .x0 ∨ r = .x30 ∨ r ∈ preserved := by
  have : ∀ n, (n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 9) → ∀ r ∈ allRegs, r ∉ clob n → r = .x0 ∨ r = .x30 ∨ r ∈ preserved := by
    intro n hn; rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  exact this n hn r (mem_allRegs r) h

theorem v29_not_slot : ∀ i < 10, VReg.v29 ≠ (slot i).1 := by decide

/-- The arguments: `x30` into lane 0 of `v29`, the offsets into `x1`–`x3`. -/
theorem args_ok (s : State) {o a b : Nat} (ho : o < 2 ^ 16) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    WP isa (.block [.vop (.ins .d2 .v29 0 .x30), .movz .x .x1 (BitVec.ofNat 16 o) 0,
      .movz .x .x2 (BitVec.ofNat 16 a) 0, .movz .x .x3 (BitVec.ofNat 16 b) 0]) s fun s₁ =>
      (s₁.gpr .x1).toNat = o ∧ (s₁.gpr .x2).toNat = a ∧ (s₁.gpr .x3).toNat = b ∧
      Keeps [.x1, .x2, .x3] s s₁ ∧ (s₁.v .v29).extractLsb' 0 64 = s.gpr .x30 := by
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_ins (show 0 < 2 by decide), runStep_some]
  simp only [runBlock_cons, exec, show 16 * 0 < Size.x.bits by decide, ite_true, runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  have v : ∀ v : BitVec 16, ∀ x, x < 2 ^ 16 → v = BitVec.ofNat 16 x →
      ((BitVec.setWidth Size.x.bits v <<< (16 * 0) : BitVec 64)).toNat = x := by
    intro v x hx e; subst e
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Size.bits]; omega_arith
  refine ⟨?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, ?_⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, BitVec.setWidth_eq]
    exact v _ _ ho rfl
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, BitVec.setWidth_eq]
    exact v _ _ ha rfl
  · simp only [RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]
    exact v _ _ hb rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false, RegUpd.gpr_setV]
  · simp only [RegUpd.v_write, RegUpd.v_setV_self]
    have := extract_setLane (s.v .v29) (s.gpr .x30) (i := 0) (j := 0) (by decide) (by decide)
    simpa using this

/-- `x30` back from lane 0 of `v29`. -/
theorem lr_ok (s : State) :
    WP isa (.block [.umov .x .x30 .v29 0]) s fun s' =>
      s'.gpr .x30 = (s.v .v29).extractLsb' 0 64 ∧ Keeps [.x30] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_umov (show 0 < 2 by decide), runStep_some, runBlock_nil,
    Option.some.injEq, exists_eq_left', Nat.mul_zero]
  refine ⟨by simp [RegUpd.gpr_write], fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- The callee's contract at a call: from the arguments, the postcondition of
`mulFn_ok` (for `F` the product and `pre` that `[b]` is below `m`) or
`sqrFn384_ok` (the square, `[a]` below `p`). -/
def callK (n m W : Nat) (base : Addr) (o a b : Nat) (mem : Mem) (pre : Nat → Nat → Prop)
    (F : Nat → Nat → Nat) : Contract isa where
  pre t := Pre n W t ∧ t.gpr .x0 = base ∧ arg t .x1 = o ∧ arg t .x2 = a ∧ arg t .x3 = b ∧
    t.mem = mem ∧ pre (wordsVal mem base a n) (wordsVal mem base b n)
  post t t' := abiPreserved t t' ∧ Kept n base o t.mem t'.mem ∧
    (wordsVal t'.mem base o n < m ∧
      wordsVal t'.mem base o n * 2 ^ (64 * n) % m = F (wordsVal t.mem base a n) (wordsVal t.mem base b n) % m) ∧
    t'.gpr .x0 = t.gpr .x0 ∧ t'.v .v29 = t.v .v29
  pub _ _ := True

theorem arg_of {v : BitVec 64} {x : Nat} (h : v.toNat = x) : (v.setWidth 32).toNat = x % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, h]

theorem mulFn_noFrames (n m : Nat) : (mulFn n m).noFrames = true := by
  unfold mulFn; split <;> (try split) <;> rfl

/-- `[o] = F [a] [b] R⁻¹ mod m` by a call of a function whose code `code`
does that from operands with `pre`, as the inline product (`mul_ok`). -/
theorem callProgV29_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hn : M.n = 4 ∨ M.n = 5 ∨ M.n = 6 ∨ M.n = 8 ∨ M.n = 9) (htmp : M.tmp = moAt M.n) {o a b : Nat}
    (ho : o + 8 * M.n ≤ own M.n) (ha : a + 8 * M.n ≤ own M.n) (hb : b + 8 * M.n ≤ own M.n)
    {f : String} {code : Prog isa} (hnf : code.noFrames = true) (pre : Nat → Nat → Prop)
    (F : Nat → Nat → Nat) (hpre : pre (wordsVal s.mem base a M.n) (wordsVal s.mem base b M.n))
    (hcode : ∀ {W : Nat} {t : State}, Pre M.n W t →
      pre (wordsVal t.mem (t.gpr .x0) (arg t .x2) M.n) (wordsVal t.mem (t.gpr .x0) (arg t .x3) M.n) →
      WP isa code t fun t' => abiPreserved t t' ∧ Kept M.n (t.gpr .x0) (arg t .x1) t.mem t'.mem ∧
        (wordsVal t'.mem (t.gpr .x0) (arg t .x1) M.n < m ∧
        wordsVal t'.mem (t.gpr .x0) (arg t .x1) M.n * 2 ^ (64 * M.n) % m =
          F (wordsVal t.mem (t.gpr .x0) (arg t .x2) M.n) (wordsVal t.mem (t.gpr .x0) (arg t .x3) M.n) % m) ∧
        t'.gpr .x0 = t.gpr .x0 ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
        t'.v .v29 = t.v .v29) :
    WP isa (callProg f code o a b) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        F (wordsVal s.mem base a M.n) (wordsVal s.mem base b M.n) % m := by
  have hn9 : M.n ≤ 9 := by rcases hn with h | h | h | h | h <;> omega_arith
  have hn4 : 4 ≤ M.n := by rcases hn with h | h | h | h | h <;> omega_arith
  have hown := own_eq hn9
  obtain ⟨hmo1, hmo2, hmo8⟩ := moAt_facts hn9 hn4
  have htsz := hM.tmp
  rw [htmp] at htsz
  have hnw := hs.nowrap
  rw [callProg]
  refine WP.seq (WP.mono (args_ok s (by omega_arith) (by omega_arith) (by omega_arith)) fun s₁ ⟨g1, g2, g3, K₁, L₁⟩ => ?_)
  have x0₁ : s₁.gpr .x0 = base := (K₁.gpr _ (by decide)).trans hs.x0
  have hcov : Covers [⟨base, moAt M.n + 8 * M.n⟩] s₁.wr := by
    rw [K₁.wr]
    exact Covers.one ⟨_, hs.wr, by
      have := hs.contains (d := 0) (n := moAt M.n + 8 * M.n) (by omega_arith) (by omega_arith)
      simpa [off] using this⟩
  have hW : moAt M.n + 8 * M.n ≤ size := htsz
  have a1 : ((s₁.gpr .x1).setWidth 32).toNat = o := by rw [arg_of g1]; omega_arith
  have a2 : ((s₁.gpr .x2).setWidth 32).toNat = a := by rw [arg_of g2]; omega_arith
  have a3 : ((s₁.gpr .x3).setWidth 32).toNat = b := by rw [arg_of g3]; omega_arith
  have ce : ∀ r ∈ [Reg.x0, .x1, .x2, .x3], (s₁.callEntry.withRegions [] [⟨base, moAt M.n + 8 * M.n⟩]).gpr r =
      s₁.gpr r := fun r hr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide)]
  refine WP.seq (WP.callV (k := callK M.n m (moAt M.n + 8 * M.n) base o a b s.mem pre F)
    (fun t ⟨hp, e0, e1, e2, e3, em, hb'⟩ => by
      obtain ⟨tr, t', he, A, K, V, R0, -, -, Vv⟩ := hcode hp (by rw [e0, e2, e3, em]; exact hb')
      refine ⟨tr, t', he, A, A, by rw [← e0, ← e1]; exact K, by rw [← e0, ← e1, ← e2, ← e3]; exact V,
        R0, Vv⟩)
    (rd := []) (wr := [⟨base, moAt M.n + 8 * M.n⟩]) ?_ (Covers.right hcov) hcov ?_ hnf)
  · have c0 := ce .x0 (by simp)
    have c1 := ce .x1 (by simp)
    have c2 := ce .x2 (by simp)
    have c3 := ce .x3 (by simp)
    refine ⟨⟨rfl, by rw [c0, x0₁]; rfl, by rw [c0, x0₁]; omega_arith, Nat.le_refl _, by omega_arith, ?_, ?_, ?_⟩,
      by rw [c0, x0₁], ?_, ?_, ?_, by rw [State.withRegions_mem, State.callEntry_mem, K₁.mem], hpre⟩
    · simp only [arg]; rw [c1, a1]; exact ho
    · simp only [arg]; rw [c2, a2]; exact ha
    · simp only [arg]; rw [c3, a3]; exact hb
    · simp only [arg]; rw [c1, a1]
    · simp only [arg]; rw [c2, a2]
    · simp only [arg]; rw [c3, a3]
  · intro s₂ r₂ w₂ p₂ _ hpres _ _ ⟨_, K, ⟨V, C⟩, R0, Vv⟩
    simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_gpr] at K V C R0
    have Vv' : s₂.v .v29 = s₁.v .v29 := Vv
    rw [K₁.mem] at K C
    refine WP.mono (lr_ok s₂) fun s₃ ⟨l₃, k₃⟩ => ?_
    have x0₂ : s₂.gpr .x0 = s.gpr .x0 := by
      rw [R0, State.callEntry_gpr _ (by decide), K₁.gpr _ (by decide)]
    refine ⟨⟨fun r hr => ?_, by rw [k₃.rd, r₂, K₁.rd], by rw [k₃.wr, w₂, K₁.wr], by rw [k₃.sp, p₂, K₁.sp],
      fun x hx hx' => ?_⟩, by rw [k₃.mem]; exact V, by rw [k₃.mem]; exact C⟩
    · by_cases h30 : r = .x30
      · subst h30; rw [l₃, Vv', L₁]
      rcases not_clob hn hr with rfl | rfl | hp
      · rw [k₃.gpr _ (by decide), x0₂]
      · exact absurd rfl h30
      · rw [k₃.gpr r (by simpa using h30), hpres r hp h30, K₁.gpr r (by
          intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> exact absurd hp (by decide))]
    · rw [k₃.mem]
      exact K x hx (by rw [← htmp]; exact hx')

theorem callProg_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hn : M.n = 4 ∨ M.n = 5 ∨ M.n = 6 ∨ M.n = 8 ∨ M.n = 9) (htmp : M.tmp = moAt M.n) {o a b : Nat}
    (ho : o + 8 * M.n ≤ own M.n) (ha : a + 8 * M.n ≤ own M.n) (hb : b + 8 * M.n ≤ own M.n)
    {f : String} {code : Prog isa} (hnf : code.noFrames = true) (pre : Nat → Nat → Prop)
    (F : Nat → Nat → Nat) (hpre : pre (wordsVal s.mem base a M.n) (wordsVal s.mem base b M.n))
    (hcode : ∀ {W : Nat} {t : State}, Pre M.n W t →
      pre (wordsVal t.mem (t.gpr .x0) (arg t .x2) M.n) (wordsVal t.mem (t.gpr .x0) (arg t .x3) M.n) →
      WP isa code t fun t' => abiPreserved t t' ∧ Kept M.n (t.gpr .x0) (arg t .x1) t.mem t'.mem ∧
        (wordsVal t'.mem (t.gpr .x0) (arg t .x1) M.n < m ∧
        wordsVal t'.mem (t.gpr .x0) (arg t .x1) M.n * 2 ^ (64 * M.n) % m =
          F (wordsVal t.mem (t.gpr .x0) (arg t .x2) M.n) (wordsVal t.mem (t.gpr .x0) (arg t .x3) M.n) % m) ∧
        t'.gpr .x0 = t.gpr .x0 ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
        ∀ d, (∀ i < 10, d ≠ (slot i).1) → t'.v d = t.v d) :
    WP isa (callProg f code o a b) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        F (wordsVal s.mem base a M.n) (wordsVal s.mem base b M.n) % m := by
  apply callProgV29_ok hs hM hn htmp ho ha hb hnf pre F hpre
  intro W t hp ha'
  exact WP.mono (hcode hp ha') fun u ⟨hA,hK,hV,h0,hr,hw,hv⟩ =>
    ⟨hA,hK,hV,h0,hr,hw,hv .v29 v29_not_slot⟩

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of `vg_<curve>_mul_mod_<p|n>`, as the
inline product (`mul_ok`). -/
theorem mulCall_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) {f : String} (hH : ModOk M.n m) (htmp : M.tmp = moAt M.n) {o a b : Nat} (ho : o + 8 * M.n ≤ own M.n)
    (ha : a + 8 * M.n ≤ own M.n) (hb : b + 8 * M.n ≤ own M.n) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (mulCall f M.n m o a b) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m :=
  callProg_ok hs hM (by
    rcases hH with h | h
    · rcases h.hn with hn | hn
      · exact .inr (.inr (.inl hn))
      · exact .inr (.inr (.inr (.inr hn)))
    · exact h.hn) htmp ho ha hb (mulFn_noFrames M.n m) (fun _ B => B < m) (· * ·) hB
    fun hp hb' => mulFn_ok hH hp hb'

/-! ## A product through registers (`mulRegsCall`) -/

theorem const64_novec (r : Reg) (v : BitVec 64) : ∀ i ∈ const64 r v, vdstOf i = none := by
  intro i hi
  obtain ⟨a, k, rfl⟩ | ⟨a, k, rfl⟩ := const64_cases r v i hi <;> rfl

theorem piece_novec (rm x : Reg) (p : Piece) : ∀ i ∈ p.code rm x, vdstOf i = none := by
  have fetch : ∀ s : Src, ∀ i ∈ s.fetch rm, vdstOf i = none := fun s i hi => by
    cases s with
    | reg r => exact absurd hi List.not_mem_nil
    | mem d => rw [List.mem_singleton.mp hi]; rfl
    | imm v => exact const64_novec _ v i hi
  intro i hi
  cases p with
  | lo s => exact (List.mem_append.mp hi).elim (fetch s i) fun h => by rw [List.mem_singleton.mp h]; rfl
  | hi s => exact (List.mem_append.mp hi).elim (fetch s i) fun h => by rw [List.mem_singleton.mp h]; rfl
  | shl k => rw [List.mem_singleton.mp hi]; rfl
  | shr k => rw [List.mem_singleton.mp hi]; rfl
  | self => exact absurd hi List.not_mem_nil

theorem stepCode_novec (rm x : Reg) (f : Bool) (t : Reg) (o : Option Piece) :
    ∀ i ∈ stepCode rm x f t o, vdstOf i = none := by
  have op : ∀ r, vdstOf (addOp f t r) = none := fun r => by cases f <;> rfl
  intro i hi
  cases o with
  | none => rw [List.mem_singleton.mp hi]; exact op _
  | some p =>
    exact (List.mem_append.mp hi).elim (piece_novec rm x p i) fun h => by rw [List.mem_singleton.mp h]; exact op _

theorem chainCode_novec (rm x : Reg) : ∀ (l : List (Reg × Option Piece)) (f : Bool),
    ∀ i ∈ chainCode rm x f l, vdstOf i = none
  | [], _, _, h => absurd h List.not_mem_nil
  | (t, o) :: l, f, i, h => (List.mem_append.mp h).elim (stepCode_novec rm x f t o i) (chainCode_novec rm x l false i)

theorem chainSkip_novec (rm x : Reg) : ∀ l : List (Reg × Option Piece), ∀ i ∈ chainSkip rm x l, vdstOf i = none
  | [], _, h => absurd h List.not_mem_nil
  | (_, none) :: l, i, h => chainSkip_novec rm x l i h
  | (t, some p) :: l, i, h =>
    (List.mem_append.mp h).elim (stepCode_novec rm x true t (some p) i) (chainCode_novec rm x l false i)

theorem row_novec (rm x : Reg) (ts : List Reg) (ws : List RWord) : ∀ i ∈ row rm x ts ws, vdstOf i = none :=
  fun i h => (List.mem_append.mp h).elim (chainSkip_novec rm x _ i) (chainSkip_novec rm x _ i)

theorem redNear_novec (lo hi : BitVec 16) (ws : List Reg) : ∀ i ∈ redNear lo hi ws, vdstOf i = none := by
  unfold redNear
  split
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  · exact fun _ h => absurd h List.not_mem_nil

/-- The product writes no vector register. -/
theorem mulRegs_novec (M : Mod) (ra rb : Reg) (a b : Nat) : ∀ i ∈ mulRegs M ra rb a b, vdstOf i = none := by
  have loads : ∀ (ts : List Reg) (b : Nat), ∀ i ∈ loadsR rb ts b, vdstOf i = none := fun ts => by
    induction ts with
    | nil => exact fun _ _ h => absurd h List.not_mem_nil
    | cons t ts ih => exact fun b i h => (List.mem_cons.mp h).elim (fun e => by rw [e]; rfl) (ih _ i)
  have maps : ∀ {α : Type} (f : α → Instr) (l : List α), (∀ x, vdstOf (f x) = none) → ∀ i ∈ l.map f, vdstOf i = none :=
    fun f l hf i h => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; exact hf x
  have single : ∀ {j i : Instr}, vdstOf j = none → i ∈ [j] → vdstOf i = none :=
    fun hj h => by rw [List.mem_singleton.mp h]; exact hj
  have diffs : ∀ (ts : List Reg) (f : Bool) (ds : List Reg) (mo : Nat), ∀ i ∈ diffsR f ts ds mo, vdstOf i = none :=
    fun ts => by
      induction ts with
      | nil => exact fun _ _ _ _ h => absurd h List.not_mem_nil
      | cons t ts ih =>
        intro f ds mo i h
        cases ds with
        | nil => exact absurd h List.not_mem_nil
        | cons d ds =>
          rcases List.mem_append.mp h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · rfl
            · cases f <;> rfl
          · exact ih _ _ _ i h
  have sels : ∀ (ts ds : List Reg), ∀ i ∈ selectsR ts ds, vdstOf i = none := fun ts => by
    induction ts with
    | nil => exact fun _ _ h => absurd h List.not_mem_nil
    | cons t ts ih =>
      intro ds i h
      cases ds with
      | nil => exact absurd h List.not_mem_nil
      | cons d ds => exact (List.mem_cons.mp h).elim (fun e => by rw [e]; rfl) (ih _ i)
  have prod : ∀ k, ∀ i ∈ prodRow M ra rb a b k, vdstOf i = none := fun k i h => by
    rcases List.mem_append.mp h with h | h
    · exact single rfl h
    · split at h
      · rcases List.mem_append.mp h with h | h
        · exact maps _ _ (fun _ => rfl) i h
        · exact chainSkip_novec _ _ _ i h
      · exact row_novec _ _ _ _ i h
  intro i h
  simp only [mulRegs, mulSetup, csubR, List.mem_append, List.mem_cons, List.mem_flatMap] at h
  rcases h with ((((h | h) | h) | h) | ⟨k, -, h⟩) | (h | h) | h
  · rw [h]; rfl
  · exact loads _ _ i h
  · unfold mulConst at h
    split at h
    · exact const64_novec _ _ i h
    · split at h
      · exact const64_novec _ _ i h
      · exact absurd h List.not_mem_nil
  · exact maps _ _ (fun _ => rfl) i h
  · unfold round at h
    rcases List.mem_append.mp h with h | h
    · exact prod k i h
    · split at h
      · split at h
        · exact redNear_novec _ _ _ i h
        · exact (List.mem_cons.mp h).elim (fun e => by rw [e]; rfl) (row_novec _ _ _ _ i)
      · exact (List.mem_append.mp h).elim (row_novec _ _ _ _ i) (single rfl)
  · exact diffs _ _ _ _ i h
  · exact single rfl (by simpa using h)
  · exact sels _ _ i h

/-- The operands' addresses, and `x30` into lane 0 of `v29`. -/
theorem regsArgs_ok (s : State) {a b : Nat} (ha : a < 4096) (hb : b < 4096) :
    WP isa (.block [.vop (.ins .d2 .v29 0 .x30), .addImm .x .x14 .x0 a, .addImm .x .x15 .x0 b]) s fun s₁ =>
      s₁.gpr .x14 = off (s.gpr .x0) a ∧ s₁.gpr .x15 = off (s.gpr .x0) b ∧
      Keeps [.x14, .x15] s s₁ ∧ (s₁.v .v29).extractLsb' 0 64 = s.gpr .x30 := by
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_ins (show 0 < 2 by decide), runStep_some]
  simp only [exec, ha, hb, ↓reduceIte, runStep_some, runBlock_cons, runBlock_nil, State.read, Option.some.injEq,
    exists_eq_left', RegUpd.gpr_write, RegUpd.gpr_setV, reduceCtorEq, BitVec.setWidth_eq, Size.bits]
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, ?_⟩
  · first | trivial | rfl
  · first | trivial | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ↓reduceIte, RegUpd.gpr_setV]
  · simp only [RegUpd.v_write, RegUpd.v_setV_self]
    have := extract_setLane (s.v .v29) (s.gpr .x30) (i := 0) (j := 0) (by decide) (by decide)
    simpa using this

/-- What the product's function needs and gives. -/
def regsK (M : Mod) (m size : Nat) (base : Addr) (a b : Nat) (mem : Mem) : Contract isa where
  pre t := Scr t base size ∧ t.gpr .x14 = off base a ∧ t.gpr .x15 = off base b ∧ t.mem = mem
  post t t' := Keeps (clob M.n) t t' ∧ t'.v = t.v ∧
    regsVal t' ((List.range M.n).map (win M.n M.n)) < m ∧
    regsVal t' ((List.range M.n).map (win M.n M.n)) * 2 ^ (64 * M.n) % m =
      wordsVal mem base a M.n * wordsVal mem base b M.n % m
  pub _ _ := True

theorem preserved_not_clob4 : ∀ r ∈ preserved, r ∉ clob 4 := by decide

theorem clob4_link : ∀ r ∈ linkRegs, r ≠ .x30 → r ∈ clob 4 := by decide

theorem lows4 : ∀ r ∈ (List.range 4).map (win 4 4), r ≠ .x30 := by decide

/-- The call of the product through registers, which leaves it in registers. -/
theorem regsFn_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hA : ModA M) (h4 : M.n = 4) {f : String} {a b : Nat}
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (g14 : s.gpr .x14 = off base a) (g15 : s.gpr .x15 = off base b) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.call f (mulRegsFn M)) s fun s' => (∀ r, r ∉ clob M.n → r ≠ .x30 → s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.v = s.v ∧
      regsVal s' ((List.range M.n).map (win M.n M.n)) < m ∧
      regsVal s' ((List.range M.n).map (win M.n M.n)) * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  have hnw := hs.nowrap
  have hn10 : M.n < 10 := by omega_arith
  have hcov : Covers [⟨base, size⟩] s.wr := Covers.one ⟨_, hs.wr, by
    have := hs.contains (d := 0) (n := size) (by omega_arith) (by omega_arith)
    simpa [off] using this⟩
  have hnv : ∀ r : VReg, ∀ i ∈ instrs (mulRegsFn M), vclobbers i r = false := fun r i hi =>
    vclobbers_of_none (mulRegs_novec M _ _ _ _ i hi) r
  refine WP.callV (k := regsK M m size base a b s.mem) (fun t ⟨ht, e14, e15, em⟩ => ?_)
    (rd := []) (wr := [⟨base, size⟩]) ⟨⟨by
        rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hs.x0], by simp,
        hs.nowrap, hs.enc⟩, by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g14],
        by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g15],
        by rw [State.withRegions_mem, State.callEntry_mem]⟩
      (Covers.right hcov) hcov ?_ rfl
  · have hMt : ModOkW M size m t.mem base := by rw [em]; exact hM.toW
    have hp : ∀ {d : Nat}, d + 8 * M.n ≤ size → ∀ e, e + 8 ≤ 8 * M.n → InRegions (t.rd ++ t.wr) (off base d + BitVec.ofNat 64 e) 8 :=
      fun {d} hd e he => by
        show InRegions _ (off (off base d) e) 8
        rw [off_off]
        have := ht.ld (d := d + e) (by omega_arith)
        rwa [ht.x0] at this
    obtain ⟨tr, t', he, K, lt, v⟩ := mulRegs_okW ht hMt hn10 hA (ra := .x14) (rb := .x15) (sa := 8 * M.n) (sb := 8 * M.n)
      ⟨e14, hp ha, by omega_arith⟩ ⟨e15, hp hb, by omega_arith⟩ (by rw [h4]; exact ⟨by decide, by decide⟩)
      (by rw [h4]; exact ⟨by decide, by decide⟩) (a := 0) (b := 0) (by omega_arith) (by omega_arith) rfl rfl
      (by rw [wordsVal_off, Nat.add_zero, em]; exact hB)
    rw [wordsVal_off, wordsVal_off, Nat.add_zero, Nat.add_zero, em] at v
    exact ⟨tr, t', he, ⟨fun r hr => K.gpr r (by rw [h4]; exact preserved_not_clob4 r hr), K.sp, Exec.preservedV he (by
      rw [Code.allInstrs_eq]; exact List.all_eq_true.mpr fun i hi => by
        exact keepsV_of_none (mulRegs_novec M _ _ _ _ i hi))⟩, K, funext fun r => Exec.vec (hnv r) he, lt, v⟩
  intro s₂ r₂ w₂ p₂ _ _ _ _ ⟨K, V, lt, v⟩
  have eV : regsVal (s₂.withRegions [] [⟨base, size⟩]) ((List.range M.n).map (win M.n M.n)) =
      regsVal s₂ ((List.range M.n).map (win M.n M.n)) := regsVal_congr fun _ _ => by rw [State.withRegions_gpr]
  rw [eV] at lt v
  refine ⟨fun r hr h30 => ?_, r₂, w₂, p₂, ?_, V, lt, v⟩
  · rw [h4] at hr
    have e := K.gpr r (by rw [h4]; exact hr)
    rw [State.withRegions_gpr, State.withRegions_gpr] at e
    rw [e, State.callEntry_gpr _ (fun h => hr (clob4_link r h h30))]
  · have := K.mem
    simp only [State.withRegions_mem, State.callEntry_mem] at this
    exact this

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of the product through registers. -/
theorem mulRegsCall_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hA : ModA M) (h4 : M.n = 4) {f : String} {o a b : Nat}
    (ho : o + 8 * M.n ≤ size) (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size) (ha4 : a < 4096) (hb4 : b < 4096)
    (ho8 : o % 8 = 0) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (mulRegsCall f M o a b) s fun s' => OpKeep M base o s s' ∧ wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  rw [mulRegsCall]
  refine WP.seq (WP.mono (regsArgs_ok s ha4 hb4) fun s₁ ⟨g14, g15, K₁, L₁⟩ => ?_)
  have hs₁ := hs.of_keeps K₁ (by decide)
  rw [hs.x0] at g14 g15
  refine WP.seq (WP.mono (regsFn_ok (m := m) hs₁ (by rw [K₁.mem]; exact hM) hA h4 ha hb g14 g15 (by rw [K₁.mem]; exact hB))
    fun s₂ ⟨g₂, r₂, w₂, p₂, m₂, V', lt, v⟩ => ?_)
  rw [K₁.mem] at m₂ v
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (lr_ok s₂) fun s₃ ⟨l₃, k₃⟩ => ?_
  have gpr₃ : ∀ r, r ∉ clob M.n → s₃.gpr r = s.gpr r := fun r hr => by
    by_cases h30 : r = .x30
    · subst h30; rw [l₃, V', L₁]
    · rw [k₃.gpr _ (by simpa using h30), g₂ r hr h30, K₁.gpr _ (by
        rw [h4] at hr
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact absurd hr (by decide))]
  have hs₃ : Scr s₃ base size := ⟨by rw [gpr₃ _ (x0_not_clob _), hs.x0], by rw [k₃.wr, w₂, K₁.wr]; exact hs.wr,
    hs.nowrap, hs.enc⟩
  have lens : ((List.range M.n).map (win M.n M.n)).length = M.n := by simp
  have rv : regsVal s₃ ((List.range M.n).map (win M.n M.n)) = regsVal s₂ ((List.range M.n).map (win M.n M.n)) :=
    regsVal_congr fun r hr => k₃.gpr r (by rw [h4] at hr; simpa using lows4 r hr)
  refine WP.mono (storesR_ok _ hs₃.ptrW (o := o) (by rw [lens]; exact ho) ho8 (by rw [h4]; decide))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  rw [lens] at e₄ O₄
  rw [rv] at e₄
  exact ⟨⟨fun r hr => by rw [k₄.gpr r (by simp), gpr₃ r hr], by rw [k₄.rd, k₃.rd, r₂, K₁.rd],
    by rw [k₄.wr, k₃.wr, w₂, K₁.wr], by rw [k₄.sp, k₃.sp, p₂, K₁.sp], fun x hx _ => by rw [O₄ x hx, k₃.mem, m₂]⟩,
    by rw [e₄]; exact lt, by rw [e₄]; exact v⟩

theorem storesR_novec (rn : Reg) : ∀ (ts : List Reg) (o : Nat), ∀ i ∈ storesR rn ts o, vdstOf i = none
  | [], _, _, h => absurd h (by simp [storesR])
  | t :: ts, o, i, h => by
    rw [storesR] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact storesR_novec rn ts (o + 8) i h

/-- The operands' addresses. -/
theorem regsPtrs_ok (s : State) {a b : Nat} (ha : a < 4096) (hb : b < 4096) :
    WP isa (.block [.addImm .x .x14 .x0 a, .addImm .x .x15 .x0 b]) s fun s₁ =>
      s₁.gpr .x14 = off (s.gpr .x0) a ∧ s₁.gpr .x15 = off (s.gpr .x0) b ∧ Keeps [.x14, .x15] s s₁ ∧ s₁.v = s.v := by
  apply WP.of_runBlock
  simp only [exec, ha, hb, ↓reduceIte, runStep_some, runBlock_cons, runBlock_nil, State.read, Option.some.injEq,
    exists_eq_left', RegUpd.gpr_write, reduceCtorEq, BitVec.setWidth_eq, Size.bits]
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · first | trivial | rfl
  · first | trivial | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ↓reduceIte]

/-- What an operation keeps of a state but `x30`, which a call writes. -/
structure LinkKeep (M : Mod) (base : Addr) (W : List Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob M.n → r ≠ .x30 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  v : s'.v = s.v
  mem : ∀ x, (∀ w ∈ W, ofs base x < w ∨ w + 8 * M.n ≤ ofs base x) →
    (ofs base x < M.tmp ∨ M.tmp + 8 * M.n ≤ ofs base x) → s'.mem x = s.mem x

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of the product through registers, which does not keep
the link. -/
theorem mulRegsBare_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hA : ModA M) (h4 : M.n = 4) {f : String} {o a b : Nat}
    (ho : o + 8 * M.n ≤ size) (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size) (ha4 : a < 4096) (hb4 : b < 4096)
    (ho8 : o % 8 = 0) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (mulRegsBare f M o a b) s fun s' => LinkKeep M base [o] s s' ∧ wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  rw [mulRegsBare]
  refine WP.seq (WP.mono (regsPtrs_ok s ha4 hb4) fun s₁ ⟨g14, g15, K₁, V₁⟩ => ?_)
  have hs₁ := hs.of_keeps K₁ (by decide)
  rw [hs.x0] at g14 g15
  refine WP.seq (WP.mono (regsFn_ok (m := m) hs₁ (by rw [K₁.mem]; exact hM) hA h4 ha hb g14 g15 (by rw [K₁.mem]; exact hB))
    fun s₂ ⟨g₂, r₂, w₂, p₂, m₂, V₂, lt, v⟩ => ?_)
  rw [K₁.mem] at m₂ v
  have gpr₂ : ∀ r, r ∉ clob M.n → r ≠ .x30 → s₂.gpr r = s.gpr r := fun r hr h30 => by
    rw [g₂ r hr h30, K₁.gpr _ (by
        rw [h4] at hr
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact absurd hr (by decide))]
  have hs₂ : Scr s₂ base size := ⟨by rw [gpr₂ _ (x0_not_clob _) (by decide), hs.x0], by rw [w₂, K₁.wr]; exact hs.wr,
    hs.nowrap, hs.enc⟩
  have lens : ((List.range M.n).map (win M.n M.n)).length = M.n := by simp
  refine WP.mono (WP.block_novec (storesR_novec _ _ _) (storesR_ok _ hs₂.ptrW (o := o) (by rw [lens]; exact ho) ho8 (by rw [h4]; decide)))
    fun s₄ ⟨⟨e₄, k₄, O₄⟩, V₄⟩ => ?_
  rw [lens] at e₄ O₄
  exact ⟨⟨fun r hr h30 => by rw [k₄.gpr r (by simp), gpr₂ r hr h30], by rw [k₄.rd, r₂, K₁.rd],
    by rw [k₄.wr, w₂, K₁.wr], by rw [k₄.sp, p₂, K₁.sp], by rw [V₄, V₂, V₁],
    fun x hx _ => by rw [O₄ x (hx o (List.mem_singleton_self _)), m₂]⟩,
    by rw [e₄]; exact lt, by rw [e₄]; exact v⟩

/-- `[o] = [a]^2 2^-384 mod p` by a call of `vg_p384_sqr_mod_p`, as the inline
product of `[a]` by itself (`mul_ok`). -/
theorem sqrCall_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod}
    (hM : ModOkA M size p384 s.mem base) (hn : M.n = 6) (htmp : M.tmp = moAt M.n) {o a : Nat}
    (ho : o + 8 * M.n ≤ own M.n) (ha : a + 8 * M.n ≤ own M.n) (hA : wordsVal s.mem base a M.n < p384) :
    WP isa (sqrCall o a) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < p384 ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % p384 =
        wordsVal s.mem base a M.n * wordsVal s.mem base a M.n % p384 := by
  have := callProg_ok (f := Impl.Weierstrass.Mont.p384p.fn "sqr") hs hM (.inr (.inr (.inl hn))) htmp ho ha ha
    (code := sqrFn384) rfl (fun A _ => A < p384) (fun A _ => A * A) hA
    (fun {W t} hp ha' => by rw [hn] at hp ha' ⊢; exact sqrFn384_ok hp ha')
  exact this

end VG.Proof.Weierstrass.AArch64.Mont
