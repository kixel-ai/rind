module

public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-! # Code on the area whose branches are public (AArch64) -/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Joint

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64

/-! Such branches may depend on data that the analysis of constant time cannot see through. So each piece of code is proven
correct and constant time in one go, with what both runs know before it. -/

/-- Two states that `I` describes. -/
def Pr {σ : Type} (I : σ → State → Prop) (s t : State) : Prop := (∃ x, I x s) ∧ ∃ x, I x t

/-- From `I x`, the code ends in `F x`, and from any two such states it runs alike. -/
structure D {σ : Type} (c : Prog isa) (I F : σ → State → Prop) : Prop where
  ok : ∀ x s, I x s → WP isa c s (F x)
  ct : RelCT isa (Pr I) c fun _ _ => True

section
variable {σ : Type} {c d : Prog isa} {I J F : σ → State → Prop}

theorem D.rel (h : D c I F) : RelCT isa (Pr I) c (Pr F) :=
  (h.ct.wp (F₁ := fun t => ∃ x, F x t) (F₂ := fun t => ∃ x, F x t) fun _ _ ⟨⟨x, hx⟩, y, hy⟩ =>
    ⟨WP.mono (h.ok x _ hx) fun _ h => ⟨x, h⟩, WP.mono (h.ok y _ hy) fun _ h => ⟨y, h⟩⟩).mono (fun _ _ h => h) fun _ _ h => h.2

theorem D.seq (h : D c I J) (k : D d J F) : D (.seq c d) I F :=
  ⟨fun x s hi => WP.seq (WP.mono (h.ok x s hi) fun t hj => k.ok x t hj), h.rel.seq k.ct⟩

theorem D.mono {I' F' : σ → State → Prop} (h : D c I F) (hi : ∀ x s, I' x s → I x s) (hf : ∀ x s, F x s → F' x s) : D c I' F' :=
  ⟨fun x s h' => WP.mono (h.ok x s (hi x s h')) (hf x), h.ct.mono (fun _ _ ⟨⟨x, hx⟩, y, hy⟩ => ⟨⟨x, hi _ _ hx⟩, y, hi _ _ hy⟩) fun _ _ h => h⟩

theorem D.nil (h : ∀ x s, I x s → F x s) : D (.block []) I F := ⟨fun x s hi => WP.block_nil (h x s hi), RelCT.block_nil fun _ _ _ => trivial⟩

/-- A branch that both runs take. -/
theorem D.ite {b : Bool} {q : Cond} (hb : ∀ x s, I x s → eval q s = some b) (h : D (if b then c else d) I F) : D (.ite q c d) I F := by
  refine ⟨fun x s hi => WP.ite b (hb x s hi) (fun e => ?_) fun e => ?_, RelCT.ite (fun s t ⟨⟨x, hx⟩, y, hy⟩ => (hb x s hx).trans (hb y t hy).symm) ?_ ?_⟩
  · have := h.ok x s hi; rwa [e] at this
  · have := h.ok x s hi; rwa [e] at this
  · cases b with
    | true => exact h.ct.mono (fun _ _ h => h.1) fun _ _ h => h
    | false => exact RelCT.of_false fun s _ ⟨⟨⟨x, hx⟩, _⟩, e⟩ => by cases (hb x s hx).symm.trans e
  · cases b with
    | false => exact h.ct.mono (fun _ _ h => h.1) fun _ _ h => h
    | true => exact RelCT.of_false fun s _ ⟨⟨⟨x, hx⟩, _⟩, e⟩ => by cases (hb x s hx).symm.trans e

theorem eval_nz (r : Reg) (s : State) : isa.eval (.nonzero .x r) s = some (s.gpr r != 0) := congrArg (fun x : BitVec 64 => some (x != 0)) (BitVec.setWidth_eq _)

/-- A loop that counts down in `T0`. -/
theorem D.loop {I : Nat → σ → State → Prop} (h : ∀ j, D c (I (j + 1)) fun x t => I j x t ∧ (t.gpr T0 = 0 ↔ j = 0)) (n : Nat) : D (.loop c (.nonzero .x T0)) (I (n + 1)) (I 0) := by
  have ev {j : Nat} {t : State} (h : t.gpr T0 = 0 ↔ j = 0) : isa.eval (.nonzero .x T0) t = some (decide (j ≠ 0)) := by
    rw [eval_nz]
    by_cases hj : j = 0
    · rw [h.mpr hj, hj]; rfl
    · rw [decide_eq_true hj, bne_iff_ne.mpr fun e => hj (h.mp e)]
  refine ⟨fun x s hi => WP.loop (M := isa) (fun k t => ∃ i, k = i + 1 ∧ I (i + 1) x t) (fun k t ⟨i, hk, ht⟩ => ?_) (n + 1) s ⟨n, rfl, hi⟩, ?_⟩
  · refine WP.mono ((h i).ok x t ht) fun u ⟨q, hz⟩ => ?_
    match i with
    | 0 => exact .inl ⟨ev hz, q⟩
    | i + 1 => exact .inr ⟨ev hz, i + 1, by omega, i, rfl, q⟩
  · refine (RelCT.loop (Q := fun _ _ => True) (fun k s t => ∃ i, k = i + 1 ∧ Pr (I (i + 1)) s t) (fun k => ?_) (n + 1)).mono (fun _ _ h => ⟨n, rfl, h⟩) fun _ _ h => h
    refine RelCT.exists_ fun i => ?_
    by_cases hk : k = i + 1
    · refine (h i).rel.mono (fun _ _ h => h.2) fun s t ⟨⟨x, hx, sx⟩, y, hy, sy⟩ => ⟨(ev sx).trans (ev sy).symm, fun _ => trivial, fun e => ?_⟩
      match i with
      | 0 => cases (ev sx).symm.trans e
      | i + 1 => exact ⟨i + 1, by omega, i, rfl, ⟨x, hx⟩, y, hy⟩
    · exact RelCT.of_false fun _ _ h => hk h.1

end

section
variable {b τ S : Addr} {c : Prog isa}

/-- Constant time for public registers, where a table's address is public. -/
abbrev CTs (n : String) (rs : List Reg) (c : Prog isa) : Prop := ConstantTime isa (fun _ => True) (Taint.AgreeS [n] (Taint.ofRegs rs)) c

theorem D.of {n : String} {rs : List Reg} {I F : State → State → Prop} (hc : CTs n rs c) (g : Reg → BitVec 64) (hg : ∀ s₀ s, I s₀ s → s.sp = S ∧ s.syms n = τ ∧ ∀ r ∈ rs, s.gpr r = g r)
    (h : ∀ s₀ s, I s₀ s → WP isa c s (F s₀)) : D c I F := by
  refine ⟨h, fun s t ts tt s' t' ⟨⟨x, hx⟩, y, hy⟩ es et => ⟨?_, trivial⟩⟩
  obtain ⟨x1, x2, x3⟩ := hg x s hx
  obtain ⟨y1, y2, y3⟩ := hg y t hy
  refine hc _ _ _ _ _ _ trivial trivial ⟨⟨x1.trans y1.symm, fun r hr => ?_⟩, fun n hn => ?_⟩ es et
  · rw [Taint.mem_ofRegs] at hr
    exact (x3 r hr).trans (y3 r hr).symm
  · rw [List.mem_singleton.mp hn]
    exact x2.trans y2.symm

/-- A byte outside the area. -/
theorem ldrb_ok {s : State} {t n : Reg} {o : Nat} {a : Addr} (ho : o < 4096) (ha : s.gpr n + BitVec.ofNat 64 o = a) (h : InRegions (s.rd ++ s.wr) a 1) :
    ∃ s', exec (.ldrb t n o) s = some s' ∧ look b s' = (look b s).set t (BitVec.ofNat 64 (s.mem a).toNat) ∧ Fr b s s' := by
  refine ⟨s.write .w t ((s.mem.read a 1).setWidth 32), ?_, ?_, rfl, rfl, rfl, Weierstrass.Unch.refl _ _ _⟩
  · simp only [exec, addr, ha, Nat.mod_one, show o < 4096 * 1 by omega, true_and, ite_true, Option.bind_some, State.load, h, Option.map_some]
  · have : ((s.mem.read a 1).setWidth 32).setWidth 64 = BitVec.ofNat 64 (s.mem a).toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, Mem.read, BitVec.toNat_append, show (0#0).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, BitVec.toNat_ofNat]
      have := (s.mem a).isLt
      omega
    simp only [look, M.set, State.write, this]
    rfl

end

/-- Code that is constant time for the pointer in `x0`. -/
theorem fcD {σ : Type} {c : Prog isa} {I F : σ → State → Prop} {a S : BitVec 64} (hc : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0])) c) (hg : ∀ x s, I x s → s.sp = S ∧ s.gpr .x0 = a) (h : ∀ x s, I x s → WP isa c s (F x)) : D c I F := by
  refine ⟨h, fun s t ts tt s' t' ⟨⟨x, hx⟩, y, hy⟩ es et => ⟨hc _ _ _ _ _ _ trivial trivial ⟨(hg x s hx).1.trans (hg y t hy).1.symm, fun r hr => ?_⟩ es et, trivial⟩⟩
  rw [Taint.mem_ofRegs, List.mem_singleton] at hr
  rw [hr, (hg x s hx).2, (hg y t hy).2]

theorem relD {σ : Type} {c : Prog isa} {I F : σ → State → Prop} {A B : State → State → Prop} (hc : RelCT isa A c B) (hg : ∀ x y s t, I x s → I y t → A s t) (h : ∀ x s, I x s → WP isa c s (F x)) : D c I F :=
  ⟨h, hc.mono (fun _ _ ⟨⟨_, hx⟩, _, hy⟩ => hg _ _ _ _ hx hy) fun _ _ _ => trivial⟩

/-- A part that is proven from the state where it starts. -/
theorem D.ix {σ : Type} {c : Prog isa} {I F : State → State → Prop} {I' : σ → State → Prop} (h : D c I F) (hi : ∀ x s, I' x s → I s s) :
    D c I' fun x t => ∃ y, I' x y ∧ F y t ∧ t.syms = y.syms :=
  ⟨fun x s hx => WP.mono_syms (h.ok s s (hi x s hx)) fun _ hf k => ⟨s, hx, hf, k⟩, h.ct.mono (fun _ _ ⟨⟨x, hx⟩, y, hy⟩ => ⟨⟨_, hi x _ hx⟩, _, hi y _ hy⟩) fun _ _ h => h⟩

end VG.Proof.Fe58.AArch64.Joint
