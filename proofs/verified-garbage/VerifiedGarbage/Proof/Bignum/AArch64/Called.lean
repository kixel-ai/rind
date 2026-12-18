module

public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
public import VerifiedGarbage.Proof.Framework.AArch64.CallInline
public import VerifiedGarbage.Impl.AArch64Sh
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
meta import VerifiedGarbage.Impl.AArch64Sh
meta import VerifiedGarbage.Proof.Framework.TaintBatch

/-! # What calls keep, for the Montgomery arithmetic's calls on AArch64 -/

@[expose] public section

namespace VG.Proof.Bignum.AArch64
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

/-- Where the arithmetic's code and the pieces it calls keep the link register. -/
abbrev lanes : List Dirty.Lane := [(.v30, 1), (.v29, 1)]

theorem lanes_free : ∀ w ∈ preservedV, (w, 0) ∉ lanes := by decide

/-- What calls leave unknown is none of what a product keeps. -/
theorem keep_of_end {vs : List Dirty.Lane} {s t t' : State} (he : Dirty.End vs t t') (hx : t.gpr .x30 = s.gpr .x30)
    (hv : ∀ w ∈ preservedV, (w, 0) ∉ vs) {rs : List Reg} (h16 : Reg.x16 ∈ rs) (h17 : Reg.x17 ∈ rs) (hk : Keep rs s t') :
    Keep rs s t where
  gpr r hr := by
    by_cases h30 : r = .x30
    · rw [h30]; exact hx
    · rw [he.gpr r (by rintro rfl; exact hr h16) (by rintro rfl; exact hr h17) h30]; exact hk.gpr r hr
  rd := he.rd.trans hk.rd
  wr := he.wr.trans hk.wr
  sp := he.sp.trans hk.sp
  vcs w hw := (he.v w 0 (by decide) (hv w hw)).trans (hk.vcs w hw)

theorem Good.of_end {vs : List Dirty.Lane} {t t' : State} {B : Addr} {Z w : Nat} {minv : BitVec 64}
    (h : Good t' B Z w minv) (he : Dirty.End vs t t') : Good t B Z w minv :=
  ⟨h.scr.congr he.wr, (he.gpr .x0 (by decide) (by decide) (by decide)).trans h.x0, he.mem ▸ h.hdr⟩

/-- A piece does the same to the memory when it is called. -/
theorem wp_call {c b : Prog isa} (hb : c.inl.nrm = b.nrm) (hc : Dirty.okK lanes c = true) {rs : List Reg}
    {P : Mem → Prop} {s : State} (h : WP isa b s fun t => P t.mem ∧ Keep rs s t) :
    WP isa c s fun t => P t.mem ∧ Keep (.x16 :: .x17 :: rs) s t :=
  WP.mono (WP.of_inlK _ hb hc h) fun _ ⟨_, ⟨hp, hk⟩, he, hx⟩ =>
    ⟨he.mem ▸ hp, keep_of_end he hx lanes_free (by simp) (by simp) (hk.mono fun r hr => by simp [hr])⟩

/-- A piece that keeps the arithmetic's registers does the same when it is called. -/
theorem wp_called {c b : Prog isa} (hb : c.inl.nrm = b.nrm) (hc : Dirty.okK lanes c = true) {rs : List Reg}
    (h16 : Reg.x16 ∈ rs) (h17 : Reg.x17 ∈ rs) {B : Addr} {Z w : Nat} {minv : BitVec 64} {P : Mem → Prop} {s : State}
    (h : WP isa b s fun t => Good t B Z w minv ∧ P t.mem ∧ Keep rs s t) :
    WP isa c s fun t => Good t B Z w minv ∧ P t.mem ∧ Keep rs s t :=
  WP.mono (WP.of_inlK _ hb hc h) fun _ ⟨_, ⟨hg, hp, hk⟩, he, hx⟩ =>
    ⟨hg.of_end he, he.mem ▸ hp, keep_of_end he hx lanes_free h16 h17 hk⟩

/-! ## Calling code that calls

Code that calls (a Montgomery multiplication) may itself be called, from its
specification alone: that it needs nothing of what a call leaves unknown, and
keeps the link register. `v28`, which it does not write, keeps the caller's. -/

/-- `v28` is not written, part by part: simp's set to reach the multiplications. -/
theorem ai_seq {I C : Type} (p : I → Bool) (a b : Code I C) :
    (Code.seq a b).allInstrs p = (a.allInstrs p && b.allInstrs p) := rfl
theorem ai_ite {I C : Type} (p : I → Bool) (c : C) (a b : Code I C) :
    (Code.ite c a b).allInstrs p = (a.allInstrs p && b.allInstrs p) := rfl
theorem ai_loop {I C : Type} (p : I → Bool) (c : C) (a : Code I C) : (Code.loop a c).allInstrs p = a.allInstrs p := rfl
theorem ai_seqs (p : isa.Instr → Bool) : ∀ l : List (Prog isa),
    (VG.Impl.Bignum.AArch64.seqs l).allInstrs p = l.all fun c => c.allInstrs p
  | [] => rfl
  | [a] => by simp [VG.Impl.Bignum.AArch64.seqs]
  | a :: b :: l => by
    rw [VG.Impl.Bignum.AArch64.seqs, ai_seq, ai_seqs p (b :: l)]
    · rfl
    · simp

theorem ai_seqs' (p : Instr → Bool) (l : List (Prog isa)) : @Code.allInstrs Instr Cond p (VG.Impl.Bignum.AArch64.seqs l) =
    l.all fun c => @Code.allInstrs Instr Cond p c := ai_seqs p l

/-- What a call changes before the function it calls runs. -/
abbrev Entered (s u : State) : Prop := Keep [.x16, .x17, .x30] s u ∧ u.mem = s.mem

theorem link_ok (s : State) : WP isa (.block [.vop (.ins .d2 .v28 0 .x30)]) s fun t =>
    t.mem = s.mem ∧ (t.v .v28).extractLsb' 0 64 = s.gpr .x30 ∧ Keep [] s t := by
  refine WP.mono (WP.keep [] (Q := fun t => t.mem = s.mem ∧ (t.v .v28).extractLsb' 0 64 = s.gpr .x30) ?_ rfl rfl rfl)
    (fun _ ⟨⟨hm, hv⟩, hk⟩ => ⟨hm, hv, hk⟩)
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_ins (show 0 < 2 by decide), runStep_some, runBlock_nil, Option.some.injEq,
    exists_eq_left']
  refine ⟨rfl, ?_⟩
  simpa only [RegUpd.v_setV_self, Nat.mul_zero, ite_true] using
    (extract_setLane64 (s.v .v28) (s.gpr .x30) (i := 0) (j := 0) (by decide) (by decide))

theorem unlink_ok (s : State) : WP isa (.block [.umov .x .x30 .v28 0]) s fun t =>
    t.mem = s.mem ∧ t.gpr .x30 = (s.v .v28).extractLsb' 0 64 ∧ Keep [.x30] s t := by
  refine WP.mono (WP.keep [.x30] (Q := fun t => t.mem = s.mem ∧ t.gpr .x30 = (s.v .v28).extractLsb' 0 64) ?_
    rfl rfl rfl) (fun _ ⟨⟨hm, hv⟩, hk⟩ => ⟨hm, hv, hk⟩)
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_umov (show 0 < 2 by decide), runStep_some, runBlock_nil, Option.some.injEq,
    exists_eq_left', laneOf, Nat.mul_zero]
  exact ⟨rfl, by simp only [RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]⟩

theorem keep_callEntry (u : State) : Keep [.x16, .x17, .x30] u u.callEntry :=
  ⟨fun r hr => State.callEntry_gpr u (by simpa [linkRegs, or_comm, or_assoc, or_left_comm] using hr), rfl, rfl, rfl,
    fun _ _ => rfl⟩

theorem wp_opaque {n : String} {b : Prog isa} (hv : b.allInstrs (fun i => !vclobbers i .v28) = true)
    {rs : List Reg} (h30 : Reg.x30 ∉ rs) {P : State → Prop} {s : State}
    (hP : ∀ t t', Keep [.x30] t t' → t'.mem = t.mem → P t → P t')
    (h : ∀ u, Entered s u → WP isa b u fun t => P t ∧ Keep rs u t) :
    WP isa (linked .v28 (.call n b)) s fun t => P t ∧ Keep (.x16 :: .x17 :: rs) s t := by
  refine WP.seq (WP.mono (link_ok s) fun u ⟨hm, hl, ku⟩ => ?_)
  have hu : Entered s u.callEntry := ⟨(ku.trans (keep_callEntry u)).mono (by simp), hm⟩
  obtain ⟨tr, v, he, hp, kv⟩ := h _ hu
  have hret : isa.ret u.callEntry v = some v := by
    simp only [isa, ret, kv.gpr .x30 h30, ite_true]
  refine WP.seq (show WP isa (.call n b) u _ from ⟨_, _, Exec.call (name := n) (call_callEntry u) he hret, ?_⟩)
  refine WP.mono (unlink_ok v) fun t ⟨hm', hl', kt⟩ => ⟨hP v t kt hm' hp, ?_⟩
  have hv' : ∀ i ∈ instrs b, vclobbers i .v28 = false := by
    rw [Code.allInstrs_eq, List.all_eq_true] at hv
    exact fun i hi => by simpa using hv i hi
  have v28 : v.v .v28 = u.v .v28 := (Exec.vec hv' he).trans rfl
  refine ⟨fun r hr => ?_, kt.rd.trans (kv.rd.trans hu.1.rd), kt.wr.trans (kv.wr.trans hu.1.wr),
    kt.sp.trans (kv.sp.trans hu.1.sp), fun r hr => (kt.vcs r hr).trans ((kv.vcs r hr).trans (hu.1.vcs r hr))⟩
  by_cases hr30 : r = .x30
  · subst hr30; rw [hl', v28, hl]
  · simp only [List.mem_cons, not_or] at hr
    rw [kt.gpr r (by simpa using hr30), kv.gpr r hr.2.2, hu.1.gpr r (by simp [hr.1, hr.2.1, hr30])]

theorem two_opaque {α : Type} {Φ : α → State → Prop} {n : String} {b : Prog isa}
    (hΦ : ∀ a s u, Entered s u → Φ a s → Φ a u)
    (hct : RelCT isa (Two Φ) b fun _ _ => True) :
    RelCT isa (Two Φ) (linked .v28 (.call n b)) fun _ _ => True := by
  refine RelCT.seq (R := Two Φ) ?_ (RelCT.seq (R := fun (s t : State) => s.sp = t.sp) ?_ ?_)
  · refine two_piece (Ψ := Φ) [] (fun _ _ _ _ _ _ h => by cases h) (by taint_decide) fun a s h => ?_
    exact WP.mono (link_ok s) fun t ⟨hm, _, hk⟩ => hΦ a s t ⟨hk.mono (by simp), hm⟩ h
  · intro s t ts tt s' t' hp es et
    have sp : s'.sp = t'.sp := by
      obtain ⟨_, _, _, hsp⟩ := hp
      rw [(Exec.rdwr es).2.2, (Exec.rdwr et).2.2, hsp]
    obtain ⟨a, h₁, h₂, hsp⟩ := hp
    cases es with
    | call hs eb hr =>
      cases et with
      | call ht eb' hr' =>
        rw [call_callEntry, Option.some.injEq] at hs ht
        subst hs ht
        obtain ⟨he, _⟩ := hct _ _ _ _ _ _ ⟨a, hΦ a s _ ⟨keep_callEntry s, rfl⟩ h₁, hΦ a t _ ⟨keep_callEntry t, rfl⟩ h₂,
          hsp⟩ eb eb'
        exact ⟨by simpa only [isa, List.map_nil, List.nil_append, List.append_nil] using he, sp⟩
  · apply RelCT.taint (A := taint) (Taint.ofRegs [])
    · exact fun s t h => ⟨h, fun r hr => by have := RegSet.mem_ofList.mp hr; contradiction⟩
    · exact (by taint_decide)

end VG.Proof.Bignum.AArch64
