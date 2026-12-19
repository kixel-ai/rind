module

public import VerifiedGarbage.Proof.Sha3.AArch64.ViaS
public import VerifiedGarbage.Proof.Sha3.AArch64.EntryDS
public import VerifiedGarbage.Proof.Framework.AArch64.CallWipeConsts
public import VerifiedGarbage.Proof.Framework.AArch64.SideFill
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Sig

/-!
# Calling a function with the addresses of several in the frame (AArch64)

`Verified.entryS`: `Verified.entryD8` for a function which also calls the
functions `S` lists by their addresses in its caller's frame
(`Contract.dS S`): `entryS S R name body` saves the return address and the
registers `R` gives, puts the addresses of `R`'s functions in them and those
of `S` at the bottom of its frame, calls `body`, and restores them.
-/

-- separate module: the entry for functions called by addresses in the frame, apart from `EntryDS.lean`,
-- which every function made so by registers alone imports.

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.Impl.Sha3.AArch64

/-! ## The frame -/

/-- The address `off` bytes into a frame of `F` bytes below `s`'s `sp`. -/
abbrev fslot (F : Nat) (s : State) (off : Nat) : Addr := s.sp - BitVec.ofNat 64 F + BitVec.ofNat 64 off

/-- The state after the frame's allocation and the save of the return address. -/
abbrev fSave₁ (S : List String) (R : List (String × VReg)) (s : State) : State :=
  { allocated (frameDS S.length R.length) s with
    mem := s.mem.write (fslot (frameDS S.length R.length) s (saveOff S.length)) 8 (s.gpr .x30) }

/-- The state after the registers' saves. -/
def fSave₂ (S : List String) (R : List (String × VReg)) (s : State) : State :=
  sRegs (saveOff S.length) 0 R (fSave₁ S R s)

/-- The state after `putAddrs i [m]` from `w`. -/
def putStep (i : Nat) (m : String) (w : State) : State :=
  { w.write .x .x16 (w.syms m) with mem := w.mem.write (w.sp + BitVec.ofNat 64 (8 * i)) 8 (w.syms m) }

/-- The state after `putAddrs i L` from `w`. -/
def putS : Nat → List String → State → State
  | _, [], w => w
  | i, m :: L, w => putS (i + 1) L (putStep i m w)

/-- What `putAddrs i L` leaks, from `sp = p`. -/
def putTrace (p : Addr) : Nat → List String → List Leak
  | _, [] => []
  | i, _ :: L => .addr (p + BitVec.ofNat 64 (8 * i)) :: putTrace p (i + 1) L

theorem putStep_gpr (i : Nat) (m : String) (w : State) {q : Reg} (h : q ≠ .x16) :
    (putStep i m w).gpr q = w.gpr q := RegUpd.gpr_write_of_ne w _ _ h

theorem putS_rest : ∀ (L : List String) (i : Nat) (w : State),
    (putS i L w).sp = w.sp ∧ (putS i L w).rd = w.rd ∧ (putS i L w).wr = w.wr ∧ (putS i L w).syms = w.syms ∧
      (putS i L w).dit = w.dit ∧ (putS i L w).v = w.v ∧ ∀ q, q ≠ .x16 → (putS i L w).gpr q = w.gpr q
  | [], _, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | m :: L, i, w => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := putS_rest L (i + 1) (putStep i m w)
    exact ⟨h1, h2, h3, h4, h5, h6, fun q hq => (h7 q hq).trans (putStep_gpr i m w hq)⟩

theorem putAddrs_run : ∀ (L : List String) (i : Nat) (w : State), 8 * (i + L.length) ≤ 32768 →
    (∀ k < L.length, InRegions w.wr (w.sp + BitVec.ofNat 64 (8 * (i + k))) 8) →
    execBlock isa (putAddrs i L) w = some (putS i L w, putTrace w.sp i L)
  | [], _, _, _, _ => rfl
  | m :: L, i, w, hb, hr => by
    simp only [List.length_cons] at hb
    have e₁ := exec_adrSym (s := w) (d := .x16) (name := m)
    have e₂ := exec_strSp' (s := w.write .x .x16 (w.syms m)) (t := .x16) (off := 8 * i) ⟨by omega, by omega⟩
      (hr 0 (by simp))
    have e₃ : execBlock isa [.adrSym .x16 m, .strSp .x16 (8 * i)] w =
        some (putStep i m w, [.addr (w.sp + BitVec.ofNat 64 (8 * i))]) := by
      simp only [execBlock, isa, e₁, e₂, Option.map_some, addrs, List.map_cons, List.map_nil,
        List.nil_append, List.cons_append]
      rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]; rfl
    rw [putAddrs, execBlock_append, e₃]
    simp only [Option.bind_some]
    rw [putAddrs_run L (i + 1) (putStep i m w) (by omega) (fun k h => by
      have := hr (k + 1) (by simp; omega)
      rw [show i + (k + 1) = i + 1 + k by omega] at this; exact this)]
    rfl

theorem putS_frame : ∀ (L : List String) (i : Nat) (w : State), 8 * (i + L.length) < 2 ^ 64 →
    Frame [⟨w.sp + BitVec.ofNat 64 (8 * i), 8 * L.length⟩] w.mem (putS i L w).mem
  | [], _, _, _ => Frame.refl _ _
  | m :: L, i, w, hb => by
    simp only [List.length_cons] at hb ⊢
    have f := putS_frame L (i + 1) (putStep i m w) (by omega)
    have h₀ : Frame [⟨w.sp + BitVec.ofNat 64 (8 * i), 8 * (L.length + 1)⟩] w.mem (putStep i m w).mem :=
      Frame.write (Frame.refl _ _) (List.mem_singleton_self _) _
        (Offset.contains _ (Nat.le_refl _) (by omega) (by omega))
    refine Frame.trans h₀ (Frame.sub f fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega) (by omega)⟩

theorem putS_read : ∀ (L : List String) (i : Nat) (w : State), 8 * (i + L.length) < 2 ^ 64 →
    ∀ k (h : k < L.length), (putS i L w).mem.read (w.sp + BitVec.ofNat 64 (8 * (i + k))) 8 = w.syms L[k]
  | [], _, _, _, k, h => absurd h (Nat.not_lt_zero _)
  | m :: L, i, w, hb, k, h => by
    simp only [List.length_cons] at hb h
    cases k with
    | zero =>
      have f := putS_frame L (i + 1) (putStep i m w) (by omega)
      rw [show putS i (m :: L) w = putS (i + 1) L (putStep i m w) from rfl,
        f.read (r := ⟨w.sp + BitVec.ofNat 64 (8 * (i + 0)), 8⟩) (Region.contains_self _ _)
          (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact Offset.disjoint _ (.inl (by omega)) (by omega) (by omega)) (by decide)]
      show (w.mem.write _ 8 _).read _ 8 = _
      rw [Nat.add_zero i, read_write_self]; rfl
    | succ k =>
      have ih := putS_read L (i + 1) (putStep i m w) (by omega) k (by omega)
      rw [show i + 1 + k = i + (k + 1) by omega] at ih
      exact ih

/-- The state after the frame's allocation and `enterS S R`. -/
def fSave (S : List String) (R : List (String × VReg)) (s : State) : State := putS 0 S (fSave₂ S R s)

section
variable (S : List String) (R : List (String × VReg)) (s : State)

theorem fSave₂_sp : (fSave₂ S R s).sp = s.sp - BitVec.ofNat 64 (frameDS S.length R.length) := sRegs_sp _ R 0 _

@[simp] theorem fSave_sp : (fSave S R s).sp = s.sp - BitVec.ofNat 64 (frameDS S.length R.length) :=
  (putS_rest S 0 _).1.trans (fSave₂_sp S R s)
@[simp] theorem fSave_rd : (fSave S R s).rd = s.rd := (putS_rest S 0 _).2.1.trans (sRegs_rd _ R 0 _)
@[simp] theorem fSave_wr : (fSave S R s).wr =
    ⟨s.sp - BitVec.ofNat 64 (frameDS S.length R.length), frameDS S.length R.length⟩ :: s.wr :=
  (putS_rest S 0 _).2.2.1.trans (sRegs_wr _ R 0 _)
@[simp] theorem fSave_syms : (fSave S R s).syms = s.syms := (putS_rest S 0 _).2.2.2.1.trans (sRegs_syms _ R 0 _)
@[simp] theorem fSave_dit : (fSave S R s).dit = s.dit := (putS_rest S 0 _).2.2.2.2.1.trans (sRegs_dit _ R 0 _)

theorem fSave_gpr {q : Reg} (h : q ≠ .x16) : (fSave S R s).gpr q = s.gpr q :=
  ((putS_rest S 0 _).2.2.2.2.2.2 q h).trans (sRegs_gpr _ h R 0 _)

theorem fSave_v {q : VReg} (h : ∀ p ∈ R, p.2 ≠ q) : (fSave S R s).v q = s.v q :=
  (congrFun (putS_rest S 0 _).2.2.2.2.2.1 q).trans (sRegs_v _ R 0 _ h)

theorem fSave_DL (hn : (R.map (·.2)).Nodup) : DL R (fSave S R s) := fun p hp => by
  rw [show (fSave S R s).v = _ from (putS_rest S 0 _).2.2.2.2.2.1,
    show (fSave S R s).syms = _ from (putS_rest S 0 _).2.2.2.1]
  exact sRegs_DL _ R 0 _ hn p hp

end

/-- The frame's slot at `off` is in its region. -/
theorem fslot_in {F : Nat} (hF : F < 4096) (rd : List Region) (s : State) {off : Nat} (h : off + 8 ≤ F) :
    InRegions (rd ++ ⟨s.sp - BitVec.ofNat 64 F, F⟩ :: s.wr) (fslot F s off) 8 :=
  ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Offset.contains_base _ h (by omega)⟩

theorem fslot_contains {F : Nat} (hF : F < 4096) (s : State) {off : Nat} (h : off + 8 ≤ F) :
    (below s.sp F).Contains (fslot F s off) 8 := Offset.contains_base _ h (by omega)

theorem frameDS_ge (k j : Nat) : 8 * k ≤ saveOff k ∧ saveOff k + 8 + 8 * j ≤ frameDS k j :=
  ⟨saveOff_ge k, saveOff_le_frameDS k j⟩

section
variable {S : List String} {R : List (String × VReg)} (hF : frameDS S.length R.length < 4096) (s : State)
include hF

theorem enterS_run : execBlock isa (enterS S R) (allocated (frameDS S.length R.length) s) =
    some (fSave S R s, .addr (fslot (frameDS S.length R.length) s (saveOff S.length)) ::
      (regsTrace (saveOff S.length) (s.sp - BitVec.ofNat 64 (frameDS S.length R.length)) 0 R ++
        putTrace (s.sp - BitVec.ofNat 64 (frameDS S.length R.length)) 0 S)) := by
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  have hm := saveOff_mod S.length
  generalize hFe : frameDS S.length R.length = F at *
  have hi : ∀ off, off + 8 ≤ F → InRegions (⟨s.sp - BitVec.ofNat 64 F, F⟩ :: s.wr) (fslot F s off) 8 :=
    fun off h => fslot_in hF [] s h
  have e₁ : exec (.strSp .x30 (saveOff S.length)) (allocated F s) = some (fSave₁ S R s) := by
    rw [fSave₁, hFe]
    exact exec_strSp' (s := allocated F s) ⟨hm, by omega⟩ (hi _ (by omega))
  have e₂ := saveRegs_run hm R 0 (fSave₁ S R s) (by omega) (fun k hk => by
    rw [fSave₁, hFe]; exact hi _ (by omega))
  have e₃ := putAddrs_run S 0 (fSave₂ S R s) (by omega) (fun k hk => by
    rw [fSave₂_sp, show (fSave₂ S R s).wr = _ from sRegs_wr _ R 0 _, fSave₁, hFe]; exact hi _ (by omega))
  rw [enterS, execBlock_cons_of e₁, execBlock_append, e₂]
  simp only [Option.bind_some]
  rw [show sRegs (saveOff S.length) 0 R (fSave₁ S R s) = fSave₂ S R s from rfl, e₃, fSave₂_sp, hFe]
  simp only [Option.map_some, addrs, List.map_cons, List.map_nil, List.singleton_append]
  rfl

theorem fSave_frame : Frame [below s.sp (frameDS S.length R.length)] s.mem (fSave S R s).mem := by
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  have f := putS_frame S 0 (fSave₂ S R s) (by omega)
  have f₁ := sRegs_frame (saveOff S.length) R 0 (fSave₁ S R s) (by omega)
  have f₀ : Frame [below s.sp (frameDS S.length R.length)] s.mem (fSave₁ S R s).mem :=
    Frame.write (Frame.refl _ _) (List.mem_singleton_self _) _ (fslot_contains hF s (by omega))
  refine Frame.trans f₀ (Frame.trans (Frame.sub f₁ fun r hr => ?_) (Frame.sub f fun r hr => ?_))
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base (s.sp - BitVec.ofNat 64 (frameDS S.length R.length)) (by omega)⟩
  · simp only [List.mem_singleton] at hr; subst hr
    rw [fSave₂_sp]
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base (s.sp - BitVec.ofNat 64 (frameDS S.length R.length)) (by omega)⟩

theorem fSave_read {off : Nat} (h₁ : 8 * S.length ≤ off) (h₂ : off + 8 ≤ frameDS S.length R.length) :
    (fSave S R s).mem.read (fslot (frameDS S.length R.length) s off) 8 =
      (fSave₂ S R s).mem.read (fslot (frameDS S.length R.length) s off) 8 := by
  have f := putS_frame S 0 (fSave₂ S R s) (by omega)
  rw [fSave₂_sp] at f
  exact f.read (r := ⟨fslot (frameDS S.length R.length) s off, 8⟩) (Region.contains_self _ _)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (Offset.disjoint _ (.inl (by omega)) (by omega) (by omega)).symm) (by decide)

theorem fSave_read0 :
    (fSave S R s).mem.read (fslot (frameDS S.length R.length) s (saveOff S.length)) 8 = s.gpr .x30 := by
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  rw [fSave_read hF s (by omega) (by omega)]
  have f₁ := sRegs_frame (saveOff S.length) R 0 (fSave₁ S R s) (by omega)
  rw [show (fSave₂ S R s).mem = _ from rfl, fSave₂,
    f₁.read (r := ⟨fslot (frameDS S.length R.length) s (saveOff S.length), 8⟩) (Region.contains_self _ _)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (.inl (by omega)) (by omega) (by omega)) (by decide)]
  show (s.mem.write _ 8 _).read _ 8 = _
  rw [read_write_self]

theorem fSave_readR (hn : (R.map (·.2)).Nodup) {k : Nat} (hk : k < R.length) :
    (fSave S R s).mem.read (fslot (frameDS S.length R.length) s (saveOff S.length + 8 + 8 * k)) 8 =
      laneOf s (R[k]).2 0 := by
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  rw [fSave_read hF s (by omega) (by omega)]
  have := sRegs_read (saveOff S.length) R 0 (fSave₁ S R s) hn (by omega) k hk
  rw [Nat.zero_add] at this
  exact this

end

/-! ## The caller's contract -/

/-- The public data under `A.withFns fns`: that under `A`, and the functions' addresses. -/
theorem pub_fnsA {sig : Sig} {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {st : Nat}
    {f : String} {fs : List String} {s₁ s₂ : State}
    (h : (sig.contract (A.withFns (f :: fs)) pre post wa st leak).pub s₁ s₂) :
    (sig.contract A pre post wa st leak).pub s₁ s₂ ∧ ∀ g ∈ f :: fs, s₁.syms g = s₂.syms g := by
  simp only [Sig.contract, Abi.withFns] at h ⊢
  revert h
  split
  · exact fun h => h.elim
  · intro h
    cases leak with
    | none => exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    | some g => exact ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩

/-- The public data under `A.withFns fns`, from that under `A` and the functions' addresses. -/
theorem pub_fnsA_mk {sig : Sig} {wa : Bool} {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {st : Nat}
    {f : String} {fs : List String} {s₁ s₂ : State}
    (h : (sig.contract A pre post wa st leak).pub s₁ s₂) (hn : ∀ g ∈ f :: fs, s₁.syms g = s₂.syms g) :
    (sig.contract (A.withFns (f :: fs)) pre post wa st leak).pub s₁ s₂ := by
  simp only [Sig.contract, Abi.withFns] at h ⊢
  revert h
  split
  · exact fun h => h.elim
  · intro h
    cases leak with
    | none => exact ⟨⟨h.1, hn⟩, h.2⟩
    | some f => exact ⟨⟨⟨h.1.1, hn⟩, h.1.2⟩, h.2⟩

/-- A contract under `A.withFns` is satisfiable where that under `A` is. -/
theorem sat_fnsA {sig : Sig} {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {st : Nat}
    {f : String} {fs : List String} (h : ∃ s, (sig.contract A pre post wa st leak).pre s) :
    ∃ s, (sig.contract (A.withFns (f :: fs)) pre post wa st leak).pre s := h

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack F : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

theorem f_sp (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true) (hF : 0 < F)
    {s : State} (hs : (sig.contract abi pre post wa (stack + F) leak).pre s) : stack + F ≤ s.sp.toNat := by
  rw [pre_regs' hk hl] at hs
  rcases hs.1 with h | h <;> omega_using [h, hF]

theorem f_below (hF : 0 < F) (s : State) : below s.sp (stack + F) ∈ stackBelow s.sp (stack + F) := by
  rw [stackBelow_pos _ (by omega_using [hF])]; exact List.mem_singleton_self _

/-- The buffers lie apart from the stack below `sp` that the caller's
contract reserves. -/
theorem f_out (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true) (hF : 0 < F)
    {s : State} (hs : (sig.contract abi pre post wa (stack + F) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), b.1.Disjoint (below s.sp F) := by
  rw [pre_regs' hk hl] at hs
  obtain ⟨-, -, -, -, hres, -, -⟩ := hs
  intro b hb
  exact (Region.Disjoint.symm (hres _ (f_below hF s) b hb)).sub_right
    (Offset.sub_below _ (by omega_using []) (by omega_using []))

/-- So do the writable regions. -/
theorem f_outW (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true) (hF : 0 < F)
    {s : State} (hs : (sig.contract abi pre post wa (stack + F) leak).pre s) :
    ∀ x ∈ s.wr, x.Disjoint (below s.sp F) := by
  have hout := f_out hk hl hF hs
  rw [pre_regs' hk hl] at hs
  intro x hx
  rw [hs.2.2.1] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  exact hout b (List.mem_filter.mp hb).1

end

section
variable {sig : Sig} {c₀ : String × List (BitVec 64)} {cs K : List (String × List (BitVec 64))}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {S : List String} {R : List (String × VReg)}

/-- The state the function runs from, with the permissions of its contract:
after the call. -/
def fInner (S : List String) (R : List (String × VReg)) (s : State) : State := (fSave S R s).callEntry.withRegions s.rd s.wr

/-- `fInner`, with the addresses in the frame readable too. -/
def fEntry (S : List String) (R : List (String × VReg)) (s : State) : State :=
  (fSave S R s).callEntry.withRegions (⟨s.sp - BitVec.ofNat 64 (frameDS S.length R.length), 8 * S.length⟩ :: s.rd) s.wr

theorem putS_withRegions (rd wr : List Region) : ∀ (L : List String) (i : Nat) (w : State),
    putS i L (w.withRegions rd wr) = (putS i L w).withRegions rd wr
  | [], _, _ => rfl
  | m :: L, i, w => putS_withRegions rd wr L (i + 1) (putStep i m w)

theorem sRegs_withRegions (o : Nat) (rd wr : List Region) : ∀ (L : List (String × VReg)) (i : Nat) (w : State),
    sRegs o i L (w.withRegions rd wr) = (sRegs o i L w).withRegions rd wr
  | [], _, _ => rfl
  | (n, v) :: L, i, w => sRegs_withRegions o rd wr L (i + 1) (regStep o i n v w)

theorem fSave_withRegions (s : State) (rd : List Region) :
    fSave S R (s.withRegions rd s.wr) = (fSave S R s).withRegions rd (fSave S R s).wr := by
  have h₂ : fSave₂ S R (s.withRegions rd s.wr) = (fSave₂ S R s).withRegions rd
      (⟨s.sp - BitVec.ofNat 64 (frameDS S.length R.length), frameDS S.length R.length⟩ :: s.wr) :=
    sRegs_withRegions _ rd _ R 0 (fSave₁ S R s)
  rw [fSave_wr, fSave, h₂, putS_withRegions]
  rfl

theorem fInner_withRegions (s : State) (rd : List Region) :
    fInner S R (s.withRegions rd s.wr) = (fInner S R s).withRegions rd s.wr := by
  simp only [fInner, fSave_withRegions]; rfl

theorem fInner_gpr (s : State) {q : Reg} (h : q ∉ linkRegs) : (fInner S R s).gpr q = s.gpr q := by
  rw [fInner, State.withRegions_gpr, State.callEntry_gpr _ h]
  exact fSave_gpr S R s (fun e => h (by rw [e]; decide))

theorem fInner_sp (s : State) : (fInner S R s).sp = s.sp - BitVec.ofNat 64 (frameDS S.length R.length) :=
  fSave_sp S R s
theorem fInner_mem (s : State) : (fInner S R s).mem = (fSave S R s).mem := rfl
theorem fInner_rd (s : State) : (fInner S R s).rd = s.rd := rfl
theorem fInner_wr (s : State) : (fInner S R s).wr = s.wr := rfl
theorem fInner_syms (s : State) : (fInner S R s).syms = s.syms := fSave_syms S R s

theorem regArgs_fInner (s : State) : regArgs sig (fInner S R s) = regArgs sig s :=
  List.map_congr_left fun q hq => fInner_gpr s (argRegs_not_link q (List.mem_of_mem_take hq))

/-- The entry's memory is the caller's in the buffers. -/
theorem f_agree (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096) {s : State} {rd : List Region}
    (hs : (sig.contract abi pre post wa (stack + frameDS S.length R.length) leak).pre (s.withRegions rd s.wr)) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ x, b.1.Contains x 1 → (fInner S R s).mem x = s.mem x :=
  fun b hb x hx => fSave_frame hF s x fun R hR hc => by
    simp only [List.mem_singleton] at hR; subst hR
    exact f_out (s := s.withRegions rd s.wr) hk hl (frameDS_pos _ _) hs b hb x hx hc

/-- The caller's precondition gives the function's at its entry. -/
theorem f_bodyPre (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract abi pre post wa (stack + frameDS S.length R.length) leak).pre s) :
    (sig.contract abi pre post wa stack leak).pre (fInner S R s) := by
  have hF0 := frameDS_pos S.length R.length
  have hsb := f_sp hk hl hF0 hs
  have hag := f_agree (s := s) (rd := s.rd) hk hl hF hs
  rw [pre_regs' hk hl] at hs
  obtain ⟨-, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
  refine (pre_regs' hk hl).mpr ?_
  rw [regArgs_fInner, fInner_sp, fInner_rd, fInner_wr]
  refine ⟨.inr ?_, hrd, hwr, hpw, ?_, hnw, ?_⟩
  · rw [toNat_sub_ofNat' (by omega_using [hsb])]; omega_using [hsb]
  · intro x hx a ha
    rcases Nat.eq_zero_or_pos stack with h0 | h0
    · subst h0; simp [stackBelow] at hx
    · rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
      exact (hres _ (f_below hF0 s) a ha).sub_left (below_below _ (frameDS S.length R.length) stack)
  · exact hpre _ _ _ (regArgs_length sig s hk) (fun b hb x hx => (hag b hb x hx).symm) hpr

/-- The caller's public data is the function's at its entry. -/
theorem f_bodyPub (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096) {s₁ s₂ : State} {rd₁ rd₂ : List Region}
    (h₁ : (sig.contract abi pre post wa (stack + frameDS S.length R.length) leak).pre (s₁.withRegions rd₁ s₁.wr))
    (h₂ : (sig.contract abi pre post wa (stack + frameDS S.length R.length) leak).pre (s₂.withRegions rd₂ s₂.wr))
    (hp : (sig.contract abi pre post wa (stack + frameDS S.length R.length) leak).pub s₁ s₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    (sig.contract abi pre post wa stack leak).pub (fInner S R s₁) (fInner S R s₂) := by
  have ag₁ : ∀ b ∈ Sig.bufs sig.params (regArgs sig s₁), ∀ x, b.1.Contains x 1 →
      (fInner S R s₁).mem x = s₁.mem x := f_agree (rd := rd₁) hk hl hF h₁
  have ag₂ : ∀ b ∈ Sig.bufs sig.params (regArgs sig s₂), ∀ x, b.1.Contains x 1 →
      (fInner S R s₂).mem x = s₂.mem x := f_agree (rd := rd₂) hk hl hF h₂
  rw [pub_regs hk] at hp ⊢
  obtain ⟨⟨⟨hsp, hdit⟩, hlk⟩, hpa, -⟩ := hp
  rw [regArgs_fInner, regArgs_fInner, fInner_sp, fInner_sp, hsp]
  refine ⟨⟨⟨rfl, (fSave_dit S R s₁).trans (hdit.trans (fSave_dit S R s₂).symm)⟩, ?_⟩, hpa, fun R hR => ?_⟩
  · cases leak with
    | none => trivial
    | some f =>
      show Curry.apply _ f (regArgs sig s₁) (fInner S R s₁).mem =
        Curry.apply _ f (regArgs sig s₂) (fInner S R s₂).mem
      rw [hleak _ _ _ (regArgs_length sig s₁ hk) ag₁, hleak _ _ _ (regArgs_length sig s₂ hk) ag₂]
      exact hlk
  · rw [Sig.descs_of_noLists 64 _ _ hl] at hR
    exact absurd hR List.not_mem_nil

/-- `abi.withConsts K`, for any list of tables: the calling convention itself
for none (`abiK_nil`). -/
def abiK (K : List (String × List (BitVec 64))) : Abi isa :=
  { abi with
    rd := fun s => s.rd.take (s.rd.length - K.length)
    wf := fun ws n s => abi.wf ws n s ∧ ConstsOk K n s
    pub := fun s₁ s₂ => abi.pub s₁ s₂ ∧ ∀ c ∈ K, s₁.syms c.1 = s₂.syms c.1 }

/-- `pre_consts` for any list of tables. -/
theorem pre_constsL {K : List (String × List (BitVec 64))} {st : Nat} {s : State} :
    (sig.contract (abiK K) pre post wa st leak).pre s ↔
      (sig.contract abi pre post wa st leak).pre (stripConsts K s) ∧ ConstsOk K st s := by
  dsimp only [Sig.contract, abiK]
  cases h : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
  | none => simp
  | some vals =>
    dsimp only
    rw [args_stripConsts h]
    constructor
    · rintro ⟨⟨hw, hd, hh, ht⟩, hrd, hwr, hpw, hres, hnw, hpr⟩
      exact ⟨⟨hw, hrd, hwr, hpw, hres, hnw, hpr⟩, hd, hh, ht⟩
    · rintro ⟨⟨hw, hrd, hwr, hpw, hres, hnw, hpr⟩, hd, hh, ht⟩
      exact ⟨⟨hw, hd, hh, ht⟩, hrd, hwr, hpw, hres, hnw, hpr⟩

/-- `post_consts` for any list of tables. -/
theorem post_constsL {K : List (String × List (BitVec 64))} {st : Nat} {s s' : State} :
    (sig.contract (abiK K) pre post wa st leak).post s s' ↔
      (sig.contract abi pre post wa st leak).post s s' := Iff.rfl

/-- `pub_consts` for any list of tables. -/
theorem pub_constsL {K : List (String × List (BitVec 64))} {st : Nat} {s₁ s₂ : State} :
    (sig.contract (abiK K) pre post wa st leak).pub s₁ s₂ ↔
      (sig.contract abi pre post wa st leak).pub s₁ s₂ ∧ ∀ c ∈ K, s₁.syms c.1 = s₂.syms c.1 := by
  dsimp only [Sig.contract, abiK]
  generalize abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = o
  cases o with
  | none => simp
  | some vals =>
    cases leak with
    | none =>
      constructor
      · rintro ⟨⟨hp, hs⟩, ha, hd⟩; exact ⟨⟨hp, ha, hd⟩, hs⟩
      · rintro ⟨⟨hp, ha, hd⟩, hs⟩; exact ⟨⟨hp, hs⟩, ha, hd⟩
    | some f =>
      constructor
      · rintro ⟨⟨⟨hp, hs⟩, hl⟩, ha, hd⟩; exact ⟨⟨⟨hp, hl⟩, ha, hd⟩, hs⟩
      · rintro ⟨⟨⟨hp, hl⟩, ha, hd⟩, hs⟩; exact ⟨⟨⟨hp, hs⟩, hl⟩, ha, hd⟩

/-- Contracts with the same parts are the same. -/
theorem contract_ext {k k' : Contract isa} (h₁ : k.pre = k'.pre) (h₂ : k.post = k'.post) (h₃ : k.pub = k'.pub)
    (h₄ : k.retExt = k'.retExt) : k = k' := by
  cases k; cases k'; cases h₁; cases h₂; cases h₃; cases h₄; rfl

/-- A contract under `abiK []` is the one under `abi`. -/
theorem abiK_nil (st : Nat) :
    sig.contract (abiK []) pre post wa st leak = sig.contract abi pre post wa st leak := by
  have h₁ : (sig.contract (abiK []) pre post wa st leak).pre = (sig.contract abi pre post wa st leak).pre := by
    funext s
    refine propext (pre_constsL.trans ?_)
    rw [show stripConsts [] s = s by simp [stripConsts, State.withRegions]]
    exact ⟨fun h => h.1, fun h => ⟨h, by simp [Abi.constRegions], fun _ hc => (List.not_mem_nil hc).elim,
      fun _ ht => (List.not_mem_nil ht).elim, fun _ ht => (List.not_mem_nil ht).elim⟩⟩
  have h₂ : (sig.contract (abiK []) pre post wa st leak).pub = (sig.contract abi pre post wa st leak).pub := by
    funext s t
    exact propext (pub_constsL.trans ⟨fun h => h.1, fun h => ⟨h, fun _ hc => (List.not_mem_nil hc).elim⟩⟩)
  exact contract_ext h₁ rfl h₂ rfl

/-- What `abi.withConsts` says of the tables holds at the function's entry. -/
theorem constsOk_fInner (hF : frameDS S.length R.length < 4096) {s : State}
    (hsb : stack + frameDS S.length R.length ≤ s.sp.toNat)
    (hc : ConstsOk K (stack + frameDS S.length R.length) s) : ConstsOk K stack (fInner S R s) := by
  obtain ⟨hd, hh, ht, hal⟩ := hc
  have hF0 := frameDS_pos S.length R.length
  have hR : below s.sp (stack + frameDS S.length R.length) ∈ abi.reserved (stack + frameDS S.length R.length) s :=
    reserved_below (by omega_using [hF0]) s
  have hK : constRegs K (fInner S R s) = constRegs K s := by
    unfold constRegs; rw [fInner_syms]
  refine ⟨by rw [hK]; exact hd, ?_, ?_, by rw [hK]; exact hal⟩
  · intro c hc i hi
    have htc : (⟨s.syms c.1, 8 * c.2.length⟩ : Region) ∈ constRegs K s :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    have hfr : Frame [below s.sp (frameDS S.length R.length)] s.mem (fInner S R s).mem := fSave_frame hF s
    have hb : (s.syms c.1).toNat + 8 * c.2.length ≤ 2 ^ 64 := (ht _ htc).1
    show (fInner S R s).mem.readW ((fInner S R s).syms c.1 + BitVec.ofNat 64 (8 * i)) 64 = c.2.getD i 0
    rw [fInner_syms, hfr.readW (r := ⟨s.syms c.1, 8 * c.2.length⟩)
      (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hb]))
      (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact ((ht _ htc).2.2 _ hR).sub_right (below_sub (by omega_using []) (by omega_using [hsb])))
      (by decide)]
    exact hh c hc i hi
  · intro t ht'
    have ht'' : t ∈ constRegs K s := hK ▸ ht'
    refine ⟨(ht t ht'').1, (ht t ht'').2.1, fun q hq => ?_⟩
    have hq' : q ∈ stackBelow (s.sp - BitVec.ofNat 64 (frameDS S.length R.length)) stack := by
      rw [← fInner_sp s]; exact hq
    rcases Nat.eq_zero_or_pos stack with h0 | h0
    · subst h0; simp [stackBelow] at hq'
    · rw [stackBelow_pos _ h0, List.mem_singleton] at hq'; subst hq'
      exact ((ht t ht'').2.2 _ hR).sub_right (below_below _ (frameDS S.length R.length) stack)

theorem stripConsts_fInner (K : List (String × List (BitVec 64))) (s : State) :
    stripConsts K (fInner S R s) = fInner S R (stripConsts K s) :=
  (fInner_withRegions s _).symm

/-- The contract of the function, its callees' addresses in the registers `R`
gives and in the frame. -/
abbrev coreS (S : List String) (R : List (String × VReg)) (k : Contract isa) : Contract isa :=
  Contract.dS S (Contract.dL R k)

/-- `Contract.dL` of one function, by `d8`. -/
theorem Verified.dL_of_d8 {n : String} {c : Prog isa} {k : Contract isa}
    (h : Verified target c (Contract.d8 n k)) : Verified target c (Contract.dL [(n, .v8)] k) := by
  obtain ⟨hok, hct, hs⟩ := h
  refine ⟨fun s ⟨hp, hd⟩ => hok s ⟨hp, (D8_iff n s).mpr hd⟩, fun s₁ s₂ t₁ t₂ u₁ u₂ ⟨p₁, d₁⟩ ⟨p₂, d₂⟩ ⟨hp, hy⟩ =>
    hct s₁ s₂ t₁ t₂ u₁ u₂ ⟨p₁, (D8_iff n s₁).mpr d₁⟩ ⟨p₂, (D8_iff n s₂).mpr d₂⟩
      ⟨hp, hy (n, .v8) (List.mem_singleton_self _)⟩, ?_⟩
  obtain ⟨s, hp, hd⟩ := hs
  exact ⟨s, hp, (D8_iff n s).mp hd⟩

theorem f_bodyPreL (hn : (R.map (·.2)).Nodup) (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre s) :
    (coreS S R (sig.contract (abiK K) pre post wa stack leak)).pre (fEntry S R s) := by
  have hF0 := frameDS_pos S.length R.length
  obtain ⟨hs₀, hc⟩ := pre_constsL.mp hs
  have hsb : stack + frameDS S.length R.length ≤ s.sp.toNat := f_sp (s := stripConsts K s) hk hl hF0 hs₀
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  refine ⟨?_, ⟨pre_constsL.mpr ⟨?_, constsOk_fInner hF hsb hc⟩, ?_⟩, ?_, ?_, fun _ => ?_, fun i hi => ?_⟩
  · show some _ = some _
    rw [show (fEntry S R s).sp = _ from fSave_sp S R s]
  · show (sig.contract abi pre post wa stack leak).pre (stripConsts K (fInner S R s))
    rw [stripConsts_fInner]
    exact f_bodyPre hk hl hF hpre hs₀
  · exact fSave_DL S R s hn
  · rw [show (fEntry S R s).sp = _ from fSave_sp S R s, toNat_sub_ofNat' (by omega_using [hsb])]
    have := s.sp.isLt
    omega_using [hsb, hg, hg', this]
  · intro r hr
    rw [show (fEntry S R s).sp = _ from fSave_sp S R s]
    exact ((f_outW (s := stripConsts K s) hk hl hF0 hs₀ r hr).symm).sub_left
      (Offset.sub_base _ (by omega_using [hg, hg']))
  · rw [show (fEntry S R s).sp = _ from fSave_sp S R s, BitVec.add_zero]
    exact List.mem_cons_self ..
  · rw [show (fEntry S R s).sp = _ from fSave_sp S R s, show (fEntry S R s).syms = _ from fSave_syms S R s,
      Nat.zero_add]
    have := putS_read S 0 (fSave₂ S R s) (by omega_using [hg, hg', hF]) i hi
    rw [Nat.zero_add, fSave₂_sp, show (fSave₂ S R s).syms = s.syms from sRegs_syms _ R 0 _] at this
    exact this

/-- `f_bodyPreL` under `abi.withConsts`. -/
theorem f_bodyPreK (hn : (R.map (·.2)).Nodup) (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + frameDS S.length R.length) leak).pre s) :
    (coreS S R (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak)).pre (fEntry S R s) :=
  f_bodyPreL hn hk hl hF hpre hs

/-- `f_bodyPreL` under `abi`. -/
theorem f_bodyPre0 (hn : (R.map (·.2)).Nodup) (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract abi pre post wa (stack + frameDS S.length R.length) leak).pre s) :
    (coreS S R (sig.contract abi pre post wa stack leak)).pre (fEntry S R s) := by
  rw [← abiK_nil] at hs ⊢
  exact f_bodyPreL hn hk hl hF hpre hs

theorem f_bodyPubL {f : String} {fs : List String} (hfs : R.map (·.1) ++ S = f :: fs)
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096) {s₁ s₂ : State}
    (h₁ : (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre s₁)
    (h₂ : (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre s₂)
    (hp : (sig.contract ((abiK K).withFns (f :: fs)) pre post wa (stack + frameDS S.length R.length) leak).pub
      s₁ s₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    (coreS S R (sig.contract (abiK K) pre post wa stack leak)).pub
      (fEntry S R s₁) (fEntry S R s₂) := by
  obtain ⟨hp', hn⟩ := pub_fnsA hp
  rw [← hfs] at hn
  obtain ⟨hp₀, hsy⟩ := pub_constsL.mp hp'
  have hsp : s₁.sp = s₂.sp := ((pub_regs hk).mp hp₀).1.1.1
  refine ⟨⟨pub_constsL.mpr ⟨f_bodyPub hk hl hF (pre_constsL.mp h₁).1 (pre_constsL.mp h₂).1 hp₀ hleak, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro c hc
    show (fInner S R s₁).syms _ = (fInner S R s₂).syms _
    rw [fInner_syms, fInner_syms]; exact hsy c hc
  · intro p hp
    show (fInner S R s₁).syms _ = (fInner S R s₂).syms _
    rw [fInner_syms, fInner_syms]; exact hn _ (List.mem_append_left _ (List.mem_map_of_mem hp))
  · show (fSave S R s₁).sp = (fSave S R s₂).sp
    rw [fSave_sp, fSave_sp, hsp]
  · intro m hm
    show (fSave S R s₁).syms _ = (fSave S R s₂).syms _
    rw [fSave_syms, fSave_syms]; exact hn m (List.mem_append_right _ hm)

/-- What the run of the function leaves, from the caller's state `s`. -/
def AfterF (sig : Sig) (post : sig.Post abi.ptrBits) (S : List String) (R : List (String × VReg))
    (s c : State) : Prop :=
  c.wr = ⟨s.sp - BitVec.ofNat 64 (frameDS S.length R.length), frameDS S.length R.length⟩ :: s.wr ∧
  c.sp = s.sp - BitVec.ofNat 64 (frameDS S.length R.length) ∧
  (∀ q ∈ preserved, q ≠ .x30 → c.gpr q = s.gpr q) ∧
  (∀ q ∈ preservedV, (∀ p ∈ R, p.2 ≠ q) → (c.v q).extractLsb' 0 64 = (s.v q).extractLsb' 0 64) ∧
  c.mem.read (fslot (frameDS S.length R.length) s (saveOff S.length)) 8 = s.gpr .x30 ∧
  (∀ k (h : k < R.length), c.mem.read (fslot (frameDS S.length R.length) s (saveOff S.length + 8 + 8 * k)) 8 =
    laneOf s (R[k]).2 0) ∧
  Curry.apply (sig.words abi.ptrBits) post (regArgs sig s) s.mem c.mem ((c.gpr .x0).setWidth _)

theorem covers_fEntry (s : State) :
    Covers (⟨s.sp - BitVec.ofNat 64 (frameDS S.length R.length), 8 * S.length⟩ :: s.rd ++ s.wr)
      ((fSave S R s).rd ++ (fSave S R s).wr) ∧ Covers s.wr (fSave S R s).wr := by
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  rw [fSave_rd, fSave_wr]
  refine ⟨fun a k ⟨r, hr, hc⟩ => ?_, Covers.of_mem fun x hx => List.mem_cons_of_mem _ hx⟩
  simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | hr | hr
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_trans hc (by show 8 * S.length ≤ frameDS S.length R.length; omega_using [hg, hg'])⟩
  · exact ⟨r, List.mem_append_left _ hr, hc⟩
  · exact ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hc⟩

/-- The call of the function, from a caller's state `s` whose precondition holds. -/
theorem f_body_wp {name : String} {body : Prog isa} (hn : (R.map (·.2)).Nodup)
    (hv : ∀ s, (coreS S R (sig.contract (abiK K) pre post wa stack leak)).pre s →
      ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
        (coreS S R (sig.contract (abiK K) pre post wa stack leak)).post s s')
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096) (hd : 16 * body.aarch64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    {s : State} (hs : (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre s) :
    WP isa (.call name body) (fSave S R s) (AfterF sig post S R s) := by
  have hF0 := frameDS_pos S.length R.length
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  have hs₀ := (pre_constsL.mp hs).1
  have hsb : stack + frameDS S.length R.length ≤ s.sp.toNat := f_sp (s := stripConsts K s) hk hl hF0 hs₀
  have hag : ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ x, b.1.Contains x 1 →
      (fInner S R s).mem x = s.mem x := f_agree (rd := (stripConsts K s).rd) hk hl hF hs₀
  have hap : ∀ x ∈ s.wr ++ [below (s.sp - BitVec.ofNat 64 (frameDS S.length R.length)) (16 * body.aarch64Depth)],
      (below s.sp (frameDS S.length R.length)).Disjoint x := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact (f_outW (s := stripConsts K s) hk hl hF0 hs₀ x hx).symm
    · simp only [List.mem_singleton] at hx; subst hx
      exact Offset.base_disjoint_below _ (by omega_using [hd, hsb, hF])
  refine WP.callFV (k := coreS S R (sig.contract (abiK K) pre post wa stack leak)) hv
    (rd := ⟨s.sp - BitVec.ofNat 64 (frameDS S.length R.length), 8 * S.length⟩ :: s.rd) (wr := s.wr)
    (f_bodyPreL hn hk hl hF hpre hs) (covers_fEntry s).1 (covers_fEntry s).2 ?_ (by omega_using [hd, hsb])
  intro c _ hwr hsp hfr hcs hv' hq
  rw [fSave_sp] at hfr hsp
  rw [fSave_wr] at hwr
  refine ⟨hwr, hsp, fun q hq hq30 => (hcs q hq hq30).trans (fSave_gpr S R s (fun e => by subst e; simp [preserved] at hq)),
    fun q hq hq8 => (hv' q hq).trans (by rw [fSave_v S R s hq8]), ?_, fun k hk => ?_, ?_⟩
  · rw [hfr.read (fslot_contains hF s (by omega_using [hg'])) hap (by decide), fSave_read0 hF]
  · rw [hfr.read (fslot_contains hF s (by omega_using [hg', hk])) hap (by decide), fSave_readR hF s hn]
  · have hq' : (sig.contract abi pre post wa stack leak).post (fInner S R s) (c.withRegions s.rd s.wr) :=
      (post_constsL (K := K)).mp hq
    rw [post_regs hk, regArgs_fInner, fInner_mem, State.withRegions_mem, State.withRegions_gpr] at hq'
    exact hpost _ _ _ _ _ (regArgs_length sig s hk) (fun b hb x hx => hag b hb x hx) hq'

/-- **Code verified against `coreS S R`** of a contract under
`abiK K` with `stack` bytes of stack, for a function
whose arguments are all in registers, is verified against the contract
under `(abiK K).withFns (f :: fs)`, the functions of `R`
and `S`, with `frameDS` more bytes
when called by `entryS S R`. The precondition must read the memory on entry
(`hpre`), and the postcondition the memory on entry and on return
(`hpost`, `hpostR`), only within the function's buffers. -/
theorem Verified.entryL {name : String} {body : Prog isa} {f : String} {fs : List String}
    (hfs : R.map (·.1) ++ S = f :: fs) (hn : (R.map (·.2)).Nodup)
    (h : Verified target body (coreS S R (sig.contract (abiK K) pre post wa stack leak)))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096) (hd : 16 * body.aarch64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (Sig.bufs sig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract ((abiK K).withFns (f :: fs)) pre post wa
      (stack + frameDS S.length R.length) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (Impl.Sha3.AArch64.entryS S R name body)
      (sig.contract ((abiK K).withFns (f :: fs)) pre post wa (stack + frameDS S.length R.length) leak) := by
  have hF0 := frameDS_pos S.length R.length
  obtain ⟨hg, hg'⟩ := frameDS_ge S.length R.length
  have hm := saveOff_mod S.length
  have hbody : ∀ s, (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre s →
      WP isa (.call name body) (fSave S R s) (AfterF sig post S R s) :=
    fun s hs => f_body_wp hn h.1 hk hl hF hd hpre hpost hs
  have hlv : ∀ {σ c : State}, AfterF sig post S R σ c →
      execBlock isa (leaveDS R S.length) c = some (dRestore R S.length c,
        rTrace (saveOff S.length) (σ.sp - BitVec.ofNat 64 (frameDS S.length R.length)) 0 R ++
          ([.addr (fslot (frameDS S.length R.length) σ (saveOff S.length))] : List Leak)) := fun {σ c} hc => by
    obtain ⟨hw, hp, -⟩ := hc
    rw [leaveDS_run hF (fun off h => by rw [hw, hp]; exact fslot_in hF c.rd σ h), hp]
  refine ⟨fun s hs => ?_, ?_, hsat⟩
  · have hs' : (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre s := hs
    have hs₀ := (pre_constsL.mp hs').1
    have hsb : stack + frameDS S.length R.length ≤ s.sp.toNat := f_sp (s := stripConsts K s) hk hl hF0 hs₀
    have hout := f_out (s := stripConsts K s) hk hl hF0 hs₀
    have hpw : (Sig.bufs sig.params (regArgs sig s)).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) :=
      ((pre_regs' hk hl).mp hs₀).2.2.2.1
    have w : WP isa (Impl.Sha3.AArch64.entryS S R name body) s fun g =>
        abiPreserved s g ∧ (sig.contract abi pre post wa (stack + frameDS S.length R.length) leak).post s g := by
      refine WP.alloc ⟨hF0, hF, frameDS_mod16 _ _⟩ (by omega_using [hsb]) ?_
      refine WP.seq (WP.block ⟨_, enterS_run hF s, ?_⟩)
      refine WP.seq (WP.mono (hbody s hs') fun c hc => ?_)
      refine WP.block ⟨_, hlv hc, ?_⟩
      obtain ⟨hwrc, hspc, hcs, hvc, h0, h8, hq⟩ := hc
      intro m u f
      refine ⟨⟨fun q hq => ?_, ?_, fun q hq => ?_⟩, ?_⟩
      · show (dRestore R S.length c).gpr q = s.gpr q
        by_cases hq30 : q = .x30
        · subst hq30; rw [dRestore_x30, hspc]; exact h0
        · rw [dRestore_gpr (fun e => by subst e; simp [preserved] at hq) hq30]
          exact hcs q hq hq30
      · show (dRestore R S.length c).sp + BitVec.ofNat 64 (frameDS S.length R.length) = s.sp
        rw [dRestore_sp, hspc, BitVec.sub_add_cancel]
      · show ((dRestore R S.length c).v q).extractLsb' 0 64 = (s.v q).extractLsb' 0 64
        by_cases hq8 : ∀ p ∈ R, p.2 ≠ q
        · rw [dRestore_v hq8]; exact hvc q hq hq8
        · simp only [ne_eq, Classical.not_forall, Classical.not_not] at hq8
          obtain ⟨p, hp, rfl⟩ := hq8
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
          rw [dRestore_lane hn hk, hspc]; exact h8 k hk
      · rw [post_regs hk]
        show Curry.apply _ post (regArgs sig s) s.mem m (((dRestore R S.length c).gpr .x0).setWidth _)
        rw [dRestore_gpr (by decide) (by decide)]
        refine hpostR _ _ c.mem _ _ (regArgs_length sig s hk) hpw (fun b hb x hx => ?_) hq
        refine Eq.trans (congrFun (rRegs_mem (saveOff S.length) R 0 c).symm x) (f x fun R hR hc => ?_).symm
        simp only [List.mem_singleton] at hR; subst hR
        exact hout b hb x hx hc
    obtain ⟨t, g, he, habi, hq⟩ := w
    exact ⟨t, g, he, habi, (post_constsL (K := K)).mpr hq⟩
  · refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.alloc (R := fun _ _ => True) ?_)
    refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
    by_cases hP0 :
        (sig.contract ((abiK K).withFns (f :: fs)) pre post wa (stack + frameDS S.length R.length) leak).pre σ₁ ∧
        (sig.contract ((abiK K).withFns (f :: fs)) pre post wa (stack + frameDS S.length R.length) leak).pre σ₂ ∧
        (sig.contract ((abiK K).withFns (f :: fs)) pre post wa (stack + frameDS S.length R.length) leak).pub σ₁ σ₂
    swap
    · exact RelCT.of_false fun a b hab => hP0 hab.1
    obtain ⟨h₁, h₂, hp⟩ := hP0
    have h₁' : (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre σ₁ := h₁
    have h₂' : (sig.contract (abiK K) pre post wa (stack + frameDS S.length R.length) leak).pre σ₂ := h₂
    have hp₀ := (pub_constsL.mp (pub_fnsA hp).1).1
    have hsp12 : σ₁.sp = σ₂.sp := ((pub_regs hk).mp hp₀).1.1.1
    refine RelCT.mono (P := fun a b => a = allocated (frameDS S.length R.length) σ₁ ∧ b = allocated (frameDS S.length R.length) σ₂)
      ?_ (fun a b hab => hab.2) (fun _ _ h => h)
    refine RelCT.seq (R := fun a b => a = fSave S R σ₁ ∧ b = fSave S R σ₂) (RelCT.block_of fun a b hab => ?_) ?_
    · obtain ⟨rfl, rfl⟩ := hab
      refine ⟨_, _, _, enterS_run hF σ₁, ?_, rfl, rfl⟩
      rw [enterS_run hF σ₂]; simp only [fslot, hsp12]
    refine RelCT.seq (R := fun c₁ c₂ => AfterF sig post S R σ₁ c₁ ∧
      AfterF sig post S R σ₂ c₂) ?_ ?_
    · refine RelCT.mono (RelCT.wp (F₁ := AfterF sig post S R σ₁)
        (F₂ := AfterF sig post S R σ₂)
        (RelCT.callEx h.1 h.2.1 fun a b hab => ?_) fun a b hab => ?_) (fun _ _ h => h) (fun _ _ h => h.2)
      · obtain ⟨rfl, rfl⟩ := hab
        exact ⟨_, σ₁.wr, _, σ₂.wr, f_bodyPreL hn hk hl hF hpre h₁', f_bodyPreL hn hk hl hF hpre h₂',
          f_bodyPubL hfs hk hl hF h₁' h₂' hp hleak, (covers_fEntry σ₁).1, (covers_fEntry σ₁).2,
          (covers_fEntry σ₂).1, (covers_fEntry σ₂).2⟩
      · obtain ⟨rfl, rfl⟩ := hab
        exact ⟨hbody σ₁ h₁', hbody σ₂ h₂'⟩
    · refine RelCT.block_of fun g₁ g₂ hg => ?_
      refine ⟨dRestore R S.length g₁, dRestore R S.length g₂, _, hlv (σ := σ₁) hg.1, ?_, trivial⟩
      rw [hlv (σ := σ₂) hg.2]; simp only [fslot, hsp12]

/-- `Verified.entryL` under `abi.withConsts`. -/
theorem Verified.entryS {name : String} {body : Prog isa} {f : String} {fs : List String}
    (hfs : R.map (·.1) ++ S = f :: fs) (hn : (R.map (·.2)).Nodup)
    (h : Verified target body (coreS S R (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak)))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096) (hd : 16 * body.aarch64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (Sig.bufs sig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa
      (stack + frameDS S.length R.length) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (Impl.Sha3.AArch64.entryS S R name body)
      (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa (stack + frameDS S.length R.length) leak) :=
  Verified.entryL (K := c₀ :: cs) hfs hn h hk hl hF hd hpre hpost hpostR hsat hleak

/-- A contract under `(abiK []).withFns` is the one under `abi.withFns`. -/
theorem abiK_nil_fns (f : String) (fs : List String) (st : Nat) :
    sig.contract ((abiK []).withFns (f :: fs)) pre post wa st leak =
      sig.contract (abi.withFns (f :: fs)) pre post wa st leak := by
  have e := abiK_nil (sig := sig) (pre := pre) (post := post) (wa := wa) (leak := leak) st
  have h₁ : (sig.contract ((abiK []).withFns (f :: fs)) pre post wa st leak).pre =
      (sig.contract (abi.withFns (f :: fs)) pre post wa st leak).pre := by
    show (sig.contract (abiK []) pre post wa st leak).pre = (sig.contract abi pre post wa st leak).pre
    rw [e]
  have h₂ : (sig.contract ((abiK []).withFns (f :: fs)) pre post wa st leak).pub =
      (sig.contract (abi.withFns (f :: fs)) pre post wa st leak).pub := by
    funext s t
    have hp : (sig.contract (abiK []) pre post wa st leak).pub s t = (sig.contract abi pre post wa st leak).pub s t := by
      rw [e]
    exact propext ⟨fun h => let ⟨a, b⟩ := pub_fnsA h; pub_fnsA_mk (hp.mp a) b,
      fun h => let ⟨a, b⟩ := pub_fnsA h; pub_fnsA_mk (hp.mpr a) b⟩
  exact contract_ext h₁ rfl h₂ rfl

/-- `Verified.entryL` under `abi`. -/
theorem Verified.entry0 {name : String} {body : Prog isa} {f : String} {fs : List String}
    (hfs : R.map (·.1) ++ S = f :: fs) (hn : (R.map (·.2)).Nodup)
    (h : Verified target body (coreS S R (sig.contract abi pre post wa stack leak)))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hF : frameDS S.length R.length < 4096) (hd : 16 * body.aarch64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (Sig.bufs sig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract (abi.withFns (f :: fs)) pre post wa
      (stack + frameDS S.length R.length) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (Impl.Sha3.AArch64.entryS S R name body)
      (sig.contract (abi.withFns (f :: fs)) pre post wa (stack + frameDS S.length R.length) leak) := by
  rw [← abiK_nil] at h
  rw [← abiK_nil_fns] at hsat ⊢
  exact Verified.entryL hfs hn h hk hl hF hd hpre hpost hpostR hsat hleak

/-- `Verified.callWipeC'` under `(abi.withConsts (c₀ :: cs)).withFns (f :: fs)`. -/
theorem Verified.callWipeFns {f : String} {fs : List String} {post' : sig.Post abi.ptrBits} {name zname : String}
    {body zcode : Prog isa} {zst : Nat} {ps₁ ps₂ : List (String × Param)} {nm : String} {e : Elem}
    {k n i : Nat}
    (h : Verified target body (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa stack leak))
    (hz : Verified target zcode (Spec.Zeroize.zeroizeContract abi zst))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hps : sig.params = ps₁ ++ (nm, .array true e k) :: ps₂)
    (hi : i = (ps₁.flatMap fun p => p.2.words 64).length)
    (hn : n ≤ k * e.size) (hn16 : n < 2 ^ 16)
    (hd : 16 * body.aarch64Depth ≤ stack) (hzdit : zcode.all (fun i => !i.touchesDit) = true)
    (hzd : 16 * zcode.aarch64Depth ≤ zst) (hzs : zst ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (Sig.bufs sig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sig.params vs, b.1.Disjoint ⟨vs.getD i 0, k * e.size⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hwiped : ∀ vs m m' x, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) post vs m m' x →
      Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
        Curry.apply (sig.words abi.ptrBits) post' vs m m' x)
    (hsat : ∃ s, (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post' wa (stack + 32) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (Impl.CallWipe.AArch64.callWipe (argRegs.getD i .x0) n name body zname zcode)
      (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post' wa (stack + 32) leak) := by
  subst hi
  generalize hr' : argRegs.getD (ps₁.flatMap fun p => p.2.words 64).length .x0 = r
  have hget := cw_get hk hps hr'
  have harr : ∀ s : State, (⟨s.gpr r, k * e.size⟩, true) ∈ Sig.bufs sig.params (regArgs sig s) :=
    cw_arr hk hps hr'
  -- The postcondition reads the memory on return only within the buffers apart from the array.
  have hout : ∀ s, (sig.contract abi pre post wa (stack + 32) leak).pre (stripConsts (c₀ :: cs) s) →
      ∀ m₁ m₂ x, (∀ b ∈ Sig.bufs sig.params (regArgs sig s), b.1.Disjoint ⟨s.gpr r, k * e.size⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post (regArgs sig s) s.mem m₁ x →
        Curry.apply (sig.words abi.ptrBits) post (regArgs sig s) s.mem m₂ x := by
    intro s hs m₁ m₂ x hag hq
    have hpw : (Sig.bufs sig.params (regArgs sig s)).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) :=
      ((pre_regs' hk hl).mp hs).2.2.2.1
    exact hpostOut _ _ _ _ _ (regArgs_length sig s hk) hpw (by rw [hget]; exact hag) hq
  -- The first function's run, from the caller's state.
  have hbody : ∀ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + 32) leak).pre s →
      WP isa (.call name body) (cwSave r s) (AfterBody sig post r stack s) := fun s hs =>
    cw_body_wpOf (rd := (stripConsts (c₀ :: cs) s).rd) h.1 (fun _ _ h => (post_consts (c₀ := c₀) (cs := cs)).mp h) hk hl hd hpost
      (pre_consts.mp hs).1 (cw_bodyPreK hk hl hpre hs)
  refine ⟨fun s hs => ?_, ?_, hsat⟩
  · have hs' : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + 32) leak).pre s := hs
    have hs₀ := (pre_consts.mp hs').1
    obtain ⟨t, g, he, habi, hq, hz0⟩ :=
      cw_wp (r := r) (post := post) (leak := leak) (rd := (stripConsts (c₀ :: cs) s).rd) hz hk hl hzd hzs
        hn hn16 hs₀ (harr s) (hbody s hs') (hout s hs₀)
    refine ⟨t, g, he, habi, ?_⟩
    show (sig.contract abi pre post' wa (stack + 32) leak).post s g
    rw [post_regs hk] at hq ⊢
    exact hwiped _ _ _ _ (regArgs_length sig s hk) hq (by rw [hget]; exact hz0)
  · refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.alloc (R := fun _ _ => True) ?_)
    refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
    by_cases hP0 : (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post' wa (stack + 32) leak).pre σ₁ ∧
        (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post' wa (stack + 32) leak).pre σ₂ ∧
        (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post' wa (stack + 32) leak).pub σ₁ σ₂
    swap
    · exact RelCT.of_false fun a b hab => hP0 hab.1
    obtain ⟨h₁, h₂, hp⟩ := hP0
    have h₁' : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + 32) leak).pre σ₁ := h₁
    have h₂' : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + 32) leak).pre σ₂ := h₂
    have hp' : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + 32) leak).pub σ₁ σ₂ := (pub_fnsA hp).1
    have hp₀ := (pub_consts.mp hp').1
    have hsp12 : σ₁.sp = σ₂.sp := ((pub_regs hk).mp hp₀).1.1.1
    have hpp : σ₁.gpr r = σ₂.gpr r := cw_pubArr hk hps hr' hp₀
    refine RelCT.mono (P := fun a b => a = allocated 32 σ₁ ∧ b = allocated 32 σ₂)
      (cw_ct (post := post) (leak := leak) (rd₁ := (stripConsts (c₀ :: cs) σ₁).rd)
        (rd₂ := (stripConsts (c₀ :: cs) σ₂).rd) hz hk hl hzd hzdit hzs hn hn16 (pre_consts.mp h₁').1
        (pre_consts.mp h₂').1 (harr σ₁) (harr σ₂) hsp12 hpp ?_)
      (fun a b hab => hab.2) (fun _ _ h => h)
    -- The first function.
    have hcov : ∀ σ : State, Covers (σ.rd ++ σ.wr) ((cwSave r σ).rd ++ (cwSave r σ).wr) ∧
        Covers σ.wr (cwSave r σ).wr := fun σ =>
      ⟨Covers.append (Covers.refl _) (Covers.of_mem fun x hx => List.mem_cons_of_mem _ hx),
        Covers.of_mem fun x hx => List.mem_cons_of_mem _ hx⟩
    refine RelCT.mono (RelCT.wp (F₁ := AfterBody sig post r stack σ₁) (F₂ := AfterBody sig post r stack σ₂)
      (RelCT.callEx h.1 h.2.1 fun a b hab => ?_) fun a b hab => ?_) (fun _ _ h => h) (fun _ _ h => h.2)
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨σ₁.rd, σ₁.wr, σ₂.rd, σ₂.wr, cw_bodyPreK hk hl hpre h₁', cw_bodyPreK hk hl hpre h₂',
        pub_fnsA_mk (cw_bodyPubK hk hl r h₁' h₂' hp' hleak) (pub_fnsA hp).2, (hcov σ₁).1, (hcov σ₁).2, (hcov σ₂).1, (hcov σ₂).2⟩
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨hbody σ₁ h₁', hbody σ₂ h₂'⟩

end

/-! ## A function made so, as emitted -/

/-- `Contract.dL` of no function. -/
theorem Verified.dL_nil {c : Prog isa} {k : Contract isa} (h : Verified target c k) :
    Verified target c (Contract.dL [] k) := by
  obtain ⟨hok, hct, s, hs⟩ := h
  exact ⟨fun s ⟨hp, _⟩ => hok s hp, fun s₁ s₂ t₁ t₂ u₁ u₂ ⟨p₁, _⟩ ⟨p₂, _⟩ ⟨hp, _⟩ =>
    hct s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp, s, hs, fun _ h => absurd h List.not_mem_nil⟩

open VG.AArch64.Scrub in
theorem Via.allInstrs {p : Instr → Bool} (hl : ∀ off, p (.ldrSp .x16 off) = true) (hb : p (.blr .x16) = true)
    {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c') (h : c.allInstrs p = true) :
    c'.allInstrs p = true := by
  induction hv with
  | refl => exact h
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    simp only [Code.allInstrs, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop _ ih | call _ ih => exact ih h
  | frame _ ih =>
    simp only [Code.allInstrs, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih h.1.2⟩, h.2⟩
  | byAddr _ =>
    simp only [callS, Code.allInstrs, hl, hb, Bool.true_and, Bool.and_true]
    exact h

open VG.AArch64.Scrub in
/-- The functions the code calls by their addresses are those `S` lists. -/
theorem Via.inames {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c') (h : inames c = []) :
    ∀ m ∈ inames c', m ∈ S := by
  induction hv with
  | refl => rw [h]; exact fun _ hm => by cases hm
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    simp only [AArch64.Scrub.inames, List.append_eq_nil_iff] at h
    intro m hm
    simp only [AArch64.Scrub.inames, List.mem_append] at hm
    exact hm.elim (iha h.1 m) (ihb h.2 m)
  | loop _ ih | call _ ih | frame _ ih => exact ih h
  | @byAddr _ n b k hk =>
    intro m hm
    have hb : AArch64.Scrub.inames b = [] := h
    simp only [callS, AArch64.Scrub.inames, hb, List.nil_append, List.append_nil, List.mem_singleton] at hm
    rw [hm]; exact List.mem_of_getElem? hk

theorem putAddrs_all {p : Instr → Bool} (ha : ∀ m, p (.adrSym .x16 m) = true) (hs : ∀ off, p (.strSp .x16 off) = true) :
    ∀ (S : List String) (i : Nat), (putAddrs i S).all p = true
  | [], _ => rfl
  | m :: S, i => by
    simp only [putAddrs, List.all_append, List.all_cons, List.all_nil, ha, hs, putAddrs_all ha hs S (i + 1),
      Bool.and_self]

open VG.AArch64.Scrub VG.Impl.Scrub.AArch64 in
/-- **A function as emitted that calls the functions `S` lists by their
addresses in its frame**: its code, then its cleanup (`scrubAllC`), from the contract it meets and what the cleanup needs of the
form `c` of its code that calls them by name: that no instruction writes PSTATE.DIT, and that it calls
nothing indirectly. -/
theorem verifiedScrubbedEntryS {S : List String} {name : String} {c c' : Prog isa} {k : Contract isa} {W rb : Nat}
    {cl : Clear} (hcl : cl.WF) (hkp : cl.Keeps (Impl.Sha3.AArch64.entryS S [] name c'))
    (hvia : Via S 0 c c')
    (hv : Verified target (Impl.Sha3.AArch64.entryS S [] name c') k)
    (hok : ScrubAllOk k W rb) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hd : 16 * c.aarch64Depth + frameDS S.length 0 ≤ W)
    (hs : sideAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ m ∈ S, s₁.syms m = s₂.syms m) :
    VerifiedScrubbed target
      (scrubAllC W rb cl (Impl.Sha3.AArch64.entryS S [] name c')) k rb := by
  have hm := frameDS_mod16 S.length 0
  have hdc : 16 * (Impl.Sha3.AArch64.entryS S [] name c').aarch64Depth ≤ W := by
    show 16 * (max 0 (max c'.aarch64Depth 0) + frameDS S.length 0 / 16) ≤ W
    rw [hvia.depth, Nat.zero_max, Nat.max_zero]
    omega
  have ha : (Impl.Sha3.AArch64.entryS S [] name c').allInstrs (fun i => !i.writesDit) = true := by
    have h := hvia.allInstrs (p := fun i => !i.writesDit) (fun _ => rfl) rfl (allInstrs_of_sideAll hs)
    rw [Code.allInstrs_eq] at h ⊢
    simp only [Impl.Sha3.AArch64.entryS, enterS, leaveDS, saveRegs, restoreRegs, instrs, List.nil_append,
      List.all_cons, List.all_append, List.all_nil, h,
      putAddrs_all (p := fun i => !i.writesDit) (fun _ => rfl) (fun _ => rfl) S 0]
    rfl
  exact ⟨Verified.scrubAllC hcl hv hW hrb hok,
    noResidue_scrubAllC hcl hkp hv hW hok.sp hdc (Code.all_of_allInstrs ha)
      (fun s₁ s₂ hp m hm => hsy s₁ s₂ hp m (hvia.inames
        (inames_of_noIcall (noIcall_of_sideAll hs)) m (by
          simpa only [Impl.Sha3.AArch64.entryS, inames, List.nil_append, List.append_nil] using hm))) hrb,
    fun ty _ h => by cases ty <;> cases h⟩

open VG.AArch64.Scrub in
/-- A function as emitted: the entry of the code of which `c` is the form that
calls functions by name, in a frame of `F` bytes, then a cleanup that clears
every register, under `abi.withConsts`. -/
theorem verifiedScrubbedEntryAll {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {f : String} {fs : List String}
    {name : String} {c c' : Prog isa} {stack F W rb : Nat}
    (hF : frameDS (f :: fs).length 0 = F) (hF' : F < 4096) (hSW : stack + F = W)
    (hv : Verified target c (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak))
    (hvia : Via (f :: fs) 0 c c')
    (hs : sideAll (fun i => !i.writesDit) c = true) (hd : 16 * c.aarch64Depth ≤ stack)
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x → Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (Sig.bufs sig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x → Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa W leak).pre s)
    (hok : ScrubAllOk (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa W leak) W rb)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    VerifiedScrubbed target
      (Impl.Scrub.AArch64.scrubAllC W rb Impl.Scrub.AArch64.Clear.all
        (Impl.Sha3.AArch64.entryS (f :: fs) [] name c'))
      (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa W leak) rb := by
  obtain ⟨s, hs'⟩ := hsat
  subst hSW
  have hl8 : 8 * (f :: fs).length ≤ F := by
    have := frameDS_ge (f :: fs).length 0
    rw [hF] at this
    omega_using [this]
  have hFl : frameDS (f :: fs).length 0 < 4096 := by rw [hF]; exact hF'
  have hsat' : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa
      (stack + frameDS (f :: fs).length 0) leak).pre s := by rw [hF]; exact hs'
  have hr := Verified.via (L := f :: fs) (Verified.dL_nil hv) hvia (okI_of_sideAll hs)
    (by omega_using [hd, hl8, hW, hF'])
    ⟨_, f_bodyPreK (R := []) (stack := stack) (by simp) hk hl hFl (s := s) hpre hsat'⟩
  have he := Verified.entryS (name := name) (R := []) (stack := stack) (S := f :: fs) rfl (by simp) hr hk hl hFl
    (by rw [hvia.depth]; exact hd) hpre hpost hpostR (sat_fnsA ⟨_, hsat'⟩) hleak
  simp only [List.length_nil, hF] at he
  exact verifiedScrubbedEntryS clearAll_wf (clearAll_keeps _) hvia he
    ⟨hok.sp, hok.post, fun _ _ hp => hok.pub _ _ (pub_fnsA hp).1⟩ hW
    (by rw [hF]; omega_using [hd]) hs hrb (fun s₁ s₂ hp m hm => (pub_fnsA hp).2 m hm)

end VG.Proof.Sha3.AArch64
