module

public import VerifiedGarbage.Impl.StackScratch.AArch64Ptr
public import VerifiedGarbage.Proof.Framework.AArch64.TrailingRo
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll

/-!
# A pointer into a buffer, passed on the stack (AArch64)

`Verified.ptrArg`: code verified for a function whose last argument is a
read-only array passed on the stack (its contract that of `sig.withRo nm e
n`; the function's other arguments fill the eight argument registers, and `m`
more are on the stack) runs as a function without that argument when
`withPtrArg` passes it the address `x0 + off`, inside a read-only buffer of
the function's (`hpw`), in a frame on the stack of `bytes` more bytes. The
frame holds what the code expects at and above `sp` on entry: a copy of the
`m` stack arguments, then the address (`setPtrArgs`). The return address is
in `x30`, which the code keeps, not on the stack. The code runs from the
state after the frame's allocation and `setPtrArgs`, with the permissions of
the contract with the argument (`narrowP`), and its run there is its run from
that state (`Exec.widen`): the array lies within the buffer, which the
function may read.

The copies are memory the code reads on entry, which the contract without
the argument says nothing of: the precondition, the postcondition and the
leak must read memory only within the function's buffers (`hpre`, `hpost`,
`hleak`), which the frame lies outside of.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.StackScratch.AArch64

/-! ## Setting up the arguments -/

/-- The state after `setPtrArgs bytes m r off` from `u`. -/
def setPtrState (bytes m : Nat) (r : Reg) (off : Nat) (u : State) : State :=
  let w := (copiedState bytes (baseState u) m).write .x .x17
    ((copiedState bytes (baseState u) m).gpr r + BitVec.ofNat 64 off)
  { w with mem := w.mem.writeW (w.gpr .x16 + BitVec.ofNat 64 (8 * m)) (w.gpr .x17) }

section
variable (bytes m : Nat) (r : Reg) (off : Nat) (u : State)
@[simp] theorem setPtrState_sp : (setPtrState bytes m r off u).sp = u.sp := by
  simp only [setPtrState, RegUpd.sp_write, copiedState_sp]
@[simp] theorem setPtrState_rd : (setPtrState bytes m r off u).rd = u.rd := by
  simp only [setPtrState, RegUpd.rd_write, copiedState_rd]
@[simp] theorem setPtrState_wr : (setPtrState bytes m r off u).wr = u.wr := by
  simp only [setPtrState, RegUpd.wr_write, copiedState_wr]
@[simp] theorem setPtrState_v : (setPtrState bytes m r off u).v = u.v := by
  simp only [setPtrState, RegUpd.v_write, copiedState_v]
theorem setPtrState_gpr {q : Reg} (h₁ : q ≠ .x16) (h₂ : q ≠ .x17) :
    (setPtrState bytes m r off u).gpr q = u.gpr q := by
  show ((copiedState bytes (baseState u) m).write .x .x17 _).gpr q = _
  rw [RegUpd.gpr_write_of_ne _ _ _ h₂, copiedState_gpr _ _ h₂, RegUpd.gpr_write_of_ne _ _ _ h₁]
theorem setPtrState_dit : (setPtrState bytes m r off u).dit = u.dit :=
  copiedState_dit bytes _ m
end

/-- `setPtrArgs`: the stack arguments copied into the frame, `r + off` after
them; nothing else written, and only `x16` and `x17` changed. -/
theorem setPtrArgs_run {bytes m : Nat} {r : Reg} {off : Nat} {u : State} (hr16 : r ≠ .x16)
    (hr17 : r ≠ .x17) (ho : off < 4096) (hb : bytes % 8 = 0) (hbl : bytes < 4096)
    (hbm : 8 * (m + 1) ≤ bytes)
    (hrd : ∀ j < m, InRegions (u.rd ++ u.wr) (u.sp + BitVec.ofNat 64 (bytes + 8 * j)) 8)
    (hw : ∀ j ≤ m, InRegions u.wr (u.sp + BitVec.ofNat 64 (8 * j)) 8) :
    execBlock isa (setPtrArgs bytes m r off) u =
        some (setPtrState bytes m r off u, setArgsTrace bytes u.sp m) ∧
      Frame [⟨u.sp, 8 * (m + 1)⟩] u.mem (setPtrState bytes m r off u).mem ∧
      (∀ j < m, (setPtrState bytes m r off u).mem.readW (u.sp + BitVec.ofNat 64 (8 * j)) 64 =
        u.mem.readW (u.sp + BitVec.ofNat 64 (bytes + 8 * j)) 64) ∧
      (setPtrState bytes m r off u).mem.readW (u.sp + BitVec.ofNat 64 (8 * m)) 64 =
        u.gpr r + BitVec.ofNat 64 off := by
  have h16 := baseState_x16 u
  have hc := copies_run (bytes := bytes) (w := baseState u) h16 hb m (by omega_using [hbl, hbm]) hrd
    (fun j hj => hw j (by omega_using [hj]))
  obtain ⟨f, hv⟩ := copiedState_mem (bytes := bytes) (w := baseState u) h16 m
    (by omega_using [hbl, hbm]) (by omega_using [hbm])
  have g16 : (copiedState bytes (baseState u) m).gpr .x16 = u.sp :=
    (copiedState_gpr bytes _ (by decide) m).trans h16
  have gr : (copiedState bytes (baseState u) m).gpr r = u.gpr r :=
    (copiedState_gpr bytes _ hr17 m).trans (RegUpd.gpr_write_of_ne _ _ _ hr16)
  have e₁ := exec_addImm_x (s := copiedState bytes (baseState u) m) (d := .x17) (n := r) ho
  rw [show (copiedState bytes (baseState u) m).read .x r = (copiedState bytes (baseState u) m).gpr r by
    simp [State.read]] at e₁
  have e₂ := exec_str_x (s := (copiedState bytes (baseState u) m).write .x .x17
      ((copiedState bytes (baseState u) m).gpr r + BitVec.ofNat 64 off))
    (t := .x17) (n := .x16) (off := 8 * m) ⟨by omega_using [], by omega_using [hbl, hbm]⟩
    (by rw [RegUpd.wr_write, copiedState_wr, RegUpd.gpr_write_of_ne _ _ _ (by decide), g16]
        exact hw m (Nat.le_refl _))
  have hx16 : ((copiedState bytes (baseState u) m).write .x .x17
      ((copiedState bytes (baseState u) m).gpr r + BitVec.ofNat 64 off)).gpr .x16 = u.sp := by
    rw [RegUpd.gpr_write_of_ne _ _ _ (by decide), g16]
  have hx17 : ((copiedState bytes (baseState u) m).write .x .x17
      ((copiedState bytes (baseState u) m).gpr r + BitVec.ofNat 64 off)).gpr .x17 =
      u.gpr r + BitVec.ofNat 64 off := by
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, gr]
  have hmem : (setPtrState bytes m r off u).mem = (copiedState bytes (baseState u) m).mem.writeW
      (u.sp + BitVec.ofNat 64 (8 * m)) (u.gpr r + BitVec.ofNat 64 off) := by
    show Mem.writeW _ (_ + _) _ = _
    rw [hx16, hx17]
    rfl
  refine ⟨?_, ?_, fun j hj => ?_, ?_⟩
  · rw [setPtrArgs, execBlock_append, execBlock_cons_of (exec_addSp (by decide)), hc]
    simp only [Option.map_some, Option.bind_some]
    rw [execBlock_cons_of e₁, execBlock_cons_of e₂]
    simp only [execBlock, Option.map_some]
    refine congrArg some (Prod.ext rfl ?_)
    simp only [addrs, hx16, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      RegUpd.sp_write, setArgsTrace]
  · rw [hmem]
    refine (Frame.sub f fun r hr => ?_).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using []) (by omega_using [hbl, hbm]))
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
  · rw [hmem, Mem.readW_writeW_sep (Offset.sep _ (.inl (by omega_using [hj])) (by omega_using [hbl, hbm, hj])
      (by omega_using [hbl, hbm])) (by decide)]
    exact hv j hj
  · rw [hmem, Mem.readW_writeW_self64]

/-! ## The state the code runs from -/

/-- Two distinct regions of a list whose writable regions are apart from the
others, one of them writable, are apart. -/
theorem pairwise_disjoint_of_mem {l : List (Region × Bool)}
    (h : l.Pairwise fun a b => (a.2 || b.2) → a.1.Disjoint b.1) {a b : Region × Bool}
    (ha : a ∈ l) (hb : b ∈ l) (hw : a.2 = true) (hb2 : b.2 = false) : a.1.Disjoint b.1 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rw [hw] at hb2; cases hb2
      · exact h.1 b hb' (by simp [hw])
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (h.1 a ha' (by simp [hw, Bool.or_true])).symm
      · exact ih h.2 ha' hb'

/-- An access a region contains is a sub-region of it. -/
theorem Region.sub_of_contains {r : Region} {a : Addr} {n : Nat} (h : r.Contains a n) :
    Region.Sub ⟨a, n⟩ r := fun x hx => by
  obtain ⟨r', hr', hc⟩ := Covers.one (rs := [r]) ⟨r, List.mem_singleton_self _, h⟩ x 1
    ⟨_, List.mem_singleton_self _, hx⟩
  rw [List.mem_singleton] at hr'
  exact hr' ▸ hc

/-- The sizes `withPtrArg` needs: the frame, one `alloc` can open, holds the
copies of the `m` stack arguments and the address, and `off` is an
immediate of `add`. -/
abbrev PtrFits (m bytes off : Nat) : Prop :=
  8 * (m + 1) ≤ bytes ∧ bytes < 4096 ∧ bytes % 16 = 0 ∧ off < 4096

/-- The array's region, from `s`: `n` elements of `e` at `x0 + off`. -/
abbrev ptrRegion (e : Elem) (n off : Nat) (s : State) : Region :=
  ⟨s.gpr .x0 + BitVec.ofNat 64 off, n * e.size⟩

/-- The regions of the contract with the array, from the state after
`setPtrArgs`: the buffers, the array, and the copied stack arguments. -/
def ptrRegions (sig : Sig) (e : Elem) (n bytes off : Nat) (s : State) : List (Region × Bool) :=
  Sig.bufs sig.params (allArgs sig s) ++
    [(ptrRegion e n off s, false), (⟨s.sp - BitVec.ofNat 64 bytes, 8 * (nStack sig + 1)⟩, false)]

/-- The state the code runs from, with the permissions of the contract with
the array: the state after the frame's allocation and `setPtrArgs`. -/
def narrowP (sig : Sig) (e : Elem) (n bytes off : Nat) (s : State) : State :=
  (setPtrState bytes (nStack sig) .x0 off (allocated bytes s)).withRegions
    (((ptrRegions sig e n bytes off s).filter (!·.2)).map (·.1))
    (((ptrRegions sig e n bytes off s).filter (·.2)).map (·.1))

theorem narrowP_dit (sig : Sig) (e : Elem) (n bytes off : Nat) (s : State) :
    (narrowP sig e n bytes off s).dit = s.dit :=
  setPtrState_dit bytes _ .x0 off _

/-- The first argument, in `x0`. -/
theorem allArgs_head (sig : Sig) (hk : 8 ≤ (sig.words abi.ptrBits).length) (s : State) :
    (allArgs sig s).headD 0 = s.gpr .x0 := by
  rw [allArgs, argRegs_take hk]
  rfl

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- What `setPtrArgs` gives, from a state satisfying the contract without the
array. -/
theorem ptrState_run {s : State} (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s)
    (hA : ArgsOk sig) (hb : PtrFits (nStack sig) bytes off) (hl : Sig.noLists sig.params = true) :
    execBlock isa (setPtrArgs bytes (nStack sig) .x0 off) (allocated bytes s) =
        some (setPtrState bytes (nStack sig) .x0 off (allocated bytes s),
          setArgsTrace bytes (s.sp - BitVec.ofNat 64 bytes) (nStack sig)) ∧
      Frame [⟨s.sp - BitVec.ofNat 64 bytes, 8 * (nStack sig + 1)⟩] s.mem
        (setPtrState bytes (nStack sig) .x0 off (allocated bytes s)).mem ∧
      (∀ j < nStack sig,
        stackArg (setPtrState bytes (nStack sig) .x0 off (allocated bytes s)) j = stackArg s j) ∧
      stackArg (setPtrState bytes (nStack sig) .x0 off (allocated bytes s)) (nStack sig) =
        s.gpr .x0 + BitVec.ofNat 64 off := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  rw [pre_args hA hl] at hs
  obtain ⟨⟨hst, hfit⟩, hrd, -, -, -, -, -⟩ := hs
  have hsb : stack + bytes ≤ s.sp.toNat := by rcases hst with h | h <;> omega_using [h]
  have hsp : (allocated bytes s).sp = s.sp - BitVec.ofNat 64 bytes := rfl
  have hsrc : ∀ j, (allocated bytes s).sp + BitVec.ofNat 64 (bytes + 8 * j) = stackArgAddr s j :=
    fun j => by
      rw [hsp, stackArgAddr, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hargs : ∀ j < nStack sig,
      InRegions ((allocated bytes s).rd ++ (allocated bytes s).wr) (stackArgAddr s j) 8 :=
    fun j hj => by
      have h0 : nStack sig ≠ 0 := by omega_using [hj]
      have hmem : (⟨stackArgAddr s 0, 8 * nStack sig⟩, false) ∈ allRegions sig s := by
        simp [allRegions, argArea, h0]
      have hc : (⟨stackArgAddr s 0, 8 * nStack sig⟩ : Region).Contains (stackArgAddr s j) 8 := by
        simp only [stackArgAddr]
        exact Offset.contains _ (d := 8 * j) (n := 8) (e := 8 * 0) (k := 8 * nStack sig)
          (by omega_using []) (by omega_using [hj]) (by omega_using [hb0, hsb])
      refine ⟨_, List.mem_append_left _ ?_, hc⟩
      show _ ∈ s.rd
      rw [hrd]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  have hframe : ∀ j ≤ nStack sig,
      InRegions (allocated bytes s).wr ((allocated bytes s).sp + BitVec.ofNat 64 (8 * j)) 8 :=
    fun j hj => ⟨_, List.mem_cons_self .., Offset.contains_base _ (by omega_using [hb0, hj])
      (by omega_using [hb0, hsb, hj])⟩
  obtain ⟨hrun, hf, hv, hlast⟩ := setPtrArgs_run (bytes := bytes) (m := nStack sig) (r := .x0) (off := off)
    (u := allocated bytes s) (by decide) (by decide) hb3 (by omega_using [hb2]) hb1 hb0
    (fun j hj => by rw [hsrc]; exact hargs j hj) hframe
  refine ⟨hrun, hf, fun j hj => ?_, ?_⟩
  · show (setPtrState bytes (nStack sig) .x0 off (allocated bytes s)).mem.readW
      ((setPtrState bytes (nStack sig) .x0 off (allocated bytes s)).sp + BitVec.ofNat 64 (8 * j)) 64 = _
    rw [setPtrState_sp, hv j hj, hsrc]
    rfl
  · show (setPtrState bytes (nStack sig) .x0 off (allocated bytes s)).mem.readW
      ((setPtrState bytes (nStack sig) .x0 off (allocated bytes s)).sp +
        BitVec.ofNat 64 (8 * nStack sig)) 64 = _
    rw [setPtrState_sp, hlast]
    rfl

/-- What `narrowP` keeps of `s`, and what it holds. -/
theorem narrowP_facts (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s)
    (hl : Sig.noLists sig.params = true) :
    (narrowP sig e n bytes off s).sp = s.sp - BitVec.ofNat 64 bytes ∧
      (∀ q, q ≠ .x16 → q ≠ .x17 → (narrowP sig e n bytes off s).gpr q = s.gpr q) ∧
      (narrowP sig e n bytes off s).v = s.v ∧
      allArgs (sig.withRo nm e n) (narrowP sig e n bytes off s) =
        allArgs sig s ++ [s.gpr .x0 + BitVec.ofNat 64 off] ∧
      Frame [⟨s.sp - BitVec.ofNat 64 bytes, 8 * (nStack sig + 1)⟩] s.mem
        (narrowP sig e n bytes off s).mem := by
  obtain ⟨-, hf, hargs, hlast⟩ := ptrState_run hs hA hb hl
  have hg : ∀ q, q ≠ .x16 → q ≠ .x17 → (narrowP sig e n bytes off s).gpr q = s.gpr q :=
    fun q h₁ h₂ => setPtrState_gpr _ _ _ _ _ h₁ h₂
  have hR : ∀ r ∈ argRegs, r ≠ .x16 ∧ r ≠ .x17 := by decide
  refine ⟨setPtrState_sp bytes (nStack sig) .x0 off _, hg, setPtrState_v bytes (nStack sig) .x0 off _, ?_, hf⟩
  rw [allArgs_withRo_eq, allArgs_withScratch sig nm e n hk s _ (fun r hr => hg r (hR r hr).1 (hR r hr).2) hargs]
  exact congrArg (fun x => allArgs sig s ++ [x]) hlast

/-- The regions of the contract with the array, in `narrowP`, are
`ptrRegions`. -/
theorem allRegions_narrowP (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s)
    (hl : Sig.noLists sig.params = true) :
    allRegions (sig.withRo nm e n) (narrowP sig e n bytes off s) = ptrRegions sig e n bytes off s := by
  obtain ⟨hsp, -, -, hargs, -⟩ := narrowP_facts (nm := nm) (e := e) (n := n) hA hk hb hs hl
  have hlen := allArgs_length sig s
  rw [allRegions, hargs, argArea, nStack_withRo sig nm e n hk,
    show (sig.withRo nm e n).params = sig.params ++ [((nm, .array false e n) : String × Param)]
      from rfl, Sig.bufs_append_ro abi.ptrBits nm e n _ sig.params _ hlen]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, ptrRegions, List.append_assoc, List.cons_append,
    List.nil_append, stackArgAddr, hsp, Nat.mul_zero, BitVec.add_zero]

end

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {pre' : Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → Prop)}
  {post' : (sig.withRo nm e n).Post abi.ptrBits}
  {leak' : Option (Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → List Nat))}

/-- The array lies within a read-only buffer of the function's, which does not
wrap around the end of the address space. -/
abbrev PtrInBuf (sig : Sig) (e : Elem) (n off : Nat) : Prop :=
  ∀ vs, vs.length = (sig.words abi.ptrBits).length →
    (∀ a ∈ Sig.bufs sig.params vs, a.1.base.toNat + a.1.len ≤ 2 ^ 64) →
    ∃ b ∈ Sig.bufs sig.params vs, b.2 = false ∧
      b.1.Contains (vs.headD 0 + BitVec.ofNat 64 off) (n * e.size) ∧
      (vs.headD 0 + BitVec.ofNat 64 off).toNat + n * e.size ≤ 2 ^ 64

/-- The precondition of the contract without the array gives the one with it
in `narrowP`, if it reads memory only within the buffers. -/
theorem narrowP_pre (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) (hpw : PtrInBuf sig e n off)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ →
      Curry.apply ((sig.withRo nm e n).words abi.ptrBits) pre' (vs ++ [vs.headD 0 + BitVec.ofNat 64 off]) m₂)
    {s : State} (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s)
    (hl : Sig.noLists sig.params = true) :
    ((sig.withRo nm e n).contract abi pre' post' wa stack leak').pre (narrowP sig e n bytes off s) := by
  obtain ⟨hrsp, -, -, hargs, hf⟩ := narrowP_facts (nm := nm) (e := e) (n := n) hA hk hb hs hl
  have hall := allRegions_narrowP (nm := nm) (e := e) (n := n) hA hk hb hs hl
  obtain ⟨hb0, -, -, -⟩ := hb
  rw [pre_args hA hl] at hs
  obtain ⟨⟨hst, -⟩, -, -, hpwA, hres, hnw, hpr⟩ := hs
  have hpw' := List.Pairwise.sublist (List.sublist_append_left _ _) hpwA
  have hsb : stack + bytes ≤ s.sp.toNat := by rcases hst with h | h <;> omega_using [h]
  have hlt := s.sp.isLt
  have hlen := allArgs_length sig s
  have hbelow : below s.sp (stack + bytes) ∈ stackBelow s.sp (stack + bytes) := by
    rw [stackBelow_pos _ (by omega_using [hb0])]; simp
  -- The buffers lie outside the frame.
  have hout : ∀ a ∈ Sig.bufs sig.params (allArgs sig s), ∀ {x k : Nat}, x ≤ stack + bytes →
      stack + bytes - x + k ≤ stack + bytes →
      a.1.Disjoint ⟨s.sp - BitVec.ofNat 64 x, k⟩ := fun a ha _ _ hx hk =>
    (Region.Disjoint.symm (hres _ hbelow a (List.mem_append_left _ ha))).sub_right
      (Offset.sub_below _ hx hk)
  obtain ⟨b, hbm, hbro, hcon, hpwrap⟩ := hpw _ hlen hnw
  rw [allArgs_head sig hk s] at hcon hpwrap
  have hsub := Region.sub_of_contains hcon
  refine (pre_args (sig := sig.withRo nm e n) (pre := pre') (post := post') (leak := leak')
    (argsOk_withRo sig nm e n hk hA) (Sig.noLists_withRo nm e n hl)).mpr ?_
  rw [hall, hrsp, hargs, nStack_withRo sig nm e n hk]
  refine ⟨⟨.inr ?_, ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [toNat_sub_ofNat' (by omega_using [hsb])]; omega_using [hsb]
  · rw [toNat_sub_ofNat' (by omega_using [hsb])]; omega_using [hb0, hsb, hlt]
  · -- Pairwise disjoint: the array and the copies are read-only.
    simp only [ptrRegions]
    rw [List.pairwise_append]
    refine ⟨hpw', List.pairwise_cons.mpr ⟨fun x hx h => by simp at hx; subst hx; simp at h,
      List.pairwise_singleton _ _⟩, fun a ha c hc hac => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have ha2 : a.2 = true := by rcases hc with rfl | rfl <;> simpa using hac
    rcases hc with rfl | rfl
    · exact (pairwise_disjoint_of_mem hpw' ha hbm ha2 hbro).sub_right hsub
    · exact hout a ha (by omega_using []) (by omega_using [hb0])
  · -- The reserved stack, below the frame.
    intro r hr a ha
    rcases Nat.eq_zero_or_pos stack with h0 | h0
    · subst h0; simp [stackBelow] at hr
    rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr
    simp only [ptrRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl
    · exact (Region.Disjoint.symm (hout a ha (x := stack + bytes) (k := stack + bytes)
        (by omega_using []) (by omega_using []))).sub_left (below_below _ bytes stack)
    · exact (((hout b hbm (x := stack + bytes) (k := stack + bytes) (by omega_using [])
        (by omega_using [])).sub_left hsub).symm).sub_left (below_below _ bytes stack)
    · exact Region.Disjoint.symm (Offset.base_disjoint_below _ (n := stack)
        (k := 8 * (nStack sig + 1)) (by omega_using [hb0, hsb]))
  · -- No buffer wraps around.
    intro a ha
    rw [show (sig.withRo nm e n).params = sig.params ++ [((nm, .array false e n) : String × Param)]
      from rfl, Sig.bufs_append_ro abi.ptrBits nm e n _ sig.params _ hlen] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hnw a ha
    · simp only [List.mem_singleton] at ha; subst ha
      exact hpwrap
  · -- The precondition, which reads only the buffers.
    have := hpre _ _ _ hlen (fun b hb x hx => (hf x fun r hr hc => ?_).symm) hpr
    · rwa [allArgs_head sig hk s] at this
    simp only [List.mem_singleton] at hr; subst hr
    exact hout b hb (x := bytes) (k := 8 * (nStack sig + 1)) (by omega_using [])
      (by omega_using [hb0]) x hx hc

/-- The buffers lie outside the frame: `narrowP`'s memory is `s`'s there. -/
theorem narrowP_agree (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s)
    (hl : Sig.noLists sig.params = true) :
    ∀ b ∈ Sig.bufs sig.params (allArgs sig s), ∀ x, b.1.Contains x 1 →
      (narrowP sig e n bytes off s).mem x = s.mem x := by
  obtain ⟨-, -, -, -, hf⟩ := narrowP_facts (nm := "") (e := e) (n := n) hA hk hb hs hl
  obtain ⟨hb0, -, -, -⟩ := hb
  rw [pre_args hA hl] at hs
  obtain ⟨⟨hst, -⟩, -, -, -, hres, -, -⟩ := hs
  have hsb : stack + bytes ≤ s.sp.toNat := by rcases hst with h | h <;> omega_using [h]
  have hbelow : below s.sp (stack + bytes) ∈ stackBelow s.sp (stack + bytes) := by
    rw [stackBelow_pos _ (by omega_using [hb0])]; simp
  intro b hb x hx
  refine hf x fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact (Region.Disjoint.symm (hres _ hbelow b (List.mem_append_left _ hb))).sub_right
    (Offset.sub_below _ (a := bytes) (n := 8 * (nStack sig + 1)) (by omega_using [])
      (by omega_using [hb0])) x hx hc

end

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {pre' : Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → Prop)}
  {post' : (sig.withRo nm e n).Post abi.ptrBits}
  {leak' : Option (Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → List Nat))}

theorem List.getD_zero_eq_headD {α : Type} (l : List α) (d : α) : l.getD 0 d = l.headD d := by
  cases l <;> rfl

/-- The first argument is a public address. -/
abbrev FirstPubAddr (sig : Sig) : Prop :=
  (sig.params.flatMap (·.2.pubs)).getD 0 false = true ∧
    ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD 0 64 = 64

/-- The public data of the contract without the array, and what it may leak,
are public in `narrowP` for the contract with it, if the leak with the array
agrees where the one without does (`hleak`), from memories that agree within
the buffers. -/
theorem narrowP_pub (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) (h0 : FirstPubAddr sig) {s₁ s₂ : State}
    (h₁ : (sig.contract abi pre post wa (stack + bytes) leak).pre s₁)
    (h₂ : (sig.contract abi pre post wa (stack + bytes) leak).pre s₂)
    (hp : (sig.contract abi pre post wa (stack + bytes) leak).pub s₁ s₂)
    (hl : Sig.noLists sig.params = true)
    (hleak : ∀ vs₁ vs₂ m₁ m₂ m₁' m₂', vs₁.length = (sig.words abi.ptrBits).length →
      vs₂.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs₁, ∀ a, b.1.Contains a 1 → m₁' a = m₁ a) →
      (∀ b ∈ Sig.bufs sig.params vs₂, ∀ a, b.1.Contains a 1 → m₂' a = m₂ a) →
      leakAgree leak vs₁ m₁ vs₂ m₂ →
      leakAgree leak' (vs₁ ++ [vs₁.headD 0 + BitVec.ofNat 64 off]) m₁'
        (vs₂ ++ [vs₂.headD 0 + BitVec.ofNat 64 off]) m₂') :
    ((sig.withRo nm e n).contract abi pre' post' wa stack leak').pub (narrowP sig e n bytes off s₁)
      (narrowP sig e n bytes off s₂) := by
  rw [pub_args hA hl] at hp
  obtain ⟨⟨⟨hsp, hdit⟩, hlk⟩, hpa⟩ := hp
  obtain ⟨e₁, -, -, a₁, -⟩ := narrowP_facts (nm := nm) (e := e) (n := n) hA hk hb h₁ hl
  obtain ⟨e₂, -, -, a₂, -⟩ := narrowP_facts (nm := nm) (e := e) (n := n) hA hk hb h₂ hl
  have l₁ := allArgs_length sig s₁
  have l₂ := allArgs_length sig s₂
  have hx : s₁.gpr .x0 = s₂.gpr .x0 := by
    have := hpa 0 h0.1
    rw [h0.2, BitVec.setWidth_eq, BitVec.setWidth_eq, List.getD_zero_eq_headD, List.getD_zero_eq_headD,
      allArgs_head sig hk, allArgs_head sig hk] at this
    exact this
  refine (pub_args (sig := sig.withRo nm e n) (pre := pre') (post := post') (leak := leak')
    (argsOk_withRo sig nm e n hk hA) (Sig.noLists_withRo nm e n hl)).mpr ?_
  rw [e₁, e₂, a₁, a₂, hsp]
  refine ⟨⟨⟨rfl, by rw [narrowP_dit, narrowP_dit, hdit]⟩, ?_⟩, fun i hi => ?_⟩
  · have := hleak _ _ _ _ _ _ l₁ l₂ (narrowP_agree (e := e) (n := n) hA hk hb h₁ hl) (narrowP_agree (e := e) (n := n) hA hk hb h₂ hl) hlk
    rwa [allArgs_head sig hk, allArgs_head sig hk] at this
  have lp := Sig.pubs_length sig.params abi.ptrBits
  have hps : ((sig.withRo nm e n).params.flatMap (·.2.pubs)) =
      sig.params.flatMap (·.2.pubs) ++ [true] := by
    simp [Sig.withRo, Param.pubs]
  rw [hps] at hi
  by_cases hik : i < (sig.words abi.ptrBits).length
  · have hW : (((sig.withRo nm e n).words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64 =
        ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64 := by
      rw [Sig.words_withRo, List.map_append]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [List.length_map]; exact hik)]
    rw [hW]
    simp only [List.getD_eq_getElem?_getD] at hi hpa ⊢
    rw [List.getElem?_append_left (by rw [l₁]; exact hik),
      List.getElem?_append_left (by rw [l₂]; exact hik)]
    rw [List.getElem?_append_left (by rw [lp]; exact hik)] at hi
    exact hpa i hi
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega_using [l₁, hik]), List.getElem?_append_right (by omega_using [l₂, hik]),
      l₁, l₂, hx]

/-- A run of the code from `narrowP s` is a run of `withPtrArg` from `s`,
after `setPtrArgs`'s accesses, which keeps what the calling convention
requires, and whose memory and registers are those of the code's run but in
the frame, whose bytes the `free` loses. -/
theorem withPtrArg_run {c : Prog isa} (hA : ArgsOk sig)
    (hk : 8 ≤ (sig.words abi.ptrBits).length) (hb : PtrFits (nStack sig) bytes off)
    (hpw : PtrInBuf sig e n off) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa c (narrowP sig e n bytes off s) t s₃)
    (ha : abiPreserved (narrowP sig e n bytes off s) s₃) (hl : Sig.noLists sig.params = true) :
    Exec isa (withPtrArg bytes (nStack sig) .x0 off c) s
        (setArgsTrace bytes (s.sp - BitVec.ofNat 64 bytes) (nStack sig) ++ t)
        (popState bytes s s₃) ∧
      abiPreserved s (popState bytes s s₃) ∧
      Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (popState bytes s s₃).mem ∧
      (popState bytes s s₃).gpr = s₃.gpr := by
  obtain ⟨hrun, -, -, -⟩ := ptrState_run hs hA hb hl
  obtain ⟨hrsp, hg, hv, -, -⟩ := narrowP_facts (nm := "") (e := e) (n := n) hA hk hb hs hl
  obtain ⟨hb0, hb1, hb2, -⟩ := hb
  have hs' := hs
  rw [pre_args hA hl] at hs
  obtain ⟨⟨hst, -⟩, hrd, hwr, -, -, hnw, -⟩ := hs
  have hsb : stack + bytes ≤ s.sp.toNat := by rcases hst with h | h <;> omega_using [h]
  have hpos : 0 < bytes := by omega_using [hb0]
  have hpush : isa.push (.alloc bytes) s = some (allocated bytes s) := by
    simp only [isa, push, allocated]
    exact ite_eq_left ⟨hpos, hb1, hb2, by omega_using [hsb]⟩
  have hbufR : ∀ a ∈ Sig.bufs sig.params (allArgs sig s), a.2 = false → a.1 ∈ s.rd :=
    fun a ha h => by
      rw [hrd]
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, by simp [h]⟩, rfl⟩
  have hbufW : ∀ a ∈ Sig.bufs sig.params (allArgs sig s), a.2 = true → a.1 ∈ s.wr :=
    fun a ha h => by
      rw [hwr]
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, h⟩, rfl⟩
  obtain ⟨b, hbm, hbro, hcon, -⟩ := hpw _ (allArgs_length sig s) hnw
  rw [allArgs_head sig hk s] at hcon
  have hcovW : Covers (((ptrRegions sig e n bytes off s).filter (·.2)).map (·.1))
      (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) := by
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [ptrRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_of_mem _ (hbufW a ha hf')
    · simp at hf'
    · simp at hf'
  have hcovR : Covers (((ptrRegions sig e n bytes off s).filter (!·.2)).map (·.1))
      (s.rd ++ ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) := by
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [ptrRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hbufR a ha (by simpa using hf'))
    · exact Covers.left (Covers.one ⟨_, hbufR b hbm hbro, hcon⟩)
    · exact Covers.right (Covers.one ⟨_, List.mem_cons_self .., Region.contains_self' (by omega_using [hb0])⟩)
  have hw := Exec.widen he (rd := s.rd) (wr := ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)
    (Covers.append_left hcovR (Covers.right hcovW)) hcovW
  rw [show (narrowP sig e n bytes off s).withRegions s.rd
      (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) =
      setPtrState bytes (nStack sig) .x0 off (allocated bytes s) by
    rw [narrowP, State.withRegions_withRegions]
    exact State.withRegions_of_eq (setPtrState_rd bytes (nStack sig) .x0 off (allocated bytes s))
      (setPtrState_wr bytes (nStack sig) .x0 off (allocated bytes s))] at hw
  have hsp₃ : s₃.sp = s.sp - BitVec.ofNat 64 bytes := ha.2.1.trans hrsp
  have hpop : isa.pop (.free bytes) (allocated bytes s)
      (s₃.withRegions s.rd (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)) =
      some (popState bytes s s₃) := by
    simp only [isa, pop, State.withRegions, allocated, hsp₃, List.head?_cons, List.tail_cons, hpos,
      hb1, hb2, and_self, ite_true, BitVec.sub_add_cancel]
    rfl
  have hex := Exec.frame hpush (Exec.seq (Exec.block hrun) hw) hpop
  simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] at hex
  have hP : ∀ q ∈ preserved, q ≠ .x16 ∧ q ≠ .x17 := by decide
  refine ⟨hex, ⟨fun q hq => ?_, rfl, fun q hq => ?_⟩, lose_frame _ _ _ _, rfl⟩
  · show s₃.gpr q = s.gpr q
    rw [ha.1 q hq]
    exact hg q (hP q hq).1 (hP q hq).2
  · show (s₃.v q).extractLsb' 0 64 = (s.v q).extractLsb' 0 64
    rw [ha.2.2 q hq, hv]

end

/-! ## The theorem -/

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {pre' : Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → Prop)}
  {post' : (sig.withRo nm e n).Post abi.ptrBits}
  {leak' : Option (Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → List Nat))}

/-- Code verified for a function whose last argument, a read-only array of `n`
elements `e`, is passed on the stack after the eight argument registers and
`nStack sig` other stack arguments, with `stack` bytes of stack, is verified
for the function without it, to which `withPtrArg` passes the address
`x0 + off` in a frame of `bytes` more bytes of stack, if the array lies within
a read-only buffer of the function's (`hpw`), the precondition gives the one
with the array (`hpre`), the postcondition with it gives the one without
(`hpost`), and the leak with it agrees where the one without does (`hleak`),
each from memories that agree within the function's buffers, and the
postcondition, when the precondition holds, reads the memory on return only
within them (`hpostOut`): they are apart from the frame, whose bytes the
`free` loses. -/
theorem Verified.ptrArg {c : Prog isa}
    (h : Verified target c ((sig.withRo nm e n).contract abi pre' post' wa stack leak'))
    (hk : 8 ≤ (sig.words abi.ptrBits).length) (hb : PtrFits (nStack sig) bytes off)
    (hpw : PtrInBuf sig e n off) (h0 : FirstPubAddr sig)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ →
      Curry.apply ((sig.withRo nm e n).words abi.ptrBits) pre' (vs ++ [vs.headD 0 + BitVec.ofNat 64 off]) m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((sig.withRo nm e n).words abi.ptrBits) post' (vs ++ [vs.headD 0 + BitVec.ofNat 64 off])
        m₂ m' r →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r)
    (hpostOut : ∀ vs mm m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs mm →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs mm m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs mm m₂ r)
    (hleak : ∀ vs₁ vs₂ m₁ m₂ m₁' m₂', vs₁.length = (sig.words abi.ptrBits).length →
      vs₂.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs₁, ∀ a, b.1.Contains a 1 → m₁' a = m₁ a) →
      (∀ b ∈ Sig.bufs sig.params vs₂, ∀ a, b.1.Contains a 1 → m₂' a = m₂ a) →
      leakAgree leak vs₁ m₁ vs₂ m₂ →
      leakAgree leak' (vs₁ ++ [vs₁.headD 0 + BitVec.ofNat 64 off]) m₁'
        (vs₂ ++ [vs₂.headD 0 + BitVec.ofNat 64 off]) m₂')
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s)
    (hl : Sig.noLists sig.params = true := by decide) :
    Verified target (withPtrArg bytes (nStack sig) .x0 off c)
      (sig.contract abi pre post wa (stack + bytes) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hA : ArgsOk sig := let ⟨_, hs⟩ := hsat; argsOk_of_pre hs
  have hb0 := hb.1
  have hfacts : ∀ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s →
      Curry.apply (sig.words abi.ptrBits) pre (allArgs sig s) s.mem ∧
      ∀ b ∈ Sig.bufs sig.params (allArgs sig s), b.1.Disjoint ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ := by
    intro s hs
    rw [pre_args hA hl] at hs
    obtain ⟨-, -, -, -, hres, -, hpr⟩ := hs
    have hbelow : below s.sp (stack + bytes) ∈ stackBelow s.sp (stack + bytes) := by
      rw [stackBelow_pos _ (by omega_using [hb0])]; simp
    refine ⟨hpr, fun b hb' => ?_⟩
    exact (Region.Disjoint.symm (hres _ hbelow b (List.mem_append_left _ hb'))).sub_right
      (Offset.sub_below _ (by omega_using []) (by omega_using []))
  have hrun : ∀ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s → ∃ t s₃,
      Exec isa c (narrowP sig e n bytes off s) t s₃ ∧
      ((sig.withRo nm e n).contract abi pre' post' wa stack leak').post (narrowP sig e n bytes off s) s₃ ∧
      Exec isa (withPtrArg bytes (nStack sig) .x0 off c) s
        (setArgsTrace bytes (s.sp - BitVec.ofNat 64 bytes) (nStack sig) ++ t)
        (popState bytes s s₃) ∧
      abiPreserved s (popState bytes s s₃) ∧
      Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (popState bytes s s₃).mem ∧
      (popState bytes s s₃).gpr = s₃.gpr := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowP_pre (post' := post') (leak' := leak') hA hk hb hpw hpre hs hl)
    exact ⟨t, s₃, he, hq, withPtrArg_run hA hk hb hpw hs he ha hl⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, hq, hex, ha, hm, hg⟩ := hrun s hs
    refine ⟨_, _, hex, ha, ?_⟩
    rw [post_args hA]
    have hq' := (post_args (sig := sig.withRo nm e n) (pre := pre') (post := post') (leak := leak')
      (argsOk_withRo sig nm e n hk hA)).mp hq
    obtain ⟨-, -, -, hargs, -⟩ := narrowP_facts (nm := nm) (e := e) (n := n) hA hk hb hs hl
    rw [hargs, ← allArgs_head sig hk s] at hq'
    rw [hg]
    have h₄ := hpost _ _ _ _ _ (allArgs_length sig s)
      (fun b hb' x hx => (narrowP_agree (e := e) (n := n) hA hk hb hs hl b hb' x hx).symm) hq'
    obtain ⟨hpr, hdisjF⟩ := hfacts s hs
    refine hpostOut _ _ _ _ _ (allArgs_length sig s) hpr (fun b hb' a ha' => ?_) h₄
    exact (hm a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hdisjF b hb' a ha').symm
  · obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pub_args hA hl).mp hp).1.1.1,
      hct _ _ _ _ _ _ (narrowP_pre (post' := post') (leak' := leak') hA hk hb hpw hpre h₁ hl)
        (narrowP_pre (post' := post') (leak' := leak') hA hk hb hpw hpre h₂ hl)
        (narrowP_pub hA hk hb h0 h₁ h₂ hp hl hleak) f₁ f₂]

end

/-! ## Without secret residue

The frame holds only copies of the stack arguments and the address, which
are public when every argument is (`AllPub64`): two runs that agree outside
the function's buffers agree outside the code's (`narrowP`), and the code,
which leaves no secret residue, leaves the two runs agreeing outside its
buffers, and on the copies, which it may not write; the `free` then loses
the frame, the same way in both runs. -/

theorem readW64_byte (m : Mem) (a : Addr) {i : Nat} (hi : i < 8) :
    m (a + BitVec.ofNat 64 i) = (m.readW a 64).extractLsb' (8 * i) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hi]
  simp only [Mem.readW]
  rfl

/-- Two memories with the same 64-bit word at `a` agree on its bytes. -/
theorem mem_eq_of_readW {m₁ m₂ : Mem} {a x : Addr} (h : m₁.readW a 64 = m₂.readW a 64)
    (hx : (x - a).toNat < 8) : m₁ x = m₂ x := by
  have e : x = a + BitVec.ofNat 64 (x - a).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e, readW64_byte m₁ a hx, readW64_byte m₂ a hx, h]

/-- Every argument of `sig` is a public 64-bit word. -/
abbrev AllPub64 (sig : Sig) : Prop :=
  ∀ i < (sig.words abi.ptrBits).length, (sig.params.flatMap (·.2.pubs)).getD i false = true ∧
    ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64 = 64

section
variable (bytes : Nat) (w : State)
theorem copiedState_c : ∀ m, (copiedState bytes w m).c = w.c
  | 0 => rfl
  | m + 1 => copiedState_c m
theorem copiedState_nf : ∀ m, (copiedState bytes w m).nf = w.nf
  | 0 => rfl
  | m + 1 => copiedState_nf m
theorem copiedState_zf : ∀ m, (copiedState bytes w m).zf = w.zf
  | 0 => rfl
  | m + 1 => copiedState_zf m
theorem copiedState_vf : ∀ m, (copiedState bytes w m).vf = w.vf
  | 0 => rfl
  | m + 1 => copiedState_vf m
theorem copiedState_unknowns : ∀ m, (copiedState bytes w m).unknowns = w.unknowns
  | 0 => rfl
  | m + 1 => copiedState_unknowns m
end

theorem setPtrState_x16 (bytes m : Nat) (r : Reg) (off : Nat) (u : State) :
    (setPtrState bytes m r off u).gpr .x16 = u.sp := by
  show ((copiedState bytes (baseState u) m).write .x .x17
    ((copiedState bytes (baseState u) m).gpr r + BitVec.ofNat 64 off)).gpr .x16 = _
  rw [RegUpd.gpr_write_of_ne _ _ _ (by decide), copiedState_gpr _ _ (by decide)]
  exact baseState_x16 u

theorem setPtrState_x17 (bytes m : Nat) {r : Reg} (off : Nat) (u : State) (hr16 : r ≠ .x16)
    (hr17 : r ≠ .x17) : (setPtrState bytes m r off u).gpr .x17 = u.gpr r + BitVec.ofNat 64 off := by
  show ((copiedState bytes (baseState u) m).write .x .x17
    ((copiedState bytes (baseState u) m).gpr r + BitVec.ofNat 64 off)).gpr .x17 = _
  rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, copiedState_gpr _ _ hr17,
    RegUpd.gpr_write_of_ne _ _ _ hr16]

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {pre' : Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → Prop)}
  {post' : (sig.withRo nm e n).Post abi.ptrBits}
  {leak' : Option (Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → List Nat))}

/-- Two runs that agree on the public data of a signature whose arguments are
all public words have the same arguments. -/
theorem allArgs_eq_of_pub (hA : ArgsOk sig) (hl : Sig.noLists sig.params = true) (hall : AllPub64 sig)
    {s₁ s₂ : State} (hp : (sig.contract abi pre post wa stack leak).pub s₁ s₂) :
    allArgs sig s₁ = allArgs sig s₂ := by
  rw [pub_args hA hl] at hp
  have l₁ := allArgs_length sig s₁
  have l₂ := allArgs_length sig s₂
  refine List.ext_getElem (l₁.trans l₂.symm) fun i h₁ h₂ => ?_
  have hi : i < (sig.words abi.ptrBits).length := l₁ ▸ h₁
  have := hp.2 i (hall i hi).1
  rw [(hall i hi).2, BitVec.setWidth_eq, BitVec.setWidth_eq, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.getD_some, Option.getD_some] at this
  exact this

end


theorem narrowP_unknowns (sig : Sig) (e : Elem) (n bytes off : Nat) (s : State) :
    (narrowP sig e n bytes off s).unknowns = s.unknowns :=
  copiedState_unknowns bytes _ _

/-- The doubleword of a region that holds the byte `x`: the region from
`base`, at offset 8 times the byte's offset over 8. -/
theorem slot_of_contains {base x : Addr} {len : Nat} (h : (⟨base, len⟩ : Region).Contains x 1) :
    (x - (base + BitVec.ofNat 64 (8 * ((x - base).toNat / 8)))).toNat < 8 ∧
      8 * ((x - base).toNat / 8) < len := by
  simp only [Region.Contains] at h
  have hb := base.isLt
  have hx := x.isLt
  have hd := (x - base).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h hd ⊢
  generalize x.toNat = X at *
  generalize base.toNat = B at *
  omega

/-- The stack arguments of two states with the same arguments. -/
theorem stackArg_eq_of_allArgs {sig : Sig} (hk : 8 ≤ (sig.words abi.ptrBits).length) {s₁ s₂ : State}
    (h : allArgs sig s₁ = allArgs sig s₂) {j : Nat} (hj : j < nStack sig) :
    stackArg s₁ j = stackArg s₂ j := by
  have := congrArg (·[8 + j]?) h
  simp only [allArgs, argRegs_take hk] at this
  rw [List.getElem?_append_right (by simp [argRegs]), List.getElem?_append_right (by simp [argRegs])] at this
  simpa [argRegs, hj] using this

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The copies, in two runs with the same arguments and stack pointer. -/
theorem narrowP_copies (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) (hl : Sig.noLists sig.params = true) {s₁ s₂ : State}
    (h₁ : (sig.contract abi pre post wa (stack + bytes) leak).pre s₁)
    (h₂ : (sig.contract abi pre post wa (stack + bytes) leak).pre s₂)
    (hargs : allArgs sig s₁ = allArgs sig s₂) (hsp : s₁.sp = s₂.sp) (hx : s₁.gpr .x0 = s₂.gpr .x0)
    {x : Addr} (hcx : (⟨s₁.sp - BitVec.ofNat 64 bytes, 8 * (nStack sig + 1)⟩ : Region).Contains x 1) :
    (narrowP sig e n bytes off s₁).mem x = (narrowP sig e n bytes off s₂).mem x := by
  obtain ⟨-, -, hv₁, hlast₁⟩ := ptrState_run h₁ hA hb hl
  obtain ⟨-, -, hv₂, hlast₂⟩ := ptrState_run h₂ hA hb hl
  obtain ⟨hslot, hj⟩ := slot_of_contains hcx
  generalize (x - (s₁.sp - BitVec.ofNat 64 bytes)).toNat / 8 = j at hslot hj
  refine mem_eq_of_readW (a := s₁.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j)) ?_ hslot
  have a₁ : s₁.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j) =
      stackArgAddr (setPtrState bytes (nStack sig) .x0 off (allocated bytes s₁)) j := by
    rw [stackArgAddr, setPtrState_sp]; rfl
  have a₂ : s₁.sp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j) =
      stackArgAddr (setPtrState bytes (nStack sig) .x0 off (allocated bytes s₂)) j := by
    rw [stackArgAddr, setPtrState_sp, hsp]; rfl
  have key : stackArg (setPtrState bytes (nStack sig) .x0 off (allocated bytes s₁)) j =
      stackArg (setPtrState bytes (nStack sig) .x0 off (allocated bytes s₂)) j := by
    rcases Nat.lt_or_ge j (nStack sig) with hjl | hjl
    · rw [hv₁ j hjl, hv₂ j hjl]
      exact stackArg_eq_of_allArgs hk hargs hjl
    · obtain rfl : j = nStack sig := by omega
      rw [hlast₁, hlast₂, hx]
  unfold stackArg at key
  rw [← a₁, ← a₂] at key
  exact key

end

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {pre' : Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → Prop)}
  {post' : (sig.withRo nm e n).Post abi.ptrBits}
  {leak' : Option (Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → List Nat))}

/-- A byte outside the regions of `narrowP s` lies outside every region of
`ptrRegions`. -/
theorem notIn_ptrRegions {s : State} {x : Addr}
    (hx : ∀ r ∈ (narrowP sig e n bytes off s).rd ++ (narrowP sig e n bytes off s).wr, ¬ r.Contains x 1) :
    ∀ a ∈ ptrRegions sig e n bytes off s, ¬ a.1.Contains x 1 := fun a ha hca => by
  cases h2 : a.2 with
  | false => exact hx a.1 (List.mem_append_left _
      (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [h2]⟩, rfl⟩)) hca
  | true => exact hx a.1 (List.mem_append_right _
      (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, h2⟩, rfl⟩)) hca

/-- A region of a state of the contract is one of its buffers or its argument
area. -/
theorem mem_allRegions {s : State} (hA : ArgsOk sig) (hl : Sig.noLists sig.params = true)
    (hs : (sig.contract abi pre post wa stack leak).pre s) {r : Region} (hr : r ∈ s.rd ++ s.wr) :
    ∃ a ∈ allRegions sig s, a.1 = r := by
  rw [pre_args hA hl] at hs
  obtain ⟨-, hrd, hwr, -⟩ := hs
  rcases List.mem_append.mp hr with hr | hr
  · rw [hrd] at hr; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩
  · rw [hwr] at hr; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩

/-- Two runs that agree outside the function's buffers, with the same
arguments, start the code from states that agree outside its regions. -/
theorem outside_narrowP (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) (hl : Sig.noLists sig.params = true) {s₁ s₂ : State}
    (h₁ : (sig.contract abi pre post wa (stack + bytes) leak).pre s₁)
    (h₂ : (sig.contract abi pre post wa (stack + bytes) leak).pre s₂)
    (hargs : allArgs sig s₁ = allArgs sig s₂) (ho : Outside 0 s₁ s₂) :
    Outside 0 (narrowP sig e n bytes off s₁) (narrowP sig e n bytes off s₂) := by
  obtain ⟨sp₁, gq₁, v₁, -, fr₁⟩ := narrowP_facts (nm := "") (e := e) (n := n) hA hk hb h₁ hl
  obtain ⟨sp₂, gq₂, v₂, -, fr₂⟩ := narrowP_facts (nm := "") (e := e) (n := n) hA hk hb h₂ hl
  obtain ⟨hrd, hwr, hg, hx0, hsp, hc, hn, hz, hvf, hdi, hvv, hm⟩ := ho
  have hx : s₁.gpr .x0 = s₂.gpr .x0 := by simpa using hx0
  have hR : ptrRegions sig e n bytes off s₁ = ptrRegions sig e n bytes off s₂ := by
    simp only [ptrRegions, ptrRegion, hargs, hx, hsp]
  have hfit : s₁.sp.toNat + 8 * nStack sig ≤ 2 ^ 64 := by
    have h := h₁; rw [pre_args hA hl] at h; exact h.1.2
  refine ⟨?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx' => ?_⟩
  · show (((ptrRegions sig e n bytes off s₁).filter (!·.2)).map (·.1)) =
      (((ptrRegions sig e n bytes off s₂).filter (!·.2)).map (·.1))
    rw [hR]
  · show (((ptrRegions sig e n bytes off s₁).filter (·.2)).map (·.1)) =
      (((ptrRegions sig e n bytes off s₂).filter (·.2)).map (·.1))
    rw [hR]
  · show (setPtrState bytes (nStack sig) .x0 off (allocated bytes s₁)).gpr q =
      (setPtrState bytes (nStack sig) .x0 off (allocated bytes s₂)).gpr q
    by_cases h16 : q = .x16
    · subst h16; rw [setPtrState_x16, setPtrState_x16]; show s₁.sp - _ = s₂.sp - _; rw [hsp]
    by_cases h17 : q = .x17
    · subst h17
      rw [setPtrState_x17 _ _ _ _ (by decide) (by decide), setPtrState_x17 _ _ _ _ (by decide) (by decide)]
      show s₁.gpr .x0 + _ = s₂.gpr .x0 + _; rw [hx]
    rw [setPtrState_gpr _ _ _ _ _ h16 h17, setPtrState_gpr _ _ _ _ _ h16 h17]
    exact hg q hq
  · rw [gq₁ .x0 (by decide) (by decide), gq₂ .x0 (by decide) (by decide), hx]
  · rw [sp₁, sp₂, hsp]
  · show (copiedState bytes (baseState (allocated bytes s₁)) (nStack sig)).c =
      (copiedState bytes (baseState (allocated bytes s₂)) (nStack sig)).c
    rw [copiedState_c, copiedState_c]; exact hc
  · show (copiedState bytes (baseState (allocated bytes s₁)) (nStack sig)).nf =
      (copiedState bytes (baseState (allocated bytes s₂)) (nStack sig)).nf
    rw [copiedState_nf, copiedState_nf]; exact hn
  · show (copiedState bytes (baseState (allocated bytes s₁)) (nStack sig)).zf =
      (copiedState bytes (baseState (allocated bytes s₂)) (nStack sig)).zf
    rw [copiedState_zf, copiedState_zf]; exact hz
  · show (copiedState bytes (baseState (allocated bytes s₁)) (nStack sig)).vf =
      (copiedState bytes (baseState (allocated bytes s₂)) (nStack sig)).vf
    rw [copiedState_vf, copiedState_vf]; exact hvf
  · rw [narrowP_dit, narrowP_dit, hdi]
  · rw [v₁, v₂, hvv]
  · have hn' := notIn_ptrRegions hx'
    have hcp : ¬ (⟨s₁.sp - BitVec.ofNat 64 bytes, 8 * (nStack sig + 1)⟩ : Region).Contains x 1 :=
      hn' _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rw [fr₁ x (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hcp),
      fr₂ x (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [← hsp]; exact hcp)]
    by_cases hout : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1
    · exact hm x hout
    · obtain ⟨r, hr, hcr⟩ : ∃ r ∈ s₁.rd ++ s₁.wr, r.Contains x 1 :=
        Classical.byContradiction fun hne => hout fun r hr hcr => hne ⟨r, hr, hcr⟩
      obtain ⟨a, ha, rfl⟩ := mem_allRegions hA hl h₁ hr
      rcases List.mem_append.mp ha with ha | ha
      · exact absurd hcr (hn' a (List.mem_append_left _ ha))
      · simp only [argArea] at ha
        split at ha
        · cases ha
        · simp only [List.mem_singleton] at ha; subst ha
          obtain ⟨hslot, hj⟩ := slot_of_contains hcr
          have e₀ : stackArgAddr s₁ 0 + BitVec.ofNat 64 (8 * ((x - stackArgAddr s₁ 0).toNat / 8)) =
              stackArgAddr s₁ ((x - stackArgAddr s₁ 0).toNat / 8) := by
            simp only [stackArgAddr, Nat.mul_zero, BitVec.add_zero]
          rw [e₀] at hslot
          generalize (x - stackArgAddr s₁ 0).toNat / 8 = j at hslot hj
          refine mem_eq_of_readW (a := stackArgAddr s₁ j) ?_ hslot
          have key := stackArg_eq_of_allArgs hk hargs (j := j) (by omega)
          unfold stackArg at key
          rw [show stackArgAddr s₂ j = stackArgAddr s₁ j by simp only [stackArgAddr, hsp]] at key
          exact key

end

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes off : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {pre' : Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → Prop)}
  {post' : (sig.withRo nm e n).Post abi.ptrBits}
  {leak' : Option (Curry ((sig.withRo nm e n).words abi.ptrBits) (Mem → List Nat))}

/-- The facts of the contract's precondition the frame needs: the stack it
leaves, and its buffers, apart from the frame and within the regions. -/
theorem frameFacts (hA : ArgsOk sig) (hl : Sig.noLists sig.params = true) (hb : PtrFits (nStack sig) bytes off)
    {s : State} (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s) :
    stack + bytes ≤ s.sp.toNat ∧
      (∀ a ∈ Sig.bufs sig.params (allArgs sig s), a.1.Disjoint ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩) ∧
      (∀ a ∈ Sig.bufs sig.params (allArgs sig s), a.1 ∈ s.rd ++ s.wr) := by
  have hb0 := hb.1
  rw [pre_args hA hl] at hs
  obtain ⟨⟨hst, -⟩, hrd, hwr, -, hres, -, -⟩ := hs
  have hsb : stack + bytes ≤ s.sp.toNat := by rcases hst with h | h <;> omega_using [h]
  have hbelow : below s.sp (stack + bytes) ∈ stackBelow s.sp (stack + bytes) := by
    rw [stackBelow_pos _ (by omega_using [hb0])]; simp
  refine ⟨hsb, fun a ha => ?_, fun a ha => ?_⟩
  · exact (Region.Disjoint.symm (hres _ hbelow a (List.mem_append_left _ ha))).sub_right
      (Offset.sub_below _ (by omega_using []) (by omega_using []))
  · cases h2 : a.2 with
    | false =>
      refine List.mem_append_left _ ?_
      rw [hrd]
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, by simp [h2]⟩, rfl⟩
    | true =>
      refine List.mem_append_right _ ?_
      rw [hwr]
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, h2⟩, rfl⟩

/-- The copies lie within the frame. -/
theorem copies_frame {s : State} {x : Addr} {m : Nat} (hm : 8 * (m + 1) ≤ bytes)
    (h : (⟨s.sp - BitVec.ofNat 64 bytes, 8 * (m + 1)⟩ : Region).Contains x 1) :
    (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ : Region).Contains x 1 := by
  simp only [Region.Contains] at h ⊢; omega

open Scrub in
/-- The code does not write the copies: they are read-only, and above its
stack pointer, where its frames are not. -/
theorem exec_keeps_copies {c : Prog isa} (hA : ArgsOk sig) (hk : 8 ≤ (sig.words abi.ptrBits).length)
    (hb : PtrFits (nStack sig) bytes off) (hl : Sig.noLists sig.params = true)
    (hd : 16 * c.aarch64Depth ≤ stack) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s) {u : List Leak} {s₃ : State}
    (f : Exec isa c (narrowP sig e n bytes off s) u s₃) {x : Addr}
    (hcx : (⟨s.sp - BitVec.ofNat 64 bytes, 8 * (nStack sig + 1)⟩ : Region).Contains x 1) :
    s₃.mem x = (narrowP sig e n bytes off s).mem x := by
  obtain ⟨hsb, hbufF, -⟩ := frameFacts (post := post) (leak := leak) hA hl hb hs
  obtain ⟨hsp, -⟩ := narrowP_facts (nm := "") (e := e) (n := n) hA hk hb hs hl
  have hlt := s.sp.isLt
  have hd64 : 16 * c.aarch64Depth < 2 ^ 64 := by omega
  refine Exec.frameSp f hd64 x fun r hr hcr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · change r ∈ (((ptrRegions sig e n bytes off s).filter (·.2)).map (·.1)) at hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, ha2⟩ := List.mem_filter.mp ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hbufF a ha x hcr (copies_frame hb.1 hcx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp at ha2
  · simp only [List.mem_singleton] at hr; subst hr
    rw [hsp] at hcr
    refine not_below (W := 16 * c.aarch64Depth) (Nat.le_refl _) ?_ ?_ hcr
    · rw [toNat_sub_ofNat' (by omega)]; omega
    · intro hlt'
      simp only [Region.Contains] at hcx
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hlt' hcx
      have := x.isLt
      generalize x.toNat = X at *
      generalize s.sp.toNat = S at *
      omega

open Scrub RTaintG RTaintF in
/-- Code verified for the function with the array, which returns without
secret residue, which calls nothing indirectly (`inames c = []`) and whose frames fit in the
stack its contract leaves it (`hd`), returns without secret residue when
`withPtrArg` runs it, if every argument is a public word (`hall`): the frame
then holds only what two runs agree on. -/
theorem noResidue_ptrArg {c : Prog isa} {rb : Nat}
    (hv : Verified target c ((sig.withRo nm e n).contract abi pre' post' wa stack leak'))
    (hr : NoResidue c ((sig.withRo nm e n).contract abi pre' post' wa stack leak') rb)
    (hk : 8 ≤ (sig.words abi.ptrBits).length) (hb : PtrFits (nStack sig) bytes off)
    (hpw : PtrInBuf sig e n off) (h0 : FirstPubAddr sig) (hall : AllPub64 sig)
    (hic : inames c = []) (hd : 16 * c.aarch64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ →
      Curry.apply ((sig.withRo nm e n).words abi.ptrBits) pre' (vs ++ [vs.headD 0 + BitVec.ofNat 64 off]) m₂)
    (hleak : ∀ vs₁ vs₂ m₁ m₂ m₁' m₂', vs₁.length = (sig.words abi.ptrBits).length →
      vs₂.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs₁, ∀ a, b.1.Contains a 1 → m₁' a = m₁ a) →
      (∀ b ∈ Sig.bufs sig.params vs₂, ∀ a, b.1.Contains a 1 → m₂' a = m₂ a) →
      leakAgree leak vs₁ m₁ vs₂ m₂ →
      leakAgree leak' (vs₁ ++ [vs₁.headD 0 + BitVec.ofNat 64 off]) m₁'
        (vs₂ ++ [vs₂.headD 0 + BitVec.ofNat 64 off]) m₂')
    (hl : Sig.noLists sig.params = true := by decide) :
    NoResidue (withPtrArg bytes (nStack sig) .x0 off c)
      (sig.contract abi pre post wa (stack + bytes) leak) rb := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂
  have hA : ArgsOk sig := argsOk_of_pre h₁
  -- Each run is the code's from `narrowP`, then the `free`.
  have run : ∀ s t s', (sig.contract abi pre post wa (stack + bytes) leak).pre s →
      Exec isa (withPtrArg bytes (nStack sig) .x0 off c) s t s' →
      ∃ u s₃, Exec isa c (narrowP sig e n bytes off s) u s₃ ∧ s' = popState bytes s s₃ := by
    intro s t s' hs ex
    obtain ⟨u, s₃, f, ha, -⟩ := hv.1 _ (narrowP_pre (post' := post') (leak' := leak') hA hk hb hpw hpre hs hl)
    obtain ⟨x, -⟩ := withPtrArg_run hA hk hb hpw hs f ha hl
    obtain ⟨-, rfl⟩ := Exec.det ex x
    exact ⟨u, s₃, f, rfl⟩
  obtain ⟨u₁, s₃₁, f₁, rfl⟩ := run _ _ _ h₁ e₁
  obtain ⟨u₂, s₃₂, f₂, rfl⟩ := run _ _ _ h₂ e₂
  have pre₁ := narrowP_pre (post' := post') (leak' := leak') hA hk hb hpw hpre h₁ hl
  have pre₂ := narrowP_pre (post' := post') (leak' := leak') hA hk hb hpw hpre h₂ hl
  have pub := narrowP_pub (pre' := pre') (post' := post') hA hk hb h0 h₁ h₂ hp hl hleak
  have hargs := allArgs_eq_of_pub hA hl hall hp
  have hx : s₁.gpr .x0 = s₂.gpr .x0 := by simpa using ho.2.2.2.1
  have hsp : s₁.sp = s₂.sp := ho.2.2.2.2.1
  have hin := outside_narrowP (e := e) (n := n) (off := off) hA hk hb hl h₁ h₂ hargs ho
  have hU : (narrowP sig e n bytes off s₁).unknowns = (narrowP sig e n bytes off s₂).unknowns := by
    rw [narrowP_unknowns, narrowP_unknowns, hu]
  obtain ⟨-, -, g3, x3, -, c3, n3, z3, vf3, d3, vv3, m3⟩ := hr _ _ _ _ _ _ pre₁ pre₂ pub hin hU f₁ f₂
  have hU3 : s₃₁.unknowns = s₃₂.unknowns :=
    (Exec.unknowns_agreeS f₁ [] [] f₂ (by rw [hic]; simp) hU
      (by rw [List.append_nil, List.append_nil]; exact hv.2.1 _ _ _ _ _ _ pre₁ pre₂ pub f₁ f₂)).2
  obtain ⟨hrd₃, hwr₃, -⟩ := Exec.rdwr f₁
  obtain ⟨-, -, hbufIn⟩ := frameFacts (post := post) (leak := leak) hA hl hb h₁
  obtain ⟨b, hbm, -, hcon, -⟩ := hpw _ (allArgs_length sig s₁)
    (by have h := h₁; rw [pre_args hA hl] at h; exact h.2.2.2.2.2.1)
  rw [allArgs_head sig hk s₁] at hcon
  have hsub := Region.sub_of_contains hcon
  refine ⟨ho.1, ho.2.1, g3, x3, hsp, c3, n3, z3, vf3, d3, vv3, fun x hx' => ?_⟩
  change ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1 at hx'
  show lose s₃₁.mem (s₁.sp - BitVec.ofNat 64 bytes) bytes s₃₁.unknowns x =
    lose s₃₂.mem (s₂.sp - BitVec.ofNat 64 bytes) bytes s₃₂.unknowns x
  rw [← hsp, ← hU3]
  -- The code's regions: the buffers, within `s₁`'s, the array, within one of
  -- them, and the copies.
  have inner : ∀ r ∈ s₃₁.rd ++ s₃₁.wr, r.Contains x 1 →
      (⟨s₁.sp - BitVec.ofNat 64 bytes, 8 * (nStack sig + 1)⟩ : Region).Contains x 1 := by
    intro r hr hcr
    rw [hrd₃, hwr₃] at hr
    have hr' : ∃ a ∈ ptrRegions sig e n bytes off s₁, a.1 = r := by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr; exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr; exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hr'
    rcases List.mem_append.mp ha with ha | ha
    · exact absurd hcr (hx' a.1 (hbufIn a ha))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact absurd (hsub x hcr) (hx' b.1 (hbufIn b hbm))
      · exact hcr
  by_cases hf : (x - (s₁.sp - BitVec.ofNat 64 bytes)).toNat < bytes
  · refine lose_agree ?_
    by_cases hxi : ∀ r ∈ s₃₁.rd ++ s₃₁.wr, ¬ r.Contains x 1
    · exact m3 x hxi
    · obtain ⟨r, hr, hcr⟩ : ∃ r ∈ s₃₁.rd ++ s₃₁.wr, r.Contains x 1 :=
        Classical.byContradiction fun hne => hxi fun r hr hcr => hne ⟨r, hr, hcr⟩
      have hcx := inner r hr hcr
      rw [exec_keeps_copies hA hk hb hl hd h₁ f₁ hcx,
        exec_keeps_copies hA hk hb hl hd h₂ f₂ (by rw [← hsp]; exact hcx)]
      exact narrowP_copies hA hk hb hl h₁ h₂ hargs hsp hx hcx
  · rw [lose_out hf, lose_out hf]
    refine m3 x fun r hr hcr => ?_
    have hcx := inner r hr hcr
    simp only [Region.Contains] at hcx
    exact hf (by omega_using [hcx, hb.1])

end

/-! ## A longer read-only first array

A function proven against the contract of a signature whose first parameter
is a read-only array of `n` elements is proven against the same contract with
that array `n' ≥ n` elements long and a stronger precondition
(`Verified.widenFirst`): it runs as it does with the array's region narrowed
to its first `n` elements. It returns without secret residue too
(`noResidue_widenFirst`) if two runs agree on the bytes the longer array adds
that no other region of the function's holds (`hextra`). -/

/-- The signature with a read-only first array of `n` elements of `e`. -/
abbrev firstArraySig (name : String) (e : Elem) (n : Nat) (rest : List (String × Param))
    (ret : Option IntTy) : Sig :=
  { params := (name, .array false e n) :: rest, ret := ret }

/-- The regions `rs`, with the first narrowed to at most `len` bytes. -/
def narrowHead (len : Nat) (rs : List Region) : List Region :=
  match rs with
  | [] => []
  | r :: rs => ⟨r.base, min len r.len⟩ :: rs

theorem narrowHead_append_prefix (len : Nat) (rs ws : List Region) :
    List.Forall₂ Region.Prefix (narrowHead len rs ++ ws) (rs ++ ws) := by
  have refl : ∀ rs : List Region, List.Forall₂ Region.Prefix rs rs := fun rs => by
    induction rs with
    | nil => exact .nil
    | cons r rs ih => exact .cons ⟨rfl, Nat.le_refl _⟩ ih
  cases rs with
  | nil => exact refl _
  | cons r rs => exact .cons ⟨rfl, Nat.min_le_right ..⟩ (refl _)

section
variable {name : String} {e : Elem} {n n' : Nat} {rest : List (String × Param)} {ret : Option IntTy}
  {pre : Curry ((firstArraySig name e n rest ret).words abi.ptrBits) (Mem → Prop)}
  {pre' : Curry ((firstArraySig name e n' rest ret).words abi.ptrBits) (Mem → Prop)}
  {post : (firstArraySig name e n rest ret).Post abi.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry ((firstArraySig name e n rest ret).words abi.ptrBits) (Mem → List Nat))}

/-- The regions of the signature with a first array of `n` elements. -/
theorem allRegions_first (hk : 8 ≤ ((firstArraySig name e n rest ret).words abi.ptrBits).length)
    (s : State) :
    allRegions (firstArraySig name e n rest ret) s =
      (⟨s.gpr .x0, n * e.size⟩, false) ::
        (Sig.bufs rest (allArgs (firstArraySig name e n rest ret) s).tail ++
          argArea (firstArraySig name e n rest ret) s) := by
  have h : allArgs (firstArraySig name e n rest ret) s =
      s.gpr .x0 :: (allArgs (firstArraySig name e n rest ret) s).tail := by
    rw [allArgs, argRegs_take hk]; rfl
  rw [allRegions, h]
  rfl

/-- The state with the first array's region narrowed to `n` elements. -/
abbrev narrowFirst (n : Nat) (e : Elem) (s : State) : State :=
  s.withRegions (narrowHead (n * e.size) s.rd) s.wr

/-- The precondition of the contract with the longer first array gives the
one with the shorter, in `narrowFirst`. -/
theorem pre_narrowFirst (hn : n ≤ n') (hk : 8 ≤ ((firstArraySig name e n rest ret).words abi.ptrBits).length)
    (hl : Sig.noLists rest = true)
    (hp : ∀ vs m, vs.length = ((firstArraySig name e n rest ret).words abi.ptrBits).length →
      Curry.apply _ pre' vs m → Curry.apply _ pre vs m)
    {s : State} (hs : ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak).pre s) :
    ((firstArraySig name e n rest ret).contract abi pre post wa stack leak).pre (narrowFirst n e s) := by
  have hl' : Sig.noLists (firstArraySig name e n rest ret).params = true := by
    simpa [Sig.noLists] using hl
  have hA' : ArgsOk (firstArraySig name e n' rest ret) := argsOk_of_pre hs
  have hA : ArgsOk (firstArraySig name e n rest ret) := hA'
  rw [pre_args (sig := firstArraySig name e n' rest ret) (pre := pre') (post := post) (leak := leak)
    hA' (by simpa [Sig.noLists] using hl)] at hs
  refine (pre_args hA hl').mpr ?_
  obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpre⟩ := hs
  have hR' := allRegions_first (name := name) (e := e) (n := n') (rest := rest) (ret := ret) hk s
  have hR := allRegions_first (name := name) (e := e) (n := n) (rest := rest) (ret := ret) hk
    (narrowFirst n e s)
  have hsub : Region.Sub ⟨s.gpr .x0, n * e.size⟩ ⟨s.gpr .x0, n' * e.size⟩ :=
    Region.sub_prefix (Nat.mul_le_mul_right _ hn)
  have eA : allArgs (firstArraySig name e n rest ret) (narrowFirst n e s) =
      allArgs (firstArraySig name e n' rest ret) s := rfl
  have eB : argArea (firstArraySig name e n rest ret) (narrowFirst n e s) =
      argArea (firstArraySig name e n' rest ret) s := rfl
  rw [eA, eB] at hR
  rw [hR'] at hrd hwr hpw hres
  refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show narrowHead (n * e.size) s.rd = _
    rw [hrd, hR]
    simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.map_cons, narrowHead,
      Nat.min_eq_left (Nat.mul_le_mul_right e.size hn)]
    rfl
  · show s.wr = _
    rw [hwr, hR]
    simp
  · rw [hR]
    rw [List.pairwise_cons] at hpw ⊢
    exact ⟨fun b hb hd => (hpw.1 b hb hd).sub_left hsub, hpw.2⟩
  · rw [hR]
    intro r hr' a ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact (hres r hr' _ (List.mem_cons_self ..)).sub_right hsub
    · exact hres r hr' a (List.mem_cons_of_mem _ ha')
  · intro a ha'
    rw [eA] at ha'
    have hb := hnw
    have e0 : allArgs (firstArraySig name e n' rest ret) s =
        s.gpr .x0 :: (allArgs (firstArraySig name e n' rest ret) s).tail := by
      rw [allArgs, argRegs_take (k := ((firstArraySig name e n' rest ret).words abi.ptrBits).length) hk]; rfl
    rw [e0] at ha' hb
    rcases List.mem_cons.mp ha' with rfl | ha'
    · have h1 := hb _ (List.mem_cons_self ..)
      have h2 := Nat.mul_le_mul_right e.size hn
      dsimp only at *; omega_using [h1, h2]
    · exact hb a (List.mem_cons_of_mem _ ha')
  · exact hp _ _ (allArgs_length _ s) hpre

/-- Moving a proof to a longer read-only first array and a stronger
precondition, all else the same. -/
theorem Verified.widenFirst {c : Prog isa} (hn : n ≤ n')
    (hk : 8 ≤ ((firstArraySig name e n rest ret).words abi.ptrBits).length) (hl : Sig.noLists rest = true)
    (h : Verified target c ((firstArraySig name e n rest ret).contract abi pre post wa stack leak))
    (hp : ∀ vs m, vs.length = ((firstArraySig name e n rest ret).words abi.ptrBits).length →
      Curry.apply _ pre' vs m → Curry.apply _ pre vs m)
    (hsat : ∃ s, ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak).pre s) :
    Verified target c ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak) := by
  have hl' : Sig.noLists (firstArraySig name e n rest ret).params = true := by
    simpa [Sig.noLists] using hl
  have hA' : ArgsOk (firstArraySig name e n' rest ret) := let ⟨_, hs⟩ := hsat; argsOk_of_pre hs
  have hA : ArgsOk (firstArraySig name e n rest ret) := hA'
  refine regionModel.verified_narrowTo (T := target) (fun _ _ _ _ h => h) h
    (fun s => narrowHead (n * e.size) s.rd) (fun s => s.wr) (fun _ hs => pre_narrowFirst hn hk hl hp hs) ?_
    (fun _ _ => Covers.refl _) ?_ ?_ hsat
  · exact fun s _ _ _ => InRegions.of_prefix (narrowHead_append_prefix _ _ _)
  · intro s s' _ h
    rw [post_args hA] at h
    rw [post_args (sig := firstArraySig name e n' rest ret) (pre := pre') (post := post) (leak := leak) hA']
    exact h
  · intro s₁ s₂ _ _ h
    rw [pub_args (sig := firstArraySig name e n' rest ret) (pre := pre') (post := post) (leak := leak)
      hA' (by simpa [Sig.noLists] using hl)] at h
    rw [pub_args hA hl']
    exact h

end

section
variable {name : String} {e : Elem} {n n' : Nat} {rest : List (String × Param)} {ret : Option IntTy}
  {pre : Curry ((firstArraySig name e n rest ret).words abi.ptrBits) (Mem → Prop)}
  {pre' : Curry ((firstArraySig name e n' rest ret).words abi.ptrBits) (Mem → Prop)}
  {post : (firstArraySig name e n rest ret).Post abi.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry ((firstArraySig name e n rest ret).words abi.ptrBits) (Mem → List Nat))}

/-- Code that returns without secret residue against the contract with the
shorter first array does against the one with the longer, if two runs agree
on the bytes of the longer array outside the regions of the shorter
(`hextra`). -/
theorem noResidue_widenFirst {c : Prog isa} {rb : Nat} (hn : n ≤ n')
    (hk : 8 ≤ ((firstArraySig name e n rest ret).words abi.ptrBits).length) (hl : Sig.noLists rest = true)
    (h : Verified target c ((firstArraySig name e n rest ret).contract abi pre post wa stack leak))
    (hr : NoResidue c ((firstArraySig name e n rest ret).contract abi pre post wa stack leak) rb)
    (hp : ∀ vs m, vs.length = ((firstArraySig name e n rest ret).words abi.ptrBits).length →
      Curry.apply _ pre' vs m → Curry.apply _ pre vs m)
    (hextra : ∀ s₁ s₂,
      ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak).pre s₁ →
      ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak).pre s₂ →
      ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak).pub s₁ s₂ →
      ∀ x, (⟨s₁.gpr .x0, n' * e.size⟩ : Region).Contains x 1 →
        ¬ (⟨s₁.gpr .x0, n * e.size⟩ : Region).Contains x 1 →
        (∀ a ∈ Sig.bufs rest (allArgs (firstArraySig name e n' rest ret) s₁).tail, ¬ a.1.Contains x 1) →
        s₁.mem x = s₂.mem x) :
    NoResidue c ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak) rb := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp' ho hu e₁ e₂
  have hl' : Sig.noLists (firstArraySig name e n rest ret).params = true := by
    simpa [Sig.noLists] using hl
  have hA' : ArgsOk (firstArraySig name e n' rest ret) := argsOk_of_pre h₁
  have hA : ArgsOk (firstArraySig name e n rest ret) := hA'
  have hpub : ((firstArraySig name e n rest ret).contract abi pre post wa stack leak).pub
      (narrowFirst n e s₁) (narrowFirst n e s₂) := by
    have h := hp'
    rw [pub_args (sig := firstArraySig name e n' rest ret) (pre := pre') (post := post) (leak := leak)
      hA' (by simpa [Sig.noLists] using hl)] at h
    rw [pub_args hA hl']
    exact h
  -- Each run is the code's from the narrowed state, with the regions back.
  have run : ∀ s t s', ((firstArraySig name e n' rest ret).contract abi pre' post wa stack leak).pre s →
      Exec isa c s t s' → ∃ s₃, Exec isa c (narrowFirst n e s) t s₃ ∧ s' = s₃.withRegions s.rd s.wr := by
    intro s t s' hs ex
    obtain ⟨u, s₃, f, -⟩ := h.1 _ (pre_narrowFirst hn hk hl hp hs)
    have hw := Exec.widen f (rd := s.rd) (wr := s.wr)
      (fun _ _ => InRegions.of_prefix (narrowHead_append_prefix _ _ _)) (Covers.refl _)
    rw [show (narrowFirst n e s).withRegions s.rd s.wr = s by
      rw [narrowFirst, State.withRegions_withRegions]; exact State.withRegions_of_eq rfl rfl] at hw
    obtain ⟨rfl, rfl⟩ := Exec.det ex hw
    exact ⟨s₃, f, rfl⟩
  obtain ⟨s₃₁, f₁, rfl⟩ := run _ _ _ h₁ e₁
  obtain ⟨s₃₂, f₂, rfl⟩ := run _ _ _ h₂ e₂
  obtain ⟨hrd, hwr, hg, hx0, hsp, hc, hn', hz, hvf, hdi, hvv, hm⟩ := ho
  have hin : Outside 0 (narrowFirst n e s₁) (narrowFirst n e s₂) := by
    refine ⟨by show narrowHead _ s₁.rd = narrowHead _ s₂.rd; rw [hrd], hwr, hg, hx0, hsp, hc, hn', hz, hvf,
      hdi, hvv, fun x hx => ?_⟩
    change ∀ r ∈ narrowHead (n * e.size) s₁.rd ++ s₁.wr, ¬ r.Contains x 1 at hx
    show s₁.mem x = s₂.mem x
    by_cases hout : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1
    · exact hm x hout
    · -- In a region of `s₁`'s but not the narrowed state's: the longer array.
      obtain ⟨r, hr, hcr⟩ : ∃ r ∈ s₁.rd ++ s₁.wr, r.Contains x 1 :=
        Classical.byContradiction fun hne => hout fun r hr hcr => hne ⟨r, hr, hcr⟩
      have hs := h₁
      rw [pre_args (sig := firstArraySig name e n' rest ret) (pre := pre') (post := post) (leak := leak)
        hA' (by simpa [Sig.noLists] using hl)] at hs
      obtain ⟨-, hrd₁, hwr₁, -⟩ := hs
      rw [allRegions_first (name := name) (e := e) (n := n') (rest := rest) (ret := ret) hk s₁] at hrd₁
      rw [allRegions_first (name := name) (e := e) (n := n') (rest := rest) (ret := ret) hk s₁] at hwr₁
      simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.map_cons] at hrd₁ hwr₁
      have hhead : ¬ (⟨s₁.gpr .x0, n * e.size⟩ : Region).Contains x 1 := fun hc => hx _
        (List.mem_append_left _ (by rw [hrd₁, narrowHead,
          Nat.min_eq_left (Nat.mul_le_mul_right e.size hn)]; exact List.mem_cons_self ..)) hc
      have hrest : ∀ a ∈ Sig.bufs rest (allArgs (firstArraySig name e n' rest ret) s₁).tail,
          ¬ a.1.Contains x 1 := fun a ha hc => by
        cases h2 : a.2 with
        | false =>
          refine hx a.1 (List.mem_append_left _ ?_) hc
          rw [hrd₁, narrowHead]
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr
            ⟨List.mem_append_left _ ha, by simp [h2]⟩, rfl⟩)
        | true =>
          refine hx a.1 (List.mem_append_right _ ?_) hc
          show a.1 ∈ s₁.wr
          rw [hwr₁]
          exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, h2⟩, rfl⟩
      refine hextra _ _ h₁ h₂ hp' x ?_ hhead hrest
      rcases List.mem_append.mp hr with hr' | hr'
      · rw [hrd₁] at hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hcr
        · refine absurd hcr (hx r (List.mem_append_left _ ?_))
          rw [hrd₁, narrowHead]
          exact List.mem_cons_of_mem _ hr'
      · exact absurd hcr (hx r (List.mem_append_right _ hr'))
  obtain ⟨-, -, g3, x3, sp3, c3, n3, z3, vf3, d3, vv3, m3⟩ :=
    hr _ _ _ _ _ _ (pre_narrowFirst hn hk hl hp h₁) (pre_narrowFirst hn hk hl hp h₂) hpub hin hu f₁ f₂
  obtain ⟨hrd₃, hwr₃, -⟩ := Exec.rdwr f₁
  refine ⟨hrd, hwr, g3, x3, sp3, c3, n3, z3, vf3, d3, vv3, fun x hx => ?_⟩
  change ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1 at hx
  refine m3 x fun r hr hcr => ?_
  rw [hrd₃, hwr₃] at hr
  have := InRegions.of_prefix (narrowHead_append_prefix (n * e.size) s₁.rd s₁.wr) ⟨r, hr, hcr⟩
  obtain ⟨r', hr', hc'⟩ := this
  exact hx r' hr' hc'

end

end VG.AArch64
