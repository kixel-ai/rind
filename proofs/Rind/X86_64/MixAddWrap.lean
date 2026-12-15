module
public import Rind.X86_64.MixAddStack
@[expose] public section

/-! Save and restore the six System V nonvolatile registers around the
core. The inline block stops before its caller's return instruction. -/

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd

def pushed (w : Bool) (s u : S) (d : Nat) (r : Reg) :=
  let v := grow w s u (d+8)
  { v with vg := {v.vg with mem := u.vg.mem.writeW (cursor s (d+8)) (s.vg.gpr r)} }

def popped (w : Bool) (s u : S) (d : Nat) (r : Reg) :=
  let v := shrink w s u d (d+8)
  { v with vg := v.vg.setReg r (s.vg.gpr r) }

variable {w : Bool} {f : Field} {s u v : S} {d : Nat} {r : Reg} {rs : List Reg}

theorem push (hs : Pre w s) (hu : Enter w s d u) (hr : r ≠ .rsp) (hd : d + 8 ≤ size w) :
    Rind.X86_64.exec (.push r) u = some (pushed w s u d r) ∧ Enter w s (d+8) (pushed w s u d r) := by
  have hsp : u.vg.gpr .rsp - 8 = cursor s (d+8) := by
    rw [hu.sp, cursor, cursor, BitVec.ofNat_add, BitVec.sub_sub]; rfl
  refine ⟨?_, ⟨rfl, rfl, hu.rd, hu.rest⟩, ?_, ?_⟩
  · rw [Rind.X86_64.exec, ite_eq_right hr, hsp, move_down hs hu.toLevel (by omega) hd, Option.bind_some]
    have hw : InRegions (grow w s u (d+8)).vg.wr ((grow w s u (d+8)).vg.gpr .rsp) 8 :=
      ⟨_, List.mem_cons_self .., by simp [grow, State.setReg, Region.Contains]⟩
    rw [State.store64, ite_eq_left hw, hu.regs r hr]
    rfl
  · intro j hj
    simp only [pushed, grow, State.setReg, hj, ↓reduceIte, hu.regs _ hj]
  · exact hu.mem.writeW (List.mem_singleton_self _) (s.vg.gpr r)
      (Offset.contains_below _ hd (by omega) (by cases w <;> decide))

theorem saved_word (hs : Pre w s) (hd : d + 8 ≤ size w)
    (hv : Exit w f s (d+8) rs (pushed w s u d r) v) :
    v.vg.mem.readW (cursor s (d+8)) 64 = s.vg.gpr r := by
  let slot : Region := ⟨cursor s (d+8), 8⟩
  have ha : slot.Disjoint (available w s (d+8)) := by
    unfold slot available
    rw [show cursor s (d+8) = cursor s (size w) + BitVec.ofNat 64 (size w - (d+8)) from
      Offset.sub_ofNat_eq _ hd]
    exact Offset.disjoint_base _ (Nat.le_refl _) (by cases w <;> simp [size, scratchSize] <;> omega)
  have ho : slot.Disjoint (output w s) :=
    hs.sep₃.sub_left (Offset.sub_below _ hd (by omega))
  rw [hv.mem.readW (Region.contains_self _ 8) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact ho) (by decide)]
  exact Mem.readW_writeW_self64 _ _ _

theorem pop (hs : Pre w s) (hr : r ≠ .rsp) (hd : d+8 ≤ size w)
    (hv : Exit w f s (d+8) rs (pushed w s u d r) v) :
    Rind.X86_64.exec (.pop r) v = some (popped w s v d r) ∧
      Exit w f s d (r :: rs) u (popped w s v d r) := by
  have hsp : cursor s (d+8) + 8 = cursor s d := by
    unfold cursor
    rw [BitVec.ofNat_add, ← BitVec.sub_sub]; exact BitVec.sub_add_cancel _ _
  have hm := shrink_frame (s := s) (u := v) (Nat.le_add_right d 8) hd
  refine ⟨?_, ⟨?_, rfl, hv.rd, hv.rest⟩, ?_, ?_, ?_⟩
  · have hw : InRegions (v.vg.rd ++ v.vg.wr) (cursor s (d+8)) 8 := by
      rw [hv.wr]
      exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), by simp [Region.Contains]⟩
    rw [Rind.X86_64.exec, ite_eq_right hr, hv.sp, State.load64, ite_eq_left hw,
      saved_word hs hd hv, Option.bind_some, hsp, move_up hs hv.toLevel (by omega) hd]
    rfl
  · simp [popped, shrink, State.setReg, Ne.symm hr]
  · intro j hj
    simp only [popped, shrink, State.setReg]
    split
    · subst j; rfl
    rename_i h
    have hj' := hv.regs j ((List.mem_cons.mp hj).resolve_left h)
    by_cases hjsp : j = .rsp
    · subst j
      rw [hv.sp] at hj'
      have he := (hs.depth hd).1
      rw [hj'] at he
      omega
    simp [hjsp, hj']
  · have hh : Frame [available w s d, output w s] u.vg.mem (pushed w s u d r).vg.mem :=
      (Frame.refl _ _).writeW (List.mem_cons_self ..) (s.vg.gpr r)
        (by simpa using inside_available (s := s) (Nat.le_add_right d 8) hd)
    exact (hh.trans (hv.widen (Nat.le_add_right d 8))).trans (hm.mono (by simp))
  · change Seen _ _ _ _ (observe s (shrink w s v d (d+8)) (result w))
    rw [left_output hs hm]
    exact hv.seen

end rind.x86_64.mixAdd
