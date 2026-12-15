module
public import Rind.Aarch64.VpaesModeStore
@[expose] public section

/-! The odd-block and pair paths load before calling the cipher.
CBC encryption additionally XORs the chaining block before the call. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {j : Job} {i : Nat} {s u : S}

def targets (pair : Bool) (r : VReg) := if pair then [r,r.succ] else [r]

theorem AtBlock.fetch (p : AtBlock j i s) (h : Valid j) (pair : Bool) (r : VReg) (hi : i+batch pair ≤ j.n)
    (ne : r ≠ r.succ) :
    ∃ u, execBlock I [.ld1 (batch pair) .b16 r .x0 true] s = some (u, j.access i pair) ∧
      u.vg.gpr .x0 = j.ptr (i+batch pair) ∧ u.vg.v r = j.block i ∧
      (pair → u.vg.v r.succ = j.block (i+1)) ∧ u.vg.mem = s.vg.mem ∧ Frame s u (targets pair r) [.x0] := by
  have lt : i < j.n := by unfold batch at hi; split at hi <;> omega
  have read := readable_of_write (rs := s.vg.rd) (p.toWalk.write h (k := 0) lt)
  have m : s.vg.mem.read (j.ptr i) 16 = j.block i := by rw [p.mem,h.read (le_refl _) lt]
  cases pair
  · apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [batch, Rind.AArch64.ldVecs, Rind.AArch64.advance, p.src, m, read,
        Nat.reduceLeDiff, eq_self_iff_true, ite_true]
      rfl
    · simp [Layout.access]
    · exact ⟨ptr_next _ _, by simp, by simp, rfl, by simp only [targets, Bool.false_eq_true, ↓reduceIte]; a64_out⟩
  · have lt' : i+1 < j.n := hi
    have read' := readable_of_write (rs := s.vg.rd) (p.toWalk.write h (k := 1) lt')
    have m' : s.vg.mem.read (j.ptr (i+1)) 16 = j.block (i+1) := by rw [p.mem,h.read (by omega) lt']
    rw [← ptr_next] at read' m'
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [batch, Rind.AArch64.ldVecs, Rind.AArch64.advance, p.src, m, m', read, read',
        Nat.reduceLeDiff, eq_self_iff_true, ite_true]
      rfl
    · simp [Layout.access,List.range_succ]; exact ptr_next _ _
    · exact ⟨ptr_pair _ _, by simp [ne], by simp, rfl, by simp only [targets, ↓reduceIte]; a64_out⟩

def dataReg (m : Mode) (pair : Bool) := if m = .ctr then VReg.v6 else input pair

def xorInput (m : Mode) : List Ins := if m = .enc then [vop (.logic .eor .v7 .v7 .v0)] else []
def beforeCall (m : Mode) (pair : Bool) : List Ins :=
  [.ld1 (batch pair) .b16 (dataReg m pair) .x0 true] ++ xorInput m

def Job.operand (j : Job) (i : Nat) :=
  match j.mode with
  | .ctr => counter j.iv0 i
  | .enc => j.block i ^^^ j.chain i
  | .dec => j.block i

/-- The pair loop holds the second counter's low word in w6. -/
def Carry (j : Job) (i : Nat) (pair : Bool) (s : S) : Prop :=
  match j.mode with
  | .ctr => s.vg.v (input pair) = counter j.iv0 i ∧
      (pair → s.vg.v .v15 = counter j.iv0 (i+1)) ∧
      s.vg.read .w .x6 = countWord j.iv0 (i + pair.toNat)
  | .enc => s.vg.v .v0 = j.chain i
  | .dec => s.vg.v .v6 = j.chain i

structure Live (j : Job) (i : Nat) (pair : Bool) (s : S) : Prop extends AtBlock j i s where
  carry : Carry j i pair s

structure Operands (j : Job) (i : Nat) (pair : Bool) (s : S) : Prop extends Walk j i s where
  src : s.vg.gpr .x0 = j.ptr (i+batch pair)
  first : s.vg.v (input pair) = j.operand i
  second : pair → s.vg.v .v15 = j.operand (i+1)
  ctr : j.mode = .ctr → s.vg.v .v6 = j.block i ∧ (pair → s.vg.v .v7 = j.block (i+1)) ∧
    s.vg.read .w .x6 = countWord j.iv0 (i + pair.toNat)
  dec : j.mode = .dec → s.vg.v .v6 = j.chain i

theorem Live.load {pair : Bool} (p : Live j i pair s) (h : Valid j) (hi : i+batch pair ≤ j.n)
    (safe : j.mode = .enc → pair = false) :
    ∃ u, execBlock I (beforeCall j.mode pair) s = some (u,j.access i pair) ∧ Operands j i pair u := by
  have ne : dataReg j.mode pair ≠ (dataReg j.mode pair).succ := by cases j.mode <;> cases pair <;> decide
  obtain ⟨u,e,src,v0,v1,m,f⟩ := p.toAtBlock.fetch h pair _ hi ne
  have q := p.toWalk.load f m (by
    cases eq : j.mode <;> cases pair <;> simp [targets,dataReg,input,VReg.succ,VReg.index]
    exact Bool.noConfusion (safe eq))
  have x : u.vg.read .w .x6 = s.vg.read .w .x6 := by simp only [VG.AArch64.State.read, f.gpr .x6 (by decide)]
  have carry := p.carry
  unfold Carry at carry
  unfold beforeCall
  cases mode : j.mode <;> rw [mode] at v0 v1 f carry e
  · refine ⟨u,e,q,src,?_,?_,fun _ => ⟨v0,v1,x.trans carry.2.2⟩,by simp [mode]⟩
    · simp only [Job.operand,mode]
      exact (f.v _ (by cases pair <;> decide)).trans carry.1
    · intro hp
      simp only [Job.operand,mode]
      exact (f.v _ (by cases pair <;> decide)).trans (carry.2.1 hp)
  · obtain rfl := safe mode
    let v : S := {u with vg := u.vg.setV .v7 (u.vg.v .v7 ^^^ u.vg.v .v0)}
    have g : execBlock I (xorInput .enc) u = some (v,[]) := rfl
    have fr : Frame u v [.v7] [.x0] := by unfold v; a64_out
    refine ⟨v, by simpa using execBlock_append_of e g, q.load fr rfl (by simp [VReg.index]), src,
      ?_, by simp, by simp [mode], by simp [mode]⟩
    change u.vg.v .v7 ^^^ u.vg.v .v0 = _
    change u.vg.v .v7 = _ at v0
    rw [v0,f.v .v0 (by decide),Job.operand,mode]; exact congrArg _ carry
  · refine ⟨u,e,q,src,?_,?_,by simp [mode],fun _ => (f.v _ (by cases pair <;> decide)).trans carry⟩
    · simp only [Job.operand,mode]; exact v0
    · intro hp
      simp only [Job.operand,mode]; subst pair; exact v1 rfl

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.Live.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Live.load
