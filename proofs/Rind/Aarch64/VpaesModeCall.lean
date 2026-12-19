module
public import Rind.Aarch64.VpaesModeLoad
@[expose] public section

/-! Across the cipher call the data registers survive. CTR XORs the
keystream with those registers, while CBC decryption uses the saved
ciphertext and the preceding block. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {j : Job} {i : Nat} {s u : S} {pair : Bool}

def afterCall (m : Mode) (pair : Bool) : List Ins :=
  match m, pair with
  | .enc, _ => []
  | .ctr, false => [vop (.logic .eor .v0 .v0 .v6)]
  | .ctr, true => [vop (.logic .eor .v0 .v0 .v6), vop (.logic .eor .v1 .v1 .v7)]
  | .dec, false => [vop (.logic .eor .v0 .v0 .v6), vop (.logic .orr .v6 .v7 .v7)]
  | .dec, true => [vop (.logic .eor .v0 .v0 .v6), vop (.logic .eor .v1 .v1 .v14), vop (.logic .orr .v6 .v15 .v15)]

theorem after_call (s : S) (m : Mode) (pair : Bool) :
    ∃ u, execBlock I (afterCall m pair) s = some (u,[]) ∧
      u.vg.v .v0 = (if m = .enc then s.vg.v .v0 else s.vg.v .v0 ^^^ s.vg.v .v6) ∧
      (pair → m ≠ .enc → u.vg.v .v1 = s.vg.v .v1 ^^^ s.vg.v (if m = .ctr then .v7 else .v14)) ∧
      (m = .dec → u.vg.v .v6 = s.vg.v (if pair then .v15 else .v7)) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [.v0,.v1,.v6] [] := by
  cases m <;> cases pair <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [afterCall,vop,BitVec.or_self]
      rfl
    · rfl
    · simp only [reduceCtorEq,↓reduceIte,IsEmpty.forall_iff, Bool.false_eq_true, forall_const,
        ne_eq, not_true_eq_false, not_false_eq_true]
      a64_out)

def calleeName (m : Mode) (pair : Bool) :=
  baseName m.inverse ++ (if pair then "_2x" else "_core")

def invoke (m : Mode) (pair : Bool) : Prog I :=
  .call (calleeName m pair) (coreCode m.inverse pair)

structure Results (j : Job) (i : Nat) (pair : Bool) (s : S) : Prop extends Walk j i s where
  src : s.vg.gpr .x0 = j.ptr (i+batch pair)
  first : s.vg.v .v0 = j.out i
  second : pair → s.vg.v .v1 = j.out (i+1)
  cbc : j.mode ≠ .ctr → Carry j (i+batch pair) pair s
  ctr : j.mode = .ctr → Carry j i pair s

theorem Operands.run (p : Operands j i pair s) (h : Valid j) (hi : i+batch pair ≤ j.n)
    (safe : j.mode = .enc → pair = false) :
    ∃ a u, Exec I (invoke j.mode pair) s (j.coreTrace pair) a ∧
      execBlock I (afterCall j.mode pair) a = some (u,[]) ∧ Results j i pair u := by
  obtain ⟨a,e,q,x,y,z,c,vec⟩ := p.toWalk.call h (by omega) pair safe (calleeName j.mode pair)
  obtain ⟨u,g,lo,high,chain,mem,f⟩ := after_call a j.mode pair
  have fr : Frame a u [.v0,.v1,.v6] [.x0] := f.mono (fun _ h => h) (by simp)
  have six : a.vg.v .v6 = s.vg.v .v6 := vec _ (by cases pair <;> decide)
  have seven : a.vg.v .v7 = s.vg.v .v7 := vec _ (by cases pair <;> decide)
  have first : a.vg.v .v0 = j.cipher (j.operand i) := y.trans (congrArg _ p.first)
  have second (hp : pair) : a.vg.v .v1 = j.cipher (j.operand (i+1)) := (z hp).trans (congrArg _ (p.second hp))
  refine ⟨a,u,e,g,q.load fr mem (by simp [VReg.index]),
    (f.gpr .x0 (by decide)).trans (x.trans p.src), ?_, ?_, ?_, ?_⟩
  · rw [lo,first,six,Job.out,Job.operand]
    cases m : j.mode
    · simp only [↓reduceIte,reduceCtorEq,(p.ctr m).1,BitVec.xor_comm]
    · rfl
    · rw [p.dec m]; rfl
  · intro hp
    have ne : j.mode ≠ .enc := fun e => by rw [safe e] at hp; contradiction
    rw [high hp ne,second hp,Job.out,Job.operand]
    cases m : j.mode
    · simp only [↓reduceIte,seven,(p.ctr m).2.1 hp,BitVec.xor_comm]
    · contradiction
    · subst pair
      have input0 : s.vg.v .v14 = j.block i := by simpa only [input, ↓reduceIte, Job.operand,m] using p.first
      rw [show (if Mode.dec = Mode.ctr then VReg.v7 else .v14) = .v14 from rfl,
        vec .v14 (by decide),input0, Job.chain]
      simp [m]
  · intro ne
    unfold Carry
    cases m : j.mode
    · contradiction
    · rw [safe m]
      change u.vg.v .v0 = j.chain (i+1)
      rw [lo,first,Job.operand,Job.chain,m]; rfl
    · rw [chain m]
      cases pair
      · change a.vg.v .v7 = j.chain (i+1)
        rw [seven,Job.chain]
        simpa only [input, Bool.false_eq_true, ↓reduceIte, Job.operand,m,reduceCtorEq] using p.first
      · change a.vg.v .v15 = j.chain (i+1+1)
        rw [vec _ (by decide),Job.chain]
        simpa only [Job.operand,m,reduceCtorEq,↓reduceIte] using p.second rfl
  · intro m
    rw [Carry,m]
    have same (r : VReg) (hr : r = .v7 ∨ r = .v14 ∨ r = .v15) : u.vg.v r = s.vg.v r :=
      (f.v r (by rcases hr with rfl|rfl|rfl <;> decide)).trans
        (vec _ (by rcases hr with rfl|rfl|rfl <;> cases pair <;> decide))
    refine ⟨?_, fun hp => ?_, ?_⟩
    · rw [same _ (by cases pair <;> simp [input])]
      simpa only [Job.operand, m] using p.first
    · rw [same _ (by simp)]
      simpa only [Job.operand, m] using p.second hp
    · simp only [VG.AArch64.State.read, f.gpr .x6 (by decide), c]
      exact (p.ctr m).2.2

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.Operands.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Operands.run
