module
public import Rind.X86_64.PolyHashAdProof
public import RindIsa.X86_64.ChaCha20Poly1305
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# Returning the one-pass tag

The two moves return the tag in the low and high words of a SysV u128.
The stack adjustment and each pop lose the bytes they release. Until a
slot is popped it still holds the value saved by the prologue.
-/

namespace rind.x86_64.chacha20poly1305asm.Epilogue

/-- The stack after releasing the first `i` bytes of the frame. -/
structure Released (s : S) (rest : List Region) (i : Nat) (t : S) : Prop where
  sp : t.vg.gpr .rsp = s.vg.gpr .rsp + BitVec.ofNat 64 i
  wr : t.vg.wr = ⟨t.vg.gpr .rsp, 376 - i⟩ :: rest
  rd : t.vg.rd = s.vg.rd
  lo : t.lo = s.lo
  mxcsr : t.vg.mxcsr = s.vg.mxcsr
  mem : ∀ x, i ≤ (x - s.vg.gpr .rsp).toNat → t.vg.mem x = s.vg.mem x

private theorem advance {s t : S} {rest : List Region} {i : Nat} (h : Released s rest i t)
    (bound : (s.vg.gpr .rsp).toNat + 368 < 2 ^ 64) (d : Nat) (hd : 0 < d) (hi : i + d ≤ 368) :
    ∃ u, Rind.X86_64.moveSp t (t.vg.gpr .rsp + BitVec.ofNat 64 d) = some u ∧
      Released s rest (i + d) u ∧ ∀ r ≠ Reg.rsp, u.vg.gpr r = t.vg.gpr r := by
  let v := t.vg.gpr .rsp + BitVec.ofNat 64 d
  have hv : v.toNat = (t.vg.gpr .rsp).toNat + d := by
    unfold v
    rw [h.sp]
    bv_omega
  have hp : v = s.vg.gpr .rsp + BitVec.ofNat 64 (i + d) := by
    unfold v
    rw [h.sp, add_ofNat]
  have hc : Rind.X86_64.claimed t.vg = some (376 - i) := by simp [Rind.X86_64.claimed, h.wr]
  change ∃ u, Rind.X86_64.moveSp t v = some u ∧ _
  simp only [Rind.X86_64.moveSp, hc, Option.bind_some, h.wr, List.tail_cons]
  rw [ite_eq_right (by omega), ite_eq_left (by constructor <;> omega),
    show v.toNat - (t.vg.gpr .rsp).toNat = d by omega]
  refine ⟨_, rfl, ⟨by simpa only [gpr_setReg, ↓reduceIte] using hp, ?_, h.rd, h.lo, h.mxcsr, ?_⟩,
    fun r hr => by simp [hr]⟩
  · simp only [gpr_setReg, ↓reduceIte, Nat.sub_sub]
  · intro x hx
    have hsep : ¬ (x - t.vg.gpr .rsp).toNat < d := by rw [h.sp]; bv_omega
    simp only [lose, hsep, ↓reduceIte]
    exact h.mem x (by omega)

private theorem pop {s t : S} {rest : List Region} {i : Nat} (h : Released s rest i t)
    (bound : (s.vg.gpr .rsp).toNat + 368 < 2 ^ 64) (hi : i + 8 ≤ 368) (r : Reg) (hr : r ≠ .rsp) :
    ∃ u, execBlock I [.pop r] t = some (u, [.addr (t.vg.gpr .rsp)]) ∧
      Released s rest (i + 8) u ∧ ∀ q ≠ Reg.rsp, u.vg.gpr q =
        if q = r then s.vg.mem.readW (s.vg.gpr .rsp + BitVec.ofNat 64 i) 64 else t.vg.gpr q := by
  have hrw : InRegions (t.vg.rd ++ t.vg.wr) (t.vg.gpr .rsp) 8 := by
    refine ⟨⟨t.vg.gpr .rsp, 376 - i⟩, List.mem_append_right _ (by rw [h.wr]; exact List.mem_cons_self), ?_⟩
    simp [Region.Contains]; omega
  have load : t.vg.load64 (t.vg.gpr .rsp) = some (s.vg.mem.readW (s.vg.gpr .rsp + BitVec.ofNat 64 i) 64) := by
    rw [load64_of _ hrw, h.sp]
    exact congrArg some (Mem.readW_congr fun j hj => h.mem _ (by bv_omega))
  obtain ⟨v, move, f, g⟩ := advance h bound 8 (by decide) hi
  change Rind.X86_64.moveSp t (t.vg.gpr .rsp + 8) = some v at move
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, hr, ↓reduceIte, load, Option.bind_some, move,
      Option.map_some]
    rfl
  · rfl
  · have ne := Ne.symm hr
    refine ⟨⟨by simp [ne, f.sp], by simp [ne, f.wr], f.rd, f.lo, f.mxcsr, f.mem⟩, ?_⟩
    intro q hq
    rw [gpr_setReg, g q hq]

private theorem start (s : S) (rest : List Region) (wr : s.vg.wr = ⟨s.vg.gpr .rsp, 376⟩ :: rest)
    (bound : (s.vg.gpr .rsp).toNat + 368 < 2 ^ 64) :
    ∃ u, execBlock I (SealSse.epilogue.take 3) s = some (u, []) ∧ Released s rest 320 u ∧
      u.vg.gpr .rax = s.vg.gpr .r10 ∧ u.vg.gpr .rdx = s.vg.gpr .r11 := by
  let g := (s.vg.setReg .rax (s.vg.gpr .r10)).setReg .rdx (s.vg.gpr .r11)
  let sp := s.vg.gpr .rsp
  let v := sp + 320#64
  let t : S := { s with vg := arithFlags g v (carry sp 320#64) (addOverflow sp 320#64 v) }
  have init : Released s rest 0 t := ⟨(BitVec.add_zero _).symm, wr, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨u, move, f, keep⟩ := advance init bound 320 (by decide) (by decide)
  refine ⟨u, ?_, f, keep .rax (by decide), keep .rdx (by decide)⟩
  rw [execBlock_acc, show SealSse.epilogue.take 3 = [.vg (.mov .rax (.reg .r10)),
    .vg (.mov .rdx (.reg .r11)), .aluRsp .add 320] from rfl, execAcc_cons]
  change execAcc (some {s with vg := s.vg.setReg .rax (s.vg.gpr .r10)}) [] _ = _
  rw [execAcc_cons]
  change execAcc (some {s with vg := g}) [] _ = _
  rw [execAcc_cons]
  change execAcc (Rind.X86_64.moveSp t (t.vg.gpr .rsp + BitVec.ofNat 64 320)) [] [] = _
  rw [move, execAcc_nil]

/-- The six callee-saved registers loaded in the order opposite to their pushes. -/
structure Restored (s t : S) : Prop where
  r15 : t.vg.gpr .r15 = s.vg.mem.readW (s.vg.gpr .rsp + 320#64) 64
  r14 : t.vg.gpr .r14 = s.vg.mem.readW (s.vg.gpr .rsp + 328#64) 64
  r13 : t.vg.gpr .r13 = s.vg.mem.readW (s.vg.gpr .rsp + 336#64) 64
  r12 : t.vg.gpr .r12 = s.vg.mem.readW (s.vg.gpr .rsp + 344#64) 64
  rbx : t.vg.gpr .rbx = s.vg.mem.readW (s.vg.gpr .rsp + 352#64) 64
  rbp : t.vg.gpr .rbp = s.vg.mem.readW (s.vg.gpr .rsp + 360#64) 64

/-- The callee saves can be read from any earlier state with the same stack slots. -/
theorem Restored.before {s t out : S}
    (saved : Restored t out) (sp : t.vg.gpr .rsp = s.vg.gpr .rsp)
    (words : ∀ k : Nat, 320 ≤ k → k + 8 ≤ 368 →
      t.vg.mem.readW (s.vg.gpr .rsp + BitVec.ofNat 64 k) 64 = s.vg.mem.readW (s.vg.gpr .rsp + BitVec.ofNat 64 k) 64) :
    Restored s out := by
  obtain ⟨a, b, c, d, e, f⟩ := saved
  rw [sp, words 320 (by decide) (by decide)] at a
  rw [sp, words 328 (by decide) (by decide)] at b
  rw [sp, words 336 (by decide) (by decide)] at c
  rw [sp, words 344 (by decide) (by decide)] at d
  rw [sp, words 352 (by decide) (by decide)] at e
  rw [sp, words 360 (by decide) (by decide)] at f
  exact ⟨a, b, c, d, e, f⟩

/-- Return the tag, restore the six registers and leave the return address in the claimed region. -/
theorem correct (s : S) (rest : List Region) (wr : s.vg.wr = ⟨s.vg.gpr .rsp, 376⟩ :: rest)
    (bound : (s.vg.gpr .rsp).toNat + 368 < 2 ^ 64) :
    ∃ t tr, execBlock I SealSse.epilogue s = some (t, tr) ∧ Released s rest 368 t ∧ Restored s t ∧
      t.vg.gpr .rax = s.vg.gpr .r10 ∧ t.vg.gpr .rdx = s.vg.gpr .r11 := by
  obtain ⟨_, x, a, lo, hi⟩ := start s rest wr bound
  obtain ⟨_, x₁, b, g₁⟩ := pop a bound (by decide) .r15 (by decide)
  obtain ⟨_, x₂, c, g₂⟩ := pop b bound (by decide) .r14 (by decide)
  obtain ⟨_, x₃, d, g₃⟩ := pop c bound (by decide) .r13 (by decide)
  obtain ⟨_, x₄, e, g₄⟩ := pop d bound (by decide) .r12 (by decide)
  obtain ⟨_, x₅, f, g₅⟩ := pop e bound (by decide) .rbx (by decide)
  obtain ⟨t, x₆, out, g₆⟩ := pop f bound (by decide) .rbp (by decide)
  have run := execBlock_append_of x (execBlock_append_of x₁ (execBlock_append_of x₂ (execBlock_append_of x₃
    (execBlock_append_of x₄ (execBlock_append_of x₅ x₆)))))
  refine ⟨t, _, run, out, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals simp (disch := decide) only [g₆, g₅, g₄, g₃, g₂, g₁, lo, hi, reduceCtorEq, ↓reduceIte]

end rind.x86_64.chacha20poly1305asm.Epilogue
