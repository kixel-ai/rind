module
public import Rind.X86_64.Asm
public import RindIsa.X86_64.Compare
@[expose] public section

/-! The inline 16-byte comparison in `low::x86_64::cpu`. -/

open VG VG.X86_64 Rind.X86_64.Compare rind.x86_64.asm
namespace rind.x86_64.compare

def witness : S where
  vg := {
    gpr := fun _ => 0, cf := none, of := none, zf := none, sf := none,
    mem := fun _ => 0, rd := [], wr := [] }
  lo := 0

-- The block can clobber arithmetic flags. Keep memory and opmasks in its frame.
structure CompareFrame (s s' : S) (gs : List Reg) : Prop extends Frame s s' gs where
  mem : s'.vg.mem = s.vg.mem
  k : s'.k = s.k

theorem CompareFrame.trans {s u v : S} {gs : List Reg}
    (a : CompareFrame s u gs) (b : CompareFrame u v gs) : CompareFrame s v gs :=
  ⟨a.toFrame.trans b.toFrame, b.mem.trans a.mem, b.k.trans a.k⟩

structure FixedPre (_ : S) : Prop

structure FixedPost (s s' : S) : Prop where
  frame : CompareFrame s s' [.rax, .rcx]
  equal : (s'.vg.gpr .rax).toNat = 0 ↔
    (s.vg.gpr .rax).toNat = (s.vg.gpr .rdx).toNat ∧ (s.vg.gpr .rcx).toNat = (s.vg.gpr .r8).toNat

theorem run_block {is : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I is s = some (u, t)) (post : P u) :
    ∃ u, Exec I (.block is) s t u ∧ P u := ⟨_, .block e, post⟩

theorem nat_zero {w : Nat} (x : BitVec w) : x.toNat = 0 ↔ x = 0#w :=
  (BitVec.toNat_eq (x := x) (y := 0#w)).symm

theorem fixed_run (s : S) : ∃ s', Exec I fixed s [] s' ∧ FixedPost s s' := by
  unfold fixed
  apply run_block
  · rw [execBlock_acc]
    simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Option.map_some,
      VG.X86_64.exec, execAlu, readSrc, Option.bind_some, Rind.X86_64.addrs,
      VG.X86_64.addrs, srcAddrs, List.map_nil, List.append_nil]
    rfl
  · refine ⟨⟨⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
    · simp at hr
      simp [hr]
    · simp only [gpr_setReg, gpr_arithFlags, reduceCtorEq, ↓reduceIte, nat_zero,
        BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, ← BitVec.toNat_eq]

/-- Register-only equality has an empty trace. -/
theorem ct_compare_16_correct :
    (∀ s, FixedPre s → ∃ t s', Exec I fixed s t s' ∧ FixedPost s s') ∧
      ConstantTime I FixedPre (fun _ _ => True) fixed ∧ ∃ s, FixedPre s := by
  refine ⟨fun s _ => ⟨[], fixed_run s⟩, ?_, witness, ⟨⟩⟩
  intro s₁ s₂ _ _ _ _ _ _ _ x₁ x₂
  obtain ⟨_, y₁, _⟩ := fixed_run s₁
  obtain ⟨_, y₂, _⟩ := fixed_run s₂
  exact (exec_det x₁ y₁).1.trans (exec_det x₂ y₂).1.symm

end rind.x86_64.compare
