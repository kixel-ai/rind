module
public import Rind.X86_64.RsazMulFinish
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-- Each iteration consumes four digits. The ninth leaves a full 36-limb product. -/
theorem rounds_ok {s u : S} {n : Nat} {rest : List Region} {A N B F : Addr}
    (h : Pre s n rest) (r : Ready s u A N B F n rest) :
    ∃ v, Exec I (.seq (.loop (.block Rind.X86_64.RsazMul.body) (.vg .ne)) (.block Rind.X86_64.RsazMul.tail))
      u (loopTrace (bodyTrace A N B F) 1 0 8 ++ (trN (s.vg.gpr .rdi) F ++ epiTrace (s.vg.gpr .rsp))) v ∧
      Post s v := by
  obtain ⟨v, hx, i⟩ := loop_ok (fun t v => Inv u v A N B F t) (fun t => t < 9)
    (fun t => !decide (t + 1 = 9)) (bodyTrace A N B F) 1
    (fun t v hI ht => step_ok u v A N B F _ rest r.ctx t ht hI) 8 0 u r.init
    (fun j hj => by omega) (fun j hj => by simp; omega) (by simp)
  change Inv u v A N B F 9 at i
  obtain ⟨w, hn, out⟩ := normalize u v A N B F _ _ rest i r.ctx h.rR h.hR
    (by rw [i.gpr .rdi (by decide), r.rdi])
  obtain ⟨t, he, post⟩ := finish_ok h r i out
  refine ⟨t, Exec.seq hx (Exec.block ?_), post⟩
  rw [tail_split]
  exact execBlock_app hn he

/-- The almost Montgomery product, including both page-crossing paths and in-place operands. -/
theorem correct (s : S) (n : Nat) (rest : List Region) (h : Pre s n rest) :
    ∃ s', Exec I Rind.X86_64.RsazMul.prog s (trace s) s' ∧ Post s s' := by
  have lo := h.lo
  obtain ⟨s₁, hx₁, P⟩ := prologue_case s (s.vg.gpr .rsp) n rest rfl h.wr (by omega) (by omega)
  have far : ∀ y : Addr, y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
      s₁.vg.mem y = s.vg.mem y := fun y hy => by rw [P.mem]; exact pushes_other _ _ _ _ (by omega) (by omega)
  obtain ⟨s₂, hx₂, Md⟩ := branch_ok s s₁ (s.vg.gpr .rsp) n rest P (by omega) h.rM h.hM
    (fun c c8 c288 _ => by rw [off_word h.hM h.oM far c c8]; exact high_zero h.zM c c8 c288)
  have spLo := Md.sp2
  have spHi := Md.sp2'
  have b := (exchange h).2.1
  obtain ⟨s₃, hx₃, St⟩ := setup_ok s₂ _ _ _ _ rest Md.rsp Md.wr
    (by rw [Md.lo, P.lo]; omega) (by omega)
    ((Md.gpr .r13 (by decide) (by decide)).trans P.r13)
    ((Md.gpr .rdi (by decide) (by decide)).trans P.rdi)
    Md.xmm Md.ymmHi (by rw [Md.rd, P.rd]; exact b.read) b.size h.rR h.hR
  have r := ready_of_setup h P Md St
  rw [Md.rsp] at r
  obtain ⟨t, hxt, post⟩ := rounds_ok h r
  exact ⟨t, Exec.seq (Exec.block hx₁) (Exec.seq hx₂ (Exec.seq (Exec.block hx₃) hxt)), post⟩

/-- Some stack the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ n rest, Pre s n rest

/-- The routine's public inputs: its pointers and the stack pointer. Not the arrays' values, nor `k`. -/
def Pub (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧ s₁.vg.gpr .rdx = s₂.vg.gpr .rdx ∧
    s₁.vg.gpr .rcx = s₂.vg.gpr .rcx ∧ s₁.vg.gpr .rsp = s₂.vg.gpr .rsp

/-- The routine's trace depends only on its public inputs. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.RsazMul.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨n₁, r₁, h₁⟩ ⟨n₂, r₂, h₂⟩ ⟨edi, esi, edx, ecx, esp⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := correct s₁ n₁ r₁ h₁
  obtain ⟨_, y₂, -⟩ := correct s₂ n₂ r₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  simp only [trace, edi, esi, edx, ecx, esp]

/-- One readable buffer containing the number 1, used for all three inputs. -/
def witness : S where
  vg := { gpr := fun r => if r = .rsp then 4096 else if r = .rdi then 8192
            else if r = .r8 then 0x1fffffff else 12288,
          cf := none, zf := none, sf := none, of := none,
          mem := fun p => if p = 12288 then 1 else 0,
          rd := [⟨12288, 320⟩], wr := [⟨4096, 8⟩, ⟨8192, 320⟩] }
  lo := 0

set_option exponentiation.threshold 2088 in
set_option maxRecDepth 8192 in
theorem pre_witness : PreAny witness := by
  have w : ∀ k < 40, word320 witness.vg.mem 12288 (8 * k) = if k = 0 then 1 else 0 := by decide
  have top : ∀ k, 36 ≤ k → k < 40 → word320 witness.vg.mem 12288 (8 * k) = 0 := by
    intro k hk ht; rw [w k ht, ite_eq_right (by omega)]
  have v : limbs (word320 witness.vg.mem 12288) 36 = 1 := by
    rw [limbs_congr (g := fun c => if c = 0 then 1 else 0) 36
      (fun k hk => by rw [w k (by omega)]; simp)]
    decide
  refine ⟨8, [⟨8192, 320⟩], ?_⟩
  constructor
  all_goals first
    | exact top
    | (simp only [Off, Sep]; decide)
    | (intro k hk; change (word320 witness.vg.mem 12288 (8 * k)).toNat ≤ _
       rw [w k (by omega)]; split <;> decide)
    | (change limbs (word320 witness.vg.mem 12288) 36 * limbs (word320 witness.vg.mem 12288) 36 +
          limbs (word320 witness.vg.mem 12288) 36 * 2 ^ 1044 < 2 ^ 2088
       rw [v]; decide)
    | decide

/-- The byte-checked product terminates, obeys its arithmetic and frame contract, and its
leakage depends only on the five public addresses. The entry contract is inhabited. -/
theorem rsaz_1024_mul_avx2_correct :
    (∀ s, PreAny s → ∃ tr t, Exec I Rind.X86_64.RsazMul.prog s tr t ∧ Post s t) ∧
      ConstantTime I PreAny Pub Rind.X86_64.RsazMul.prog ∧ ∃ s, PreAny s := by
  refine ⟨?_, constant_time, witness, pre_witness⟩
  rintro s ⟨n, rest, h⟩
  obtain ⟨t, hx, p⟩ := correct s n rest h
  exact ⟨_, t, hx, p⟩

end rind.x86_64.rsaz_mul

/-- info: 'rind.x86_64.rsaz_mul.rsaz_1024_mul_avx2_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_mul.rsaz_1024_mul_avx2_correct
