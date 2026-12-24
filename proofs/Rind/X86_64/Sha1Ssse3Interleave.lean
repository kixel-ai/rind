module
public import Rind.X86_64.Sha1Ssse3Round
import Rind.X86_64.Sha2Interleave
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-!
# Separating the rounds from the vector schedule

Four rounds run among the vector instructions of one schedule group. The
scalar instructions own the general-purpose registers and the flags, the
vector ones the vector registers and memory. The vector ones store one group
of the stack's words, and the rounds read another, so either half runs as if
alone. The traces are left to the constant-time proof.
-/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm
open rind.x86_64.sha1 (at4)
open rind.x86_64.sha2asm (runs_cons runs_nil)

/-- Registers and flags from the rounds, vectors and memory from the schedule. -/
def mix (s v : S) : S :=
  { v with vg := { v.vg with gpr := s.vg.gpr, cf := s.vg.cf, of := s.vg.of, zf := s.vg.zf, sf := s.vg.sf } }

/-- The rounds see the memory they started from in group `q`, and share two pointers with the schedule. -/
private structure Agree (q : Nat) (s v : S) : Prop where
  sp : s.vg.gpr .rsp = v.vg.gpr .rsp
  table : s.vg.gpr .r14 = v.vg.gpr .r14
  load : ∀ i < 4, v.vg.load32 (at4 (v.vg.gpr .rsp) (4 * q + i)) = s.vg.load32 (at4 (v.vg.gpr .rsp) (4 * q + i))

/-- An instruction of the rounds, whose loads are from group `q`. -/
def scalar (q : Nat) : Ins → Bool
  | .vg (.mov32 d (.reg _)) | .vg (.alu32 .add d (.reg _)) | .vg (.alu32 .xor d (.reg _))
  | .vg (.alu32 .and d (.reg _)) | .vg (.shift32 .ror d _) | .rol32 d _ => d != .rsp && d != .r14
  | .vg (.alu32 .add d (.mem o)) => d != .rsp && d != .r14 && (List.range 4).any fun i => o == m .rsp ↑(4 * (4 * q + i))
  | _ => false

/-- An instruction of the schedule, whose stores are to group `p`. -/
def vector (p : Nat) : Ins → Bool
  | .vg (.xop (.bin ..)) | .vg (.xop (.shift ..)) | .vg (.xop (.pshufd ..)) => true
  | .movdqaLoad _ o => o == m .r14 o.disp
  | .movdqaStore o _ => o == m .rsp ↑(16 * p)
  | _ => false

private theorem Agree.scalar_step {q : Nat} {s v u : S} {i : Ins} (hi : scalar q i = true) (h : Agree q s v)
    (e : Rind.X86_64.exec i s = some u) :
    Rind.X86_64.exec i (mix s v) = some (mix u v) ∧ Agree q u v := by
  have keep (hs : u.vg.gpr .rsp = s.vg.gpr .rsp) (ht : u.vg.gpr .r14 = s.vg.gpr .r14)
      (hl : u.vg.load32 = s.vg.load32) : Agree q u v :=
    ⟨hs.trans h.sp, ht.trans h.table, fun i hi => by rw [hl]; exact h.load i hi⟩
  unfold scalar at hi
  split at hi <;> simp only [Bool.and_eq_true, bne_iff_ne, Bool.false_eq_true] at hi
  case h_7 d o =>
    obtain ⟨hd, hm⟩ := hi
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    have load : (mix s v).vg.load32 ((mix s v).vg.ea (m .rsp ↑(4 * (4 * q + k)))) =
        s.vg.load32 (s.vg.ea (m .rsp ↑(4 * (4 * q + k)))) := by
      have := h.load k hk
      simp only [at4] at this
      simp only [State.ea, m, mix, BitVec.ofInt_natCast, h.sp]
      exact this
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu32, readSrc32, load] at e ⊢
    cases hl : s.vg.load32 (s.vg.ea (m .rsp ↑(4 * (4 * q + k)))) <;> rw [hl] at e
    · contradiction
    · cases e
      exact ⟨rfl, keep (by simp [State.setReg32, Ne.symm hd.1]) (by simp [State.setReg32, Ne.symm hd.2]) rfl⟩
  all_goals
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu32, execShift32, readSrc32, Option.bind_some,
      Option.map_some] at e ⊢
    try (split at e <;> rename_i hh <;> first | contradiction | rw [ite_eq_left hh])
  all_goals first
    | contradiction
    | (cases e
       exact ⟨rfl, keep (by simp [State.setReg32, Ne.symm hi.1]) (by simp [State.setReg32, Ne.symm hi.2]) rfl⟩)

private theorem Agree.vector_step {p q : Nat} (hp : p < 4) (hq : q < 4) (ne : p ≠ q) {s v w : S} {i : Ins}
    (hi : vector p i = true) (h : Agree q s v) (e : Rind.X86_64.exec i v = some w) :
    Rind.X86_64.exec i (mix s v) = some (mix s w) ∧ Agree q s w := by
  unfold vector at hi
  split at hi <;> simp only [beq_iff_eq, Bool.false_eq_true] at hi
  iterate 3 (cases e; exact ⟨rfl, h.sp, h.table, h.load⟩)
  · rename_i d o
    rw [hi] at e ⊢
    generalize o.disp = k at e ⊢
    simp only [Rind.X86_64.exec, State.ea, m, mix, State.load128, h.table] at e ⊢
    by_cases ha : (v.vg.gpr .r14 + BitVec.ofInt 64 k).toNat % 16 = 0 <;>
      by_cases hr : InRegions (v.vg.rd ++ v.vg.wr) (v.vg.gpr .r14 + BitVec.ofInt 64 k) 16 <;>
      simp only [ha, hr, ↓reduceIte, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at e ⊢
    cases e
    exact ⟨rfl, h.sp, h.table, h.load⟩
  · rename_i o r
    subst hi
    simp only [Rind.X86_64.exec, State.ea, m, mix, State.store128, h.sp, BitVec.ofInt_natCast] at e ⊢
    by_cases ha : (v.vg.gpr .rsp + BitVec.ofNat 64 (16 * p)).toNat % 16 = 0 <;>
      by_cases hr : InRegions v.vg.wr (v.vg.gpr .rsp + BitVec.ofNat 64 (16 * p)) 16 <;>
      simp only [ha, hr, ↓reduceIte, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at e ⊢
    cases e
    refine ⟨rfl, h.sp, h.table, fun i hi => ?_⟩
    rw [← h.load i hi]
    simp only [State.load32]
    rw [readW_writeW_disj]
    simp only [at4, Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

private theorem shuffle {p q : Nat} (hp : p < 4) (hq : q < 4) (ne : p ≠ q) (l : List Ins) {s v a b : S}
    (h : Agree q s v) (ok : (l.filter fun i => !scalar q i).all (vector p) = true)
    (hs : Runs (l.filter (scalar q)) s a) (hv : Runs (l.filter fun i => !scalar q i) v b) :
    Runs l (mix s v) (mix a b) := by
  induction l generalizing s v with
  | nil => simp only [List.filter_nil, runs_nil] at hs hv; subst a b; exact runs_nil.mpr rfl
  | cons i l ih =>
    cases hi : scalar q i <;> simp only [List.filter_cons, hi, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, runs_cons, List.all_cons, Bool.and_eq_true] at hs hv ok
    · obtain ⟨w, he, hv⟩ := hv
      obtain ⟨hx, h⟩ := h.vector_step hp hq ne ok.1 he
      exact runs_cons.mpr ⟨_, hx, ih h ok.2 hs hv⟩
    · obtain ⟨w, he, hs⟩ := hs
      obtain ⟨hx, h⟩ := h.scalar_step hi he
      exact runs_cons.mpr ⟨_, hx, ih h ok hs hv⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Each half of a group runs from the group's own start. -/
theorem group_run {j : Nat} (hj : j < 20) {s a b : S} (hs : Runs (rounds j) s a) (hv : Runs (schedule j) s b) :
    Runs (group j) s (mix a b) := by
  have shape : ∀ k : Fin 20, (group k).filter (scalar (k % 4)) = rounds k ∧
      ((group k).filter fun i => !scalar (k % 4) i) = schedule k ∧
      (schedule k).all (vector ((k + 3) % 4)) = true := by decide +kernel
  obtain ⟨h₁, h₂, ok⟩ := shape ⟨j, hj⟩
  simp only at h₁ h₂ ok
  rw [← h₁] at hs
  rw [← h₂] at hv ok
  exact shuffle (p := (j + 3) % 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) _
    ⟨rfl, rfl, fun _ _ => rfl⟩ ok hs hv

end rind.x86_64.sha1ssse3
