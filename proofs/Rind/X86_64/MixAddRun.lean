module
public import Rind.X86_64.MixAddCore
@[expose] public section

/-! Core execution and uniqueness of the output Z limbs. -/

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd taint

def core (w : Bool) (f : Field) : Prog I :=
  .seq (.block (startCode w)) (.seq (.block (body f w)) (.block (finish w)))

def observe (s u : S) (ps : List MemOp) := ps.map (get s u)

def Seen (w : Bool) (f : Field) (jac x z : List Addr) : Prop :=
  ∃ s u t, CorePre w s ∧ Exec I (core w f) s t u ∧
    jac = observe s s (left w) ∧ x = observe s s (right w) ∧ z = observe s u (result w)

variable {w : Bool} {s t u v : S} {f : Field}

theorem Boundary.ready (h : Boundary w s u) (he : u.vg.gpr .rsi = s.vg.gpr .rsi) :
    Ready w s (before w).ptr u := by
  refine ⟨⟨?_, fun _ _ => rfl, h.rest, h.rd, h.wr, by simp [before], by simp [before],
    by simp [before]⟩, h.spill₁, h.spill₂, fun x hx => h.mem x (hx _ (by simp))⟩
  intro r hr
  cases w <;> simp only [before, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  · rcases hr with rfl | rfl | rfl | rfl
    · exact h.sp
    · exact h.out
    · exact he
    · exact h.right rfl
  · rcases hr with rfl | rfl | rfl
    · exact h.sp
    · exact h.out
    · exact he

private theorem initial_cells (w : Bool) :
    (left w ++ right w).all fun p => fits w p && decide (p.base ≠ .rsp) := by
  cases w <;> decide +kernel

theorem inputs (hs : CorePre w s) (ht : CorePre w t) (hu : Boundary w s u) (hv : Boundary w t v)
    (hj : observe s s (left w) = observe t t (left w))
    (ha : observe s s (right w) = observe t t (right w)) : Equal w s t (before w) u v := by
  refine ⟨.of_agreeV ⟨fun r hr => ?_, by simp [before, entry], by simp [before, entry], by simp⟩ rfl, ?_⟩
  · simp [before, entry, Taint.pub] at hr
  intro p hp
  have hh := List.all_eq_true.mp (initial_cells w) p hp
  obtain ⟨hf, hn⟩ := and_pub hh
  have same {s u : S} (hs : CorePre w s) (hu : Boundary w s u) : get s u p = get s s p := by
    apply Mem.readW_congr
    intro i hi
    exact hu.mem _ (apart hs hf (of_decide_eq_true hn) _ (by
      rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hi))
  refine ⟨hf, (same hs hu).trans (Eq.trans ?_ (same ht hv).symm)⟩
  rcases List.mem_append.mp hp with h | h
  · exact List.map_inj_left.mp hj p h
  · exact List.map_inj_left.mp ha p h

structure CoreFrame (w : Bool) (s u : S) : Prop where
  regs : ∀ r ∈ (if w then [Reg.rsp, .rdi] else [.rsp, .rdi, .rsi]), u.vg.gpr r = s.vg.gpr r
  fixed : mixAdd.fixed u = mixAdd.fixed s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  mem : Frame [stack w s, output w s] s.vg.mem u.vg.mem

theorem seq_of_append {xs ys : List Ins} {a : List Leak}
    (h : execBlock I (xs ++ ys) s = some (u, a)) :
    Exec I (.seq (.block xs) (.block ys)) s a u := by
  rw [rind.asm.execBlock_append] at h
  obtain ⟨⟨v, b⟩, hv, hh⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, c⟩, hz, e⟩ := Option.map_eq_some_iff.mp hh
  cases e
  exact .seq (.block hv) (.block hz)

theorem runBoth (hc : ok w f) (hs : CorePre w s) (ht : CorePre w t)
    (hj : observe s s (left w) = observe t t (left w))
    (ha : observe s s (right w) = observe t t (right w)) :
    ∃ u v a b, Exec I (core w f) s a u ∧ Exec I (core w f) t b v ∧
      CoreFrame w s u ∧ observe s u (result w) = observe t v (result w) := by
  unfold ok at hc
  split at hc
  · rename_i k hk
    obtain ⟨u, a, he, hu, hu'⟩ := start_run hs
    obtain ⟨v, b, hf, hv, hv'⟩ := start_run ht
    obtain ⟨z, z', c, d, hz, hz', hr, _, eq⟩ := together hk hs ht (hu.ready hu') (hv.ready hv')
      (inputs hs ht hu hv hj ha)
    obtain ⟨hm, hp⟩ := and_pub hc
    refine ⟨z, z', a ++ c, b ++ d, .seq (.block he) (seq_of_append hz), .seq (.block hf) (seq_of_append hz'),
      ⟨?_, hr.inv.rest, hr.inv.rd, hr.inv.wr, hr.frame⟩, ?_⟩
    · intro r h
      have e := hr.inv.regs r (by simpa using List.all_eq_true.mp hp r h)
      rw [e]
      change base s r = _
      cases w <;> simp at h <;> simp_all only [base, reduceCtorEq, ite_false] <;>
        rcases h with rfl | h <;> first | rfl | rcases h with rfl | rfl <;> rfl
    · apply List.map_congr_left
      exact fun p h => (eq.mem p (by simpa using List.all_eq_true.mp hm p h)).2
  · contradiction

theorem Seen.unique {jac x z z' : List Addr} (h : Seen w f jac x z) (h' : Seen w f jac x z')
    (hc : ok w f) : z = z' := by
  obtain ⟨s, u, _, hs, hu, rfl, rfl, rfl⟩ := h
  obtain ⟨t, v, _, ht, hv, hj, ha, rfl⟩ := h'
  obtain ⟨_, _, _, _, he, hf, _, eq⟩ := runBoth hc hs ht hj ha
  rw [(rind.asm.exec_det hu he).2, (rind.asm.exec_det hv hf).2]
  exact eq

theorem runCore (hc : ok w f) (hs : CorePre w s) :
    ∃ u t, Exec I (core w f) s t u ∧ CoreFrame w s u ∧
      Seen w f (observe s s (left w)) (observe s s (right w)) (observe s u (result w)) := by
  obtain ⟨u, _, t, _, he, _, hf, _⟩ := runBoth hc hs hs rfl rfl
  exact ⟨u, t, he, hf, s, u, t, hs, he, rfl, rfl, rfl⟩

end rind.x86_64.mixAdd
