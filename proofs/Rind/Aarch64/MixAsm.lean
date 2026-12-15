module
public import Rind.Aarch64.MixCore
public import Rind.Aarch64.MixFrame
@[expose] public section

/-! The actual inline blocks, including their stack frames. Project the
functional result to z, which is independent of the affine y coordinate.
This lets us apply ordinary mixed addition to a different y with the same x. -/

open VG VG.AArch64 Rind.AArch64.MixAdd rind.aarch64.asm
namespace rind.aarch64.mix

def observe (m : Mem) (a : Addr) (i n : Nat) : List Pair :=
  (List.range n).map fun j => get m (shift a (i+j))

def limbs (m : Mem) (a : Addr) (i n : Nat) : List Addr :=
  (observe m a i n).flatMap fun p => [p.1, p.2]

def Seen (c : Curve) (jac x : List Pair) (z : List Addr) : Prop :=
  ∃ s u, Pre c s ∧ Run c (args c s) (core c) (start c s) u ∧
    jac = observe s.vg.mem (s.vg.gpr .x1) 0 (3*c.width) ∧
    x = observe s.vg.mem (s.vg.gpr .x2) 0 c.width ∧
    z = limbs u.vg.mem (s.vg.gpr .x0) (2*c.width) c.width

variable {c : Curve} {s t : S}

theorem inputs (hs : Pre c s) (ht : Pre c t)
    (hj : observe s.vg.mem (s.vg.gpr .x1) 0 (3*c.width) =
      observe t.vg.mem (t.vg.gpr .x1) 0 (3*c.width))
    (ha : observe s.vg.mem (s.vg.gpr .x2) 0 c.width = observe t.vg.mem (t.vg.gpr .x2) 0 c.width) :
    Agree c (args c s) (args c t) (initial c) (start c s) (start c t) := by
  refine ⟨⟨fun r hr => ?_, fun _ => by contradiction, rfl, by simp⟩, ?_⟩
  · simp [initial, taint.Taint.pub] at hr
  intro l hl
  have unchanged (l : Loc) (fit : fits c l) (ne : l.space ≠ .tmp) (s : S) (h : Pre c s) :
      get (start c s).vg.mem (address (args c s) l) = get s.vg.mem (address (args c s) l) :=
    get_eq fun b hb => start_mem _ _ _ (h.sep _ ne _ (inside fit hb))
  rcases List.mem_append.mp hl with hj' | ha'
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj'
    have fit : fits c ⟨.jac, 0+i⟩ := by simpa [fits, count] using List.mem_range.mp hi
    refine ⟨fit, ?_⟩
    rw [unchanged _ fit (by simp) s hs, unchanged _ fit (by simp) t ht]
    exact List.map_inj_left.mp hj i hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha'
    have fit : fits c ⟨.aff, 0+i⟩ := by
      have := List.mem_range.mp hi
      simp [fits, count]; omega
    refine ⟨fit, ?_⟩
    rw [unchanged _ fit (by simp) s hs, unchanged _ fit (by simp) t ht]
    exact List.map_inj_left.mp ha i hi

theorem certificate (c : Curve) : ∃ k, (core c).foldlM (step c) (initial c) = some k ∧
    ∀ l ∈ result c, l ∈ k.slots := by
  have h := checked c
  unfold check at h
  generalize (core c).foldlM (step c) (initial c) = out at h ⊢
  cases out with
  | none => contradiction
  | some k => exact ⟨k, rfl, by simpa using h⟩

theorem Seen.unique {jac x : List Pair} {z z' : List Addr} (h : Seen c jac x z) (h' : Seen c jac x z') :
    z = z' := by
  obtain ⟨s, u, hs, hu, rfl, rfl, rfl⟩ := h
  obtain ⟨t, v, ht, hv, hj, ha, rfl⟩ := h'
  obtain ⟨k, hk, result⟩ := certificate c
  obtain ⟨u', v', hu', hv', eq⟩ := run hk (ready hs) (ready ht) (inputs hs ht hj ha)
  have eu := Prod.mk.inj (Option.some.inj (hu.run.symm.trans hu'.run)) |>.1
  have ev := Prod.mk.inj (Option.some.inj (hv.run.symm.trans hv'.run)) |>.1
  subst u'; subst v'
  unfold limbs
  apply congrArg (List.flatMap _)
  apply List.map_congr_left
  intro i hi
  exact (eq.mem _ (result _ (List.mem_map.mpr ⟨i, hi, rfl⟩))).2

structure Post (c : Curve) (s u : S) : Prop where
  frame : Frame s u [] volatileRegs
  mem : ∀ b, ¬ (region c (args c s) .out).Contains b 1 →
    ¬ (region c (args c s) .tmp).Contains b 1 → u.vg.mem b = s.vg.mem b
  seen : Seen c (observe s.vg.mem (s.vg.gpr .x1) 0 (3*c.width))
    (observe s.vg.mem (s.vg.gpr .x2) 0 c.width)
    (limbs u.vg.mem (s.vg.gpr .x0) (2*c.width) c.width)

def leaks (c : Curve) (s : S) :=
  enterEvents c s.vg.sp ++ trace (args c s) (core c) ++ exitEvents c s.vg.sp

theorem execute (h : Pre c s) : ∃ u, Exec I (program c) s (leaks c s) u ∧ Post c s u := by
  obtain ⟨_, hk, _⟩ := certificate c
  obtain ⟨u, _, hu, _⟩ := run hk (ready h) (ready h) (inputs h h rfl rfl)
  have mem : (finish c s u).vg.mem = u.vg.mem := by cases c <;> rfl
  refine ⟨finish c s u, .block (execBlock_append_of (execBlock_append_of (enter h) hu.run)
    (leave h hu.frame hu.mem)), finish_frame hu.frame, ?_, s, u, h, hu, rfl, rfl, by rw [mem]⟩
  intro b ho hs
  rw [mem, hu.mem b ho, start_mem _ _ _ hs]
  intro hb
  apply hs
  exact Nat.le_trans hb (by cases c <;> simp [scratch, region, size, count, Curve.width])

def Pub (s t : S) : Prop :=
  s.vg.gpr .x0 = t.vg.gpr .x0 ∧ s.vg.gpr .x1 = t.vg.gpr .x1 ∧
  s.vg.gpr .x2 = t.vg.gpr .x2 ∧ s.vg.sp = t.vg.sp

def witness (c : Curve) : S :=
  let a : Args := ⟨0, 0, 0, 4096 - BitVec.ofNat 64 (size c)⟩
  { vg := { gpr := fun _ => 0, sp := 4096, mem := fun _ => 0,
            rd := [region c a .jac, region c a .aff], wr := [region c a .out, region c a .tmp] }
    x29 := 0 }

theorem correct (c : Curve) :
    (∀ s, Pre c s → ∃ t s', Exec I (program c) s t s' ∧ Post c s s') ∧
    ConstantTime I (Pre c) Pub (program c) ∧ ∃ s, Pre c s := by
  refine ⟨fun s h => ⟨_, execute h⟩, ?_, witness c, ⟨rfl, rfl, ?_⟩, by change (4096#64).toNat % 16 = 0; decide⟩
  · intro s t _ _ _ _ hs ht ⟨a,b,d,e⟩ xs xt
    obtain ⟨_, ys, _⟩ := execute hs
    obtain ⟨_, yt, _⟩ := execute ht
    rw [(rind.asm.exec_det xs ys).1, (rind.asm.exec_det xt yt).1]
    simp only [leaks, args, a, b, d, e]
  · intro k hk b hb hb'
    cases c <;> cases k <;> simp [region, args, witness, Args.base, size, count, Curve.width,
      Region.Contains] at hk hb hb' <;> bv_omega

theorem p256_correct :
    (∀ s, Pre .p256 s → ∃ t s', Exec I (program .p256) s t s' ∧ Post .p256 s s') ∧
    ConstantTime I (Pre .p256) Pub (program .p256) ∧ ∃ s, Pre .p256 s := correct .p256

theorem p384_correct :
    (∀ s, Pre .p384 s → ∃ t s', Exec I (program .p384) s t s' ∧ Post .p384 s s') ∧
    ConstantTime I (Pre .p384) Pub (program .p384) ∧ ∃ s, Pre .p384 s := correct .p384

end rind.aarch64.mix
