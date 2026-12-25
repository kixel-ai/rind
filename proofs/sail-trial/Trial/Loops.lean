module
public import Trial.Bits
@[expose] public section

/-! Sail's `for i in [0:k-1:1]i`, as a loop over a list. -/

namespace Trial
open scoped Sail
open Armv9

theorem loop [Monad m] (f : Int → β → m (ForInStep β)) (k : Nat) {stop : Int} (h : stop = (k : Int) - 1) :
    forIn ({ start := 0, stop := stop, step := 1, step_pos := by decide } : Sail.IntRange) b f =
      forIn ((List.range k).map Int.ofNat) b f := by
  have n : ((stop - 0).fdiv 1 + 1).toNat = k := by subst h; simp
  show forIn (Sail.IntRange.values _) b f = _
  simp only [Sail.IntRange.values, n, Int.mul_one, Int.zero_add]
  rfl

/-- What holds of a loop's state after `i` steps, `I i`, holds after all of them. The steps are
Sail's alone. -/
theorem Refines.loop [Hooks] [Cpu] {f : Int → β → Armv9.SailM (ForInStep β)} {k : Nat} (I : Nat → β → Prop) {s : β}
    {p : β → Armv9.SailM δ} {R : δ → ε → Prop} {q : ArmPilot.SailM ε} (init : I 0 s)
    (body : ∀ i < k, ∀ s, I i s → Reports (f (Int.ofNat i) s) fun r => ∃ s', r = .yield s' ∧ I (i + 1) s')
    (done : ∀ s, I k s → Refines R (p s) q) :
    Refines R (forIn ((List.range k).map Int.ofNat) s f >>= p) q := by
  suffices ∀ n i, i + n = k → ∀ s, I i s → Refines R (forIn ((List.range' i n).map Int.ofNat) s f >>= p) q by
    rw [List.range_eq_range']; exact this k 0 (by omega) s init
  intro n
  induction n with
  | zero => rintro i rfl s h; simpa using done s h
  | succ n ih =>
    intro i hi s h
    simp only [List.range'_succ, List.map_cons, List.forIn_cons, bind_assoc]
    refine Refines.skip (body i (by omega) s h) ?_
    rintro _ ⟨s', rfl, h'⟩
    exact ih (i + 1) (by omega) s' h'

end Trial
