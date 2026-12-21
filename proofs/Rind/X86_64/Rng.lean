module
public import Rind.X86_64.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# Random sources on x86_64

`DrawsAt` records one buffer length and a state invariant preserved on each
draw. A failed draw returns `RngFailed`.
-/

namespace rind.x86_64

/-- The translated system source has unit state. Repeated calls on the
same input in this model return the same result. -/
theorem system_random_draw (s : Slice U8) (hf : ∃ r, getrandom.fill s = ok r) :
    ∃ d, (∀ rng, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill rng s = ok d) ∧
      ∀ e, d.1 = .Err e → e = .RngFailed := by
  obtain ⟨⟨r, out⟩, hf⟩ := hf
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rcases r with _ | e
  · exact ⟨(.Ok (), (), out), fun _ => by simp [hf, core.result.Result.map_err], by simp⟩
  · exact ⟨(.Err .RngFailed, (), out), fun _ => by
      simp [hf, core.result.Result.map_err,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once],
      by simp⟩

/-- A scalar draw from a fresh buffer preserves the generator invariant,
including across rejection and the next nonce attempt. -/
def DrawsAt {T : Type} (inst : mid.rng.RandomSource T) (n : Usize) (Inv : T → Prop) : Prop :=
  ∀ rng, Inv rng → inst.fill rng (Array.repeat n 0#u8).to_slice ⦃ r =>
    (∀ e, r.1 = .Err e → e = .RngFailed) ∧ Inv r.2.1 ⦄

theorem system_scalar_draw {n : Usize} (hf : getrandom.Returns n) :
    ∃ d, (∀ rng, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill rng
      (Array.repeat n 0#u8).to_slice = ok d) ∧ ∀ e, d.1 = .Err e → e = .RngFailed := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact system_random_draw _ ⟨(r, out), hr⟩

theorem system_draws_at {n : Usize} (hf : getrandom.Returns n) :
    DrawsAt mid.rng.SystemRandom.Insts.RindMidRngRandomSource n (fun _ => True) := by
  obtain ⟨d, hd, herr⟩ := system_scalar_draw hf
  intro rng _
  simp only [hd, WP.spec_ok]
  exact ⟨herr, trivial⟩

end rind.x86_64
