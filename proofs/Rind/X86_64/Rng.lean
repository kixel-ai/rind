module
public import Rind.X86_64.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# Random sources on x86_64

`Draws` states that a `RandomSource` returns without panicking and fails only
with `RngFailed`; `system_draws` proves it for `SystemRandom` given `Fills`.
-/

namespace rind.x86_64

/-- A random source whose draws return without panicking, and fail only with
`RngFailed`. -/
def Draws {T : Type} (inst : mid.rng.RandomSource T) : Prop :=
  ∀ rng s, inst.fill rng s ⦃ r => ∀ e, r.1 = .Err e → e = .RngFailed ⦄

/-- The system random source, `getrandom::fill`, returns without panicking;
what it draws the functional spec leaves out. -/
def Fills : Prop := ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r

/-- The system source's draws: `getrandom::fill`'s failure is `RngFailed`. -/
theorem system_draws (hfill : Fills) : Draws mid.rng.SystemRandom.Insts.RindMidRngRandomSource := by
  intro rng s
  obtain ⟨⟨fr, fs⟩, hf⟩ := hfill s
  simp only [mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill, hf, bind_ok]
  rcases fr with _ | e <;>
    simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

end rind.x86_64
