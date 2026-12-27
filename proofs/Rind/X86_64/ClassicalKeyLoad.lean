module
public import Rind.Der.PanicFree
public import Rind.X86_64.ClassicalKey.Funs
public import Rind.X86_64.PanicFree
public import Rind.X86_64.Ed25519Keys
@[expose] public section

/-!
# Loading a PKCS#8 key without ML-DSA or SLH-DSA

`rind::KeyPair::from_pkcs8` in a build without the `ml-dsa` and `slh-dsa`
features, as Aeneas translates it: a key of either is refused by its feature's
name, and any other is loaded by its type's own loader. No document makes it
panic. `AnyKeyLoad` proves the same with both features on. Each feature changes
only its own types' arms of the match, so the two hold every arm that a build
with one of them runs.
-/

open Aeneas Aeneas.Std Result
noncomputable section
namespace rind.x86_64.classicalKey

open rind.x86_64.classicalkey

private theorem loaded {α β : Type} {r : Result (core.result.Result α error.Error)}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) α →
      Result (core.result.Result β error.Error)} (h : PanicFree r)
    (hok : ∀ a, ∃ b, k (.Continue a) = ok b) (herr : ∀ e, ∃ b, k (.Break (.Err e)) = ok b) :
    PanicFree (do
      let r ← r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf) := by
  cases r with
  | vis i f =>
    cases i with
    | fail e => exact False.elim (h e (by rw [fail_eq_vis]; congr 1; funext x; exact PEmpty.elim x))
  | div => intro e; simp
  | ret r =>
    rcases r with a | e
    · obtain ⟨b, hb⟩ := hok a
      intro e; simp [core.result.Result.Insts.CoreOpsTry.branch, hb]
    · obtain ⟨b, hb⟩ := herr e
      intro e; simp [core.result.Result.Insts.CoreOpsTry.branch, hb]

/-- What follows a type's own loader returns, wrapping its key or its error. -/
local macro "load_with " h:term : tactic => `(tactic|
  exact loaded $h (fun _ => by first | exact ⟨_, rfl⟩ | simp [high.signature.any.Boxed.new]) fun e => ⟨.Err e, by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]⟩)

/-- `KeyPair::from_pkcs8` without either feature never panics, whatever `der`
holds. -/
theorem from_pkcs8_panic_free (h : Runs) (h256 : RunsP256) (h384 : RunsP384) (held : Held)
    (hi : ∃ o, CurveIfma o) (hr : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (h5 : RunsSha512) (der : Slice U8) : PanicFree (high.signature.any.KeyPair.from_pkcs8 der) := by
  obtain ⟨_, he⟩ := h.1
  obtain ⟨r, hkt⟩ := rind.der.key_type_ok der
  unfold high.signature.any.KeyPair.from_pkcs8 high.signature.any.key_type
  simp only [he, hkt, bind_ok]
  rcases r with t | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    unfold high.signature.any.KeyPair.load
    cases t <;> dsimp only [keyTypeOfDer]
    case EcdsaP256 => load_with p256_signing_pkcs8_panic_free _ (by simp [global_simps]) h h256 held der
    case EcdsaP384 => load_with p384_signing_pkcs8_panic_free _ (by simp [global_simps]) h h384 held der
    case EcdsaP521 => load_with p521_signing_pkcs8_panic_free _ (by simp [global_simps]) h held der
    case Ed25519 =>
      obtain ⟨_ | t, ht⟩ := hi
      · load_with ed25519_pkcs8_panic_free h h5 ht der
      · load_with ed25519_pkcs8_ifma_panic_free h ht der
    case Rsa => load_with rsa_key_pair_from_pkcs8_panic_free h held hr hl der
    all_goals
      intro e
      simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · intro e
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

end rind.x86_64.classicalKey
