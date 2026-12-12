module
public import Rind.PanicFree
public import Rind.Armv7.X25519
public import Rind.Armv7.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Curve25519's hostile-input entry points never panic, on armv7

As `Rind/X86_64/PanicFree.lean` states x86_64's: X25519 agreement with any
peer key, and Ed25519 public-key parsing with verification under any key it
returns, from their total-correctness theorems over curve25519-dalek's.
-/

namespace rind.armv7

theorem x25519_agree_panic_free {o : Option low.arm.cpu.HaveNeon} (h : Runs) (hi : NeonCheck o)
    (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (x25519_agree h hi key k hk peer)

/-- `PublicKey::new` for Ed25519 never panics, and neither does `verify` with
any key it returns. -/
theorem ed25519_verify_panic_free (h : Runs) (hs : RunsSha512) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length + 64 < 2 ^ 64 →
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new h hs key)
  rintro r hr pk rfl msg sig hm
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig hm)

end rind.armv7
