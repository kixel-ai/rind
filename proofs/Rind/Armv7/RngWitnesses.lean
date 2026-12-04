import Rind.HypothesisWitness
import Rind.Armv7.Ed25519
import Rind.Armv7.Sha256Entry
import Rind.Armv7.X25519

open Aeneas Aeneas.Std Result
namespace rind.armv7.witness

theorem x25519Generate (h : Runs) (hc : ∃ o, NeonCheck o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, ho, r, out, hr, trivial⟩

theorem ed25519Generate (h : Runs) (hs : RunsSha512) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% ed25519_generate := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hs, r, out, hr, trivial⟩

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice

theorem x25519FromScalar (h : Runs) (hc : ∃ o, NeonCheck o) :
    hypotheses_of% x25519_from_scalar := by
  obtain ⟨o, ho⟩ := hc
  exact ⟨o, h, ho, bytes 32#usize, trivial⟩

theorem x25519Agree (h : Runs) (hc : ∃ o, NeonCheck o) : hypotheses_of% x25519_agree := by
  obtain ⟨o, ho⟩ := hc
  let k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey :=
    ⟨Array.repeat 4#usize 0#u64, ()⟩
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.repeat 133#usize 0#u8, 32#usize⟩
  exact ⟨o, h, ho, ⟨.X25519 k, pk⟩, k, rfl, bytes 32#usize, trivial⟩

theorem ed25519Load (h : Runs) (hs : RunsSha512) :
    hypotheses_of% ed25519_from_seed_and_public_key :=
  ⟨h, hs, bytes 32#usize, bytes 32#usize, trivial⟩

theorem ed25519Parse (h : Runs) (hs : RunsSha512) : hypotheses_of% ed25519_public_key_new :=
  ⟨h, hs, bytes 32#usize, trivial⟩

theorem sha256Compress (hc : ∃ o, low.arm.cpu.HaveCryptoExt.check = ok o)
    (hn : ∃ o, NeonCheck o) : hypotheses_of% sha256_compress_blocks_spec :=
  ⟨hc, hn, Array.repeat 8#usize 0#u32, bytes 64#usize, by decide, by decide, trivial⟩

end rind.armv7.witness
