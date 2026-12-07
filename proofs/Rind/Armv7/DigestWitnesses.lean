module
public import Rind.HypothesisWitness
public import Rind.Armv7.DigestApi
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness

/-- The returning entry guards and feature checks the SHA-256 routines take. -/
theorem sha256Blocks (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveCryptoExt.check = ok t)
    (hn : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : Sha256Blocks :=
  ⟨he, held, hc, hn⟩

theorem sha256HashSpec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveCryptoExt.check = ok t)
    (hn : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% sha256_hashSpec :=
  ⟨sha256Blocks he held hc hn, trivial⟩

theorem sha256Context (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveCryptoExt.check = ok t)
    (hn : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% sha256_context :=
  ⟨sha256Blocks he held hc hn, [(Array.repeat 64#usize 0#u8).to_slice],
    by simp [maxInput, U64.max_eq], by simp [Slice.length], trivial⟩

end rind.armv7.witness
