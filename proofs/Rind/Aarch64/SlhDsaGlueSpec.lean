module
public import Rind.Aarch64.SlhDsa.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.aarch64.slhdsa

namespace rind.aarch64.SlhDsaGlue

/-- The SHA-256 binding agrees with its quote-checked model by definition. -/
structure Glue : Prop where
  sha256_finish_x8 : ∀ (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize),
    low.aarch64.sha256x8.sha256_finish_x8 state messages length = sha256FinishX8 state messages length

/-- `Sha256State::finish_x8` is SHA-256 of what the state has absorbed, then
each message. -/
theorem finish_x8_spec (hg : Glue) (hb : Sha256Blocks) (_h3 : RunsSha3) (P : List U8)
    (s : mid.sha2.Sha256State) (messages : Slice (Slice U8)) (hs : Sha256Absorbed P s)
    (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length)
    (hlen : 8 * (P.length + (messages.val[0]!).length) ≤ U64.max) :
    mid.sha2.Sha256State.finish_x8 s messages ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256.hash (bv (P ++ (messages.val[j]!).val)) ⦄ := by
  obtain ⟨⟨hh, hP⟩, hn⟩ := hs
  unfold mid.sha2.Sha256State.finish_x8
  step as ⟨m0, hm0⟩
  have hm0' : m0 = messages.val[0]! := by rw [hm0, getElem!_pos messages.val 0 (by scalar_tac)]
  have hml : m0.len.val = m0.length := by simp [Slice.len]
  step with sha256_length_spec P s m0.len hn (by rw [hml, hm0']; omega) as ⟨l, bits, hbits, hlv⟩
  simp only [hb.held, bind_ok]
  rw [hg.sha256_finish_x8]
  apply WP.spec_mono (sha256FinishX8_spec hb P s.h messages l ⟨hh, hP⟩ hl heq)
  intro r hr j hj
  rw [hr j hj, sha256Finished, hlv,
    pad_bv P (messages.val[j]!).val bits hP (by rw [hbits, hml, hm0', ← heq j hj])]
  rfl

end rind.aarch64.SlhDsaGlue
