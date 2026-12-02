import Rind.Armv7.Funs
import Rind.VgChaCha20Glue
open Aeneas Aeneas.Std Result rind.spec

namespace rind.armv7
namespace chacha

private abbrev State := Std.Array U32 16#usize

private def key (st : State) := vg.wordBytes ((st.val.drop 4).take 8)
private def nonce (st : State) := vg.wordBytes (st.val.drop 13)

/-- The RFC 8439 encryption selected by the state words that both assembly routines read. -/
def encrypt (st : State) (buf : Slice U8) :=
  chacha20.encrypt (key st) st.val[12]!.bv (nonce st) (bvs buf.val)

/-- `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT`, about the in-place call in
`cipher_nohw`. The fixed array provides the aligned key and counter/nonce
words. The live borrows and the callee's own 176-byte frame are disjoint,
the writable buffer is disjoint from code, and the AAPCS call provides the
aligned stack and interworking return address. The HOL theorem and the byte
check cover the constants as well as the instructions. -/
axiom nohw_spec (st : State) (buf : Slice U8) (hn : 0 < buf.length) (hl : buf.length < 2^32) :
    low.arm.chacha_armv4.cipher_nohw st buf ⦃ r =>
      bvs r.val = s2n.chacha20Encrypt (key st) st.val[12]!.bv (nonce st) (bvs buf.val) ⦄

/-- The integer routine computes the RFC 8439 specification in `Rind.Spec`. -/
theorem cipher_nohw_spec (st : State) (buf : Slice U8) (hn : 0 < buf.length) (hl : buf.length < 2^32) :
    low.arm.chacha_armv4.cipher_nohw st buf ⦃ r => bvs r.val = encrypt st buf ⦄ := by
  have hk : (key st).length = 32 := by simp [key, vg.length_wordBytes]
  have hv : (nonce st).length = 12 := by simp [nonce, vg.length_wordBytes]
  simpa only [encrypt, s2n.chacha20Encrypt_eq _ _ _ _ hk hv] using nohw_spec st buf hn hl

/-- The contract needed only for a call to the NEON assembly leaf. -/
def Neon (token : low.arm.cpu.HaveNeon) : Prop :=
  ∀ (st : State) (buf : Slice U8), 192 ≤ buf.length → buf.length < 2^32 →
    low.arm.chacha_armv4.cipher_neon token st buf ⦃ r => bvs r.val = encrypt st buf ⦄

/-- Empty input skips both leaves. Without NEON, or below 192 bytes, the
integer subroutine suffices. -/
theorem ctr32_spec (st : State) (buf : Slice U8) (feature : Option low.arm.cpu.HaveNeon)
    (hl : buf.length < 2^32) (h : ∀ t, feature = some t → 192 ≤ buf.length → Neon t) :
    low.arm.chacha_armv4.chacha20_ctr32 st buf feature ⦃ r => bvs r.val = encrypt st buf ⦄ := by
  unfold low.arm.chacha_armv4.chacha20_ctr32
  by_cases hz : buf.len = 0#usize
  · have hb : buf.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    simp [hz, encrypt, hb, bvs, chacha20.encrypt]
  · have hn : 0 < buf.length := by scalar_tac
    simp only [hz, ↓reduceIte]
    cases feature with
    | none => exact cipher_nohw_spec st buf hn hl
    | some t =>
      simp only
      split
      · have hlen : 192 ≤ buf.length := by
          simp only [low.arm.chacha_armv4.NEON_MIN_LEN] at *
          scalar_tac
        exact h t rfl hlen st buf hlen hl
      · exact cipher_nohw_spec st buf hn hl

end chacha
end rind.armv7
