module
public import Rind.Armv7.AesModesApi
import Rind.HaclAesEq
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

namespace rind.armv7
open rind.armv7.aes

/-- The ARMv7 API at the full counter width, on the AES-128 and AES-256
inputs covered by HACL*'s Spec.Agile.CTR. -/
theorem aes_ctr128_apply_keystream_spec (h : RunsAes) (alg : Algorithm) {A KeyBytes : Type}
    (algorithm : cipher.Algorithm A KeyBytes) (key : List (BitVec 8))
    (c : mid.aes.AesCtr A KeyBytes 128#u8)
    (hc : AesCtrIs alg key 128 c) (counter_block : Std.Array U8 16#usize)
    (inout : Slice U8) (hi : Ctr128Inputs alg key (bvs counter_block.val) (bvs inout.val)) :
    c.apply_keystream algorithm counter_block inout ⦃ r =>
      (2 ^ 128 < (inout.length + 15) / 16 ∨
        ofBe (bvs counter_block.val) % 2 ^ 128 + (inout.length + 15) / 16 > 2 ^ 128 →
        r = (.Err .WrongLength, inout)) ∧
      (¬ (2 ^ 128 < (inout.length + 15) / 16 ∨
        ofBe (bvs counter_block.val) % 2 ^ 128 + (inout.length + 15) / 16 > 2 ^ 128) →
        r.1 = .Ok () ∧ bvs r.2.val = aesCtr128 alg key (bvs counter_block.val) (bvs inout.val) hi) ⦄ := by
  rw [← rind.hacl.aesCtr_128]
  exact aes_ctr_apply_keystream_spec h alg algorithm key 128 c hc counter_block inout
    (by simpa [bvs, Slice.length] using hi.2.2)

end rind.armv7
