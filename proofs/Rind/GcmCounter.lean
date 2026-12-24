module
public import Rind.S2nGcm
public import Rind.AesModesBytes
public import Rind.AesKw
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

namespace rind.modes

/-- The nonce and big-endian count in GCM block order. -/
theorem nonce_counter_rev (n : List (BitVec 8)) (hn : n.length = 12) (c : Nat) :
    reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 c)) =
      rind.s2n.ctrBlock (BitVec.ofNat 96 (ofBe n)) c := by
  apply BitVec.eq_of_toNat_eq
  rw [reverseBytesQuad32, leQuad32ToBytes_leBytesToQuad32 _ (by simp [hn, length_be32]),
    leBytesToQuad32, rind.exec.packLE_eq, BitVec.toNat_setWidth]
  have hbe : (BitVec.fromLEBytes (n ++ be32 c).reverse).toNat = ofBe (n ++ be32 c) := by
    simpa only [BitVec.fromBEBytes, BitVec.toNat_cast] using toNat_fromBEBytes (n ++ be32 c)
  have hnonce : ofBe n < 2 ^ 96 := calc
    ofBe n < 256 ^ n.length := ofBe_lt n
    _ = 2 ^ 96 := by norm_num [hn]
  rw [hbe, Nat.mod_eq_of_lt (by simpa [hn, length_be32] using ofBe_lt (n ++ be32 c)),
    rind.modes.ofBe_append, length_be32, ofBe_be32, rind.s2n.ctrBlock, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnonce, show (256 : Nat) ^ 4 = 2 ^ 32 by decide]

/-- GCM and CTR advance the same low 32 bits, including at wraparound. -/
theorem inc32_nonce_counter (n : List (BitVec 8)) (hn : n.length = 12) (c i : Nat) :
    reverseBytesQuad32 (inc32 (reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 c))) i) =
      leBytesToQuad32 (n ++ be32 ((c + i) % 2 ^ 32)) := by
  have h : inc32 (reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 c))) i =
      reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 ((c + i) % 2 ^ 32))) := by
    rw [nonce_counter_rev n hn, nonce_counter_rev n hn, rind.s2n.inc32_ctrBlock, Nat.add_comm i c]
    simp only [rind.s2n.ctrBlock]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [h, reverseBytesQuad32_involutive]

/-- A 96-bit nonce sets the low word of J₀ to one. -/
theorem initial_nonce_counter (h : Quad32) (n : List (BitVec 8)) (hn : n.length = 12) :
    computeIvBE h n = reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 1)) := by
  rw [computeIvBE_96 h n hn, show List.replicate 4 (0 : BitVec 8) = be32 0 by decide,
    nonce_counter_rev n hn, nonce_counter_rev n hn, s2n.ctrBlock, s2n.ctrBlock]
  rw [BitVec.extractLsb'_append_eq_left]
  rfl

end rind.modes
