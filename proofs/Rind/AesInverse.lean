module
public import Rind.Vale
public import Rind.Exec.AesInverse
@[expose] public section

namespace rind.vale

private theorem invAffine_affine (x : BitVec 8) :
    invAffine (x ^^^ x.rotateLeft 1 ^^^ x.rotateLeft 2 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 4 ^^^ 0x63) = x := by
  have all : ∀ b : Fin 256,
      let y := BitVec.ofNat 8 b.val
      invAffine (y ^^^ y.rotateLeft 1 ^^^ y.rotateLeft 2 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 4 ^^^ 0x63) = y := by
    decide +kernel
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using all ⟨x.toNat, x.isLt⟩

/-- The bitsliced inverse S-box can reuse the forward S-box circuit. -/
theorem invSbox_eq_invAffine (b : BitVec 8) :
    invSbox b = invAffine (sbox (invAffine b)) := by
  rw [sbox_eq, invSbox_eq, fips197InvSbox, fips197Sbox, invAffine_affine]

end rind.vale
