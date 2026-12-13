module
public import Rind.AesInverse
public import Rind.AesSbox
@[expose] public section

/-! FIPS 197's inverse S-box from the checked forward table. -/

namespace rind.vale

def invAffine (b : BitVec 8) : BitVec 8 :=
  b.rotateLeft 1 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 6 ^^^ 0x05

private theorem invAffine_affine (x : BitVec 8) :
    invAffine (x ^^^ x.rotateLeft 1 ^^^ x.rotateLeft 2 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 4 ^^^ 0x63) = x := by
  have all : ∀ b : Fin 256,
      let y := BitVec.ofNat 8 b.val
      invAffine (y ^^^ y.rotateLeft 1 ^^^ y.rotateLeft 2 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 4 ^^^ 0x63) = y := by
    decide +kernel
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using all ⟨x.toNat, x.isLt⟩

-- The forward S-box proof has already checked the field inverse on every
-- byte. Undo its affine transformation to use those same checked values.
theorem invSbox_eq_tree (b : BitVec 8) :
    invSbox b = invAffine (sboxTree (invAffine b)) := by
  rw [← sbox_eq_tree, sbox_eq, invSbox_eq, fips197InvSbox, fips197Sbox, invAffine_affine]
  rfl

end rind.vale
