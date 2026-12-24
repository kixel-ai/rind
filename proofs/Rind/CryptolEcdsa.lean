-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- Copyright (c) 2020, Galois Inc.
-- SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause

module
public import Rind.CryptolAesKw
@[expose] public section

/-!
# aws-lc-verification's P-384 digest conversion

aws-lc-verification 797302470c17 proves aws-lc's `EVP_DigestSign` and
`EVP_DigestVerify` against `ECDSA_Sign_Final` and `ECDSA_Verify_Final`, for
P-384 with SHA-384. This transliterates how they turn a digest into an integer:

- `z`, from
  https://github.com/awslabs/aws-lc-verification/blob/797302470c1703cbb1a3a6fa98daffef0bfd3d80/SAW/spec/ECDSA/ECDSA.cry;
- `n`, `scalarFromBV`, and where `ECDSA_sign` and `ECDSA_verify` use `z`, from
  https://github.com/GaloisInc/cryptol-specs/blob/fba861b858fc62e6f77e7bc033d81eff6c0af9df/Common/EC/EC_P384.cry,
  its cryptol-specs submodule.

The second file leaves the point operations and `inv0` `undefined`, so it says
nothing of the rest of ECDSA. `inv0` is an argument here, and what this proves
holds for any. `Rind.CryptolAesKw` says how a sequence and a word are read.
-/

namespace rind.cryptol.ecdsa

/-- `n`, or `P384_n`. -/
def n : Nat :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

/-- `scalarFromBV`, which is `toInteger`. -/
def scalarFromBV (x : BitVec 384) : Nat := x.toNat

/-- `z` in `ECDSA_Sign_Final` and `ECDSA_Verify_Final`, of the digest's bytes,
``split`{digestsize_bytes} (SHAFinal_Array state)``. -/
def z (digest : List (BitVec 8)) : Nat := scalarFromBV (join 384 digest)

/-- `s` in `ECDSA_sign`, the one place it uses `z`. -/
def signS (inv0 : Nat → Nat) (d z k r : Nat) : Nat := inv0 k * (z + r * d) % n

/-- `u1` in `ECDSA_verify`, the one place it uses `z`. -/
def verifyU1 (inv0 : Nat → Nat) (z s : Nat) : Nat := z * inv0 s % n

/-- Signing depends on `z` mod `n` alone. -/
theorem signS_mod (inv0 : Nat → Nat) (d z k r : Nat) : signS inv0 d (z % n) k r = signS inv0 d z k r := by
  simp only [signS, Nat.mul_mod (inv0 k), Nat.mod_add_mod]

/-- And so does verifying. -/
theorem verifyU1_mod (inv0 : Nat → Nat) (z s : Nat) : verifyU1 inv0 (z % n) s = verifyU1 inv0 z s := by
  simp only [verifyU1, Nat.mod_mul_mod]

end rind.cryptol.ecdsa
