module
public import Rind.HypothesisWitness
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness.agreementKeys
open rind.x86_64.nist
open rind.x86_64.curves

set_option exponentiation.threshold 600

def scalarOne (n : Usize) : Std.Array U64 n :=
  (Array.repeat n 0#u64).set 0#usize 1#u64

def encode (n : Nat) (p : nist.Point) : List U8 :=
  let (x, y) := p.getD (0, 0)
  4#u8 :: (leBytesOf n x).reverse ++ (leBytesOf n y).reverse

/-- A point's coordinates as `n` 64-bit limbs each, in the form `repr` gives. -/
def limbs (n : Nat) (repr : Nat → Nat) (p : nist.Point) : List U64 :=
  let (x, y) := p.getD (0, 0)
  let words a := (List.range n).map fun i => (⟨BitVec.ofNat 64 (repr a >>> (64 * i))⟩ : U64)
  words x ++ words y

abbrev p256k : mid.p256.PrivateKey :=
  ⟨scalarOne 4#usize⟩
abbrev p384k : mid.p384.PrivateKey :=
  ⟨scalarOne 6#usize⟩
abbrev p521k : mid.p521.PrivateKey :=
  ⟨scalarOne 9#usize⟩

abbrev pk256 : P256PublicKey :=
  ⟨⟨⟨Array.from (limbs 4 (fun a => (a <<< 256) % p256) p256G) (by decide)⟩⟩, Array.from (encode 32 p256G) (by decide)⟩

abbrev pk384 : P384PublicKey :=
  ⟨⟨⟨Array.from (limbs 6 (fun a => (a <<< 384) % p384) p384G) (by decide)⟩⟩, Array.from (encode 48 p384G) (by decide)⟩

abbrev pk521 : P521PublicKey :=
  ⟨⟨⟨Array.from (limbs 9 id p521G) (by decide)⟩⟩, Array.from (encode 66 p521G) (by decide)⟩

theorem pk256Peer : p256Peer p256G pk256 :=
  ⟨p256OnCurve_G, by unfold p256Represents2; decide, by decide, by decide⟩

theorem pk384Peer : p384Peer p384G pk384 :=
  ⟨p384OnCurve_G, by unfold p384Represents2; decide, by decide, by decide⟩

theorem pk521Peer : p521Peer p521G pk521 :=
  ⟨p521OnCurve_G, by unfold p521Affine; decide, by decide, by decide⟩

theorem pk256Holds : p256Key 1 ⟨p256k, pk256⟩ := by
  refine ⟨by decide, ?_⟩
  rw [show p256Pow p256G 1 = p256G from rfl]
  exact pk256Peer

theorem pk384Holds : p384Key 1 ⟨p384k, pk384⟩ := by
  refine ⟨by decide, ?_⟩
  rw [show p384Pow p384G 1 = p384G from rfl]
  exact pk384Peer

theorem pk521Holds : p521Key 1 ⟨p521k, pk521⟩ := by
  refine ⟨by decide, ?_⟩
  rw [show p521Pow p521G 1 = p521G from rfl]
  exact pk521Peer

end rind.x86_64.witness.agreementKeys

namespace rind.x86_64.witness
open agreementKeys

theorem p256Public : hypotheses_of% p256_public_key :=
  ⟨⟨p256k, pk256⟩, 1, pk256Holds, trivial⟩

/-- Scalar one lets HPKE check agreement with the generator directly. -/
theorem p384One : ∃ k, p384Key 1 k := ⟨_, pk384Holds⟩

theorem p384Public : hypotheses_of% p384_public_key := by
  obtain ⟨k, hk⟩ := p384One
  exact ⟨k, 1, hk, trivial⟩

theorem p521Public : hypotheses_of% p521_public_key :=
  ⟨⟨p521k, pk521⟩, 1, pk521Holds, trivial⟩

end rind.x86_64.witness
