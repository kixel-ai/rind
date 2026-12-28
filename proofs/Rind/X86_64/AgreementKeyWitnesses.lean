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

def coords (n : Nat) (repr : Nat → Nat) (g : nist.Point) : List U64 :=
  let (x, y) := g.getD (0, 0)
  let words a := (List.range n).map fun i => (⟨BitVec.ofNat 64 (repr a >>> (64 * i))⟩ : U64)
  words x ++ words y

def montCoords (n p : Nat) := coords n (fun a => (a <<< (64 * n)) % p)

abbrev p256k : mid.p256.PrivateKey :=
  ⟨scalarOne 4#usize⟩
abbrev p384k : mid.p384.PrivateKey :=
  ⟨scalarOne 6#usize⟩
abbrev p521k : mid.p521.PrivateKey :=
  ⟨scalarOne 9#usize⟩

abbrev p256Gen : mid.p256.PublicKey :=
  ⟨⟨Array.from (montCoords 4 p256 p256G) (by decide)⟩⟩
abbrev p384Gen : mid.p384.PublicKey :=
  ⟨⟨Array.from (montCoords 6 p384 p384G) (by decide)⟩⟩
abbrev p521Gen : mid.p521.PublicKey :=
  ⟨⟨Array.from (coords 9 id p521G) (by decide)⟩⟩

abbrev pk256 : high.agreement.PublicKey :=
  ⟨high.agreement.ECDH_P256, Array.from (encode 32 p256G ++ List.replicate 68 0#u8) (by decide), 65#usize, .P256 p256Gen⟩

abbrev pk384 : high.agreement.PublicKey :=
  ⟨high.agreement.ECDH_P384, Array.from (encode 48 p384G ++ List.replicate 36 0#u8) (by decide), 97#usize, .P384 p384Gen⟩

abbrev pk521 : high.agreement.PublicKey :=
  ⟨high.agreement.ECDH_P521, Array.from (encode 66 p521G) (by decide), 133#usize, .P521 p521Gen⟩

theorem pk256Peer : p256Peer pk256 p256G :=
  ⟨p256Gen, rfl, p256OnCurve_G, by unfold p256Represents2; decide⟩

theorem pk384Peer : p384Peer pk384 p384G :=
  ⟨p384Gen, rfl, p384OnCurve_G, by unfold p384Represents2; decide⟩

theorem pk521Peer : p521Peer pk521 p521G :=
  ⟨p521Gen, rfl, p521OnCurve_G, by unfold p521Affine; decide⟩

private theorem pk256Holds : p256Key 1 ⟨.P256 p256k, pk256⟩ := by
  refine ⟨p256k, rfl, by decide, ?_, ?_⟩
  · rw [show p256Pow p256G 1 = p256G from rfl]
    exact pk256Peer
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hb : out.val = encode 32 p256G := by
    simpa [pk256, Array.from_val, List.slice, List.take_append_of_le_length, show (encode 32 p256G).length = 65 by decide] using hout
  rw [hb]
  refine ⟨by decide, by decide, ?_⟩
  rw [show p256Pow p256G 1 = p256G from rfl]
  decide

private theorem pk384Holds : p384Key 1 ⟨.P384 p384k, pk384⟩ := by
  refine ⟨p384k, rfl, by decide, ?_, ?_⟩
  · rw [show p384Pow p384G 1 = p384G from rfl]
    exact pk384Peer
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hb : out.val = encode 48 p384G := by
    simpa [pk384, Array.from_val, List.slice, List.take_append_of_le_length, show (encode 48 p384G).length = 97 by decide] using hout
  rw [hb]
  refine ⟨by decide, by decide, ?_⟩
  rw [show p384Pow p384G 1 = p384G from rfl]
  decide

private theorem pk521Holds : p521Key 1 ⟨.P521 p521k, pk521⟩ := by
  refine ⟨p521k, rfl, by decide, ?_, ?_⟩
  · rw [show p521Pow p521G 1 = p521G from rfl]
    exact pk521Peer
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  rw [hout]
  refine ⟨by decide, by decide, ?_⟩
  rw [show p521Pow p521G 1 = p521G from rfl]
  decide

end rind.x86_64.witness.agreementKeys

namespace rind.x86_64.witness
open agreementKeys

theorem p256Public : hypotheses_of% p256_public_key :=
  ⟨⟨.P256 p256k, pk256⟩, 1, pk256Holds, trivial⟩

/-- Scalar one lets HPKE check agreement with the generator directly. -/
theorem p384One : ∃ k, p384Key 1 k := ⟨_, pk384Holds⟩

theorem p384Public : hypotheses_of% p384_public_key := by
  obtain ⟨k, hk⟩ := p384One
  exact ⟨k, 1, hk, trivial⟩

theorem p521Public : hypotheses_of% p521_public_key :=
  ⟨⟨.P521 p521k, pk521⟩, 1, pk521Holds, trivial⟩

end rind.x86_64.witness
