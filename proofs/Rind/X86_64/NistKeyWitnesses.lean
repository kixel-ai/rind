module
public import Rind.HypothesisWitness
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.EcdsaPublicKey
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness.keys
open rind.x86_64.nist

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

theorem p256KeyPair : ∃ kp, EcdsaKeyPairOf kp 1 := by
  obtain ⟨c, -, hc⟩ := encoded_point_cache_new
  obtain ⟨pc, -, hp⟩ := multiples_cache_new
  let signing : P256SigningKey := ⟨⟨scalarOne 4#usize⟩, c⟩
  let point : mid.p256.AffineMontPoint := ⟨Array.from (montCoords 4 p256 p256G) (by decide)⟩
  let vk : P256VerifyingKey := ⟨⟨point, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 32 p256G ++ List.replicate 68 0#u8) (by decide), 65#usize⟩
  have hs : P256.scNat (scalarOne 4#usize) = 1 := by decide
  refine ⟨⟨.P256Sha256Fixed signing, ⟨.P256Sha256Fixed vk, ep⟩⟩,
    ⟨⟨signing, rfl, hs, by decide, by decide, hc _⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩⟩
  · unfold P256.VKey
    rw [show p256Pow p256G 1 = p256G from rfl]
    refine ⟨?_, by decide, ?_, hp _⟩
    · unfold p256OnCurve nist.OnCurve p256G
      dsimp only
      decide
    · change p256Represents2 p256G (pairNat (montCoords 4 p256 p256G))
      unfold p256Represents2
      decide
  · change p256PublicKey 1 (ep.bytes.val.take 65)
    refine ⟨by decide, by decide, ?_⟩
    rw [show p256Pow p256G 1 = p256G from rfl]
    decide

theorem p384KeyPair : ∃ kp, EcdsaKeyPairOf384 kp 1 := by
  obtain ⟨c, -, hc⟩ := encoded_point_cache_new
  obtain ⟨pc, -, hp⟩ := P384.multiples_cache_new
  let signing : P384SigningKey := ⟨⟨scalarOne 6#usize⟩, c⟩
  let point : mid.p384.AffineMontPoint := ⟨Array.from (montCoords 6 p384 p384G) (by decide)⟩
  let vk : P384VerifyingKey := ⟨⟨point, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 48 p384G ++ List.replicate 36 0#u8) (by decide), 97#usize⟩
  have hs : P384.scNat (scalarOne 6#usize) = 1 := by decide
  refine ⟨⟨.P384Sha384Fixed signing, ⟨.P384Sha384Fixed vk, ep⟩⟩,
    ⟨⟨signing, rfl, hs, by decide, by decide, hc _⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩⟩
  · unfold P384.VKey
    rw [show p384Pow p384G 1 = p384G from rfl]
    refine ⟨?_, by decide, ?_, hp _⟩
    · unfold p384OnCurve nist.OnCurve p384G
      dsimp only
      decide
    · change p384Represents2 p384G (pairNat6 (montCoords 6 p384 p384G))
      unfold p384Represents2
      decide
  · change p384PublicKey 1 (ep.bytes.val.take 97)
    refine ⟨by decide, by decide, ?_⟩
    rw [show p384Pow p384G 1 = p384G from rfl]
    decide

open rind.x86_64.curves

abbrev p256k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey :=
  ⟨⟨scalarOne 4#usize⟩, ()⟩
abbrev p384k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey :=
  ⟨⟨scalarOne 6#usize⟩, ()⟩

abbrev pk256 : high.agreement.PublicKey :=
  ⟨high.agreement.ECDH_P256, Array.from (encode 32 p256G ++ List.replicate 68 0#u8) (by decide), 65#usize⟩

abbrev pk384 : high.agreement.PublicKey :=
  ⟨high.agreement.ECDH_P384, Array.from (encode 48 p384G ++ List.replicate 36 0#u8) (by decide), 97#usize⟩

private theorem pk256Holds : p256Key 1 ⟨.P256 p256k, pk256⟩ := by
  refine ⟨p256k, rfl, by decide, ?_⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hb : out.val = encode 32 p256G := by
    simpa [pk256, Array.from_val, List.slice, List.take_append_of_le_length, show (encode 32 p256G).length = 65 by decide] using hout
  rw [hb]
  refine ⟨by decide, by decide, ?_⟩
  rw [show p256Pow p256G 1 = p256G from rfl]
  decide

private theorem pk384Holds : p384Key 1 ⟨.P384 p384k, pk384⟩ := by
  refine ⟨p384k, rfl, by decide, ?_⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hb : out.val = encode 48 p384G := by
    simpa [pk384, Array.from_val, List.slice, List.take_append_of_le_length, show (encode 48 p384G).length = 97 by decide] using hout
  rw [hb]
  refine ⟨by decide, by decide, ?_⟩
  rw [show p384Pow p384G 1 = p384G from rfl]
  decide

end rind.x86_64.witness.keys

namespace rind.x86_64.witness
open keys

theorem p256Public : hypotheses_of% p256_public_key :=
  ⟨⟨.P256 p256k, pk256⟩, 1, pk256Holds, trivial⟩

/-- Scalar one lets HPKE check agreement with the generator directly. -/
theorem p384One : ∃ k, p384Key 1 k := ⟨_, pk384Holds⟩

theorem p384Public : hypotheses_of% p384_public_key := by
  obtain ⟨k, hk⟩ := p384One
  exact ⟨k, 1, hk, trivial⟩

end rind.x86_64.witness
