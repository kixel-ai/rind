module
public import Rind.X86_64.CurveWitnesses
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.KeyLoad
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.nist

private def scalarOne (n : Usize) : Std.Array U64 n :=
  (Array.repeat n 0#u64).set 0#usize 1#u64

private def encode (n : Nat) (p : nist.Point) : List U8 :=
  let (x, y) := p.getD (0, 0)
  4#u8 :: (leBytesOf n x).reverse ++ (leBytesOf n y).reverse

private def montCoords (n p : Nat) (g : nist.Point) : List U64 :=
  let (x, y) := g.getD (0, 0)
  let words a := (List.range n).map fun i => (⟨BitVec.ofNat 64 (((a <<< (64 * n)) % p) >>> (64 * i))⟩ : U64)
  words x ++ words y

private theorem p256KeyPair : ∃ kp, EcdsaKeyPairOf kp 1 := by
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

private theorem p384KeyPair : ∃ kp, EcdsaKeyPairOf384 kp 1 := by
  obtain ⟨c, -, hc⟩ := encoded_point_cache_new
  obtain ⟨pc, -, hp⟩ := P384.multiples_cache_new
  let signing : P384SigningKey := ⟨⟨scalarOne 6#usize⟩, c⟩
  let point : mid.p384.AffineMontPoint := ⟨Array.from (montCoords 6 p384 p384G) (by decide)⟩
  let vk : P384VerifyingKey := ⟨⟨point, pc, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 48 p384G ++ List.replicate 36 0#u8) (by decide), 97#usize⟩
  have hs : P384.scNat (scalarOne 6#usize) = 1 := by decide
  refine ⟨⟨.P384Sha384Fixed signing, ⟨.P384Sha384Fixed vk, ep⟩⟩,
    ⟨⟨signing, rfl, hs, by decide, by decide, hc _⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩⟩
  · unfold P384.VKey
    rw [show p384Pow p384G 1 = p384G from rfl]
    refine ⟨?_, by decide, ?_, hp _, hp _⟩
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

theorem p256EcdsaPublic : hypotheses_of% p256_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p256KeyPair
  exact ⟨kp, 1, hkp, trivial⟩

theorem p384EcdsaPublic : hypotheses_of% p384_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p384KeyPair
  exact ⟨kp, 1, hkp, trivial⟩

private theorem emptyBound : emptyBytes.length ≤ maxInput := by
  unfold maxInput
  scalar_tac

theorem p256EcdsaVerify (h : Runs) (hv : RunsP256)
    (hs : Sha256Checks) : hypotheses_of% p256_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p256KeyPair
  exact ⟨h, hv, sha256Blocks hs,
    kp, 1, hkp, emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, emptyBound, trivial⟩

private abbrev p256PublicBytes :=
  (Array.from (encode 32 p256G) (by decide) : Std.Array U8 65#usize).to_slice

theorem p256EcdsaNew (h : Runs) (hv : RunsP256)
    (hs : Sha256Checks) : hypotheses_of% p256_ecdsa_public_key_new := by
  exact ⟨h, hv, hs.2.1, sha256Blocks hs, p256PublicBytes, trivial⟩

theorem p256EcdsaNewAsn1 (h : Runs) (hv : RunsP256)
    (hs : Sha256Checks) : hypotheses_of% p256_ecdsa_public_key_new_asn1 :=
  p256EcdsaNew h hv hs

theorem p384EcdsaVerify (h : Runs) (hv : RunsP384)
    (hs : RunsSha512) : hypotheses_of% p384_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p384KeyPair
  exact ⟨h, hv, hs,
    kp, 1, hkp, emptyBytes, (Array.repeat 96#usize 0#u8).to_slice, emptyBound, trivial⟩

private abbrev p384PublicBytes :=
  (Array.from (encode 48 p384G) (by decide) : Std.Array U8 97#usize).to_slice

theorem p384EcdsaNew (h : Runs) (hv : RunsP384)
    (hs : RunsSha512) : hypotheses_of% p384_ecdsa_public_key_new := by
  exact ⟨h, hv, hs.held, hs, p384PublicBytes, trivial⟩

theorem p384EcdsaNewAsn1 (h : Runs) (hv : RunsP384)
    (hs : RunsSha512) : hypotheses_of% p384_ecdsa_public_key_new_asn1 :=
  p384EcdsaNew h hv hs

theorem p521FromScalar (h : Runs) : hypotheses_of% p521_from_scalar :=
  ⟨h, emptyBytes, trivial⟩

theorem p256EcdsaLoad (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held) :
    hypotheses_of% p256_ecdsa_from_pkcs8 :=
  ⟨h, hv, held, emptyBytes, trivial⟩

theorem p384EcdsaLoad (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held) :
    hypotheses_of% p384_ecdsa_from_pkcs8 :=
  ⟨h, hv, held, emptyBytes, trivial⟩

theorem p521EcdsaLoad (h : Runs) (held : rind.x86_64.Held) : hypotheses_of% p521_ecdsa_from_pkcs8 :=
  ⟨h, held, emptyBytes, trivial⟩

theorem p521EcdsaNew (h : Runs) (hs : RunsSha512) : hypotheses_of% p521_ecdsa_public_key_new :=
  ⟨h, hs.held, hs, emptyBytes, trivial⟩

end rind.x86_64.witness
