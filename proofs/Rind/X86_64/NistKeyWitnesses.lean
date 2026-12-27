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
  obtain ⟨c, -, hc⟩ := KeepsPublicKey.new
  obtain ⟨pc, -, hp⟩ := Caches.new
  let signing : P256SigningKey := ⟨⟨scalarOne 4#usize⟩, c⟩
  let point : mid.p256.AffineMontPoint := ⟨Array.from (montCoords 4 p256 p256G) (by decide)⟩
  let vk : P256VerifyingKey := ⟨⟨point, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 32 p256G ++ List.replicate 68 0#u8) (by decide), 65#usize⟩
  have hs : P256.scNat (scalarOne 4#usize) = 1 := by decide
  refine ⟨⟨.P256 signing, some high.signature.ecdsa.sign.P256_SHA256_FIXED,
      ⟨.P256 vk, some high.signature.ecdsa.verify.P256_SHA256_FIXED, ep⟩⟩,
    ⟨⟨signing, rfl, rfl, hs, by decide, by decide, hc _ rfl⟩, ⟨vk, ?_, rfl, rfl⟩, rfl, ?_⟩⟩
  · unfold P256.VKey
    rw [show p256Pow p256G 1 = p256G from rfl]
    refine ⟨?_, by decide, ?_, hp _ rfl⟩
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
  obtain ⟨c, -, hc⟩ := KeepsPublicKey384.new
  obtain ⟨pc, -, hp⟩ := P384.Caches.new
  let signing : P384SigningKey := ⟨⟨scalarOne 6#usize⟩, c⟩
  let point : mid.p384.AffineMontPoint := ⟨Array.from (montCoords 6 p384 p384G) (by decide)⟩
  let vk : P384VerifyingKey := ⟨⟨point, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 48 p384G ++ List.replicate 36 0#u8) (by decide), 97#usize⟩
  have hs : P384.scNat (scalarOne 6#usize) = 1 := by decide
  refine ⟨⟨.P384 signing, some high.signature.ecdsa.sign.P384_SHA384_FIXED,
      ⟨.P384 vk, some high.signature.ecdsa.verify.P384_SHA384_FIXED, ep⟩⟩,
    ⟨⟨signing, rfl, rfl, hs, by decide, by decide, hc _ rfl⟩, ⟨vk, ?_, rfl, rfl⟩, rfl, ?_⟩⟩
  · unfold P384.VKey
    rw [show p384Pow p384G 1 = p384G from rfl]
    refine ⟨?_, by decide, ?_, hp _ rfl⟩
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

theorem p521KeyPair : ∃ kp, EcdsaKeyPairOf521 kp 1 := by
  obtain ⟨c, -, hc⟩ := KeepsPublicKey521.new
  obtain ⟨pc, -, hp⟩ := P521.Caches.new
  let signing : P521SigningKey := ⟨⟨scalarOne 9#usize⟩, c⟩
  let point : mid.p521.AffinePoint := ⟨Array.from (coords 9 id p521G) (by decide)⟩
  let vk : P521VerifyingKey := ⟨⟨point, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 66 p521G) (by decide), 133#usize⟩
  have hs : P521.scNat (scalarOne 9#usize) = 1 := by decide
  refine ⟨⟨.P521 signing, some high.signature.ecdsa.sign.P521_SHA512_FIXED,
      ⟨.P521 vk, some high.signature.ecdsa.verify.P521_SHA512_FIXED, ep⟩⟩,
    ⟨⟨signing, rfl, rfl, hs, by decide, by decide, hc _ rfl⟩, ⟨vk, ?_, rfl, rfl⟩, rfl, ?_⟩⟩
  · unfold P521.VKey
    rw [show p521Pow p521G 1 = p521G from rfl]
    refine ⟨?_, by decide, ?_, hp _ rfl⟩
    · unfold p521OnCurve nist.OnCurve p521G
      dsimp only
      decide
    · change p521Affine p521G (coords 9 id p521G)
      unfold p521Affine
      decide
  · change p521PublicKey 1 (ep.bytes.val.take 133)
    refine ⟨by decide, by decide, ?_⟩
    rw [show p521Pow p521G 1 = p521G from rfl]
    decide

end rind.x86_64.witness.keys
