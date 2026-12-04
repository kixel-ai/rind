import Rind.HypothesisWitness
import Rind.X86_64.P256Signature
import Rind.X86_64.P384Signature

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

private def scalarOne (n : Usize) : Std.Array U64 n :=
  (Array.repeat n 0#u64).set 0#usize 1#u64

private def encode (n : Nat) (p : nist.Point) : List U8 :=
  let (x, y) := p.getD (0, 0)
  4#u8 :: (leBytesOf n x).reverse ++ (leBytesOf n y).reverse

private def montCoords (n p : Nat) (g : nist.Point) : List U64 :=
  let (x, y) := g.getD (0, 0)
  let words a := (List.range n).map fun i => (⟨BitVec.ofNat 64 (((a <<< (64 * n)) % p) >>> (64 * i))⟩ : U64)
  words x ++ words y

private abbrev EncodedCache := ∃ c, low.generic.reuse_cache.ReuseCache.new
  high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = ok c
private abbrev P256Cache := ∃ c, low.generic.reuse_cache.ReuseCache.new
  (core.default.DefaultArray 8#usize mid.p256.AffineMontPoint.Insts.CoreDefaultDefault) = ok c
private abbrev P384Cache := ∃ c, low.generic.reuse_cache.ReuseCache.new
  (core.default.DefaultArray 8#usize mid.p384.AffineMontPoint.Insts.CoreDefaultDefault) = ok c

theorem p256EcdsaPublic (hc : EncodedCache) (hp : P256Cache) : hypotheses_of% p256_ecdsa_key_pair_public_key := by
  obtain ⟨c, _⟩ := hc
  obtain ⟨pc, _⟩ := hp
  let signing : P256SigningKey := ⟨⟨scalarOne 4#usize⟩, c⟩
  let point : mid.p256.AffineMontPoint := ⟨Array.from (montCoords 4 p256 p256G) (by decide)⟩
  let vk : P256VerifyingKey := ⟨⟨point, pc, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 32 p256G ++ List.replicate 68 0#u8) (by decide), 65#usize⟩
  have hs : P256.scNat (scalarOne 4#usize) = 1 := by decide
  refine ⟨⟨.P256Sha256Fixed signing, ⟨.P256Sha256Fixed vk, ep⟩⟩, 1,
    ⟨⟨signing, rfl, hs, by decide, by decide⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩, trivial⟩
  · unfold P256.VKey
    rw [show p256Pow p256G 1 = p256G from rfl]
    refine ⟨?_, by decide, ?_⟩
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

theorem p384EcdsaPublic (hc : EncodedCache) (hp : P384Cache) : hypotheses_of% p384_ecdsa_key_pair_public_key := by
  obtain ⟨c, _⟩ := hc
  obtain ⟨pc, _⟩ := hp
  let signing : P384SigningKey := ⟨⟨scalarOne 6#usize⟩, c⟩
  let point : mid.p384.AffineMontPoint := ⟨Array.from (montCoords 6 p384 p384G) (by decide)⟩
  let vk : P384VerifyingKey := ⟨⟨point, pc, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 48 p384G ++ List.replicate 36 0#u8) (by decide), 97#usize⟩
  have hs : P384.scNat (scalarOne 6#usize) = 1 := by decide
  refine ⟨⟨.P384Sha384Fixed signing, ⟨.P384Sha384Fixed vk, ep⟩⟩, 1,
    ⟨⟨signing, rfl, hs, by decide, by decide⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩, trivial⟩
  · unfold P384.VKey
    rw [show p384Pow p384G 1 = p384G from rfl]
    refine ⟨?_, by decide, ?_⟩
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

end rind.x86_64.witness
