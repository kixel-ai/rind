module
public import Rind.X86_64.CurveWitnesses
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.P256Signature
public import Rind.X86_64.P384Signature
@[expose] public section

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

abbrev EncodedCache := ∃ c, low.generic.reuse_cache.ReuseCache.new
  high.ecdsa.EncodedPoint.Insts.CoreDefaultDefault = ok c
private theorem p256KeyPair (hc : EncodedCache) (hp : CacheNew) : ∃ kp, EcdsaKeyPairOf kp 1 := by
  obtain ⟨c, _⟩ := hc
  obtain ⟨pc, _⟩ := hp
  let signing : P256SigningKey := ⟨⟨scalarOne 4#usize⟩, c⟩
  let point : mid.p256.AffineMontPoint := ⟨Array.from (montCoords 4 p256 p256G) (by decide)⟩
  let vk : P256VerifyingKey := ⟨⟨point, pc, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 32 p256G ++ List.replicate 68 0#u8) (by decide), 65#usize⟩
  have hs : P256.scNat (scalarOne 4#usize) = 1 := by decide
  refine ⟨⟨.P256Sha256Fixed signing, ⟨.P256Sha256Fixed vk, ep⟩⟩,
    ⟨⟨signing, rfl, hs, by decide, by decide⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩⟩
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

private theorem p384KeyPair (hc : EncodedCache) (hp : P384.CacheNew) : ∃ kp, EcdsaKeyPairOf384 kp 1 := by
  obtain ⟨c, _⟩ := hc
  obtain ⟨pc, _⟩ := hp
  let signing : P384SigningKey := ⟨⟨scalarOne 6#usize⟩, c⟩
  let point : mid.p384.AffineMontPoint := ⟨Array.from (montCoords 6 p384 p384G) (by decide)⟩
  let vk : P384VerifyingKey := ⟨⟨point, pc, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 48 p384G ++ List.replicate 36 0#u8) (by decide), 97#usize⟩
  have hs : P384.scNat (scalarOne 6#usize) = 1 := by decide
  refine ⟨⟨.P384Sha384Fixed signing, ⟨.P384Sha384Fixed vk, ep⟩⟩,
    ⟨⟨signing, rfl, hs, by decide, by decide⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩⟩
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

theorem p256EcdsaPublic (hc : EncodedCache) (hp : CacheNew) : hypotheses_of% p256_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p256KeyPair hc hp
  exact ⟨kp, 1, hkp, trivial⟩

theorem p384EcdsaPublic (hc : EncodedCache) (hp : P384.CacheNew) : hypotheses_of% p384_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p384KeyPair hc hp
  exact ⟨kp, 1, hkp, trivial⟩

abbrev P256VgCheck := ∃ t, low.x86_64.p256_vg.P256.check = ok (some t)

private theorem p256NoCache (h : P256VgCheck) : P256.VerifyCached := by
  obtain ⟨t, ht⟩ := h
  intro hnone
  simp only [ht, ok.injEq, Option.some_ne_none] at hnone

private theorem emptyBound : emptyBytes.length ≤ maxInput := by
  unfold maxInput
  scalar_tac

theorem p256EcdsaVerify (h : Runs) (hv : P256VgCheck)
    (hp : ∃ t, low.x86_64.p256_vg.P256.check_public_key = ok t)
    (hs : Sha256Checks) (hc : EncodedCache) (hn : CacheNew) : hypotheses_of% p256_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p256KeyPair hc hn
  obtain ⟨t, ht⟩ := hv
  exact ⟨h, ⟨⟨some t, ht⟩, hp⟩, p256NoCache ⟨t, ht⟩, sha256Blocks hs,
    kp, 1, hkp, emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, emptyBound, trivial⟩

private abbrev p256PublicBytes :=
  (Array.from (encode 32 p256G) (by decide) : Std.Array U8 65#usize).to_slice

theorem p256EcdsaNew (h : Runs) (hv : P256VgCheck)
    (hp : ∃ t, low.x86_64.p256_vg.P256.check_public_key = ok t)
    (hs : Sha256Checks) (hn : CacheNew) : hypotheses_of% p256_ecdsa_public_key_new := by
  obtain ⟨t, ht⟩ := hv
  exact ⟨h, ⟨⟨some t, ht⟩, hp⟩, hs.2.1, hn, p256NoCache ⟨t, ht⟩, sha256Blocks hs, p256PublicBytes, trivial⟩

theorem p256EcdsaNewAsn1 (h : Runs) (hv : P256VgCheck)
    (hp : ∃ t, low.x86_64.p256_vg.P256.check_public_key = ok t)
    (hs : Sha256Checks) (hn : CacheNew) : hypotheses_of% p256_ecdsa_public_key_new_asn1 :=
  p256EcdsaNew h hv hp hs hn

-- BEGIN x86_64
abbrev P384VgCheck := ∃ t, low.x86_64.p384_vg.Verify.check = ok (some t)

private theorem p384NoCache (h : P384VgCheck) : P384.VerifyCached := by
  obtain ⟨t, ht⟩ := h
  intro hnone
  simp only [ht, ok.injEq, Option.some_ne_none] at hnone

theorem p384EcdsaVerify (h : Runs) (hv : P384VgCheck)
    (hp : ∃ t, low.x86_64.p384_vg.MulBase.check = ok t)
    (hs : RunsSha512) (hc : EncodedCache) (hn : P384.CacheNew) : hypotheses_of% p384_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p384KeyPair hc hn
  obtain ⟨t, ht⟩ := hv
  exact ⟨h, ⟨hp, some t, ht⟩, p384NoCache ⟨t, ht⟩, hs,
    kp, 1, hkp, emptyBytes, (Array.repeat 96#usize 0#u8).to_slice, emptyBound, trivial⟩

private abbrev p384PublicBytes :=
  (Array.from (encode 48 p384G) (by decide) : Std.Array U8 97#usize).to_slice

theorem p384EcdsaNew (h : Runs) (hv : P384VgCheck)
    (hp : ∃ t, low.x86_64.p384_vg.MulBase.check = ok t)
    (hs : RunsSha512) (hn : P384.CacheNew) : hypotheses_of% p384_ecdsa_public_key_new := by
  obtain ⟨t, ht⟩ := hv
  exact ⟨h, ⟨hp, some t, ht⟩, hs.held, hn, p384NoCache ⟨t, ht⟩, hs, p384PublicBytes, trivial⟩

theorem p384EcdsaNewAsn1 (h : Runs) (hv : P384VgCheck)
    (hp : ∃ t, low.x86_64.p384_vg.MulBase.check = ok t)
    (hs : RunsSha512) (hn : P384.CacheNew) : hypotheses_of% p384_ecdsa_public_key_new_asn1 :=
  p384EcdsaNew h hv hp hs hn
-- END x86_64

end rind.x86_64.witness
