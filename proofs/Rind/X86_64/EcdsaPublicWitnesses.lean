module
public import Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.Rfc6979
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P521Agreement
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.nist

private def scalarOne (n : Usize) : Std.Array U64 n :=
  (Array.repeat n 0#u64).set 0#usize 1#u64

private def encode (n : Nat) (p : nist.Point) : List U8 :=
  let (x, y) := p.getD (0, 0)
  4#u8 :: (leBytesOf n x).reverse ++ (leBytesOf n y).reverse

private def coords (n : Nat) (repr : Nat → Nat) (g : nist.Point) : List U64 :=
  let (x, y) := g.getD (0, 0)
  let words a := (List.range n).map fun i => (⟨BitVec.ofNat 64 (repr a >>> (64 * i))⟩ : U64)
  words x ++ words y

private def montCoords (n p : Nat) := coords n (fun a => (a <<< (64 * n)) % p)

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

private theorem p521KeyPair : ∃ kp, EcdsaKeyPairOf521 kp 1 := by
  obtain ⟨c, -, hc⟩ := encoded_point_cache_new
  obtain ⟨pc, -, hp⟩ := P521.multiples_cache_new
  let signing : P521SigningKey := ⟨⟨scalarOne 9#usize⟩, c⟩
  let point : mid.p521.AffinePoint := ⟨Array.from (coords 9 id p521G) (by decide)⟩
  let vk : P521VerifyingKey := ⟨⟨point, pc⟩⟩
  let ep : high.ecdsa.EncodedPoint := ⟨Array.from (encode 66 p521G) (by decide), 133#usize⟩
  have hs : P521.scNat (scalarOne 9#usize) = 1 := by decide
  refine ⟨⟨.P521Sha512Fixed signing, ⟨.P521Sha512Fixed vk, ep⟩⟩,
    ⟨⟨signing, rfl, hs, by decide, by decide, hc _⟩, ⟨vk, ?_, rfl⟩, rfl, ?_⟩⟩
  · unfold P521.VKey
    rw [show p521Pow p521G 1 = p521G from rfl]
    refine ⟨?_, by decide, ?_, fun _ _ => hp _⟩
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

theorem p521AffineOfJacobian (h : Runs) : hypotheses_of% P521.Swu.as_affine_spec := by
  obtain ⟨pt, hp⟩ := WP.spec_exists P521.infinity_spec
  exact ⟨h, pt, none, hp, trivial⟩

theorem p521EcdsaPublic : hypotheses_of% p521_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hkp⟩ := p521KeyPair
  exact ⟨kp, 1, hkp, trivial⟩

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

theorem p521EcdsaVerify (h : Runs) (hs : RunsSha512) :
    hypotheses_of% p521_ecdsa_key_pair_verify := by
  obtain ⟨kp, hkp⟩ := p521KeyPair
  exact ⟨h, hs, kp, 1, hkp, emptyBytes, (Array.repeat 132#usize 0#u8).to_slice, emptyBound, trivial⟩

theorem p256EcdsaGenerate (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% p256_ecdsa_generate :=
  ⟨h, hv, held, hf, trivial⟩

theorem p256EcdsaFromScalar (h : Runs) (hv : RunsP256) (held : rind.x86_64.Held) :
    hypotheses_of% p256_ecdsa_from_scalar_and_public_key :=
  ⟨h, hv, held, emptyBytes, emptyBytes, trivial⟩

theorem p256EcdsaSign (h : Runs) (hv : RunsP256) (hs : Sha256Checks) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p256_ecdsa_sign := by
  obtain ⟨kp, hkp⟩ := p256KeyPair
  have hd := drbg_spec (sha256_hashSpec (sha256Blocks hs))
    (fun k hk => hmac_key_fallback_spec (sha256_hashSpec (sha256Blocks hs)) k hk rfl) (by decide)
    ⟨⟨.SHA256, Array.repeat 64#usize 0#u8⟩, by
      simp [high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State.ALGORITHM,
        high.digest.SHA256, high.digest.Digest.zeroed]⟩ 32#usize (by decide)
  exact ⟨h, hv, hd, hf, (sha256Blocks hs), kp, 1, hkp, emptyBytes, emptyBound, trivial⟩

theorem p384EcdsaGenerate (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% p384_ecdsa_generate :=
  ⟨h, hv, held, hf, trivial⟩

theorem p384EcdsaFromScalar (h : Runs) (hv : RunsP384) (held : rind.x86_64.Held) :
    hypotheses_of% p384_ecdsa_from_scalar_and_public_key :=
  ⟨h, hv, held, emptyBytes, emptyBytes, trivial⟩

theorem p384EcdsaSign (h : Runs) (hv : RunsP384) (hs : RunsSha512) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p384_ecdsa_sign := by
  obtain ⟨kp, hkp⟩ := p384KeyPair
  have hd := drbg_spec (sha384_hashSpec hs)
    (key_sha384_spec hs) (by decide)
    ⟨⟨.SHA384, Array.repeat 64#usize 0#u8⟩, by
      simp [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM,
        high.digest.SHA384, high.digest.Digest.zeroed]⟩ 48#usize (by decide)
  exact ⟨h, hv, hd, hf, hs, kp, 1, hkp, emptyBytes, emptyBound, trivial⟩

theorem p521EcdsaGenerate (h : Runs) (held : rind.x86_64.Held)
    (hf : getrandom.Returns 66#usize) : hypotheses_of% p521_ecdsa_generate :=
  ⟨h, held, hf, trivial⟩

theorem p521EcdsaFromScalar (h : Runs) (held : rind.x86_64.Held) :
    hypotheses_of% p521_ecdsa_from_scalar_and_public_key :=
  ⟨h, held, emptyBytes, emptyBytes, trivial⟩

theorem p521EcdsaSign (h : Runs) (hs : RunsSha512) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p521_ecdsa_sign := by
  obtain ⟨kp, hkp⟩ := p521KeyPair
  have hd := drbg_spec (sha512_hashSpec hs)
    (key_sha512_spec hs) (by decide)
    ⟨⟨.SHA512, Array.repeat 64#usize 0#u8⟩, by
      simp [high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM,
        high.digest.SHA512, high.digest.Digest.zeroed]⟩ 66#usize (by decide)
  exact ⟨h, hd, hf, hs, kp, 1, hkp, emptyBytes, emptyBound, trivial⟩

end rind.x86_64.witness
