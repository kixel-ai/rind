module
public import Rind.HypothesisWitness
public import Rind.Armv7.Ed25519
public import Rind.Armv7.Sha256Entry
public import Rind.Armv7.X25519
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness

theorem x25519Generate (h : Runs) (hc : ∃ o, NeonCheck o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, ho, r, out, hr, trivial⟩

theorem ed25519Generate (h : Runs) (hs : RunsSha512) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% ed25519_generate := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hs, r, out, hr, trivial⟩

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice

theorem x25519FromScalar (h : Runs) (hc : ∃ o, NeonCheck o) :
    hypotheses_of% x25519_from_scalar := by
  obtain ⟨o, ho⟩ := hc
  exact ⟨o, h, ho, bytes 32#usize, trivial⟩

theorem x25519Agree (h : Runs) (hc : ∃ o, NeonCheck o) : hypotheses_of% x25519_agree := by
  obtain ⟨o, ho⟩ := hc
  let k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey :=
    ⟨Array.repeat 4#usize 0#u64, ()⟩
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.repeat 133#usize 0#u8, 32#usize⟩
  exact ⟨o, h, ho, ⟨.X25519 k, pk⟩, k, rfl, bytes 32#usize, trivial⟩

theorem ed25519Load (h : Runs) (hs : RunsSha512) :
    hypotheses_of% ed25519_from_seed_and_public_key :=
  ⟨h, hs, bytes 32#usize, bytes 32#usize, trivial⟩

theorem ed25519Parse (h : Runs) (hs : RunsSha512) : hypotheses_of% ed25519_public_key_new :=
  ⟨h, hs, bytes 32#usize, trivial⟩

theorem sha256Compress (hc : ∃ o, low.arm.cpu.HaveCryptoExt.check = ok o)
    (hn : ∃ o, NeonCheck o) : hypotheses_of% sha256_compress_blocks_spec :=
  ⟨hc, hn, Array.repeat 8#usize 0#u32, bytes 64#usize, by decide, by decide, trivial⟩

theorem x25519Public : hypotheses_of% x25519_public_key := by
  let s := Array.repeat 4#usize 0#u64
  let d := wordsNat s.val
  let enc := curve25519.X25519 (curve25519.encodeLittleEndian 32 d)
    (curve25519.encodeLittleEndian 32 9)
  let b := enc.toList.map (fun x => (⟨x.toBitVec⟩ : U8))
  have hb : b.length = 32 := by simp [b]
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.from (b ++ List.replicate 101 0#u8) (by simp [hb]), 32#usize⟩
  let k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey := ⟨s, ()⟩
  refine ⟨none, ⟨.X25519 k, pk⟩, d, ⟨k, rfl, rfl, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hv : out.val = b := by
    simpa [pk, Array.from_val, List.slice, List.take_append_of_le_length, hb] using hout
  refine ⟨by simpa [Slice.length, hv] using hb, ?_⟩
  rw [hv]
  simp [b, cpuX25519Base, ← dalekX25519_eq_rfcx25519, dalekX25519, enc, leNat, curve25519.decodeLittleEndian,
    List.map_map, Function.comp_def]
  rfl

private theorem digestLen (m : List U8) : (sha512 m).length = 64 := by
  unfold sha512 sha512Words
  rw [List.length_flatMap]
  have h (w : U64) : (beBytes w).length = 8 := by simp [beBytes]
  rw [show ((compress sha512Iv (sha512Pad m)).map fun w => (beBytes w).length) =
    (compress sha512Iv (sha512Pad m)).map (fun _ => 8) from List.map_congr_left fun w _ => h w]
  simp [compress_length sha512Iv (by decide) (sha512Pad m)]

private theorem ed25519KeyOf (seed : Array U8 32#usize) :
    ∃ kp, KeyPairOf kp seed.val := by
  let a := ed25519Scalar seed.val % n25519
  have halt : a < 2 ^ 255 := by
    have ha := Nat.mod_lt (ed25519Scalar seed.val) (show 0 < n25519 by decide)
    exact lt_trans ha (by decide)
  let s : curve25519_dalek.scalar.Scalar := ⟨Array.from (leBytesOf 32 a) (length_leBytesOf 32 a)⟩
  have hs : s.bytes.asNat 8 = a := by
    rw [asNat_eq_leNat]
    change leNat (leBytesOf 32 a) = a
    have hfits : a < 256 ^ 32 := lt_trans halt (by decide)
    rw [leNat_leBytesOf, Nat.mod_eq_of_lt hfits]
  obtain ⟨p, hp, hpoint⟩ := WP.spec_exists (dalek_mul_base_spec s (hs.symm ▸ halt))
  let keyPrefix : Array U8 32#usize :=
    Array.from ((sha512 seed.val).drop 32) (by rw [List.length_drop, digestLen]; rfl)
  have hpkLen : (ed25519PublicKey seed.val).length = (32#usize).val := length_leBytesOf ..
  let pk : mid.ed25519.VerifyingKey := ⟨Array.from (ed25519PublicKey seed.val) hpkLen, p⟩
  have hpk : pk.bytes.val = ed25519PublicKey seed.val := Array.from_val (h := hpkLen)
  refine ⟨⟨⟨seed, s, keyPrefix, pk⟩, pk⟩,
    ⟨rfl, hs, by simp [keyPrefix, Array.from_val], hpk, hp, ?_⟩, rfl⟩
  change ofDalek p.toPoint = edPow edB (ed25519Scalar seed.val)
  rw [hpoint, hs]
  change ofDalek ((ed25519Scalar seed.val % n25519) • curve25519.basepoint) = _
  rw [← L_eq, ofDalek_nsmul_basepoint]

theorem ed25519Sign (h : Runs) (sha : RunsSha512) : hypotheses_of% ed25519_sign := by
  let seed := Array.repeat 32#usize 0#u8
  obtain ⟨kp, hkp⟩ := ed25519KeyOf seed
  exact ⟨h, sha, kp, seed.val, hkp, (Array.repeat 0#usize 0#u8).to_slice, by decide, trivial⟩

theorem ed25519Public : hypotheses_of% ed25519_key_pair_public_key := by
  let seed := Array.repeat 32#usize 0#u8
  obtain ⟨kp, hkp⟩ := ed25519KeyOf seed
  exact ⟨kp, seed.val, hkp, trivial⟩

theorem ed25519Verify (h : Runs) (sha : RunsSha512) : hypotheses_of% ed25519_key_pair_verify := by
  let seed := Array.repeat 32#usize 0#u8
  obtain ⟨kp, hkp⟩ := ed25519KeyOf seed
  exact ⟨h, sha, kp, seed.val, hkp, bytes 0#usize, bytes 64#usize, by decide, trivial⟩

end rind.armv7.witness
