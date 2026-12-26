module
public import Rind.WitnessAttributes
public import Rind.Armv7.Ed25519Keys
@[expose] public section
open rind.armv7.curve25519

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness

theorem ed25519Generate (h : Runs) (hs : RunsSha512) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% ed25519_generate := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hs, r, out, hr, trivial⟩

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice

theorem ed25519Load (h : Runs) (hs : RunsSha512) :
    hypotheses_of% ed25519_from_seed_and_public_key :=
  ⟨h, hs, bytes 32#usize, bytes 32#usize, trivial⟩

theorem ed25519Parse (h : Runs) (hs : RunsSha512) : hypotheses_of% ed25519_public_key_new :=
  ⟨h, hs, bytes 32#usize, trivial⟩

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
