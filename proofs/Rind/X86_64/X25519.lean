module
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.S2nCurve25519
public import Rind.X86_64.X25519Bytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519

/-! X25519's Rust implementation over the CPU-specific ladder contracts.
`admin/prove` copies this proof to aarch64 and armv7. -/

namespace rind.x86_64

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

/-! ## `mid::x25519` -/

@[step]
theorem public_key_spec (h : Runs) (hi : CurveIfma o) (k : mid.x25519.PrivateKey) :
    mid.x25519.PrivateKey.public_key k ⦃ pk => wordsNat pk.val = cpuX25519Base o (wordsNat k.val) ⦄ := by
  unfold mid.x25519.PrivateKey.public_key low.ct.into_public
  step*

@[step]
theorem as_bytes_spec (h : Runs) (pk : mid.x25519.PublicKey) :
    mid.x25519.PublicKey.as_bytes pk ⦃ b => leNat b.val = wordsNat pk.val ⦄ := by
  unfold mid.x25519.PublicKey.as_bytes
  step*

@[step]
theorem try_from_slice_spec (h : Runs) (b : Slice U8) :
    mid.x25519.PublicKey.try_from_slice b ⦃ r =>
      if b.length = 32 then ∃ pk, r = .Ok pk ∧ wordsNat pk.val = leNat b.val
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold mid.x25519.PublicKey.try_from_slice
  step
  step as ⟨o, ho⟩
  simp only [core.option.Option.map,
    P.Insts.CoreOpsFunctionFnOnceTupleArrayU644PublicKey.call_once, mid.x25519.PublicKey.constructor,
    error.Error.Insts.CoreConvertFromKeyFormatError.from, core.option.Option.ok_or]
  split_ifs at ho with hb
  · obtain ⟨w, rfl, hw⟩ := ho
    simp [hb, hw]
  · subst ho
    simp [hb]

@[step]
theorem from_bytes_spec (h : Runs) (b : Slice U8) :
    mid.x25519.PrivateKey.from_bytes b ⦃ r =>
      if b.length = 32 then ∃ k, r = .Ok k ∧ wordsNat k.val = leNat b.val
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold mid.x25519.PrivateKey.from_bytes
  step
  step as ⟨o, ho⟩
  simp only [core.option.Option.map,
    mid.x25519.PrivateKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU644PrivateKey.call_once,
    low.ct.into_secret,
    error.Error.Insts.CoreConvertFromKeyFormatError.from, core.option.Option.ok_or]
  split_ifs at ho with hb
  · obtain ⟨w, rfl, hw⟩ := ho
    simp [hb, hw]
  · subst ho
    simp [hb]

theorem wordsNat_ZERO : wordsNat mid.x25519.ZERO.val = 0 := by
  unfold mid.x25519.ZERO
  simp [wordsNat, Array.repeat, Nat.ofDigits]

@[step]
theorem diffie_hellman_spec (h : Runs) (hi : CurveIfmaLadder o) (k : mid.x25519.PrivateKey) (peer : mid.x25519.PublicKey) :
    mid.x25519.PrivateKey.diffie_hellman k peer ⦃ r =>
      if cpuX25519 o (wordsNat k.val) (wordsNat peer.val) = 0 then r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok s ∧ leNat s.val = cpuX25519 o (wordsNat k.val) (wordsNat peer.val) ⦄ := by
  unfold mid.x25519.PrivateKey.diffie_hellman low.ct.into_public
  step*
  · have hz : wordsNat s1.val = 0 := by rw [s1_post, Array.val_to_slice, wordsNat_ZERO]
    rw [s_post, Array.val_to_slice, res1_post, hz] at b1_post
    simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    simp_all
  · have hz : wordsNat s1.val = 0 := by rw [s1_post, Array.val_to_slice, wordsNat_ZERO]
    rw [s_post, Array.val_to_slice, res1_post, hz] at b1_post
    simp_all

-- BEGIN xwing: X-Wing's key wrappers, which armv7's translation does not reach.
@[step]
theorem private_from_array_spec (h : Runs) (b : Std.Array U8 32#usize) :
    mid.x25519.PrivateKey.from_array b ⦃ k => wordsNat k.val = leNat b.val ⦄ := by
  unfold mid.x25519.PrivateKey.from_array low.ct.into_secret
  step*

@[step]
theorem public_from_array_spec (h : Runs) (b : Std.Array U8 32#usize) :
    mid.x25519.PublicKey.from_array b ⦃ pk => wordsNat pk.val = leNat b.val ⦄ := by
  unfold mid.x25519.PublicKey.from_array
  step*

/-- `diffie_hellman_unchecked` is RFC 7748's X25519 of the key's scalar and
the peer's u-coordinate, as 32 little-endian bytes, the all-zero output of a
small-order point included. -/
@[step]
theorem diffie_hellman_unchecked_spec (h : Runs) (hi : CurveIfmaLadder o) (k : mid.x25519.PrivateKey)
    (peer : mid.x25519.PublicKey) :
    mid.x25519.PrivateKey.diffie_hellman_unchecked k peer ⦃ s =>
      leNat s.val = cpuX25519 o (wordsNat k.val) (wordsNat peer.val) ⦄ := by
  unfold mid.x25519.PrivateKey.diffie_hellman_unchecked
  step*
-- END xwing

end rind.x86_64
