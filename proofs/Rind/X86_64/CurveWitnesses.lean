module
public import Rind.HypothesisWitness
public import Rind.X86_64.RistrettoMul
public import Rind.X86_64.RistrettoHash
public import Rind.X86_64.NistKeys
public import Rind.X86_64.NistScalars
public import Rind.X86_64.NistSuites
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.xmd curve25519
namespace rind.x86_64.witness
open rind.x86_64.nist rind.x86_64.curves rind.x86_64.curve25519

private abbrev scalar := Array.repeat 4#usize 0#u64
private noncomputable abbrev point : curve25519.edwards.Point := 0
private abbrev one : ZMod curve25519.p := 1
private noncomputable abbrev packed := Fe25519.pack (Fe25519.repr (point.x * one)) (Fe25519.repr (point.y * one))
  (Fe25519.repr one) (Fe25519.repr (point.x * point.y * one))

private theorem oneNonzero : one ≠ 0 := one_ne_zero
private theorem evenPoint : Even point := ⟨0, by simp⟩
private theorem reprPoint : ExProjective (ofDalek point) packed.val :=
  exProjective_pack point one oneNonzero

private noncomputable abbrev group : EdG := ⟨ofDalek point, edOnCurve_ofDalek point⟩

theorem ristrettoEqual : hypotheses_of% rind.spec.ristretto255.equal_iff :=
  ⟨point, point, packed.val, packed.val, reprPoint.1, reprPoint.1, trivial⟩

theorem ristrettoRadix : hypotheses_of% Radix16.recode :=
  ⟨scalar, by decide +kernel, trivial⟩

theorem ristrettoDecode (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% ristretto255_from_bytes :=
  ⟨h, held, Array.repeat 32#usize 0#u8, trivial⟩

theorem ristrettoEncode (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% ristretto255_to_bytes :=
  ⟨h, held, point, evenPoint, one, oneNonzero, trivial⟩

theorem ristrettoFromUniform (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% ristretto255_from_uniform_bytes :=
  ⟨h, held, Array.repeat 64#usize 0#u8, trivial⟩

theorem ristrettoMulBase (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% ristretto255_mul_base :=
  ⟨h, held, scalar, trivial⟩

theorem ristrettoMulS2n (h : Runs) : hypotheses_of% RistrettoMul.mul_s2n :=
  ⟨h, packed, scalar, group, reprPoint, by decide +kernel, trivial⟩

-- BEGIN x86_64
theorem ristrettoMul (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (hno : low.x86_64.cpu.HaveAvx2.check_edwards25519 = ok none) :
    hypotheses_of% RistrettoMul.mul :=
  ⟨h, held, packed, scalar, group, reprPoint, by decide +kernel, none, hno, by simp, trivial⟩
-- END x86_64

/- BEGIN aarch64
theorem ristrettoMul (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% RistrettoMul.mul :=
  ⟨h, held, packed, scalar, group, reprPoint, by decide +kernel, trivial⟩
END aarch64 -/

private abbrev emptyBytes := (Array.repeat 0#usize 0#u8).to_slice
private abbrev emptyParts := (Array.repeat 0#usize emptyBytes).to_slice

private abbrev oneByte := (Array.repeat 1#usize 0#u8).to_slice

private theorem xmdEmpty {C : Type} (inst : mid.hash_to_curve.Xmd C) (B L : Usize)
    (limit : Nat) (hl : B.val + 5 ≤ limit) :
    rind.xmd.HashBounds (xmdTraitOps inst B L) limit [] (bv oneByte.val) := by
  constructor
  · intro tooLong
    change 255 < 1 at tooLong
    omega
  · change B.val + 0 + 4 + 1 ≤ limit
    omega

private theorem xmd256Small : (64#usize).val + 5 ≤ xmdSha256Limit := by
  rcases Usize.bounds_eq with h | h <;> simp [xmdSha256Limit, maxInput, h, U32.max_eq, U64.max_eq]

private theorem xmd512Small : (128#usize).val + 5 ≤ xmdSha512Limit := by
  rcases Usize.bounds_eq with h | h <;> simp [xmdSha512Limit, h, U32.max_eq, U64.max_eq]

theorem ristrettoHashScalar (h : RunsSha512) : hypotheses_of% ristretto255_hash_to_scalar :=
  ⟨h, emptyParts, oneByte, fun _ => xmdEmpty _ _ _ _ xmd512Small, trivial⟩

theorem ristrettoHashGroup (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hs : RunsSha512) :
    hypotheses_of% ristretto255_hash_to_group :=
  ⟨h, held, hs, emptyBytes, oneByte, fun _ => xmdEmpty _ _ _ _ xmd512Small, trivial⟩

-- BEGIN x86_64
/-- The returning entry and dispatch checks for one SHA-256 path. -/
def Sha256Checks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
    ∃ t, low.x86_64.sha256_mux.path = ok (.Shaext t)

/-- The selected SHA-256 path supports the block proof. -/
theorem sha256Blocks (h : Sha256Checks) : Sha256Blocks := by
  obtain ⟨entry, held, t, ht⟩ := h
  exact ⟨entry, held, .Shaext t, ht, trivial⟩
-- END x86_64

/- BEGIN aarch64
/-- The returning entry and dispatch checks for one SHA-256 path. -/
def Sha256Checks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
    ∃ t, low.x86_64.cpu.HaveCryptoExt.check = ok (some t)

/-- The selected SHA-256 path supports the block proof. -/
theorem sha256Blocks (h : Sha256Checks) : Sha256Blocks := ⟨h.1, h.2.1, h.2.2⟩
END aarch64 -/

theorem p256HashCurve (h : Runs) (sha : Sha256Checks) : hypotheses_of% P256.Swu.hash_to_curve :=
  ⟨h, sha256Blocks sha, emptyBytes, oneByte, fun _ => xmdEmpty _ _ _ _ xmd256Small, trivial⟩

theorem p256HashKey (h : Runs) (sha : Sha256Checks) : hypotheses_of% P256.Swu.hash_to_key :=
  p256HashCurve h sha

theorem p256HashScalar (h : Runs) (sha : Sha256Checks) : hypotheses_of% P256.hash_to_scalar :=
  ⟨h, sha256Blocks sha, emptyParts, oneByte, fun _ => xmdEmpty _ _ _ _ xmd256Small, trivial⟩

theorem p384HashCurve (h : Runs) (sha : RunsSha512) : hypotheses_of% P384.Swu.hash_to_curve :=
  ⟨h, sha, emptyBytes, oneByte, fun _ => xmdEmpty _ _ _ _ xmd512Small, trivial⟩

theorem p384HashKey (h : Runs) (sha : RunsSha512) : hypotheses_of% P384.Swu.hash_to_key :=
  p384HashCurve h sha

theorem p384HashScalar (h : Runs) (sha : RunsSha512) : hypotheses_of% P384.hash_to_scalar :=
  ⟨h, sha, emptyParts, oneByte, fun _ => xmdEmpty _ _ _ _ xmd512Small, trivial⟩

theorem p521HashCurve (h : Runs) (sha : RunsSha512) : hypotheses_of% P521.Swu.hash_to_curve :=
  ⟨h, sha, emptyBytes, oneByte, fun _ => xmdEmpty _ _ _ _ xmd512Small, trivial⟩

theorem p521HashKey (h : Runs) (sha : RunsSha512) : hypotheses_of% P521.Swu.hash_to_key :=
  p521HashCurve h sha

theorem p521HashScalar (h : Runs) (sha : RunsSha512) : hypotheses_of% P521.hash_to_scalar :=
  ⟨h, sha, emptyParts, oneByte, fun _ => xmdEmpty _ _ _ _ xmd512Small, trivial⟩

end rind.x86_64.witness
