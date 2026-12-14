module
public import Rind.HypothesisWitness
public import Rind.X86_64.FrostP256
public import Rind.X86_64.FrostEd25519
public import Rind.X86_64.CurveWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.frost
namespace rind.x86_64.witness
open rind.x86_64.curves rind.x86_64.nist rind.x86_64.curve25519

/-! ## Fixtures any FROST suite meets -/

namespace frost

open Frost

/-- `l` followed by zeros, as `Bytes::zeroed` and a copy leave a buffer. -/
def padded (N len : Usize) (l : List U8) (hl : l.length = len.val) (hN : len.val ≤ N.val) :
    high.frost.Bytes N :=
  ⟨Array.from (l ++ List.replicate (N.val - l.length) 0#u8) (by simp; omega), len⟩

theorem padded_spec (N len : Usize) (l : List U8) (hl : l.length = len.val) (hN : len.val ≤ N.val) :
    Padded (padded N len l hl hN) l :=
  ⟨hl.symm, by simp [padded]⟩

theorem serializeScalar_length (S : Suite) (n : Nat) : (S.serializeScalar n).length = 32 := by
  unfold Suite.serializeScalar
  split <;> simp

/-- The scalar `n`'s 32 bytes. -/
def scalarBytes (S : Suite) (n : Nat) : Std.Array U8 32#usize :=
  Array.from (S.serializeScalar n) (serializeScalar_length S n)

theorem scalarBytes_val (S : Suite) (n : Nat) : (scalarBytes S n).val = S.serializeScalar n :=
  Array.from_val _ _

/-- No bytes. -/
abbrev emptyBytes : Slice U8 := Slice.from [] (by scalar_tac)

variable {G Sc E H : Type} {inst : high.frost.Group G Sc E H} {S : Suite} {sid : high.frost.SuiteId}

/-- The public key `P`, whose encoding has `len` bytes. -/
def pkOf (S : Suite) (sid : high.frost.SuiteId) (len : Usize) (P : S.E) (hl : (S.serialize P).length = len.val)
    (hN : len.val ≤ 33) : high.frost.PublicKey :=
  ⟨sid, padded 33#usize len (S.serialize P) hl hN⟩

theorem pkOfRep (S : Suite) (sid : high.frost.SuiteId) (len : Usize) (P : S.E)
    (hl : (S.serialize P).length = len.val) (hN : len.val ≤ 33) (hP : P ≠ 0) :
    PkRep S sid P (pkOf S sid len P hl hN) :=
  ⟨rfl, padded_spec 33#usize len (S.serialize P) hl hN, hP⟩

/-- The public key `P`. -/
abbrev pk (L : Lawful inst S sid) (P : S.E) : high.frost.PublicKey :=
  pkOf S sid L.elementLen P (L.serialize_len P) L.elementLen_le

theorem pkRep (L : Lawful inst S sid) (P : S.E) (hP : P ≠ 0) : PkRep S sid P (pk L P) :=
  pkOfRep S sid L.elementLen P (L.serialize_len P) L.elementLen_le hP

theorem one_lt (L : Lawful inst S sid) : 1 < S.order := by
  have := L.order_gt
  omega

/-- The identifier 1. -/
def identifier (S : Suite) (sid : high.frost.SuiteId) : high.frost.Identifier :=
  ⟨sid, scalarBytes S 1⟩

theorem idRep (L : VssLawful inst S sid) : IdRep S sid 1 (identifier S sid) :=
  ⟨rfl, scalarBytes_val S 1, Nat.one_pos, by have := L.order_gt; omega⟩

/-- The VSS commitment `[G, G]` of the polynomial `1 + x`. -/
def vss (L : VssLawful inst S sid) : high.frost.VssCommitment :=
  ⟨sid, pkOf S sid L.elementLen S.generator (L.serialize_len _) L.elementLen_le, 2#u16, alloc.vec.Vec.from ([S.generator, S.generator].map S.serialize).flatten (by
    have := L.elementLen_le
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.length_append,
      L.serialize_len, List.length_nil]
    scalar_tac)⟩

theorem vssRep (L : VssLawful inst S sid) : VssRep S sid [S.generator, S.generator] (vss L) :=
  ⟨rfl, alloc.vec.Vec.from_val _ _, by simp [L.generator_ne], by simp, by simp, by simp [vss],
    pkOfRep S sid _ _ (L.serialize_len _) L.elementLen_le L.generator_ne⟩

/-- Participant 1's share 1 of the group key `G`, of threshold 2. -/
def share (L : Lawful inst S sid) : high.frost.SigningShare :=
  ⟨sid, identifier S sid, scalarBytes S 1, pk L S.generator, 2#u16⟩

theorem shareRep (L : Lawful inst S sid) : ShareRep S sid 1 1 S.generator 2 (share L) :=
  ⟨rfl, idRep L.toVssLawful, scalarBytes_val S 1, one_lt L, pkRep L _ L.generator_ne, by simp [share]⟩

/-- Participant `c.1`'s commitments `(c.2.1, c.2.2)`, of `len` bytes. -/
def com (L : Lawful inst S sid) (len : Usize) (hl : 32 + 2 * L.elementLen.val = len.val)
    (hN : len.val ≤ 98) (c : Nat × S.E × S.E) : high.frost.Commitments :=
  ⟨sid, padded 98#usize len (S.serializeScalar c.1 ++ S.serialize c.2.1 ++ S.serialize c.2.2)
    (by simp only [List.length_append, serializeScalar_length, L.serialize_len]; omega) hN⟩

theorem comRep (L : Lawful inst S sid) (len : Usize) (hl : 32 + 2 * L.elementLen.val = len.val)
    (hN : len.val ≤ 98) (c : Nat × S.E × S.E) (h0 : 0 < c.1) (h1 : c.1 < S.order) (hD : c.2.1 ≠ 0)
    (hE : c.2.2 ≠ 0) : ComRep S sid c (com L len hl hN c) :=
  ⟨rfl, padded_spec _ _ _ (by simp only [List.length_append, serializeScalar_length, L.serialize_len]; omega) hN,
    h0, h1, hD, hE⟩

/-- Participant 1's nonces 1 and 1 for its share 1 of the group key `G`. -/
def nonces (L : Lawful inst S sid) (len : Usize) (hl : 32 + 2 * L.elementLen.val = len.val)
    (hN : len.val ≤ 98) : high.frost.SigningNonces :=
  ⟨sid, scalarBytes S 1, pk L S.generator, scalarBytes S 1, scalarBytes S 1,
    com L len hl hN (1, 1 • S.generator, 1 • S.generator)⟩

theorem noncesRep (L : Lawful inst S sid) (len : Usize) (hl : 32 + 2 * L.elementLen.val = len.val)
    (hN : len.val ≤ 98) : NoncesRep S sid 1 1 S.generator 1 1 (nonces L len hl hN) :=
  ⟨rfl, scalarBytes_val S 1, pkRep L _ L.generator_ne, scalarBytes_val S 1, scalarBytes_val S 1, one_lt L,
    one_lt L, comRep L len hl hN _ Nat.one_pos (one_lt L) (by simpa using L.generator_ne)
      (by simpa using L.generator_ne)⟩

/-- The signing package of the group key `P`, the one commitment `c`, and
the message. -/
def pack (L : Lawful inst S sid) (len : Usize) (hl : 32 + 2 * L.elementLen.val = len.val)
    (hN : len.val ≤ 98) (P : S.E) (c : Nat × S.E × S.E) (msg : List U8) : high.frost.SigningPackage :=
  ⟨sid, pk L P, alloc.vec.Vec.from [com L len hl hN c] (by simp; scalar_tac),
    alloc.vec.Vec.from ((S.bindingFactors P [c] msg).map (fun b => scalarBytes S b.2)) (by simp [Suite.bindingFactors]; scalar_tac),
    padded 33#usize L.elementLen (S.serialize (S.groupCommitment P [c] msg)) (L.serialize_len _) L.elementLen_le,
    scalarBytes S (S.challenge (S.groupCommitment P [c] msg) P msg)⟩

theorem packRep (L : Lawful inst S sid) (len : Usize) (hl : 32 + 2 * L.elementLen.val = len.val)
    (hN : len.val ≤ 98) (P : S.E) (hP : P ≠ 0) (c : Nat × S.E × S.E) (h0 : 0 < c.1) (h1 : c.1 < S.order)
    (hD : c.2.1 ≠ 0) (hE : c.2.2 ≠ 0) (msg : List U8)
    (hρ : ∀ b ∈ S.bindingFactors P [c] msg, b.2 < S.order) (hgc : S.groupCommitment P [c] msg ≠ 0)
    (hch : S.challenge (S.groupCommitment P [c] msg) P msg < S.order) :
    PackRep S sid P [c] msg (pack L len hl hN P c msg) := by
  refine ⟨rfl, pkRep L P hP, ?_, ?_, hgc,
    padded_spec 33#usize L.elementLen (S.serialize (S.groupCommitment P [c] msg)) (L.serialize_len _)
      L.elementLen_le, scalarBytes_val .., hch⟩
  · show List.Forall₂ _ _ (alloc.vec.Vec.from _ _).val
    rw [alloc.vec.Vec.from_val]
    exact .cons (comRep L len hl hN c h0 h1 hD hE) .nil
  · show List.Forall₂ _ _ (alloc.vec.Vec.from _ _).val
    rw [alloc.vec.Vec.from_val]
    generalize S.bindingFactors P [c] msg = bs at hρ
    induction bs with
    | nil => exact .nil
    | cons b bs ih =>
      exact .cons ⟨scalarBytes_val .., hρ b (by simp)⟩ (ih fun x hx => hρ x (by simp [hx]))

/-- Participant 1's signature share with the scalar 0. -/
def sigShare (S : Suite) (sid : high.frost.SuiteId) : high.frost.SignatureShare :=
  ⟨sid, Array.make 2#usize [scalarBytes S 1, scalarBytes S 0]⟩

theorem sigShareRep (L : Lawful inst S sid) : SigShareRep S sid 1 0 (sigShare S sid) :=
  ⟨rfl, by simp [sigShare, scalarBytes_val], Nat.one_pos, one_lt L, by have := one_lt L; omega⟩

end frost

/-! ## FROST(P-256, SHA-256) -/

namespace frostP256

open P256 FrostP256 frost

private abbrev random := Array.repeat 2#usize (Array.repeat 32#usize 0#u8)

/-- The scalar 1. -/
private abbrev one : mid.p256.Scalar := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

private theorem oneRep : OprfP256.SRep 1 one := ⟨by decide +kernel, by simp [n256]⟩

private noncomputable abbrev L (h : Runs) (sha : Sha256Checks) := lawful h (sha256Blocks sha)

theorem dealWith (h : Runs) (sha : Sha256Checks) : hypotheses_of% FrostP256.deal_with :=
  ⟨h, sha256Blocks sha, Slice.from [one, one] (by scalar_tac), [1, 1],
    by rw [Slice.from_val]; exact .cons oneRep (.cons oneRep .nil), by simp, by simp, by simp, 2#u16, trivial⟩

theorem commitWith (h : Runs) (sha : Sha256Checks) : hypotheses_of% FrostP256.commit_with :=
  ⟨h, sha256Blocks sha, 1, 1, suite.generator, 2, share (L h sha), shareRep (L h sha), random, trivial⟩

theorem packageNew (h : Runs) (sha : Sha256Checks) : hypotheses_of% FrostP256.package_new :=
  ⟨h, sha256Blocks sha, suite.generator, pk (L h sha) suite.generator,
    pkRep (L h sha) _ OprfP256.generator_ne, [], Slice.from [] (by scalar_tac), by rw [Slice.from_val]; exact .nil,
    emptyBytes, by simp, trivial⟩

theorem verify (h : Runs) (sha : Sha256Checks) : hypotheses_of% FrostP256.verify :=
  ⟨h, sha256Blocks sha, suite.generator, pk (L h sha) suite.generator,
    pkRep (L h sha) _ OprfP256.generator_ne, emptyBytes, emptyBytes, by simp, trivial⟩

theorem publicKeyNew (h : Runs) : hypotheses_of% FrostP256.public_key_new :=
  ⟨h, emptyBytes, trivial⟩

theorem vssNew (h : Runs) : hypotheses_of% FrostP256.vss_new :=
  ⟨h, emptyBytes, trivial⟩

theorem fromScalar (h : Runs) : hypotheses_of% FrostP256.from_scalar :=
  ⟨h, [suite.generator, suite.generator], vss (vssLawful h), vssRep (vssLawful h), 1,
    identifier suite .P256Sha256, idRep (vssLawful h), emptyBytes, trivial⟩

/-! ### A signing package whose group commitment is not the identity -/

/-- The generator's compressed encoding. -/
private def gBytes : List U8 :=
  OprfP256.compress (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
    0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)

private theorem serialize_generator : suite.serialize suite.generator = gBytes := by
  show OprfP256.compress ((nist.fromM (OprfP256.toM p256G)).getD (0, 0)) = gBytes
  rw [OprfP256.fromM_toM p256OnCurve_G]
  rfl

private noncomputable abbrev c1 : Nat × suite.E × suite.E := (1, suite.generator, suite.generator)

private theorem encode_c1 : suite.encodeCommitments [c1] = suite.serializeScalar 1 ++ gBytes ++ gBytes := by
  simp [Suite.encodeCommitments, serialize_generator]

set_option maxRecDepth 100000 in
/-- The binding factor of the one commitment `c1` to the empty message under
the group key `G` is not `n - 1`, as the kernel finds by computing SHA-256. -/
private theorem rho_ne :
    (1 + suite.H1 (gBytes ++ suite.H4 [] ++ suite.H5 (suite.serializeScalar 1 ++ gBytes ++ gBytes) ++
      suite.serializeScalar 1)) % n256 ≠ 0 := by
  decide +kernel

private theorem groupCommitment_ne : suite.groupCommitment suite.generator [c1] [] ≠ 0 := by
  have hgc : suite.groupCommitment suite.generator [c1] [] =
      (1 + suite.H1 (suite.serialize suite.generator ++ suite.H4 [] ++ suite.H5 (suite.encodeCommitments [c1]) ++
        suite.serializeScalar 1)) • suite.generator := by
    simp [Suite.groupCommitment, Suite.bindingFactors, add_nsmul]
  rw [hgc, encode_c1, serialize_generator]
  exact OprfP256.nsmul_ne_zero OprfP256.generator_ne _ rho_ne

private theorem len98 (h : Runs) (sha : Sha256Checks) :
    32 + 2 * (L h sha).elementLen.val = (98#usize).val := rfl

private noncomputable abbrev package (h : Runs) (sha : Sha256Checks) :=
  pack (L h sha) 98#usize (len98 h sha) (by decide) suite.generator c1 []

private theorem h1_lt (m : List U8) : suite.H1 m < suite.order := Nat.mod_lt _ n256_pos

private theorem challenge_lt (R P : suite.E) (m : List U8) : suite.challenge R P m < suite.order :=
  Nat.mod_lt _ n256_pos

private theorem packageRep (h : Runs) (sha : Sha256Checks) :
    Frost.PackRep suite .P256Sha256 suite.generator [c1] [] (package h sha) :=
  packRep (L h sha) _ _ _ _ OprfP256.generator_ne c1 Nat.one_pos (one_lt (L h sha)) OprfP256.generator_ne
    OprfP256.generator_ne []
    (fun b hb => by
      simp only [Suite.bindingFactors, List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact h1_lt _)
    groupCommitment_ne (challenge_lt _ _ _)

private theorem sorted : Frost.Sorted suite [c1] := List.pairwise_singleton _ _

theorem sign (h : Runs) (sha : Sha256Checks) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% FrostP256.sign :=
  ⟨h, sha256Blocks sha, held, 1, 1, suite.generator, 2, 1, 1, nonces (L h sha) 98#usize (len98 h sha) (by decide),
    noncesRep (L h sha) _ _ _, share (L h sha), shareRep (L h sha), [c1], [], package h sha, packageRep h sha,
    sorted, trivial⟩

theorem verifyShare (h : Runs) (sha : Sha256Checks) : hypotheses_of% FrostP256.verify_share :=
  ⟨h, sha256Blocks sha, suite.generator, [c1], [], package h sha, packageRep h sha, sorted, 1, 0,
    sigShare suite .P256Sha256, sigShareRep (L h sha), [suite.generator, suite.generator], vss (L h sha).toVssLawful,
    vssRep (L h sha).toVssLawful, trivial⟩

theorem aggregate (h : Runs) (sha : Sha256Checks) : hypotheses_of% FrostP256.aggregate :=
  ⟨h, sha256Blocks sha, suite.generator, [c1], [], package h sha, packageRep h sha, sorted, [],
    Slice.from [] (by scalar_tac), by rw [Slice.from_val]; exact .nil, trivial⟩

end frostP256

/-! ## FROST over edwards25519's prime-order group

The ristretto255 and Ed25519 suites share edwards25519's scalars. A signing
package's binding factor hashes the basepoint's encoding. The kernel computes
Ed25519's, but ristretto255's needs an inverse square root it cannot evaluate
in reasonable time, so ristretto255's `sign`, `verify_share`, and `aggregate`
keep their exceptions. -/

namespace frostEdwards

open frost

/-- The scalar 1. -/
private abbrev one : mid.edwards25519.Scalar := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

private theorem oneRep : OprfRistretto.SRep 1 one := ⟨by decide +kernel, by simp [n25519]⟩

private theorem coeffsRep :
    List.Forall₂ OprfRistretto.SRep [1, 1] (Slice.from [one, one] (by scalar_tac)).val := by
  rw [Slice.from_val]
  exact .cons oneRep (.cons oneRep .nil)

-- BEGIN x86_64
/-- The returning checks the x86_64 ristretto255 suite takes: its curve and
SHA-512 dispatch, and the multi-scalar multiplication on s2n-bignum's
routines. -/
def RistrettoChecks : Prop := Runs ∧ RunsSha512 ∧ Msm.MsmRuns

/-- The x86_64 Ed25519 suite also takes the AVX2 check finding no AVX2
multiplication. -/
def EdChecks : Prop := RistrettoChecks ∧ low.x86_64.cpu.HaveAvx2.check_edwards25519 = ok none

noncomputable abbrev ristretto (c : RistrettoChecks) := FrostRistretto.lawful c.1 c.2.1 c.2.2

theorem mulAvx2 (c : EdChecks) : Edwards25519.MulAvx2 := ⟨none, c.2, by simp⟩

noncomputable abbrev ed (c : EdChecks) := FrostEd25519.lawful c.1.1 c.1.2.1 c.1.2.2 (mulAvx2 c)

theorem rRuns (c : RistrettoChecks) : Runs := c.1
theorem rSha (c : RistrettoChecks) : RunsSha512 := c.2.1
theorem edRuns (c : EdChecks) : Runs := c.1.1
theorem edSha (c : EdChecks) : RunsSha512 := c.1.2.1
-- END x86_64

/- BEGIN aarch64
/-- The returning checks the aarch64 ristretto255 suite takes: its curve and
SHA-512 dispatch. -/
def RistrettoChecks : Prop := Runs ∧ RunsSha512

/-- The aarch64 Ed25519 suite takes the same checks. -/
abbrev EdChecks : Prop := RistrettoChecks

noncomputable abbrev ristretto (c : RistrettoChecks) := FrostRistretto.lawful c.1 c.2

noncomputable abbrev ed (c : EdChecks) := FrostEd25519.lawful c.1 c.2

theorem rRuns (c : RistrettoChecks) : Runs := c.1
theorem rSha (c : RistrettoChecks) : RunsSha512 := c.2
theorem edRuns (c : EdChecks) : Runs := c.1
theorem edSha (c : EdChecks) : RunsSha512 := c.2
END aarch64 -/

private abbrev random := Array.repeat 2#usize (Array.repeat 32#usize 0#u8)

/-! ### ristretto255 -/

section
open FrostRistretto

namespace ristrettoPackage

private noncomputable abbrev c1 : Nat × suite.E × suite.E := (1, suite.generator, suite.generator)

set_option maxRecDepth 100000 in
/-- The binding factor of the one commitment `c1` to the empty message under
the group key `G` is not `L - 1`, as the kernel finds by computing SHA-512. -/
private theorem rho_ne : (1 + suite.H1 (suite.serialize suite.generator ++ suite.H4 [] ++
    suite.H5 (suite.encodeCommitments [c1]) ++ suite.serializeScalar 1)) % suite.order ≠ 0 := by
  have h : suite.serialize suite.generator =
      leBytesOf 32 53453403443306840533278073560698739391446669128918427283046925944918568268514 := by
    change leBytesOf 32 (curve25519.Ristretto.encodeRepNat curve25519.basepoint) = _
    rw [curve25519.Ristretto.encodeRepNat_basepoint]
  simp only [Suite.encodeCommitments, c1, List.flatMap_cons, List.flatMap_nil, h]
  decide +kernel

private theorem groupCommitment_ne (c : RistrettoChecks) : suite.groupCommitment suite.generator [c1] [] ≠ 0 := by
  have hgc : suite.groupCommitment suite.generator [c1] [] =
      (1 + suite.H1 (suite.serialize suite.generator ++ suite.H4 [] ++ suite.H5 (suite.encodeCommitments [c1]) ++
        suite.serializeScalar 1)) • suite.generator := by
    simp [Suite.groupCommitment, Suite.bindingFactors, add_nsmul]
  rw [hgc]
  exact Frost.nsmul_ne_zero (ristretto c).toVssLawful gen_ne rho_ne

private theorem h1_lt (m : List U8) : suite.H1 m < suite.order := Nat.mod_lt _ (by simp [n25519])

private theorem challenge_lt (R P : suite.E) (m : List U8) : suite.challenge R P m < suite.order :=
  Nat.mod_lt _ (by simp [n25519])

private theorem len96 (c : RistrettoChecks) : 32 + 2 * (ristretto c).elementLen.val = (96#usize).val := rfl

private noncomputable abbrev package (c : RistrettoChecks) :=
  pack (ristretto c) 96#usize (len96 c) (by decide) suite.generator c1 []

private theorem packageRep (c : RistrettoChecks) :
    Frost.PackRep suite .Ristretto255Sha512 suite.generator [c1] [] (package c) :=
  packRep (ristretto c) _ _ _ _ gen_ne c1 Nat.one_pos (one_lt (ristretto c)) gen_ne gen_ne []
    (fun b hb => by
      simp only [Suite.bindingFactors, List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact h1_lt _)
    (groupCommitment_ne c) (challenge_lt _ _ _)

private theorem sorted : Frost.Sorted suite [c1] := List.pairwise_singleton _ _

theorem ristrettoSign (c : RistrettoChecks) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% FrostRistretto.sign := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨held, 1, 1, suite.generator, 2, 1, 1, nonces (ristretto c) 96#usize (len96 c) (by decide),
    noncesRep (ristretto c) _ _ _, share (ristretto c), shareRep (ristretto c), [c1], [], package c, packageRep c, sorted, trivial⟩

theorem ristrettoVerifyShare (c : RistrettoChecks) : hypotheses_of% FrostRistretto.verify_share := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨suite.generator, [c1], [], package c, packageRep c, sorted, 1, 0, sigShare suite .Ristretto255Sha512,
    sigShareRep (ristretto c), [suite.generator, suite.generator], vss (ristretto c).toVssLawful, vssRep (ristretto c).toVssLawful, trivial⟩

theorem ristrettoAggregate (c : RistrettoChecks) : hypotheses_of% FrostRistretto.aggregate := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨suite.generator, [c1], [], package c, packageRep c, sorted, [], Slice.from [] (by scalar_tac),
    by rw [Slice.from_val]; exact .nil, trivial⟩


end ristrettoPackage

theorem ristrettoDealWith (c : RistrettoChecks) : hypotheses_of% FrostRistretto.deal_with := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨_, [1, 1], coeffsRep, by simp, by simp, by simp, 2#u16, trivial⟩

theorem ristrettoCommitWith (c : RistrettoChecks) : hypotheses_of% FrostRistretto.commit_with := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨1, 1, suite.generator, 2, share (ristretto c), shareRep (ristretto c), random, trivial⟩

theorem ristrettoPackageNew (c : RistrettoChecks) : hypotheses_of% FrostRistretto.package_new := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨suite.generator, pk (ristretto c) suite.generator, pkRep (ristretto c) _ (ristretto c).generator_ne,
    [], Slice.from [] (by scalar_tac), by rw [Slice.from_val]; exact .nil, emptyBytes, by simp, trivial⟩

theorem ristrettoVerify (c : RistrettoChecks) : hypotheses_of% FrostRistretto.verify := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨suite.generator, pk (ristretto c) suite.generator, pkRep (ristretto c) _ (ristretto c).generator_ne,
    emptyBytes, emptyBytes, by simp, trivial⟩

theorem ristrettoPublicKeyNew (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% FrostRistretto.public_key_new := ⟨h, held, emptyBytes, trivial⟩

theorem ristrettoVssNew (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% FrostRistretto.vss_new := ⟨h, held, emptyBytes, trivial⟩

theorem ristrettoFromScalar (c : RistrettoChecks) : hypotheses_of% FrostRistretto.from_scalar := by
  refine ⟨rRuns c, (rSha c).held, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  let L := vssLawful (rRuns c) (rSha c).held
    -- BEGIN x86_64
    c.2.2
    -- END x86_64
  exact ⟨[suite.generator, suite.generator], vss L, vssRep L, 1,
    identifier suite .Ristretto255Sha512, idRep L, emptyBytes, trivial⟩

end

/-! ### Ed25519 -/

section
open FrostEd25519

theorem edDealWith (c : EdChecks) : hypotheses_of% FrostEd25519.deal_with := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.1.2.2, mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨_, [1, 1], coeffsRep, by simp, by simp, by simp, 2#u16, trivial⟩

theorem edCommitWith (c : EdChecks) : hypotheses_of% FrostEd25519.commit_with := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.1.2.2, mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨1, 1, suite.generator, 2, share (ed c), shareRep (ed c), random, trivial⟩

theorem edPackageNew (c : EdChecks) : hypotheses_of% FrostEd25519.package_new := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.1.2.2, mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨suite.generator, pk (ed c) suite.generator, pkRep (ed c) _ (ed c).generator_ne,
    [], Slice.from [] (by scalar_tac), by rw [Slice.from_val]; exact .nil, emptyBytes, by simp, trivial⟩

/-- `PublicKey::verify` takes none of the group's arithmetic, so its witness
builds the key without the suite's contract. -/
theorem edVerify (c : RistrettoChecks) (hi : NoCurveIfma) (ha : NoAvxIfma) :
    hypotheses_of% FrostEd25519.verify := by
  refine ⟨rRuns c, rSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.2.2, ?_⟩
  -- END x86_64
  exact ⟨hi, ha, suite.generator, pkOf suite .Ed25519Sha512 32#usize _ (serialize_len _) (by decide),
    pkOfRep suite .Ed25519Sha512 32#usize _ (serialize_len _) (by decide) gen_ne, emptyBytes, emptyBytes,
    by simp, trivial⟩

theorem edPublicKeyNew (c : EdChecks) : hypotheses_of% FrostEd25519.public_key_new := by
  refine ⟨edRuns c, ?_⟩
  -- BEGIN x86_64
  refine ⟨mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨emptyBytes, trivial⟩

theorem edVssNew (c : EdChecks) : hypotheses_of% FrostEd25519.vss_new := by
  refine ⟨edRuns c, ?_⟩
  -- BEGIN x86_64
  refine ⟨mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨emptyBytes, trivial⟩

theorem edFromScalar (c : EdChecks) : hypotheses_of% FrostEd25519.from_scalar := by
  refine ⟨edRuns c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.1.2.2, mulAvx2 c, ?_⟩
  -- END x86_64
  let L := vssLawful (edRuns c)
    -- BEGIN x86_64
    (mulAvx2 c) c.1.2.2
    -- END x86_64
  exact ⟨[suite.generator, suite.generator], vss L, vssRep L, 1,
    identifier suite .Ed25519Sha512, idRep L, emptyBytes, trivial⟩


private noncomputable abbrev c1 : Nat × suite.E × suite.E := (1, suite.generator, suite.generator)

set_option maxRecDepth 100000 in
/-- The binding factor of the one commitment `c1` to the empty message under
the group key `G` is not `L - 1`, as the kernel finds by computing SHA-512. -/
private theorem rho_ne : (1 + suite.H1 (suite.serialize suite.generator ++ suite.H4 [] ++
    suite.H5 (suite.encodeCommitments [c1]) ++ suite.serializeScalar 1)) % suite.order ≠ 0 := by
  decide +kernel

private theorem groupCommitment_ne (c : EdChecks) : suite.groupCommitment suite.generator [c1] [] ≠ 0 := by
  have hgc : suite.groupCommitment suite.generator [c1] [] =
      (1 + suite.H1 (suite.serialize suite.generator ++ suite.H4 [] ++ suite.H5 (suite.encodeCommitments [c1]) ++
        suite.serializeScalar 1)) • suite.generator := by
    simp [Suite.groupCommitment, Suite.bindingFactors, add_nsmul]
  rw [hgc]
  exact Frost.nsmul_ne_zero (ed c).toVssLawful gen_ne rho_ne

private theorem h1_lt (m : List U8) : suite.H1 m < suite.order := Nat.mod_lt _ (by simp [n25519])

private theorem challenge_lt (R P : suite.E) (m : List U8) : suite.challenge R P m < suite.order :=
  Nat.mod_lt _ (by simp [n25519])

private theorem len96 (c : EdChecks) : 32 + 2 * (ed c).elementLen.val = (96#usize).val := rfl

private noncomputable abbrev package (c : EdChecks) :=
  pack (ed c) 96#usize (len96 c) (by decide) suite.generator c1 []

private theorem packageRep (c : EdChecks) :
    Frost.PackRep suite .Ed25519Sha512 suite.generator [c1] [] (package c) :=
  packRep (ed c) _ _ _ _ gen_ne c1 Nat.one_pos (one_lt (ed c)) gen_ne gen_ne []
    (fun b hb => by
      simp only [Suite.bindingFactors, List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact h1_lt _)
    (groupCommitment_ne c) (challenge_lt _ _ _)

private theorem sorted : Frost.Sorted suite [c1] := List.pairwise_singleton _ _

theorem edSign (c : EdChecks) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% FrostEd25519.sign := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.1.2.2, mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨held, 1, 1, suite.generator, 2, 1, 1, nonces (ed c) 96#usize (len96 c) (by decide),
    noncesRep (ed c) _ _ _, share (ed c), shareRep (ed c), [c1], [], package c, packageRep c, sorted, trivial⟩

theorem edVerifyShare (c : EdChecks) : hypotheses_of% FrostEd25519.verify_share := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.1.2.2, mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨suite.generator, [c1], [], package c, packageRep c, sorted, 1, 0, sigShare suite .Ed25519Sha512,
    sigShareRep (ed c), [suite.generator, suite.generator], vss (ed c).toVssLawful, vssRep (ed c).toVssLawful, trivial⟩

theorem edAggregate (c : EdChecks) : hypotheses_of% FrostEd25519.aggregate := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨c.1.2.2, mulAvx2 c, ?_⟩
  -- END x86_64
  exact ⟨suite.generator, [c1], [], package c, packageRep c, sorted, [], Slice.from [] (by scalar_tac),
    by rw [Slice.from_val]; exact .nil, trivial⟩

end

end frostEdwards

end rind.x86_64.witness
