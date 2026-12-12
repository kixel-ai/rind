module
public import Rind.X86_64.MlDsaStream
public import Rind.Der.Keys
@[expose] public section

/-!
# Loading RFC 9881 private keys on x86_64

`from_pkcs8` calls the shared DER decoder, checks a supplied expansion
against the seed or reconstructs the public key from the expansion alone,
then checks any public key the container carried. As in `MlDsaApi`, the
parameter set is an argument. `admin/prove` checks the OID selection:

```rust
impl ParameterSet for MlDsa44 {
    const ALGORITHM: Algorithm = Algorithm {
        name: "ML-DSA-44",
        oid: &asn1::oid::id_ml_dsa_44,
    };
}

impl ParameterSet for MlDsa65 {
    const ALGORITHM: Algorithm = Algorithm {
        name: "ML-DSA-65",
        oid: &asn1::oid::id_ml_dsa_65,
    };
}

impl ParameterSet for MlDsa87 {
    const ALGORITHM: Algorithm = Algorithm {
        name: "ML-DSA-87",
        oid: &asn1::oid::id_ml_dsa_87,
    };
}

```
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64.MlDsaPkcs8

open MlKemCoding MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaKeygen MlDsaKeyPair
  MlDsaLoad MlDsaStream high.signature.ml_dsa

variable {X : Type} {n m s : Usize}

abbrev Pair (X : Type) (n m s : Usize) := KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)
abbrev Reply (X : Type) (n m s : Usize) := core.result.Result (Pair X n m s) error.Error

/-- The optional v2 public key must agree with the derived one. -/
def Checked (p : Params) (b : Bounds) (seed : Option (List Byte)) (pk sk : List Byte)
    (pub : Option (List U8)) (r : Reply X n m s) : Prop :=
  if (pub.map bv).getD pk = pk then ∃ kp, r = .Ok kp ∧ Valid kp p b seed pk sk
  else r = .Err (.KeyRejected .MismatchedPkcs8PublicKey)

/-- A seed, alone or with its expansion, always goes through KeyGen_internal.
Agreement covers every expanded byte, including the length. -/
def Seeded (p : Params) (ξ : List U8) (expanded pub : Option (List U8)) (r : Reply X n m s) : Prop :=
  if ξ.length = 32 then
    ∃ b pk sk, keyGenInternal p b (bv ξ) = some (pk, sk) ∧
      if (expanded.map bv).getD sk = sk then Checked p b (some (bv ξ)) pk sk pub r
      else r = .Err (.KeyRejected .MismatchedMlDsaSeed)
  else r = .Err (.KeyRejected .WrongLength)

open Classical in
/-- Without a seed, check the coefficient bounds, t₀ and tr against the
recomputed public key. Malformed DER or an unexpected algorithm is refused. -/
def Loads (p : Params) (oid : rind.der.high.asn1.ObjectId) (bytes : List U8) (r : Reply X n m s) : Prop :=
  match rind.der.decodeMlDsa oid bytes with
  | none => ∃ e, r = .Err e
  | some (.seed ξ, pub) => Seeded p ξ none pub r
  | some (.both ξ sk, pub) => Seeded p ξ (some sk) pub r
  | some (.expanded sk, pub) =>
    if sk.length = m.val then
      ∃ b Ahat, expandA p b ((bv sk).take 32) = some Ahat ∧
        if SkValid p Ahat (bv sk) then Checked p b none (pkOfSk p Ahat (bv sk)) (bv sk) pub r
        else r = .Err (.KeyRejected .MlDsaSecretKey)
    else r = .Err (.KeyRejected .WrongLength)

/-- A checked, expanded private key supplies the same invariant with no seed. -/
theorem valid_of_loaded {p : Params} {b : Bounds} {Ahat : List (List Poly)} {sk : List Byte}
    (hA : expandA p b (sk.take 32) = some Ahat) (hv : SkValid p Ahat sk)
    (kp : mid.mldsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (pub : mid.mldsa.PublicKey X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (h : kp.seed = none ∧ bv kp.secret_key.val = sk ∧ bv pub.bytes.val = pkOfSk p Ahat sk ∧
      bv pub.key.tr.val = skTr sk ∧ (∀ f, rind.reuseCache.Owns pub.key.expanded f) ∧
      ∃ a, kp.expanded = some a ∧ Holds p b sk a) :
    Valid ⟨kp, pub⟩ p b none (pkOfSk p Ahat sk) sk := by
  obtain ⟨hs, hsk, hpk, ht, ho, he⟩ := h
  have htr : skTr sk = pkTr (pkOfSk p Ahat sk) := hv.2.2.2
  exact ⟨by simp [hs], hpk, ht.trans htr, htr, ho, ⟨hsk, he⟩, Ahat, hA⟩

/-- ParameterSet's OID is the translated ASN.1 constant. -/
def HasOid (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (oid : Result rind.der.high.asn1.ObjectId) : Prop :=
  ∃ a, P.ALGORITHM = ok a ∧ oid = ok (oidToDer a.oid)

private theorem slice_ne (x y : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y ⦃ b =>
      b ↔ x.val ≠ y.val ⦄ := by
  unfold core.cmp.impls.PartialEqShared.ne
  apply WP.spec_mono (core.cmp.PartialEq.ne.trait_default.spec (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y (fun a b => by simp [liftFun2])))
  intro b hb
  rw [hb, ne_eq, ne_eq, Slice.eq_iff]

private def checkPublic (kp : Pair X n m s) (pub : Option (Slice U8)) : Result (Reply X n m s) := do
  match pub with
  | none => ok (.Ok kp)
  | some x =>
    let b ← core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      x (mid.mldsa.PublicKey.bytes kp.public).to_slice
    if b then ok (.Err (.KeyRejected .MismatchedPkcs8PublicKey)) else ok (.Ok kp)

private theorem check_public {kp : Pair X n m s} {p : Params} {b : Bounds}
    {seed : Option (List Byte)} {pk sk : List Byte}
    (hk : Valid kp p b seed pk sk) (pub : Option (Slice U8)) :
    checkPublic kp pub ⦃ r => Checked p b seed pk sk (pub.map (·.val)) r ⦄div := by
  apply WP.spec_dspec
  rcases pub with _ | x
  · simpa [checkPublic, Checked] using hk
  · unfold checkPublic
    step with slice_ne x _ as ⟨v, hv⟩
    rw [Std.Array.val_to_slice, ne_eq, ← bv_eq_iff, hk.bytes] at hv
    by_cases he : bv x.val = pk
    · simp [Checked, he, hv, hk]
    · simp [Checked, he, hv]

set_option maxHeartbeats 800000 in
/-- Compose the two loaders with the DER reader. There is no termination
assumption on rejection sampling, even for malformed inputs. -/
theorem from_pkcs8_returns (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst) (hI : IsKeygen P.midmldsaParamsInst)
    (p : Params) (oid : rind.der.high.asn1.ObjectId) (ho : HasOid P (ok oid))
    (hseed : ∀ ξ : Slice U8, KeyPair.from_seed P ξ ⦃ r =>
      (ξ.length = 32 → ∃ kp, r = .Ok kp ∧ ∃ b pk sk, keyGenInternal p b (bv ξ.val) = some (pk, sk) ∧
        Expanded kp (bv ξ.val) pk sk (Holds p b sk)) ∧
      (ξ.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄div)
    (hload : ∀ sk : Slice U8, mid.mldsa.KeyPair.from_secret_key P.midmldsaParamsInst sk ⦃ r =>
      (sk.length = m.val → ∃ b Ahat, expandA p b ((bv sk.val).take 32) = some Ahat ∧
        Loaded sk (pkOfSk p Ahat (bv sk.val)) (SkValid p Ahat (bv sk.val))
          (Holds p b (bv sk.val)) r) ∧
      (sk.length ≠ m.val → r = .Err (.KeyRejected .WrongLength)) ⦄div)
    (der : Slice U8) :
    KeyPair.from_pkcs8 P der ⦃ r => Loads p oid der.val r ⦄div := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨alg, halg, ho⟩ := ho
  obtain rfl : oid = oidToDer alg.oid := by simpa using ho
  obtain ⟨r, hr, hd⟩ := eq_ok_of_spec (rind.der.ml_dsa_decode_pkcs8_spec der (oidToDer alg.oid))
  unfold KeyPair.from_pkcs8 decode_pkcs8
  simp only [he, halg, hr, bind_ok, Loads,
    PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref, mid.mldsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref,
    utilByteArrayInst_publicKey, hpk.as_ref, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, core.convert.IntoFrom.into,
    error.Error.Insts.CoreConvertFromKeyFormatError.from]
  rcases r with ⟨k, pub⟩ | err
  case Err =>
    simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp only at hd
  rw [hd]
  rcases k with ξ | sk | both
  all_goals
    simp only [mlDsaOfDer, rind.der.mlDsaV, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      high.asn1.OctetString.as_octets, uncurry_apply_pair]
  · refine WP.dspec_bind (hseed ξ.octets) fun r hξ => ?_
    unfold Seeded
    by_cases hl : ξ.octets.val.length = 32
    · simp only [hl, ↓reduceIte]
      obtain ⟨kp, rfl, b, pk, sk, hg, hx⟩ := hξ.1 hl
      simp only [bind_ok, Option.map_none, Option.getD_none,
        ↓reduceIte]
      exact WP.dspec_mono (check_public (valid_of_expanded hg hx) pub) fun r hc => ⟨b, pk, sk, hg, hc⟩
    · simp [hl, hξ.2 hl,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · refine WP.dspec_bind (hload sk.octets) fun r hr => ?_
    by_cases hl : sk.octets.val.length = m.val
    · simp only [hl, ↓reduceIte]
      obtain ⟨b, Ahat, hA, hld⟩ := hr.1 hl
      by_cases hv : SkValid p Ahat (bv sk.octets.val)
      · obtain ⟨kp, pk, rfl, hk⟩ := (hld.1 hl).1 hv
        simp only [bind_ok, KeyPair.from_parts, uncurry_apply_pair]
        refine WP.dspec_mono (check_public (valid_of_loaded hA hv kp pk hk) pub) fun r hc =>
          ⟨b, Ahat, hA, ?_⟩
        rwa [ite_eq_left hv]
      · simp only [(hld.1 hl).2 hv, bind_ok, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.dspec_ok]
        exact ⟨b, Ahat, hA, by rw [ite_eq_right hv, core.convert.FromSame.from]⟩
    · simp [hl, hr.2 hl,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · refine WP.dspec_bind (hseed both.seed.octets) fun r hξ => ?_
    unfold Seeded
    by_cases hl : both.seed.octets.val.length = 32
    · simp only [hl, ↓reduceIte]
      obtain ⟨kp, rfl, b, pk, sk, hg, hx⟩ := hξ.1 hl
      have hk := valid_of_expanded hg hx
      obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec
        (ct_equal_spec h.2.1 kp.pair.secret_key.to_slice both.expandedKey.octets)
      have heq : v = true ↔ sk = bv both.expandedKey.octets.val := by
        rw [hv', decide_eq_true_eq, Std.Array.val_to_slice, ← bv_eq_iff, hk.signs.1]
      have href : P.midmldsaParamsInst.utilByteArraySecretKeyInst.coreconvertAsRefSelfSliceU8Inst.as_ref
          kp.pair.secret_key = ok kp.pair.secret_key.to_slice := by
        rw [hI.sk.as_ref]
        rfl
      simp only [bind_ok, mid.mldsa.KeyPair.impl.secret_key, utilByteArrayInst_secretKey,
        href, hv, low.ct.into_public, heq, Option.map_some, Option.getD_some]
      by_cases hsk : sk = bv both.expandedKey.octets.val
      · rw [ite_eq_left hsk]
        refine WP.dspec_mono (check_public hk pub) fun r hc => ⟨b, pk, sk, hg, ?_⟩
        rwa [ite_eq_left hsk.symm]
      · rw [ite_eq_right hsk, WP.dspec_ok]
        exact ⟨b, pk, sk, hg, by rw [ite_eq_right (Ne.symm hsk)]⟩
    · simp [hl, hξ.2 hl,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- ML-DSA-44 accepts exactly the RFC 9881 forms described by `Loads` whenever key sampling returns. -/
theorem from_pkcs8_44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : ParameterSet X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize) (Std.Array U8 2420#usize))
    (ho : HasOid P rind.der.high.asn1.oid.id_ml_dsa_44)
    (hP : Is44 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst) (der : Slice U8) :
    KeyPair.from_pkcs8 P der ⦃ r => Loads mlDsa44 rind.der.mlDsa44Oid der.val r ⦄div := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_44_spec
  rw [he] at ho
  exact from_pkcs8_returns h hent P hpk hI mlDsa44 _ ho
    (from_seed_44_returns havx h hmcdt hent P hP hpk hI)
    (from_secret_key_44_returns havx h hmcdt hent _ hP hpk hI hL) der

/-- ML-DSA-65 accepts exactly the RFC 9881 forms described by `Loads` whenever key sampling returns. -/
theorem from_pkcs8_65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : ParameterSet X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize) (Std.Array U8 3309#usize))
    (ho : HasOid P rind.der.high.asn1.oid.id_ml_dsa_65)
    (hP : Is65 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst) (der : Slice U8) :
    KeyPair.from_pkcs8 P der ⦃ r => Loads mlDsa65 rind.der.mlDsa65Oid der.val r ⦄div := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_65_spec
  rw [he] at ho
  exact from_pkcs8_returns h hent P hpk hI mlDsa65 _ ho
    (from_seed_65_returns havx h hmcdt hent P hP hpk hI)
    (from_secret_key_65_returns havx h hmcdt hent _ hP hpk hI hL) der

/-- ML-DSA-87 accepts exactly the RFC 9881 forms described by `Loads` whenever key sampling returns. -/
theorem from_pkcs8_87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : ParameterSet X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize) (Std.Array U8 4627#usize))
    (ho : HasOid P rind.der.high.asn1.oid.id_ml_dsa_87)
    (hP : Is87 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst) (der : Slice U8) :
    KeyPair.from_pkcs8 P der ⦃ r => Loads mlDsa87 rind.der.mlDsa87Oid der.val r ⦄div := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_87_spec
  rw [he] at ho
  exact from_pkcs8_returns h hent P hpk hI mlDsa87 _ ho
    (from_seed_87_returns havx h hmcdt hent P hP hpk hI)
    (from_secret_key_87_returns havx h hmcdt hent _ hP hpk hI hL) der

end rind.x86_64.MlDsaPkcs8
