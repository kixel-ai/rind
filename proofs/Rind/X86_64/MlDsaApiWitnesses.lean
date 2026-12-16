module
public import Rind.HypothesisWitness
public import Rind.MlDsaSeed44
public import Rind.MlDsaSeed65
public import Rind.MlDsaSeed87
public import Rind.X86_64.PanicFree
@[expose] public section

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa
namespace rind.x86_64.witness.dsa
open rind.x86_64.mldsa MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaKeyPair MlDsaLoad MlDsaSignApi

private abbrev Bytes := Std.Array U8
private def byteArray (n : Usize) : mid.util.ByteArray (Bytes n) where
  corecloneCloneInst := { clone := ok }
  corefmtDebugInst := ⟨fun _ f => ok (core.result.Result.Ok (), f)⟩
  coreconvertAsRefSelfSliceU8Inst := Array.Insts.CoreConvertAsRefSlice U8 n
  coreconvertAsMutSelfSliceU8Inst := Array.Insts.CoreConvertAsMutSlice U8 n
  corepanicunwind_safeUnwindSafeInst := ⟨⟩
  corepanicunwind_safeRefUnwindSafeInst := ⟨⟩
  lowgenericzeroiseZeroableInst :=
    Array.Insts.RindLowGenericZeroiseZeroable n U8.Insts.RindLowGenericZeroiseZeroable
  zeroed := ok (Array.repeat n 0#u8)

private abbrev Dict (n m s : Usize) := mid.mldsa.Params Unit (Bytes n) (Bytes m) (Bytes s)

-- The internal routines read only the constants. Tie each wrapper to those
-- routines after installing the derived constants, as params! does in Rust.
private def constants (n m s k l tau omega ct : Usize) (eta g2 : I32) (bits : U32) : Dict n m s :=
  let p : Dict n m s := {
    K := ok k, L := ok l, ETA := ok eta, TAU := ok tau, GAMMA1_BITS := ok bits,
    GAMMA2 := ok g2, OMEGA := ok omega, CTILDE_LEN := ok ct,
    BETA := ok 0#i32, GAMMA1 := ok 0#i32, ETA_PACKED := ok 0#usize, Z_PACKED := ok 0#usize, W1_PACKED := ok 0#usize,
    corefmtDebugInst := ⟨fun _ f => ok (core.result.Result.Ok (), f)⟩,
    corepanicunwind_safeUnwindSafeInst := ⟨⟩, corepanicunwind_safeRefUnwindSafeInst := ⟨⟩,
    utilByteArrayPublicKeyInst := byteArray n, utilByteArraySecretKeyInst := byteArray m,
    utilByteArraySignatureInst := byteArray s,
    keygen := fun _ _ pk sk e => ok (pk, sk, e),
    public_key_from_secret := fun _ _ pk e => ok (false, pk, e),
    sign := fun _ _ _ _ _ => ok (.Err .WrongLength),
    verify := fun _ _ _ _ _ => ok (.Err .BadSignature) }
  { p with BETA := mid.mldsa.Params.BETA.default p, GAMMA1 := mid.mldsa.Params.GAMMA1.default p,
           ETA_PACKED := mid.mldsa.Params.ETA_PACKED.default p, Z_PACKED := mid.mldsa.Params.Z_PACKED.default p,
           W1_PACKED := mid.mldsa.Params.W1_PACKED.default p }

variable {n m s : Usize}

private def methods (p : Dict n m s) (scr : Usize) : Dict n m s :=
  { p with
    keygen := fun _ seed pk sk polys => do
      let (a, back) ← mid.mldsa.Polys.polys_mut polys
      let (pk', sk', a') ← mid.mldsa.keygen p seed pk sk a
      ok (pk', sk', back a')
    public_key_from_secret := fun _ sk pk polys => do
      let (a, back) ← mid.mldsa.Polys.polys_mut polys
      let (b, pk', a') ← mid.mldsa.public_key_from_secret p sk pk a
      ok (b, pk', back a')
    sign := fun _ sk expanded mu rnd => do
      let signature ← p.utilByteArraySignatureInst.zeroed
      let scratch ← mid.mldsa.Polys.new scr
      let e ← mid.mldsa.Polys.polys expanded
      let (sc, _) ← mid.mldsa.Polys.polys_mut scratch
      let (sg, back) ← p.utilByteArraySignatureInst.coreconvertAsMutSelfSliceU8Inst.as_mut signature
      let (r, _, sg') ← mid.mldsa.sign_internal p sk e mu rnd sc sg
      match r with
      | .Ok _ => ok (.Ok (back sg'))
      | .Err err => ok (.Err err)
    verify := fun _ key pk mu sig => mid.mldsa.verify_internal p pk key.expanded mu sig }

private theorem impl (p : Dict n m s) (scr : Usize) (hb : IsBytes p.utilByteArrayPublicKeyInst) :
    IsImpl (methods p scr) := by
  refine ⟨hb, ?_⟩
  intros
  rfl

private theorem gen (p : Dict n m s) (scr : Usize) (hb : IsBytes p.utilByteArraySecretKeyInst) :
    IsKeygen (methods p scr) := by
  refine ⟨hb, ?_⟩
  intros
  rfl

private theorem load (p : Dict n m s) (scr : Usize) : IsLoad (methods p scr) := by
  constructor
  intros
  rfl

private theorem sign (p : Dict n m s) (scr : Usize) (hb : IsBytes p.utilByteArraySignatureInst) :
    IsSign (methods p scr) scr := by
  refine ⟨hb, ?_⟩
  intros
  rfl

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

private theorem hash64 (msg : List Byte) : ∃ d : Bytes 64#usize, bv d.val = H msg 64 := by
  have hl : (H msg 64).length = 64 := by rw [H, vgSha3.shake256_eq_vg, MlDsaExpandS.length_shake256]
  refine ⟨Array.from ((H msg 64).map (@UScalar.mk UScalarTy.U8)) (by simp [hl]), ?_⟩
  simp [bv, List.map_map, Function.comp_def]

private theorem publicKey (p : Dict n m s) :
    ∃ key : mid.mldsa.PublicKey Unit (Bytes n) (Bytes m) (Bytes s),
      MlDsaSpki.Holds key.bytes.val key ∧ Owned p key.key.expanded key.bytes.to_slice := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  let pk := Array.repeat n 0#u8
  obtain ⟨tr, ht⟩ := hash64 (bv pk.val)
  exact ⟨⟨pk, ⟨tr, c⟩⟩, ⟨rfl, ht, hc⟩, hc _⟩

private theorem bytesOk (n : Usize) : IsBytes (byteArray n) := ⟨rfl, rfl, rfl⟩

private def suite (p : Dict n m s) (label : Str) (oid : rind.der.high.asn1.ObjectId) :
    high.signature.ml_dsa.ParameterSet Unit (Bytes n) (Bytes m) (Bytes s) :=
  ⟨ok ⟨label, oidOfDer oid⟩, p⟩

abbrev PublicEntry := ∃ e, low.entry.Entry.new_public = ok e
abbrev SecretEntry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Mcdt := ∃ g, low.mcdt.Mcdt.enter = ok g

private abbrev p44 := methods (constants 1312#usize 2560#usize 2420#usize 4#usize 4#usize 39#usize 80#usize 32#usize
  2#i32 95232#i32 17#u32) 16#usize

private abbrev alg44 := suite p44 (toStr "ML-DSA-44") rind.der.mlDsa44Oid

private theorem set44 : Is44 p44 := by
  constructor <;> with_unfolding_all rfl

private theorem oid44 : MlDsaPkcs8.HasOid alg44 rind.der.high.asn1.oid.id_ml_dsa_44 := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_44_spec
  exact ⟨_, rfl, he⟩

private theorem impl44 : IsImpl p44 := impl _ _ (bytesOk 1312#usize)
private theorem gen44 : IsKeygen p44 := gen _ _ (bytesOk 2560#usize)
private theorem load44 : IsLoad p44 := load _ _

theorem spki44 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaSpki.from_spki_44 :=
  ⟨h, he, Unit, alg44, oid44, impl44.pk, empty, trivial⟩

theorem pkcs44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaPkcs8.from_pkcs8_44 :=
  ⟨havx, h, hm, he, Unit, alg44, oid44, set44, impl44.pk, gen44, load44, empty, trivial⟩

theorem fromSeed44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_44_returns :=
  ⟨havx, h, hm, he, Unit, _, alg44, set44, impl44.pk, gen44, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem generate44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_44_returns := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨havx, h, hm, he, Unit, _, alg44, set44, impl44.pk, gen44, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSecret44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_44_returns :=
  ⟨havx, h, hm, he, Unit, _, p44, set44, impl44.pk, gen44, load44, empty, trivial⟩

theorem verifyMu44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_mu_44 := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  exact ⟨havx, h, hm, Unit, _, _, _, p44, set44, minBounds, empty, c, hc _, Array.repeat 64#usize 0#u8,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internal44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_44 := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨havx, h, hm, Unit, _, _, _, p44, set44, minBounds, empty, c, hc _, [], mu, hmu,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internalReturns44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_44_returns := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨havx, h, hm, Unit, _, _, _, p44, set44, empty, c, hc _, [], mu, hmu, empty, trivial⟩

theorem verify44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_44 := by
  obtain ⟨key, hk, ho⟩ := publicKey p44
  exact ⟨havx, h, hm, he, Unit, _, _, alg44, set44, impl44, key, hk.2.1, ho, minBounds,
    empty, empty, empty, false, fun _ _ => Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem verifyReturns44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_44_returns := by
  obtain ⟨key, hk, ho⟩ := publicKey p44
  exact ⟨havx, h, hm, he, Unit, _, _, alg44, set44, impl44, key, hk.2.1, ho, empty, empty, empty, trivial⟩

theorem streamSafe44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% mldsa44_stream_verify_panic_free := by
  obtain ⟨key, hk, ho⟩ := publicKey p44
  exact ⟨havx, h, hm, he, Unit, _, _, alg44, set44, impl44, key, hk.2.1, ho, empty, [], empty, trivial⟩

private abbrev p65 := methods (constants 1952#usize 4032#usize 3309#usize 6#usize 5#usize 49#usize 55#usize 48#usize
  4#i32 261888#i32 19#u32) 22#usize

private abbrev alg65 := suite p65 (toStr "ML-DSA-65") rind.der.mlDsa65Oid

private theorem set65 : Is65 p65 := by
  constructor <;> with_unfolding_all rfl

private theorem oid65 : MlDsaPkcs8.HasOid alg65 rind.der.high.asn1.oid.id_ml_dsa_65 := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_65_spec
  exact ⟨_, rfl, he⟩

private theorem impl65 : IsImpl p65 := impl _ _ (bytesOk 1952#usize)
private theorem gen65 : IsKeygen p65 := gen _ _ (bytesOk 4032#usize)
private theorem load65 : IsLoad p65 := load _ _

theorem spki65 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaSpki.from_spki_65 :=
  ⟨h, he, Unit, alg65, oid65, impl65.pk, empty, trivial⟩

theorem pkcs65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaPkcs8.from_pkcs8_65 :=
  ⟨havx, h, hm, he, Unit, alg65, oid65, set65, impl65.pk, gen65, load65, empty, trivial⟩

theorem fromSeed65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_65_returns :=
  ⟨havx, h, hm, he, Unit, _, alg65, set65, impl65.pk, gen65, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem generate65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_65_returns := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨havx, h, hm, he, Unit, _, alg65, set65, impl65.pk, gen65, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSecret65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_65_returns :=
  ⟨havx, h, hm, he, Unit, _, p65, set65, impl65.pk, gen65, load65, empty, trivial⟩

theorem verifyMu65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_mu_65 := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  exact ⟨havx, h, hm, Unit, _, _, _, p65, set65, minBounds, empty, c, hc _, Array.repeat 64#usize 0#u8,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internal65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_65 := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨havx, h, hm, Unit, _, _, _, p65, set65, minBounds, empty, c, hc _, [], mu, hmu,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internalReturns65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_65_returns := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨havx, h, hm, Unit, _, _, _, p65, set65, empty, c, hc _, [], mu, hmu, empty, trivial⟩

theorem verify65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_65 := by
  obtain ⟨key, hk, ho⟩ := publicKey p65
  exact ⟨havx, h, hm, he, Unit, _, _, alg65, set65, impl65, key, hk.2.1, ho, minBounds,
    empty, empty, empty, false, fun _ _ => Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem verifyReturns65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_65_returns := by
  obtain ⟨key, hk, ho⟩ := publicKey p65
  exact ⟨havx, h, hm, he, Unit, _, _, alg65, set65, impl65, key, hk.2.1, ho, empty, empty, empty, trivial⟩

theorem streamSafe65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% mldsa65_stream_verify_panic_free := by
  obtain ⟨key, hk, ho⟩ := publicKey p65
  exact ⟨havx, h, hm, he, Unit, _, _, alg65, set65, impl65, key, hk.2.1, ho, empty, [], empty, trivial⟩

private abbrev p87 := methods (constants 2592#usize 4896#usize 4627#usize 8#usize 7#usize 60#usize 75#usize 64#usize
  2#i32 261888#i32 19#u32) 30#usize

private abbrev alg87 := suite p87 (toStr "ML-DSA-87") rind.der.mlDsa87Oid

private theorem set87 : Is87 p87 := by
  constructor <;> with_unfolding_all rfl

private theorem oid87 : MlDsaPkcs8.HasOid alg87 rind.der.high.asn1.oid.id_ml_dsa_87 := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_87_spec
  exact ⟨_, rfl, he⟩

private theorem impl87 : IsImpl p87 := impl _ _ (bytesOk 2592#usize)
private theorem gen87 : IsKeygen p87 := gen _ _ (bytesOk 4896#usize)
private theorem load87 : IsLoad p87 := load _ _

theorem spki87 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaSpki.from_spki_87 :=
  ⟨h, he, Unit, alg87, oid87, impl87.pk, empty, trivial⟩

theorem pkcs87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaPkcs8.from_pkcs8_87 :=
  ⟨havx, h, hm, he, Unit, alg87, oid87, set87, impl87.pk, gen87, load87, empty, trivial⟩

theorem fromSeed87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_87_returns :=
  ⟨havx, h, hm, he, Unit, _, alg87, set87, impl87.pk, gen87, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem generate87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_87_returns := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨havx, h, hm, he, Unit, _, alg87, set87, impl87.pk, gen87, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSecret87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_87_returns :=
  ⟨havx, h, hm, he, Unit, _, p87, set87, impl87.pk, gen87, load87, empty, trivial⟩

theorem verifyMu87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_mu_87 := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  exact ⟨havx, h, hm, Unit, _, _, _, p87, set87, minBounds, empty, c, hc _, Array.repeat 64#usize 0#u8,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internal87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_87 := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨havx, h, hm, Unit, _, _, _, p87, set87, minBounds, empty, c, hc _, [], mu, hmu,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internalReturns87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_87_returns := by
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨havx, h, hm, Unit, _, _, _, p87, set87, empty, c, hc _, [], mu, hmu, empty, trivial⟩

theorem verify87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_87 := by
  obtain ⟨key, hk, ho⟩ := publicKey p87
  exact ⟨havx, h, hm, he, Unit, _, _, alg87, set87, impl87, key, hk.2.1, ho, minBounds,
    empty, empty, empty, false, fun _ _ => Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem verifyReturns87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_87_returns := by
  obtain ⟨key, hk, ho⟩ := publicKey p87
  exact ⟨havx, h, hm, he, Unit, _, _, alg87, set87, impl87, key, hk.2.1, ho, empty, empty, empty, trivial⟩

theorem streamSafe87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% mldsa87_stream_verify_panic_free := by
  obtain ⟨key, hk, ho⟩ := publicKey p87
  exact ⟨havx, h, hm, he, Unit, _, _, alg87, set87, impl87, key, hk.2.1, ho, empty, [], empty, trivial⟩

theorem newKey (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaApi.new_spec :=
  ⟨h, he, Unit, _, _, _, alg44, impl44.pk, empty, trivial⟩

theorem spkiPanicFree (h : RunsSha3) (he : PublicEntry) : hypotheses_of% mldsa_public_key_from_spki_panic_free :=
  ⟨h, he, Unit, _, _, _, alg44, impl44.pk, rind.der.mlDsa44Oid, ⟨_, rfl, rfl⟩, empty, trivial⟩

private abbrev pk44 := Array.repeat 1312#usize 0#u8
private abbrev spkiBytes := rind.der.encSpki ((rind.der.mlDsa44Oid, none), pk44.val)

private theorem spkiRead : (rind.der.readSpki spkiBytes).isSome := by decide +kernel

theorem loadsDer : hypotheses_of% MlDsaSpki.loads_der := by
  let parsed := (rind.der.readSpki spkiBytes).get spkiRead
  have hn : parsed.1.2.isNone := by unfold parsed; decide +kernel
  have hp : parsed.1.2 = none := Option.isNone_iff_eq_none.mp hn
  have hl : parsed.2.length = (1312#usize).val := by unfold parsed; decide +kernel
  obtain ⟨c, _, hc⟩ := expansion_cache_new
  obtain ⟨tr, ht⟩ := hash64 (bv parsed.2)
  let key : MlDsaSpki.Key Unit 1312#usize 2560#usize 2420#usize := ⟨Array.from parsed.2 hl, ⟨tr, c⟩⟩
  refine ⟨Unit, _, _, _, parsed.1.1, spkiBytes, key, ?_, trivial⟩
  have hd : rind.der.decodeSpki [parsed.1.1] none spkiBytes = some parsed.2 := by
    have hr : rind.der.readSpki spkiBytes = some parsed := (Option.some_get spkiRead).symm
    rw [rind.der.decodeSpki, hr]
    simp only [hp, List.mem_singleton, and_self, ↓reduceIte]
  simp only [MlDsaSpki.Loads, hd, hl, ↓reduceIte]
  exact ⟨key, rfl, by simp only [key, Array.from_val], ht, hc⟩

theorem holdsVerifies : hypotheses_of% MlDsaSpki.holds_verifies := by
  obtain ⟨key, hk, _⟩ := publicKey p44
  exact ⟨Unit, _, _, _, _, key, hk, p44, trivial⟩

theorem streamVerify (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaStream.verify_mu := by
  obtain ⟨key, hk, _⟩ := publicKey p44
  exact ⟨Unit, _, _, _, alg44, key, empty, [], empty, h, he, impl44, hk.2.1, by decide, trivial⟩

theorem streamEq (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaStream.verify_eq := by
  obtain ⟨key, hk, _⟩ := publicKey p44
  exact ⟨Unit, _, _, _, alg44, key, empty, [], empty, h, he, impl44, hk.2.1, empty, rfl, by decide, trivial⟩

theorem wrongLength (h : RunsSha3) : hypotheses_of% MlDsaStream.wrong_length := by
  obtain ⟨key, _, _⟩ := publicKey p44
  exact ⟨Unit, _, _, _, alg44, ⟨⟨none, Array.repeat 2560#usize 0#u8, none⟩, key⟩, key,
    (Array.repeat 256#usize 0#u8).to_slice, h, by simp [Slice.length], trivial⟩


attribute [local irreducible] keyGenInternal

private abbrev seed := Array.repeat 32#usize 0#u8
private theorem bufferLength (n : Usize) : (Array.repeat n 0#u8).to_slice.length = n.val := by
  simp [Slice.length]

private abbrev polys (k : Usize) := (Array.repeat k (Array.repeat 256#usize 0#i32)).to_slice

private theorem seedEq : bv seed.val = rind.witness.mlDsa.seed := by
  simp [bv, seed, rind.witness.mlDsa.seed]

private abbrev longCtx := (Array.repeat 256#usize 0#u8).to_slice
private theorem invalidContext : formatMessage (bv longCtx.val) (bv empty.val) = none := by
  simp [formatMessage, bv, longCtx]

private theorem seed44 : ∃ pk sk, keyGenInternal mlDsa44 minBounds (bv seed.val) = some (pk, sk) := by
  rw [seedEq]
  exact rind.witness.mlDsa.key44

theorem keygen44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaKeygen.keygen_44 := by
  obtain ⟨pk, sk, hg⟩ := seed44
  exact ⟨havx, h, hm, Unit, _, _, _, p44, set44, seed, (Array.repeat 1312#usize 0#u8).to_slice,
    (Array.repeat 2560#usize 0#u8).to_slice, polys 28#usize, bufferLength _, bufferLength _,
    by simp [polys, Slice.length], minBounds, pk, sk, hg, trivial⟩

theorem seeded44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_44 := by
  obtain ⟨pk, sk, hg⟩ := seed44
  exact ⟨havx, h, hm, he, Unit, _, alg44, set44, impl44.pk, gen44, seed.to_slice, minBounds, pk, sk, hg, trivial⟩

private theorem valid44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    ∃ (kp : high.signature.ml_dsa.KeyPair Unit (Bytes 1312#usize) (Bytes 2560#usize) (Bytes 2420#usize)), ∃ pk sk,
      MlDsaStream.Valid kp mlDsa44 minBounds (some (bv seed.val)) pk sk := by
  obtain ⟨pk, sk, hg⟩ := seed44
  obtain ⟨_, hr⟩ := WP.spec_exists (MlDsaKeyPair.from_seed_44 havx h hm he alg44 set44 impl44.pk gen44
    seed.to_slice minBounds pk sk hg)
  obtain ⟨kp, _, hex⟩ := hr.1 (by simp [Slice.length, seed])
  exact ⟨kp, pk, sk, MlDsaStream.valid_of_expanded hg hex⟩

theorem generateExact44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_44 := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨pk, sk, _⟩ := seed44
  exact ⟨havx, h, hm, he, Unit, _, alg44, set44, impl44.pk, gen44, r, out, getrandom.fill_length hr, hr,
    pk, sk, trivial⟩

theorem loadSecret44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_44 := by
  obtain ⟨kp, _, _, hv⟩ := valid44 havx h hm he
  obtain ⟨A, ha⟩ := hv.matrix
  exact ⟨havx, h, hm, he, Unit, _, p44, set44, impl44.pk, gen44, load44, kp.pair.secret_key.to_slice,
    minBounds, A, by rw [Array.val_to_slice, hv.signs.1]; exact ha, trivial⟩

theorem signMuReturns44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaSignFips.sign_mu_44_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid44 havx h hm he
  obtain ⟨hs, ex, _, hold⟩ := hv.signs
  exact ⟨havx, h, hm, Unit, _, _, _, p44, set44, minBounds, kp.pair.secret_key.to_slice, by simp [Slice.length],
    ex, by rw [Array.val_to_slice, hs]; exact hold, by rw [Array.val_to_slice, hs]; exact hv.matrix,
    Array.repeat 64#usize 0#u8, seed, polys 16#usize, by simp [polys, Slice.length],
    (Array.repeat 2420#usize 0#u8).to_slice, bufferLength _, trivial⟩

theorem signMuExact44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaSignFips.sign_mu_44 := by
  obtain ⟨havx, runs, m, X, pk, sk, sig, p, hp, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, _⟩ :=
    signMuReturns44 havx h hm he
  exact ⟨havx, runs, m, X, pk, sk, sig, p, hp, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, none, trivial⟩

private theorem signer44 : IsSign p44 16#usize := sign _ _ (bytesOk 2420#usize)

theorem signReturns44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_44_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid44 havx h hm he
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨havx, h, hm, he, Unit, alg44, set44, gen44, signer44, kp, minBounds, sk, hv.signs, hv.matrix,
    r, out, getrandom.fill_length hr, hr, empty, empty, trivial⟩

theorem signContext44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_44 := by
  obtain ⟨kp, _, sk, hv⟩ := valid44 havx h hm he
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨havx, h, hm, he, Unit, alg44, set44, gen44, signer44, kp, minBounds, by decide, sk, hv.signs,
    r, out, getrandom.fill_length hr, hr, longCtx, empty, none, ?_, trivial⟩
  simp only [invalidContext, reduceCtorEq, false_implies, implies_true]

private theorem seed65 : ∃ pk sk, keyGenInternal mlDsa65 minBounds (bv seed.val) = some (pk, sk) := by
  rw [seedEq]
  exact rind.witness.mlDsa.key65

theorem keygen65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaKeygen.keygen_65 := by
  obtain ⟨pk, sk, hg⟩ := seed65
  exact ⟨havx, h, hm, Unit, _, _, _, p65, set65, seed, (Array.repeat 1952#usize 0#u8).to_slice,
    (Array.repeat 4032#usize 0#u8).to_slice, polys 47#usize, bufferLength _, bufferLength _,
    by simp [polys, Slice.length], minBounds, pk, sk, hg, trivial⟩

theorem seeded65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_65 := by
  obtain ⟨pk, sk, hg⟩ := seed65
  exact ⟨havx, h, hm, he, Unit, _, alg65, set65, impl65.pk, gen65, seed.to_slice, minBounds, pk, sk, hg, trivial⟩

private theorem valid65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    ∃ (kp : high.signature.ml_dsa.KeyPair Unit (Bytes 1952#usize) (Bytes 4032#usize) (Bytes 3309#usize)), ∃ pk sk,
      MlDsaStream.Valid kp mlDsa65 minBounds (some (bv seed.val)) pk sk := by
  obtain ⟨pk, sk, hg⟩ := seed65
  obtain ⟨_, hr⟩ := WP.spec_exists (MlDsaKeyPair.from_seed_65 havx h hm he alg65 set65 impl65.pk gen65
    seed.to_slice minBounds pk sk hg)
  obtain ⟨kp, _, hex⟩ := hr.1 (by simp [Slice.length, seed])
  exact ⟨kp, pk, sk, MlDsaStream.valid_of_expanded hg hex⟩

theorem generateExact65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_65 := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨pk, sk, _⟩ := seed65
  exact ⟨havx, h, hm, he, Unit, _, alg65, set65, impl65.pk, gen65, r, out, getrandom.fill_length hr, hr,
    pk, sk, trivial⟩

theorem loadSecret65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_65 := by
  obtain ⟨kp, _, _, hv⟩ := valid65 havx h hm he
  obtain ⟨A, ha⟩ := hv.matrix
  exact ⟨havx, h, hm, he, Unit, _, p65, set65, impl65.pk, gen65, load65, kp.pair.secret_key.to_slice,
    minBounds, A, by rw [Array.val_to_slice, hv.signs.1]; exact ha, trivial⟩

theorem signMuReturns65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaSignFips.sign_mu_65_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid65 havx h hm he
  obtain ⟨hs, ex, _, hold⟩ := hv.signs
  exact ⟨havx, h, hm, Unit, _, _, _, p65, set65, minBounds, kp.pair.secret_key.to_slice, by simp [Slice.length],
    ex, by rw [Array.val_to_slice, hs]; exact hold, by rw [Array.val_to_slice, hs]; exact hv.matrix,
    Array.repeat 64#usize 0#u8, seed, polys 22#usize, by simp [polys, Slice.length],
    (Array.repeat 3309#usize 0#u8).to_slice, bufferLength _, trivial⟩

theorem signMuExact65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaSignFips.sign_mu_65 := by
  obtain ⟨havx, runs, m, X, pk, sk, sig, p, hp, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, _⟩ :=
    signMuReturns65 havx h hm he
  exact ⟨havx, runs, m, X, pk, sk, sig, p, hp, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, none, trivial⟩

private theorem signer65 : IsSign p65 22#usize := sign _ _ (bytesOk 3309#usize)

theorem signReturns65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_65_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid65 havx h hm he
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨havx, h, hm, he, Unit, alg65, set65, gen65, signer65, kp, minBounds, sk, hv.signs, hv.matrix,
    r, out, getrandom.fill_length hr, hr, empty, empty, trivial⟩

theorem signContext65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_65 := by
  obtain ⟨kp, _, sk, hv⟩ := valid65 havx h hm he
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨havx, h, hm, he, Unit, alg65, set65, gen65, signer65, kp, minBounds, by decide, sk, hv.signs,
    r, out, getrandom.fill_length hr, hr, longCtx, empty, none, ?_, trivial⟩
  simp only [invalidContext, reduceCtorEq, false_implies, implies_true]

private theorem seed87 : ∃ pk sk, keyGenInternal mlDsa87 minBounds (bv seed.val) = some (pk, sk) := by
  rw [seedEq]
  exact rind.witness.mlDsa.key87

theorem keygen87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaKeygen.keygen_87 := by
  obtain ⟨pk, sk, hg⟩ := seed87
  exact ⟨havx, h, hm, Unit, _, _, _, p87, set87, seed, (Array.repeat 2592#usize 0#u8).to_slice,
    (Array.repeat 4896#usize 0#u8).to_slice, polys 79#usize, bufferLength _, bufferLength _,
    by simp [polys, Slice.length], minBounds, pk, sk, hg, trivial⟩

theorem seeded87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_87 := by
  obtain ⟨pk, sk, hg⟩ := seed87
  exact ⟨havx, h, hm, he, Unit, _, alg87, set87, impl87.pk, gen87, seed.to_slice, minBounds, pk, sk, hg, trivial⟩

private theorem valid87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    ∃ (kp : high.signature.ml_dsa.KeyPair Unit (Bytes 2592#usize) (Bytes 4896#usize) (Bytes 4627#usize)), ∃ pk sk,
      MlDsaStream.Valid kp mlDsa87 minBounds (some (bv seed.val)) pk sk := by
  obtain ⟨pk, sk, hg⟩ := seed87
  obtain ⟨_, hr⟩ := WP.spec_exists (MlDsaKeyPair.from_seed_87 havx h hm he alg87 set87 impl87.pk gen87
    seed.to_slice minBounds pk sk hg)
  obtain ⟨kp, _, hex⟩ := hr.1 (by simp [Slice.length, seed])
  exact ⟨kp, pk, sk, MlDsaStream.valid_of_expanded hg hex⟩

theorem generateExact87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_87 := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨pk, sk, _⟩ := seed87
  exact ⟨havx, h, hm, he, Unit, _, alg87, set87, impl87.pk, gen87, r, out, getrandom.fill_length hr, hr,
    pk, sk, trivial⟩

theorem loadSecret87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_87 := by
  obtain ⟨kp, _, _, hv⟩ := valid87 havx h hm he
  obtain ⟨A, ha⟩ := hv.matrix
  exact ⟨havx, h, hm, he, Unit, _, p87, set87, impl87.pk, gen87, load87, kp.pair.secret_key.to_slice,
    minBounds, A, by rw [Array.val_to_slice, hv.signs.1]; exact ha, trivial⟩

theorem signMuReturns87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaSignFips.sign_mu_87_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid87 havx h hm he
  obtain ⟨hs, ex, _, hold⟩ := hv.signs
  exact ⟨havx, h, hm, Unit, _, _, _, p87, set87, minBounds, kp.pair.secret_key.to_slice, by simp [Slice.length],
    ex, by rw [Array.val_to_slice, hs]; exact hold, by rw [Array.val_to_slice, hs]; exact hv.matrix,
    Array.repeat 64#usize 0#u8, seed, polys 30#usize, by simp [polys, Slice.length],
    (Array.repeat 4627#usize 0#u8).to_slice, bufferLength _, trivial⟩

theorem signMuExact87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaSignFips.sign_mu_87 := by
  obtain ⟨havx, runs, m, X, pk, sk, sig, p, hp, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, _⟩ :=
    signMuReturns87 havx h hm he
  exact ⟨havx, runs, m, X, pk, sk, sig, p, hp, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, none, trivial⟩

private theorem signer87 : IsSign p87 30#usize := sign _ _ (bytesOk 4627#usize)

theorem signReturns87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_87_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid87 havx h hm he
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨havx, h, hm, he, Unit, alg87, set87, gen87, signer87, kp, minBounds, sk, hv.signs, hv.matrix,
    r, out, getrandom.fill_length hr, hr, empty, empty, trivial⟩

theorem signContext87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_87 := by
  obtain ⟨kp, _, sk, hv⟩ := valid87 havx h hm he
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨havx, h, hm, he, Unit, alg87, set87, gen87, signer87, kp, minBounds, by decide, sk, hv.signs,
    r, out, getrandom.fill_length hr, hr, longCtx, empty, none, ?_, trivial⟩
  simp only [invalidContext, reduceCtorEq, false_implies, implies_true]

theorem loadsKey : hypotheses_of% MlDsaLoad.keyGen_loads := by
  obtain ⟨pk, sk, hg⟩ := seed44
  exact ⟨mlDsa44, minBounds, by decide, bv seed.val, pk, sk, hg, trivial⟩

theorem streamSign (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaStream.sign_mu := by
  obtain ⟨kp, pk, sk, hv⟩ := valid44 havx h hm he
  exact ⟨Unit, _, _, _, alg44, kp, empty, [], h, he, _, _, _, pk, sk, hv, by decide, trivial⟩

theorem streamSignEq (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaStream.sign_eq := by
  obtain ⟨kp, pk, sk, hv⟩ := valid44 havx h hm he
  exact ⟨Unit, _, _, _, alg44, kp, empty, [], h, he, gen44, by decide, _, _, _, pk, sk, hv,
    empty, rfl, by decide, trivial⟩

end rind.x86_64.witness.dsa
