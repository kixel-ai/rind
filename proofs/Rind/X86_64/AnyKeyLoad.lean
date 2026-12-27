module
public import Rind.Der.PanicFree
public import Rind.X86_64.AnyKey.Funs
public import Rind.X86_64.PanicFree
public import Rind.X86_64.Ed25519Keys
public import Rind.X86_64.SlhDsaKeys
@[expose] public section

/-!
# Loading a PKCS#8 key of any type

`rind::KeyPair::from_pkcs8`, as Aeneas translates it: it reads the type of key
the document names, then runs that type's own loader on the same document. No
document makes it panic.

The translation has every Cargo feature on, so it reaches all fifteen ML-DSA
and SLH-DSA parameter sets; `ClassicalKeyLoad` covers a build with neither.
Theirs are the sets' own translated impls, whose constants this checks against
FIPS 204's and 205's. ML-DSA's operations on each set are opaque in the
translation (UPSTREAM.md, "Aeneas cannot translate an impl whose methods use
the impl"), so the theorem takes what they do as premises: `IsKeygen` and
`IsLoad`, that each runs `mid::mldsa`'s generic routine at its own set, as
`params!` writes them.
-/

open Aeneas Aeneas.Std Result rind.spec
noncomputable section
namespace rind.x86_64.anyKey

open rind.x86_64.anykey rind.x86_64.mldsa rind.x86_64.slhdsa
open rind.spec.mldsa MlDsaLoad MlDsaKeyPair MlDsaApi MlDsaKeygen MlDsaVerifyFips

/-! ## The parameter sets -/

/-- `GAMMA2`, `(Q - 1) / d` as Rust computes it. -/
private theorem gamma2 (d v : Std.I32) (h0 : d.val ≠ 0) (h : v.val = Int.tdiv 8380416 d.val ∧ d.val ≠ -1) :
    (do let i ← 8380417#i32 - 1#i32; i / d) = ok v := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, (do let i ← 8380417#i32 - 1#i32; i / d) = ok r ∧ r = v := by
    apply spec_eq_ok
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    scalar_tac
  exact hr

/-- ML-DSA-44's impl. -/
abbrev MlDsa44P := mid.mldsa.MlDsa44.Insts.RindHighSignatureMl_dsaParameterSetArrayU81312ArrayU82560ArrayU82420
/-- ML-DSA-65's impl. -/
abbrev MlDsa65P := mid.mldsa.MlDsa65.Insts.RindHighSignatureMl_dsaParameterSetArrayU81952ArrayU84032ArrayU83309
/-- ML-DSA-87's impl. -/
abbrev MlDsa87P := mid.mldsa.MlDsa87.Insts.RindHighSignatureMl_dsaParameterSetArrayU82592ArrayU84896ArrayU84627

private theorem oid44 : MlDsaPkcs8.HasOid MlDsa44P rind.der.high.asn1.oid.id_ml_dsa_44 := by
  obtain ⟨o, ho, -⟩ := spec_eq_ok rind.der.id_ml_dsa_44_spec
  exact ⟨⟨toStr "ML-DSA-44", oidOfDer o⟩, by simp [global_simps, high.asn1.oid.id_ml_dsa_44, ho], ho⟩

private theorem set44 : Is44 MlDsa44P.midmldsaParamsInst := by
  constructor <;> first | with_unfolding_all rfl | (simp only [global_simps]; exact gamma2 _ _ (by decide) (by decide))

private theorem oid65 : MlDsaPkcs8.HasOid MlDsa65P rind.der.high.asn1.oid.id_ml_dsa_65 := by
  obtain ⟨o, ho, -⟩ := spec_eq_ok rind.der.id_ml_dsa_65_spec
  exact ⟨⟨toStr "ML-DSA-65", oidOfDer o⟩, by simp [global_simps, high.asn1.oid.id_ml_dsa_65, ho], ho⟩

private theorem set65 : Is65 MlDsa65P.midmldsaParamsInst := by
  constructor <;> first | with_unfolding_all rfl | (simp only [global_simps]; exact gamma2 _ _ (by decide) (by decide))

private theorem oid87 : MlDsaPkcs8.HasOid MlDsa87P rind.der.high.asn1.oid.id_ml_dsa_87 := by
  obtain ⟨o, ho, -⟩ := spec_eq_ok rind.der.id_ml_dsa_87_spec
  exact ⟨⟨toStr "ML-DSA-87", oidOfDer o⟩, by simp [global_simps, high.asn1.oid.id_ml_dsa_87, ho], ho⟩

private theorem set87 : Is87 MlDsa87P.midmldsaParamsInst := by
  constructor <;> first | with_unfolding_all rfl | (simp only [global_simps]; exact gamma2 _ _ (by decide) (by decide))

private theorem bytes (n : Usize) : IsBytes (ArrayU8LEN.Insts.RindMidUtilByteArray n) := ⟨rfl, rfl, rfl⟩

private theorem slhBytes (n : Usize) : SlhDsaApi.IsBytes (ArrayU8LEN.Insts.RindMidUtilByteArray n) :=
  ⟨rfl, rfl, rfl⟩

/-- `Consts` of a set's translated impl: the constants it writes, and those
`Params` derives from them. -/
local macro "slh_consts" : tactic => `(tactic| (
  constructor
  · simp [global_simps] <;> decide
  all_goals
    refine spec_eq_ok ?_
    simp only [global_simps, bind_ok]
    step*
    all_goals simp_all [global_simps]
    all_goals decide))

/-- A set's ALGORITHM is built: its OID returns. -/
local macro "slh_alg" h:term:max oid:ident : tactic => `(tactic| (
  obtain ⟨o, ho⟩ := $h
  simp [global_simps, $oid:ident, ho]))

private theorem sha2_128s : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaSha2_128s.Insts.RindHighSignatureSlh_dsaParameterSetArrayU832ArrayU864.midslhdsaParamsInst
    rind.spec.slhdsa.sha2_128s := by slh_consts

private theorem sha2_128f : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaSha2_128f.Insts.RindHighSignatureSlh_dsaParameterSetArrayU832ArrayU864.midslhdsaParamsInst
    rind.spec.slhdsa.sha2_128f := by slh_consts

private theorem sha2_192s : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaSha2_192s.Insts.RindHighSignatureSlh_dsaParameterSetArrayU848ArrayU896.midslhdsaParamsInst
    rind.spec.slhdsa.sha2_192s := by slh_consts

private theorem sha2_192f : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaSha2_192f.Insts.RindHighSignatureSlh_dsaParameterSetArrayU848ArrayU896.midslhdsaParamsInst
    rind.spec.slhdsa.sha2_192f := by slh_consts

private theorem sha2_256s : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaSha2_256s.Insts.RindHighSignatureSlh_dsaParameterSetArrayU864ArrayU8128.midslhdsaParamsInst
    rind.spec.slhdsa.sha2_256s := by slh_consts

private theorem sha2_256f : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaSha2_256f.Insts.RindHighSignatureSlh_dsaParameterSetArrayU864ArrayU8128.midslhdsaParamsInst
    rind.spec.slhdsa.sha2_256f := by slh_consts

private theorem shake_128s : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaShake128s.Insts.RindHighSignatureSlh_dsaParameterSetArrayU832ArrayU864.midslhdsaParamsInst
    rind.spec.slhdsa.shake_128s := by slh_consts

private theorem shake_128f : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaShake128f.Insts.RindHighSignatureSlh_dsaParameterSetArrayU832ArrayU864.midslhdsaParamsInst
    rind.spec.slhdsa.shake_128f := by slh_consts

private theorem shake_192s : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaShake192s.Insts.RindHighSignatureSlh_dsaParameterSetArrayU848ArrayU896.midslhdsaParamsInst
    rind.spec.slhdsa.shake_192s := by slh_consts

private theorem shake_192f : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaShake192f.Insts.RindHighSignatureSlh_dsaParameterSetArrayU848ArrayU896.midslhdsaParamsInst
    rind.spec.slhdsa.shake_192f := by slh_consts

private theorem shake_256s : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaShake256s.Insts.RindHighSignatureSlh_dsaParameterSetArrayU864ArrayU8128.midslhdsaParamsInst
    rind.spec.slhdsa.shake_256s := by slh_consts

private theorem shake_256f : SlhDsaApi.Consts
    mid.slhdsa.SlhDsaShake256f.Insts.RindHighSignatureSlh_dsaParameterSetArrayU864ArrayU8128.midslhdsaParamsInst
    rind.spec.slhdsa.shake_256f := by slh_consts

/-! ## The loader -/

private theorem loaded {α β : Type} {r : Result (core.result.Result α error.Error)}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) α →
      Result (core.result.Result β error.Error)} (h : PanicFree r)
    (hok : ∀ a, ∃ b, k (.Continue a) = ok b) (herr : ∀ e, ∃ b, k (.Break (.Err e)) = ok b) :
    PanicFree (do
      let r ← r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf) := by
  cases r with
  | vis i f =>
    cases i with
    | fail e => exact False.elim (h e (by rw [fail_eq_vis]; congr 1; funext x; exact PEmpty.elim x))
  | div => intro e; simp
  | ret r =>
    rcases r with a | e
    · obtain ⟨b, hb⟩ := hok a
      intro e; simp [core.result.Result.Insts.CoreOpsTry.branch, hb]
    · obtain ⟨b, hb⟩ := herr e
      intro e; simp [core.result.Result.Insts.CoreOpsTry.branch, hb]

/-- What follows a type's own loader returns, wrapping its key or its error. -/
local macro "load_with " h:term : tactic => `(tactic|
  exact loaded $h (fun _ => by first | exact ⟨_, rfl⟩ | simp [high.signature.any.Boxed.new]) fun e => ⟨.Err e, by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]⟩)

/-- `KeyPair::from_pkcs8` never panics, whatever `der` holds. -/
theorem from_pkcs8_panic_free (h : Runs) (h256 : RunsP256) (h384 : RunsP384) (held : Held)
    (hi : ∃ o, CurveIfma o) (hr : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hb : Sha256Blocks) (h5 : RunsSha512) (hg : SlhDsaGlue.Glue)
    (hk44 : IsKeygen MlDsa44P.midmldsaParamsInst) (hl44 : IsLoad MlDsa44P.midmldsaParamsInst)
    (hk65 : IsKeygen MlDsa65P.midmldsaParamsInst) (hl65 : IsLoad MlDsa65P.midmldsaParamsInst)
    (hk87 : IsKeygen MlDsa87P.midmldsaParamsInst) (hl87 : IsLoad MlDsa87P.midmldsaParamsInst)
    (der : Slice U8) : PanicFree (high.signature.any.KeyPair.from_pkcs8 der) := by
  obtain ⟨_, he⟩ := h.1
  obtain ⟨r, hkt⟩ := rind.der.key_type_ok der
  unfold high.signature.any.KeyPair.from_pkcs8 high.signature.any.key_type
  simp only [he, hkt, bind_ok]
  rcases r with t | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    unfold high.signature.any.KeyPair.load
    cases t <;> dsimp only [keyTypeOfDer]
    case EcdsaP256 => load_with p256_signing_pkcs8_panic_free _ (by simp [global_simps]) h h256 held der
    case EcdsaP384 => load_with p384_signing_pkcs8_panic_free _ (by simp [global_simps]) h h384 held der
    case EcdsaP521 => load_with p521_signing_pkcs8_panic_free _ (by simp [global_simps]) h held der
    case Ed25519 =>
      obtain ⟨_ | t, ht⟩ := hi
      · load_with ed25519_pkcs8_panic_free h h5 ht der
      · load_with ed25519_pkcs8_ifma_panic_free h ht der
    case Rsa => load_with rsa_key_pair_from_pkcs8_panic_free h held hr hl der
    case MlDsa44 =>
      load_with mldsa44_from_pkcs8_panic_free h3 hmcdt h.1 MlDsa44P oid44 set44 (bytes _) hk44 hl44 der
    case MlDsa65 =>
      load_with mldsa65_from_pkcs8_panic_free h3 hmcdt h.1 MlDsa65P oid65 set65 (bytes _) hk65 hl65 der
    case MlDsa87 =>
      load_with mldsa87_from_pkcs8_panic_free h3 hmcdt h.1 MlDsa87P oid87 set87 (bytes _) hk87 hl87 der
    case SlhDsaSha2_128s =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.sha2_128s (by simp [rind.spec.slhdsa.all])
        sha2_128s hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_sha2_128s_ok high.asn1.oid.id_slh_dsa_sha2_128s) der
    case SlhDsaSha2_128f =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.sha2_128f (by simp [rind.spec.slhdsa.all])
        sha2_128f hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_sha2_128f_ok high.asn1.oid.id_slh_dsa_sha2_128f) der
    case SlhDsaSha2_192s =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.sha2_192s (by simp [rind.spec.slhdsa.all])
        sha2_192s hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_sha2_192s_ok high.asn1.oid.id_slh_dsa_sha2_192s) der
    case SlhDsaSha2_192f =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.sha2_192f (by simp [rind.spec.slhdsa.all])
        sha2_192f hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_sha2_192f_ok high.asn1.oid.id_slh_dsa_sha2_192f) der
    case SlhDsaSha2_256s =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.sha2_256s (by simp [rind.spec.slhdsa.all])
        sha2_256s hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_sha2_256s_ok high.asn1.oid.id_slh_dsa_sha2_256s) der
    case SlhDsaSha2_256f =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.sha2_256f (by simp [rind.spec.slhdsa.all])
        sha2_256f hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_sha2_256f_ok high.asn1.oid.id_slh_dsa_sha2_256f) der
    case SlhDsaShake128s =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.shake_128s (by simp [rind.spec.slhdsa.all])
        shake_128s hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_shake_128s_ok high.asn1.oid.id_slh_dsa_shake_128s) der
    case SlhDsaShake128f =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.shake_128f (by simp [rind.spec.slhdsa.all])
        shake_128f hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_shake_128f_ok high.asn1.oid.id_slh_dsa_shake_128f) der
    case SlhDsaShake192s =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.shake_192s (by simp [rind.spec.slhdsa.all])
        shake_192s hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_shake_192s_ok high.asn1.oid.id_slh_dsa_shake_192s) der
    case SlhDsaShake192f =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.shake_192f (by simp [rind.spec.slhdsa.all])
        shake_192f hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_shake_192f_ok high.asn1.oid.id_slh_dsa_shake_192f) der
    case SlhDsaShake256s =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.shake_256s (by simp [rind.spec.slhdsa.all])
        shake_256s hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_shake_256s_ok high.asn1.oid.id_slh_dsa_shake_256s) der
    case SlhDsaShake256f =>
      load_with SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 _ rind.spec.slhdsa.shake_256f (by simp [rind.spec.slhdsa.all])
        shake_256f hg (slhBytes _) rfl (slhBytes _) rfl (by slh_alg rind.der.id_slh_dsa_shake_256f_ok high.asn1.oid.id_slh_dsa_shake_256f) der
  · intro e
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

end rind.x86_64.anyKey
