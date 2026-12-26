module
public import Rind.X86_64.AnyKeyLoad
public import Rind.X86_64.MlDsaApiWitnesses
public import Rind.X86_64.SlhDsaWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
noncomputable section
namespace rind.x86_64.witness

/-!
The loader's translation leaves ML-DSA's operations on each parameter set
opaque, so the witness pins the two it runs to what `params!` writes for them:
`mid::mldsa`'s generic routine at the set, over the lent polynomials. That
routine reads only the set's constants, never the operation being pinned.
-/

open rind.x86_64.anykey rind.x86_64.mldsa anyKey

/-- `MlDsa44`'s `Params::keygen`. -/
def mldsa44Keygen : mid.mldsa.Internal → Array U8 32#usize → Slice U8 → Slice U8 → mid.mldsa.Polys →
    Result (Slice U8 × Slice U8 × mid.mldsa.Polys) := fun _ seed pk sk polys => do
  let (s, back) ← mid.mldsa.Polys.polys_mut polys
  let (pk1, sk1, s1) ← mid.mldsa.keygen MlDsa44P.midmldsaParamsInst seed pk sk s
  ok (pk1, sk1, back s1)

/-- `MlDsa44`'s `Params::public_key_from_secret`. -/
def mldsa44Load : mid.mldsa.Internal → Slice U8 → Slice U8 → mid.mldsa.Polys →
    Result (Bool × Slice U8 × mid.mldsa.Polys) := fun _ sk pk polys => do
  let (s, back) ← mid.mldsa.Polys.polys_mut polys
  let (b, pk1, s1) ← mid.mldsa.public_key_from_secret MlDsa44P.midmldsaParamsInst sk pk s
  ok (b, pk1, back s1)

/-- `MlDsa65`'s `Params::keygen`. -/
def mldsa65Keygen : mid.mldsa.Internal → Array U8 32#usize → Slice U8 → Slice U8 → mid.mldsa.Polys →
    Result (Slice U8 × Slice U8 × mid.mldsa.Polys) := fun _ seed pk sk polys => do
  let (s, back) ← mid.mldsa.Polys.polys_mut polys
  let (pk1, sk1, s1) ← mid.mldsa.keygen MlDsa65P.midmldsaParamsInst seed pk sk s
  ok (pk1, sk1, back s1)

/-- `MlDsa65`'s `Params::public_key_from_secret`. -/
def mldsa65Load : mid.mldsa.Internal → Slice U8 → Slice U8 → mid.mldsa.Polys →
    Result (Bool × Slice U8 × mid.mldsa.Polys) := fun _ sk pk polys => do
  let (s, back) ← mid.mldsa.Polys.polys_mut polys
  let (b, pk1, s1) ← mid.mldsa.public_key_from_secret MlDsa65P.midmldsaParamsInst sk pk s
  ok (b, pk1, back s1)

/-- `MlDsa87`'s `Params::keygen`. -/
def mldsa87Keygen : mid.mldsa.Internal → Array U8 32#usize → Slice U8 → Slice U8 → mid.mldsa.Polys →
    Result (Slice U8 × Slice U8 × mid.mldsa.Polys) := fun _ seed pk sk polys => do
  let (s, back) ← mid.mldsa.Polys.polys_mut polys
  let (pk1, sk1, s1) ← mid.mldsa.keygen MlDsa87P.midmldsaParamsInst seed pk sk s
  ok (pk1, sk1, back s1)

/-- `MlDsa87`'s `Params::public_key_from_secret`. -/
def mldsa87Load : mid.mldsa.Internal → Slice U8 → Slice U8 → mid.mldsa.Polys →
    Result (Bool × Slice U8 × mid.mldsa.Polys) := fun _ sk pk polys => do
  let (s, back) ← mid.mldsa.Polys.polys_mut polys
  let (b, pk1, s1) ← mid.mldsa.public_key_from_secret MlDsa87P.midmldsaParamsInst sk pk s
  ok (b, pk1, back s1)

theorem anyKeyLoad (h : Runs) (h256 : RunsP256) (h384 : RunsP384)
    (hi : NoCurveIfma) (hr : IfmaCheckReturns) (hl : LinuxBuild)
    (h3 : RunsSha3) (hm : dsa.Mcdt) (hc : slh.Checks) (h5 : RunsSha512)
    (hk44 : mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.keygen = mldsa44Keygen)
    (hl44 : mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.public_key_from_secret = mldsa44Load)
    (hk65 : mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.keygen = mldsa65Keygen)
    (hl65 : mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.public_key_from_secret = mldsa65Load)
    (hk87 : mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.keygen = mldsa87Keygen)
    (hl87 : mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.public_key_from_secret = mldsa87Load) :
    hypotheses_of% anyKey.from_pkcs8_panic_free := by
  obtain ⟨hb, _, _, _, _, _, _, _, _, _, _, glue, _⟩ := slh.pkcs8 hc h5 h3
  exact ⟨h, h256, h384, h5.held, ⟨none, hi⟩, hr, fun _ _ _ => hl, h3, hm, hb, h5, glue,
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => congrFun (congrFun (congrFun (congrFun (congrFun hk44 _) _) _) _) _⟩,
    ⟨fun _ _ _ => congrFun (congrFun (congrFun (congrFun hl44 _) _) _) _⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => congrFun (congrFun (congrFun (congrFun (congrFun hk65 _) _) _) _) _⟩,
    ⟨fun _ _ _ => congrFun (congrFun (congrFun (congrFun hl65 _) _) _) _⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => congrFun (congrFun (congrFun (congrFun (congrFun hk87 _) _) _) _) _⟩,
    ⟨fun _ _ _ => congrFun (congrFun (congrFun (congrFun hl87 _) _) _) _⟩,
    (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

end rind.x86_64.witness
