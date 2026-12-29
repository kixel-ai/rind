module
public import Rind.X86_64.MlDsaExpand
public import Rind.Der.Oid
@[expose] public section

/-!
# ML-DSA's parameter sets on x86_64

`ParameterSet`'s impls for ML-DSA-44, -65 and -87, as Aeneas translates them
(`p44`, `p65`, `p87`), and what the other ML-DSA proofs read of them: the
constants (`IsSet`), each array's `ByteArray` impl (`IsBytes`), the four
operations (`IsKeygen`, `IsLoad`, `IsSign`, `IsImpl`), and the OID
(`HasOid`). Lemmas that hold for any parameter set take these as hypotheses.
Here they are proved of the three impls, so the theorems about ML-DSA-44, -65
and -87 assume nothing about them.
-/

open Aeneas Aeneas.Std Result

namespace rind.x86_64

open rind.x86_64.mldsa

namespace MlDsaParams

/-! ## What the proofs read of a parameter set -/

/-- `P`'s constants, and the trait's defaults for those it derives. -/
structure IsSet {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L TAU OM CT : Usize) (ETA G2 : I32) (bits : U32) : Prop where
  K : P.K = ok K
  L : P.L = ok L
  ETA : P.ETA = ok ETA
  TAU : P.TAU = ok TAU
  GAMMA1_BITS : P.GAMMA1_BITS = ok bits
  GAMMA2 : P.GAMMA2 = ok G2
  OMEGA : P.OMEGA = ok OM
  CTILDE_LEN : P.CTILDE_LEN = ok CT
  BETA : P.BETA = mid.mldsa.Params.BETA.default P
  GAMMA1 : P.GAMMA1 = mid.mldsa.Params.GAMMA1.default P
  Z_PACKED : P.Z_PACKED = mid.mldsa.Params.Z_PACKED.default P
  W1_PACKED : P.W1_PACKED = mid.mldsa.Params.W1_PACKED.default P
  ETA_PACKED : P.ETA_PACKED = mid.mldsa.Params.ETA_PACKED.default P

/-- `inst` is `[u8; n]`'s `ByteArray` impl: zeroed is every byte zero, and
its slices are the array's. -/
structure IsBytes {n : Usize} (inst : mid.util.ByteArray (Std.Array U8 n)) : Prop where
  zeroed : inst.zeroed = ok (Std.Array.repeat n 0#u8)
  as_ref : inst.coreconvertAsRefSelfSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 n
  as_mut : inst.coreconvertAsMutSelfSliceU8Inst = Array.Insts.CoreConvertAsMutSlice U8 n

/-- `P`'s public key is an array of `n` bytes, and its `verify` is
`verify_internal` of the key's cache. -/
structure IsImpl {X SK Sig : Type} {n : Usize} (P : mid.mldsa.Operations X (Std.Array U8 n) SK Sig) :
    Prop where
  pk : IsBytes P.ParamsInst.utilByteArrayPublicKeyInst
  verify : ∀ key pk mu sig,
    P.verify () key pk mu sig = mid.mldsa.verify_internal P.ParamsInst pk key.expanded mu sig

/-- `P`'s private key is an array of bytes, and its `keygen` is `keygen` over
the key's polynomials. -/
structure IsKeygen {X Sig : Type} {n m : Usize}
    (P : mid.mldsa.Operations X (Std.Array U8 n) (Std.Array U8 m) Sig) : Prop where
  sk : IsBytes P.ParamsInst.utilByteArraySecretKeyInst
  keygen : ∀ seed pk sk polys, P.keygen () seed pk sk polys = do
    let (s, back) ← mid.mldsa.Polys.polys_mut polys
    let (pk1, sk1, s1) ← mid.mldsa.keygen P.ParamsInst seed pk sk s
    ok (pk1, sk1, back s1)

/-- `P`'s `public_key_from_secret` is `public_key_from_secret` over the key's
polynomials. -/
structure IsLoad {X Sig : Type} {n m : Usize}
    (P : mid.mldsa.Operations X (Std.Array U8 n) (Std.Array U8 m) Sig) : Prop where
  load : ∀ sk pk polys, P.public_key_from_secret () sk pk polys = do
    let (s, back) ← mid.mldsa.Polys.polys_mut polys
    let (b, pk1, s1) ← mid.mldsa.public_key_from_secret P.ParamsInst sk pk s
    ok (b, pk1, back s1)

/-- `P`'s signature is an array of bytes, and its `sign` is `sign_internal`
over the key's polynomials and `scr` fresh ones, into a zeroed signature. The
impls take `scr = 2L + K`. -/
structure IsSign {X : Type} {n m s : Usize}
    (P : mid.mldsa.Operations X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)) (K scr : Usize) :
    Prop where
  sig : IsBytes P.ParamsInst.utilByteArraySignatureInst
  sign : ∀ sk expanded mu rnd, P.sign () sk expanded mu rnd = do
    let signature ← P.ParamsInst.utilByteArraySignatureInst.zeroed
    let scratch := Std.Array.repeat scr low.generic.mldsa_poly.MldsaPoly.ZERO
    let e ← mid.mldsa.Polys.polys expanded
    let (sc, _) ← lift (Std.Array.to_slice_mut scratch)
    let (sg, back) ← P.ParamsInst.utilByteArraySignatureInst.coreconvertAsMutSelfSliceU8Inst.as_mut signature
    let (r, _, sg1) ← mid.mldsa.sign_internal K P.ParamsInst sk e mu rnd sc sg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue _ => ok (.Ok (back sg1))
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Std.Array U8 s)
        (core.convert.FromSame error.Error) residual

/-- `P`'s OID is `oid`. -/
def HasOid {X PK SK Sig : Type} (P : high.signature.ml_dsa.ParameterSet X PK SK Sig)
    (oid : rind.der.high.asn1.ObjectId) : Prop :=
  ∃ a, P.ALGORITHM = ok a ∧ oid = oidToDer a.oid

/-- `[u8; n]`'s translated `ByteArray` impl. -/
theorem isBytes (n : Usize) : IsBytes (ArrayU8LEN.Insts.RindMidUtilByteArray n) := ⟨rfl, rfl, rfl⟩

/-! ## ML-DSA-44, -65, and -87 -/

/-- ML-DSA-44's: `K = 4, L = 4, ETA = 2, TAU = 39, GAMMA1 = 2^17,
GAMMA2 = (Q - 1) / 88, OMEGA = 80, LAMBDA = 128`. -/
abbrev Is44 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) : Prop :=
  IsSet P 4#usize 4#usize 39#usize 80#usize 32#usize 2#i32 95232#i32 17#u32

/-- ML-DSA-65's: `K = 6, L = 5, ETA = 4, TAU = 49, GAMMA1 = 2^19,
GAMMA2 = (Q - 1) / 32, OMEGA = 55, LAMBDA = 192`. -/
abbrev Is65 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) : Prop :=
  IsSet P 6#usize 5#usize 49#usize 55#usize 48#usize 4#i32 261888#i32 19#u32

/-- ML-DSA-87's: `K = 8, L = 7, ETA = 2, TAU = 60, GAMMA1 = 2^19,
GAMMA2 = (Q - 1) / 32, OMEGA = 75, LAMBDA = 256`. -/
abbrev Is87 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) : Prop :=
  IsSet P 8#usize 7#usize 60#usize 75#usize 64#usize 2#i32 261888#i32 19#u32

/-- ML-DSA-44's `ParameterSet` impl. -/
abbrev p44 := mid.mldsa.MlDsa44.Insts.RindHighSignatureMl_dsaParameterSetArrayU81312ArrayU82560ArrayU82420
/-- ML-DSA-65's `ParameterSet` impl. -/
abbrev p65 := mid.mldsa.MlDsa65.Insts.RindHighSignatureMl_dsaParameterSetArrayU81952ArrayU84032ArrayU83309
/-- ML-DSA-87's `ParameterSet` impl. -/
abbrev p87 := mid.mldsa.MlDsa87.Insts.RindHighSignatureMl_dsaParameterSetArrayU82592ArrayU84896ArrayU84627

/-- ML-DSA-44's `Operations` impl. -/
abbrev ops44 := p44.midmldsaOperationsInst
/-- ML-DSA-65's `Operations` impl. -/
abbrev ops65 := p65.midmldsaOperationsInst
/-- ML-DSA-87's `Operations` impl. -/
abbrev ops87 := p87.midmldsaOperationsInst

/-- ML-DSA-44's `Params` impl. -/
abbrev params44 := ops44.ParamsInst
/-- ML-DSA-65's `Params` impl. -/
abbrev params65 := ops65.ParamsInst
/-- ML-DSA-87's `Params` impl. -/
abbrev params87 := ops87.ParamsInst

/-- ML-DSA-44's public key. -/
abbrev Public44 := mid.mldsa.PublicKey mid.mldsa.MlDsa44 (Std.Array U8 1312#usize) (Std.Array U8 2560#usize)
  (Std.Array U8 2420#usize)
/-- ML-DSA-44's key pair. -/
abbrev Pair44 := high.signature.ml_dsa.KeyPair mid.mldsa.MlDsa44 (Std.Array U8 1312#usize)
  (Std.Array U8 2560#usize) (Std.Array U8 2420#usize)
/-- ML-DSA-65's public key. -/
abbrev Public65 := mid.mldsa.PublicKey mid.mldsa.MlDsa65 (Std.Array U8 1952#usize) (Std.Array U8 4032#usize)
  (Std.Array U8 3309#usize)
/-- ML-DSA-65's key pair. -/
abbrev Pair65 := high.signature.ml_dsa.KeyPair mid.mldsa.MlDsa65 (Std.Array U8 1952#usize)
  (Std.Array U8 4032#usize) (Std.Array U8 3309#usize)
/-- ML-DSA-87's public key. -/
abbrev Public87 := mid.mldsa.PublicKey mid.mldsa.MlDsa87 (Std.Array U8 2592#usize) (Std.Array U8 4896#usize)
  (Std.Array U8 4627#usize)
/-- ML-DSA-87's key pair. -/
abbrev Pair87 := high.signature.ml_dsa.KeyPair mid.mldsa.MlDsa87 (Std.Array U8 2592#usize)
  (Std.Array U8 4896#usize) (Std.Array U8 4627#usize)

/-- `GAMMA2`, `(Q - 1) / d`. -/
private theorem gamma2 (d v : I32) (h : (d.val = 88 ∧ v.val = 95232) ∨ (d.val = 32 ∧ v.val = 261888)) :
    (do let i ← mid.mldsa.Q - 1#i32; i / d) = ok v := by
  have : (do let i ← mid.mldsa.Q - 1#i32; i / d) ⦃ r => r = v ⦄ := by
    simp only [global_simps]
    step as ⟨i, hi⟩
    have hd : d.val ≠ 0 := by omega
    step as ⟨r, hr⟩
    apply IScalar.eq_of_val_eq
    rw [hr, hi]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rfl
  obtain ⟨_, hr, rfl⟩ := eq_ok_of_spec this
  exact hr

/-- `CTILDE_LEN`, `LAMBDA / 4`. -/
private theorem ctilde (l v : Usize) (h : l.val / 4 = v.val) : l / 4#usize = ok v := by
  have : l / 4#usize ⦃ r => r = v ⦄ := by
    step as ⟨r, hr⟩
    exact UScalar.eq_of_val_eq (by rw [hr, ← h])
  obtain ⟨_, hr, rfl⟩ := eq_ok_of_spec this
  exact hr

theorem set44 : Is44 params44 := by
  constructor
  case GAMMA2 => with_unfolding_all exact gamma2 88#i32 _ (.inl ⟨rfl, rfl⟩)
  case CTILDE_LEN =>
    have h := ctilde 128#usize 32#usize (by simp)
    with_unfolding_all exact h
  all_goals with_unfolding_all rfl
theorem set65 : Is65 params65 := by
  constructor
  case GAMMA2 => with_unfolding_all exact gamma2 32#i32 _ (.inr ⟨rfl, rfl⟩)
  case CTILDE_LEN =>
    have h := ctilde 192#usize 48#usize (by simp)
    with_unfolding_all exact h
  all_goals with_unfolding_all rfl
theorem set87 : Is87 params87 := by
  constructor
  case GAMMA2 => with_unfolding_all exact gamma2 32#i32 _ (.inr ⟨rfl, rfl⟩)
  case CTILDE_LEN =>
    have h := ctilde 256#usize 64#usize (by simp)
    with_unfolding_all exact h
  all_goals with_unfolding_all rfl

theorem impl44 : IsImpl ops44 := ⟨isBytes _, fun _ _ _ _ => rfl⟩
theorem impl65 : IsImpl ops65 := ⟨isBytes _, fun _ _ _ _ => rfl⟩
theorem impl87 : IsImpl ops87 := ⟨isBytes _, fun _ _ _ _ => rfl⟩

theorem gen44 : IsKeygen ops44 := ⟨isBytes _, fun _ _ _ _ => rfl⟩
theorem gen65 : IsKeygen ops65 := ⟨isBytes _, fun _ _ _ _ => rfl⟩
theorem gen87 : IsKeygen ops87 := ⟨isBytes _, fun _ _ _ _ => rfl⟩

theorem load44 : IsLoad ops44 := ⟨fun _ _ _ => rfl⟩
theorem load65 : IsLoad ops65 := ⟨fun _ _ _ => rfl⟩
theorem load87 : IsLoad ops87 := ⟨fun _ _ _ => rfl⟩

theorem sign44 : IsSign ops44 4#usize 12#usize := ⟨isBytes _, fun _ _ _ _ => rfl⟩
theorem sign65 : IsSign ops65 6#usize 16#usize := ⟨isBytes _, fun _ _ _ _ => rfl⟩
theorem sign87 : IsSign ops87 8#usize 22#usize := ⟨isBytes _, fun _ _ _ _ => rfl⟩

theorem oid44 : HasOid p44 rind.der.mlDsa44Oid := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_44_spec
  simp [HasOid, global_simps, high.asn1.oid.id_ml_dsa_44, he, oidToDer, oidOfDer]
theorem oid65 : HasOid p65 rind.der.mlDsa65Oid := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_65_spec
  simp [HasOid, global_simps, high.asn1.oid.id_ml_dsa_65, he, oidToDer, oidOfDer]
theorem oid87 : HasOid p87 rind.der.mlDsa87Oid := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_87_spec
  simp [HasOid, global_simps, high.asn1.oid.id_ml_dsa_87, he, oidToDer, oidOfDer]

/-! ## All three at once -/

/-- The three parameter sets, for a theorem that holds of each. -/
inductive Suite where
  | s44 | s65 | s87

/-- The set's marker type. -/
abbrev Suite.Marker : Suite → Type
  | .s44 => mid.mldsa.MlDsa44 | .s65 => mid.mldsa.MlDsa65 | .s87 => mid.mldsa.MlDsa87

/-- Its public key's length. -/
abbrev Suite.pk : Suite → Usize
  | .s44 => 1312#usize | .s65 => 1952#usize | .s87 => 2592#usize

/-- Its private key's length. -/
abbrev Suite.sk : Suite → Usize
  | .s44 => 2560#usize | .s65 => 4032#usize | .s87 => 4896#usize

/-- Its signature's length. -/
abbrev Suite.sig : Suite → Usize
  | .s44 => 2420#usize | .s65 => 3309#usize | .s87 => 4627#usize

/-- Its `ParameterSet` impl. -/
abbrev Suite.api : (S : Suite) → high.signature.ml_dsa.ParameterSet S.Marker (Std.Array U8 S.pk)
    (Std.Array U8 S.sk) (Std.Array U8 S.sig)
  | .s44 => p44 | .s65 => p65 | .s87 => p87

/-- Its public key. -/
abbrev Suite.Public (S : Suite) := mid.mldsa.PublicKey S.Marker (Std.Array U8 S.pk) (Std.Array U8 S.sk)
  (Std.Array U8 S.sig)

/-- Its key pair. -/
abbrev Suite.Pair (S : Suite) := high.signature.ml_dsa.KeyPair S.Marker (Std.Array U8 S.pk)
  (Std.Array U8 S.sk) (Std.Array U8 S.sig)

/-- Its OID. -/
abbrev Suite.oid : Suite → rind.der.high.asn1.ObjectId
  | .s44 => rind.der.mlDsa44Oid | .s65 => rind.der.mlDsa65Oid | .s87 => rind.der.mlDsa87Oid

theorem Suite.impl : (S : Suite) → IsImpl S.api.midmldsaOperationsInst
  | .s44 => impl44 | .s65 => impl65 | .s87 => impl87

theorem Suite.gen : (S : Suite) → IsKeygen S.api.midmldsaOperationsInst
  | .s44 => gen44 | .s65 => gen65 | .s87 => gen87

theorem Suite.hasOid : (S : Suite) → HasOid S.api S.oid
  | .s44 => oid44 | .s65 => oid65 | .s87 => oid87

end MlDsaParams

end rind.x86_64
