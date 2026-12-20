module
public import Rind.PanicFree
public import Rind.X86_64.MlDsaSpki
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.mldsa

namespace rind.x86_64

/-! ## ML-DSA -/

section
open rind.spec.mldsa rind.x86_64.mldsa MlDsaVerify MlDsaVerifyFips MlDsaApi

theorem mldsa_public_key_new_panic_free (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} {n : Usize} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) SK Sig)
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst) (bytes : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.new P bytes) :=
  .of_spec (MlDsaApi.new_spec h hent P hB bytes)

theorem mldsa_public_key_from_spki_panic_free (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X : Type} {n m s : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (oid : rind.der.high.asn1.ObjectId) (ho : MlDsaPkcs8.HasOid P (ok oid)) (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.from_spki P der) :=
  .of_spec (MlDsaSpki.from_spki_spec h hent P hB oid ho der)

theorem mldsa44_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1312#usize) SK Sig)
    (hP : Is44 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 1312#usize) SK Sig)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify P key ctx msg sig) :=
  .of_dspec (verify_44_returns h hmcdt hent P hP hI key htr hown ctx msg sig)

theorem mldsa65_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1952#usize) SK Sig)
    (hP : Is65 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 1952#usize) SK Sig)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify P key ctx msg sig) :=
  .of_dspec (verify_65_returns h hmcdt hent P hP hI key htr hown ctx msg sig)

theorem mldsa87_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 2592#usize) SK Sig)
    (hP : Is87 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 2592#usize) SK Sig)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify P key ctx msg sig) :=
  .of_dspec (verify_87_returns h hmcdt hent P hP hI key htr hown ctx msg sig)

/-- ML-DSA-44 streaming verification never panics, even when the chunks
together exceed the length of a single slice. -/
theorem mldsa44_stream_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X : Type} {m s : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1312#usize) (Std.Array U8 m) (Std.Array U8 s))
    (hP : Is44 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 1312#usize) (Std.Array U8 m) (Std.Array U8 s))
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice)
    (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8) :
    PanicFree (MlDsaStream.verify P key ctx chunks sig) := by
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨M', μ, -, hμ, hv⟩ := MlDsaStream.verify_mu P key ctx chunks sig h hent hI htr hc
    rw [hv]
    exact .of_dspec (verify_internal_44_returns h hmcdt P.midmldsaParamsInst hP
      key.bytes.to_slice key.key.expanded hown M' μ (by rw [Std.Array.val_to_slice]; exact hμ) sig)
  · rw [MlDsaStream.verify_wrong_length P key ctx chunks sig h (by omega)]
    exact .of_spec (P := fun _ => True) ((WP.spec_ok _).2 trivial)

/-- ML-DSA-65 streaming verification never panics, even when the chunks
together exceed the length of a single slice. -/
theorem mldsa65_stream_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X : Type} {m s : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1952#usize) (Std.Array U8 m) (Std.Array U8 s))
    (hP : Is65 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 1952#usize) (Std.Array U8 m) (Std.Array U8 s))
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice)
    (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8) :
    PanicFree (MlDsaStream.verify P key ctx chunks sig) := by
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨M', μ, -, hμ, hv⟩ := MlDsaStream.verify_mu P key ctx chunks sig h hent hI htr hc
    rw [hv]
    exact .of_dspec (verify_internal_65_returns h hmcdt P.midmldsaParamsInst hP
      key.bytes.to_slice key.key.expanded hown M' μ (by rw [Std.Array.val_to_slice]; exact hμ) sig)
  · rw [MlDsaStream.verify_wrong_length P key ctx chunks sig h (by omega)]
    exact .of_spec (P := fun _ => True) ((WP.spec_ok _).2 trivial)

/-- ML-DSA-87 streaming verification never panics, even when the chunks
together exceed the length of a single slice. -/
theorem mldsa87_stream_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X : Type} {m s : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 2592#usize) (Std.Array U8 m) (Std.Array U8 s))
    (hP : Is87 P.midmldsaParamsInst) (hI : IsImpl P.midmldsaParamsInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 2592#usize) (Std.Array U8 m) (Std.Array U8 s))
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned P.midmldsaParamsInst key.key.expanded key.bytes.to_slice)
    (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8) :
    PanicFree (MlDsaStream.verify P key ctx chunks sig) := by
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨M', μ, -, hμ, hv⟩ := MlDsaStream.verify_mu P key ctx chunks sig h hent hI htr hc
    rw [hv]
    exact .of_dspec (verify_internal_87_returns h hmcdt P.midmldsaParamsInst hP
      key.bytes.to_slice key.key.expanded hown M' μ (by rw [Std.Array.val_to_slice]; exact hμ) sig)
  · rw [MlDsaStream.verify_wrong_length P key ctx chunks sig h (by omega)]
    exact .of_spec (P := fun _ => True) ((WP.spec_ok _).2 trivial)

end

section
open rind.spec.mldsa MlDsaLoad MlDsaKeyPair MlDsaApi MlDsaKeygen MlDsaVerifyFips

theorem mldsa44_from_secret_key_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize) Sig)
    (hP : Is44 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key P sk) :=
  .of_dspec (from_secret_key_44_returns h hmcdt hent P hP hpk hI hL sk)

theorem mldsa65_from_secret_key_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize) Sig)
    (hP : Is65 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key P sk) :=
  .of_dspec (from_secret_key_65_returns h hmcdt hent P hP hpk hI hL sk)

theorem mldsa87_from_secret_key_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} (P : mid.mldsa.Params X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize) Sig)
    (hP : Is87 P) (hpk : IsBytes P.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hL : IsLoad P)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key P sk) :=
  .of_dspec (from_secret_key_87_returns h hmcdt hent P hP hpk hI hL sk)

/-- `KeyPair::from_pkcs8` never panics, whatever the DER: it returns, or
diverges only where key sampling would. -/
theorem mldsa44_from_pkcs8_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize)
      (Std.Array U8 2420#usize))
    (ho : MlDsaPkcs8.HasOid P rind.der.high.asn1.oid.id_ml_dsa_44)
    (hP : Is44 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst) (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.KeyPair.from_pkcs8 P der) :=
  .of_dspec (MlDsaPkcs8.from_pkcs8_44 h hmcdt hent P ho hP hpk hI hL der).1

/-- `KeyPair::from_pkcs8` never panics, whatever the DER: it returns, or
diverges only where key sampling would. -/
theorem mldsa65_from_pkcs8_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize)
      (Std.Array U8 3309#usize))
    (ho : MlDsaPkcs8.HasOid P rind.der.high.asn1.oid.id_ml_dsa_65)
    (hP : Is65 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst) (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.KeyPair.from_pkcs8 P der) :=
  .of_dspec (MlDsaPkcs8.from_pkcs8_65 h hmcdt hent P ho hP hpk hI hL der).1

/-- `KeyPair::from_pkcs8` never panics, whatever the DER: it returns, or
diverges only where key sampling would. -/
theorem mldsa87_from_pkcs8_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize)
      (Std.Array U8 4627#usize))
    (ho : MlDsaPkcs8.HasOid P rind.der.high.asn1.oid.id_ml_dsa_87)
    (hP : Is87 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst) (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.KeyPair.from_pkcs8 P der) :=
  .of_dspec (MlDsaPkcs8.from_pkcs8_87 h hmcdt hent P ho hP hpk hI hL der).1

end

end rind.x86_64
