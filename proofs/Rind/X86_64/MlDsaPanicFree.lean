module
public import Rind.PanicFree
public import Rind.X86_64.MlDsaSpki
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.mldsa

namespace rind.x86_64

/-! ## ML-DSA -/

section
open rind.spec.mldsa rind.x86_64.mldsa MlDsaParams MlDsaVerify MlDsaVerifyFips MlDsaApi

theorem mldsa_public_key_new_panic_free (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (S : Suite) (bytes : Slice U8) : PanicFree (high.signature.ml_dsa.PublicKey.new S.api bytes) :=
  .of_spec (MlDsaApi.new_spec h hent S.api S.impl.pk bytes)

theorem mldsa_public_key_from_spki_panic_free (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (S : Suite) (der : Slice U8) : PanicFree (high.signature.ml_dsa.PublicKey.from_spki S.api der) :=
  .of_spec (MlDsaSpki.from_spki_spec h hent S.api S.impl.pk _ S.hasOid der)

theorem mldsa44_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public44)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params44 key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify p44 key ctx msg sig) :=
  .of_dspec (verify_44_returns h hmcdt hent key htr hown ctx msg sig)

theorem mldsa65_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public65)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params65 key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify p65 key ctx msg sig) :=
  .of_dspec (verify_65_returns h hmcdt hent key htr hown ctx msg sig)

theorem mldsa87_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public87)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params87 key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    PanicFree (high.signature.ml_dsa.PublicKey.verify p87 key ctx msg sig) :=
  .of_dspec (verify_87_returns h hmcdt hent key htr hown ctx msg sig)

/-- ML-DSA-44 streaming verification never panics, even when the chunks
together exceed the length of a single slice. -/
theorem mldsa44_stream_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public44)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params44 key.key.expanded key.bytes.to_slice)
    (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8) :
    PanicFree (MlDsaStream.verify p44 key ctx chunks sig) := by
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨M', μ, -, hμ, hv⟩ := MlDsaStream.verify_mu .s44 key ctx chunks sig h hent htr hc
    rw [hv]
    exact .of_dspec (verify_internal_44_returns h hmcdt
      key.bytes.to_slice key.key.expanded hown M' μ (by rw [Std.Array.val_to_slice]; exact hμ) sig)
  · rw [MlDsaStream.verify_wrong_length p44 key ctx chunks sig h (by omega)]
    exact .of_spec (P := fun _ => True) ((WP.spec_ok _).2 trivial)

/-- ML-DSA-65 streaming verification never panics, even when the chunks
together exceed the length of a single slice. -/
theorem mldsa65_stream_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public65)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params65 key.key.expanded key.bytes.to_slice)
    (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8) :
    PanicFree (MlDsaStream.verify p65 key ctx chunks sig) := by
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨M', μ, -, hμ, hv⟩ := MlDsaStream.verify_mu .s65 key ctx chunks sig h hent htr hc
    rw [hv]
    exact .of_dspec (verify_internal_65_returns h hmcdt
      key.bytes.to_slice key.key.expanded hown M' μ (by rw [Std.Array.val_to_slice]; exact hμ) sig)
  · rw [MlDsaStream.verify_wrong_length p65 key ctx chunks sig h (by omega)]
    exact .of_spec (P := fun _ => True) ((WP.spec_ok _).2 trivial)

/-- ML-DSA-87 streaming verification never panics, even when the chunks
together exceed the length of a single slice. -/
theorem mldsa87_stream_verify_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public87)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params87 key.key.expanded key.bytes.to_slice)
    (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8) :
    PanicFree (MlDsaStream.verify p87 key ctx chunks sig) := by
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨M', μ, -, hμ, hv⟩ := MlDsaStream.verify_mu .s87 key ctx chunks sig h hent htr hc
    rw [hv]
    exact .of_dspec (verify_internal_87_returns h hmcdt
      key.bytes.to_slice key.key.expanded hown M' μ (by rw [Std.Array.val_to_slice]; exact hμ) sig)
  · rw [MlDsaStream.verify_wrong_length p87 key ctx chunks sig h (by omega)]
    exact .of_spec (P := fun _ => True) ((WP.spec_ok _).2 trivial)

end

section
open rind.spec.mldsa MlDsaParams MlDsaLoad MlDsaKeyPair MlDsaApi MlDsaKeygen MlDsaVerifyFips

theorem mldsa44_from_secret_key_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key ops44 sk) :=
  .of_dspec (from_secret_key_44_returns h hmcdt hent sk)

theorem mldsa65_from_secret_key_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key ops65 sk) :=
  .of_dspec (from_secret_key_65_returns h hmcdt hent sk)

theorem mldsa87_from_secret_key_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (sk : Slice U8) :
    PanicFree (mid.mldsa.KeyPair.from_secret_key ops87 sk) :=
  .of_dspec (from_secret_key_87_returns h hmcdt hent sk)

/-- `KeyPair::from_pkcs8` never panics, whatever the DER: it returns, or
diverges only where key sampling would. -/
theorem mldsa44_from_pkcs8_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.KeyPair.from_pkcs8 p44 der) :=
  .of_dspec (MlDsaPkcs8.from_pkcs8_44 h hmcdt hent der).1

/-- `KeyPair::from_pkcs8` never panics, whatever the DER: it returns, or
diverges only where key sampling would. -/
theorem mldsa65_from_pkcs8_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.KeyPair.from_pkcs8 p65 der) :=
  .of_dspec (MlDsaPkcs8.from_pkcs8_65 h hmcdt hent der).1

/-- `KeyPair::from_pkcs8` never panics, whatever the DER: it returns, or
diverges only where key sampling would. -/
theorem mldsa87_from_pkcs8_panic_free (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (der : Slice U8) :
    PanicFree (high.signature.ml_dsa.KeyPair.from_pkcs8 p87 der) :=
  .of_dspec (MlDsaPkcs8.from_pkcs8_87 h hmcdt hent der).1

end

end rind.x86_64
