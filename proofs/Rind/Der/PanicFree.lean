module
public import Rind.Der.Keys
public import Rind.PanicFree
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# DER readers never panic

The DER readers every target links, `Keys.lean`'s key containers and
`EcdsaSig.lean`'s signatures, are total on every byte slice, so each is
`PanicFree` for every input, the algorithm list and parameters included.
-/

namespace rind.der

theorem ecdsa_sig_from_bytes_panic_free (b : Slice U8) :
    PanicFree (high.asn1.Type.from_bytes.default
      high.asn1.pkix.EcdsaSigValue.Insts.RindHighAsn1Type b) :=
  .of_spec (from_bytes_spec b)

theorem der_to_fixed_panic_free (sig fixed : Slice U8) (L : Nat) (hL : fixed.length = 2 * L) :
    PanicFree (high.ecdsa.der_to_fixed sig fixed) :=
  .of_spec (der_to_fixed_spec sig fixed L hL)

theorem decode_rsa_public_key_panic_free (der : Slice U8) :
    PanicFree (high.asn1.decode_key high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type der) :=
  .of_spec (decode_rsa_public_key_spec der)

theorem pkcs8_decode_panic_free (slice : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    PanicFree (high.pkcs8.Key.decode slice algorithms parameters) :=
  .of_spec (pkcs8_decode_spec slice algorithms parameters)

theorem sec1_decode_panic_free (der : Slice U8) (curve : high.asn1.ObjectId) :
    PanicFree (high.sec1.decode der curve) :=
  .of_spec (sec1_decode_spec der curve)

theorem sec1_decode_pkcs8_panic_free (der : Slice U8) (curve : high.asn1.ObjectId) :
    PanicFree (high.sec1.decode_pkcs8 der curve) :=
  .of_spec (sec1_decode_pkcs8_spec der curve)

theorem spki_decode_panic_free (der : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    PanicFree (high.spki.decode der algorithms parameters) :=
  .of_spec (spki_decode_spec der algorithms parameters)

theorem pkcs1_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.pkcs1_components bytes) :=
  .of_spec (pkcs1_components_spec bytes)

theorem spki_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.spki_components bytes) :=
  .of_spec (spki_components_spec bytes)

theorem private_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.private_components bytes) :=
  .of_spec (private_components_spec bytes)

theorem pkcs8_private_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.pkcs8_private_components bytes) :=
  .of_spec (pkcs8_private_components_spec bytes)

/-! ## The type of key a PKCS#8 document names -/

/-- An OID whose arcs encode in at most 16 bytes is built, whatever it names. -/
private theorem oid_ok (n : Usize) (l : List Usize) (h : l.length = n.val) {c : List U8}
    (hc : oidEnc (l.map (·.val)) = c) (hcl : c.length ≤ 16)
    (h0 : ∀ a b rest, l = a :: b :: rest → a.val % 256 * 40 + b.val % 256 < 256) :
    ∃ o, (do let s ← lift (Array.to_slice (Array.make n l h)); high.asn1.ObjectId.from_path s) = ok o := by
  obtain ⟨o, ho, -⟩ := spec_eq_ok (oid_const_spec n l h c hc hcl h0)
  exact ⟨o, ho⟩

theorem id_slh_dsa_sha2_128s_ok : ∃ o, high.asn1.oid.id_slh_dsa_sha2_128s = ok o := by
  unfold high.asn1.oid.id_slh_dsa_sha2_128s
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_sha2_128f_ok : ∃ o, high.asn1.oid.id_slh_dsa_sha2_128f = ok o := by
  unfold high.asn1.oid.id_slh_dsa_sha2_128f
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_sha2_192s_ok : ∃ o, high.asn1.oid.id_slh_dsa_sha2_192s = ok o := by
  unfold high.asn1.oid.id_slh_dsa_sha2_192s
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_sha2_192f_ok : ∃ o, high.asn1.oid.id_slh_dsa_sha2_192f = ok o := by
  unfold high.asn1.oid.id_slh_dsa_sha2_192f
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_sha2_256s_ok : ∃ o, high.asn1.oid.id_slh_dsa_sha2_256s = ok o := by
  unfold high.asn1.oid.id_slh_dsa_sha2_256s
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_sha2_256f_ok : ∃ o, high.asn1.oid.id_slh_dsa_sha2_256f = ok o := by
  unfold high.asn1.oid.id_slh_dsa_sha2_256f
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_shake_128s_ok : ∃ o, high.asn1.oid.id_slh_dsa_shake_128s = ok o := by
  unfold high.asn1.oid.id_slh_dsa_shake_128s
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_shake_128f_ok : ∃ o, high.asn1.oid.id_slh_dsa_shake_128f = ok o := by
  unfold high.asn1.oid.id_slh_dsa_shake_128f
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_shake_192s_ok : ∃ o, high.asn1.oid.id_slh_dsa_shake_192s = ok o := by
  unfold high.asn1.oid.id_slh_dsa_shake_192s
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_shake_192f_ok : ∃ o, high.asn1.oid.id_slh_dsa_shake_192f = ok o := by
  unfold high.asn1.oid.id_slh_dsa_shake_192f
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_shake_256s_ok : ∃ o, high.asn1.oid.id_slh_dsa_shake_256s = ok o := by
  unfold high.asn1.oid.id_slh_dsa_shake_256s
  exact oid_ok _ _ _ rfl (by decide) (by simp)

theorem id_slh_dsa_shake_256f_ok : ∃ o, high.asn1.oid.id_slh_dsa_shake_256f = ok o := by
  unfold high.asn1.oid.id_slh_dsa_shake_256f
  exact oid_ok _ _ _ rfl (by decide) (by simp)

private theorem oid_eq_ok (a b : high.asn1.ObjectId) :
    high.asn1.ObjectId.Insts.CoreCmpPartialEqObjectId.eq a b = ok (decide (a = b)) := by
  obtain ⟨_, h, rfl⟩ := spec_eq_ok (oid_eq_spec a b)
  exact h

private theorem is_one_of_ok (o : high.asn1.ObjectId) (s : Slice high.asn1.ObjectId) :
    high.asn1.ObjectId.is_one_of o s = ok (decide (o ∈ s.val)) := by
  obtain ⟨_, h, rfl⟩ := spec_eq_ok (is_one_of_spec o s.val s rfl)
  exact h

private theorem ite_ok {α : Type} {c : Prop} [Decidable c] {x y : Result α} (hx : ∃ r, x = ok r)
    (hy : ∃ r, y = ok r) : ∃ r, (if c then x else y) = ok r := by
  split <;> assumption

private theorem rejected_ok (e : error.KeyFormatError) :
    ∃ r : core.result.Result high.signature.any.KeyType error.Error, (do
      let e ← core.convert.IntoFrom.into error.Error.Insts.CoreConvertFromKeyFormatError e
      ok (core.result.Result.Err e)) = ok r := by
  simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]

private theorem post_quantum_ok (id : high.asn1.ObjectId) : ∃ r, high.signature.any.post_quantum id = ok r := by
  unfold high.signature.any.post_quantum
  obtain ⟨_, h44, -⟩ := spec_eq_ok id_ml_dsa_44_spec
  obtain ⟨_, h65, -⟩ := spec_eq_ok id_ml_dsa_65_spec
  obtain ⟨_, h87, -⟩ := spec_eq_ok id_ml_dsa_87_spec
  obtain ⟨_, h0⟩ := id_slh_dsa_sha2_128s_ok
  obtain ⟨_, h1⟩ := id_slh_dsa_sha2_128f_ok
  obtain ⟨_, h2⟩ := id_slh_dsa_sha2_192s_ok
  obtain ⟨_, h3⟩ := id_slh_dsa_sha2_192f_ok
  obtain ⟨_, h4⟩ := id_slh_dsa_sha2_256s_ok
  obtain ⟨_, h5⟩ := id_slh_dsa_sha2_256f_ok
  obtain ⟨_, h6⟩ := id_slh_dsa_shake_128s_ok
  obtain ⟨_, h7⟩ := id_slh_dsa_shake_128f_ok
  obtain ⟨_, h8⟩ := id_slh_dsa_shake_192s_ok
  obtain ⟨_, h9⟩ := id_slh_dsa_shake_192f_ok
  obtain ⟨_, h10⟩ := id_slh_dsa_shake_256s_ok
  obtain ⟨_, h11⟩ := id_slh_dsa_shake_256f_ok
  simp only [h44, h65, h87, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, oid_eq_ok, bind_ok]
  repeat' refine ite_ok ⟨_, rfl⟩ ?_
  exact rejected_ok _

private theorem ecdsa_type_ok (curve : high.asn1.ObjectId) :
    ∃ r, high.signature.any.ecdsa_type curve = ok r := by
  unfold high.signature.any.ecdsa_type
  obtain ⟨_, h256, -⟩ := spec_eq_ok id_prime256v1_spec
  obtain ⟨_, h384, -⟩ := spec_eq_ok secp384r1_spec
  obtain ⟨_, h521, -⟩ := spec_eq_ok secp521r1_spec
  simp only [h256, h384, h521, oid_eq_ok, bind_ok]
  repeat' refine ite_ok ⟨_, rfl⟩ ?_
  exact rejected_ok _

/-- Naming the type of key pair a document holds returns, whatever the
document. -/
theorem key_type_ok (der : Slice U8) : ∃ r, high.signature.any.key_type der = ok r := by
  obtain ⟨r, hr, -⟩ := spec_eq_ok (decode_key_reads high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type
    readOakT oakV der rfl (oak_parse_spec _))
  unfold high.signature.any.key_type
  obtain ⟨_, hec, -⟩ := spec_eq_ok id_ecPublicKey_spec
  obtain ⟨_, hed, -⟩ := spec_eq_ok id_ed25519_spec
  obtain ⟨_, hrsa, -⟩ := spec_eq_ok rsaEncryption_spec
  obtain ⟨_, hoaep, -⟩ := spec_eq_ok id_RSAES_OAEP_spec
  obtain ⟨_, hea, -⟩ := spec_eq_ok id_ea_rsa_spec
  obtain ⟨_, hx, -⟩ := spec_eq_ok id_X25519_spec
  simp only [hr, bind_ok]
  rcases r with key | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, hec, hed, hrsa, hoaep, hea, hx, oid_eq_ok,
      is_one_of_ok, lift, bind_ok]
    refine ite_ok ?_ (ite_ok ⟨_, rfl⟩ (ite_ok ⟨_, rfl⟩ (ite_ok (rejected_ok _) (post_quantum_ok _))))
    rcases key.privateKeyAlgorithm.parameters with _ | a
    · exact rejected_ok _
    · cases a <;> first | exact ecdsa_type_ok _ | exact rejected_ok _
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem key_type_panic_free (der : Slice U8) : PanicFree (high.signature.any.key_type der) := by
  obtain ⟨r, hr⟩ := key_type_ok der
  rw [hr]
  intro e
  simp

end rind.der
