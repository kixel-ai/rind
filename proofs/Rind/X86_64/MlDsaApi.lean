module
public import Rind.X86_64.MlDsaVerifyFips
@[expose] public section

/-!
# ML-DSA's verification API on x86_64, against FIPS 204

`PublicKey::new` keeps a public key's bytes and their hash `tr`
(`new_44`, `new_65`, `new_87`), and `PublicKey::verify` of such a key is
FIPS 204's `ML-DSA.Verify` (Algorithm 3): it formats the message with its context
(`formatPure`), refusing a context over 255 bytes, hashes `μ` from `tr`,
and runs `verify_internal`, which `MlDsaVerifyFips` proves.

`MlDsaParams` proves what these read of the parameter sets' translated impls:
the constants, each array's `ByteArray` impl, and the operations.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa

namespace rind.x86_64

open rind.x86_64.mldsa

namespace MlDsaApi

open rind.Loop MlDsaParams MlDsaVerify MlDsaVerifyFips

/-- The translation's name for `Params`'s bound on the public key's array. -/
theorem utilByteArrayInst_publicKey {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) :
    P.utilByteArrayInst (T := PK) = P.utilByteArrayPublicKeyInst := rfl

/-- The translation's name for `Params`'s bound on the private key's array. -/
theorem utilByteArrayInst_secretKey {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) :
    P.utilByteArrayInst (T := SK) = P.utilByteArraySecretKeyInst := rfl

/-! ## `tr` and `μ` -/

/-- 64 bytes of SHAKE256's output on what `xof` absorbed. -/
theorem read64_spec (h : RunsSha3) (xof : mid.sha3.Shake 136#usize) (M : List Byte)
    (hx : Reading xof M 0) :
    (do
      let (s1, back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 64#usize 0#u8))
      let (_, s2) ← mid.sha3.Shake.read xof s1
      ok (back s2)) ⦃ t => bv t.val = shake256 M 64 ⦄ := by
  step as ⟨s1, back, hs1, hback⟩
  step with shake_read_spec h (by decide) xof M 0 hx s1 as ⟨xof1, s2, hs2l, hs2, _⟩
  have hl : s1.length = 64 := by simp [Slice.length, hs1]
  rw [hback, Std.Array.from_slice_val _ _ (by rw [show s2.val.length = s2.length from rfl, hs2l, hl]; rfl),
    hs2, List.drop_zero, Nat.zero_add, hl]
  rfl

/-- `tr = H(pk, 64)` (Algorithm 8, line 6). -/
theorem tr_spec (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e) (pk : Slice U8) :
    mid.mldsa.tr pk ⦃ t => bv t.val = pkTr (bv pk.val) ⦄ := by
  obtain ⟨e, he⟩ := hent
  unfold mid.mldsa.tr
  simp only [he, bind_ok]
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp pk as ⟨sp1, hsp1⟩
  step with shake_new_spec (by decide) sp1 _ hsp1 as ⟨xof, hxof⟩
  refine WP.spec_mono (read64_spec h xof _ hxof) fun t ht => ?_
  rw [ht, pkTr, H, List.nil_append]

/-- `MuHasher::finish`: `μ`, 64 bytes of SHAKE256 of what it absorbed. -/
theorem finish_spec (h : RunsSha3) (s : mid.mldsa.MuHasher) (M : List Byte)
    (hs : SpongeAbsorbed 136 s.s s.used.val M) :
    mid.mldsa.MuHasher.finish s ⦃ t => bv t.val = shake256 M 64 ⦄ := by
  unfold mid.mldsa.MuHasher.finish
  step with shake_new_spec (by decide) s M hs as ⟨xof, hxof⟩
  exact read64_spec h xof M hxof

/-- The bytes `formatPure` puts before the context. -/
theorem prefix_bytes (c : ℕ) (hc : c ≤ 255) (u : U8) (hu : u.val = c) :
    bv [0#u8, u] = integerToBytes 0 1 ++ integerToBytes c 1 := by
  have hb : u.bv = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), ← hu]
    rfl
  simp [bv, integerToBytes, hb]

/-- `MuHasher::new_validated`: for a context `Context::new` accepted, it has
absorbed `tr`, then `formatPure`'s prefix and the context. -/
theorem mu_hasher_new_validated_spec (h : RunsSha3) (tr : Std.Array U8 64#usize) (ctx : Slice U8)
    (hc : ctx.length ≤ 255) :
    mid.mldsa.MuHasher.new_validated tr ctx ⦃ r =>
      SpongeAbsorbed 136 r.s r.used.val
        (bv tr.val ++ integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ bv ctx.val) ⦄ := by
  unfold mid.mldsa.MuHasher.new_validated
  have hle : (Slice.len ctx).val ≤ UScalar.max .U8 := by
    simp only [Slice.len_val, UScalar.max]
    simpa using hc
  simp only [lift, bind_ok]
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp tr.to_slice as ⟨sp1, hsp1⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 _ as ⟨sp2, hsp2⟩
  step with sponge_absorb_spec h (by decide) sp2 _ hsp2 ctx as ⟨sp3, hsp3⟩
  have hu : (UScalar.cast UScalarTy.U8 (Slice.len ctx)).val = ctx.length := by
    rw [UScalar.cast_val_eq]
    simp only [Slice.len_val]
    exact Nat.mod_eq_of_lt (by simp [Slice.length] at hc ⊢; omega)
  have hb2 : bv (Std.Array.make 2#usize [0#u8, UScalar.cast UScalarTy.U8 (Slice.len ctx)]
      (by simp)).to_slice.val = integerToBytes 0 1 ++ integerToBytes ctx.length 1 := by
    rw [← prefix_bytes _ hc _ hu]
    rfl
  rw [hb2, Std.Array.val_to_slice, List.nil_append] at hsp3
  simpa only [List.append_assoc] using hsp3

/-- `MuHasher::new`: refuses a context over 255 bytes, and otherwise has
absorbed `tr`, then `formatPure`'s prefix and the context. -/
theorem mu_hasher_new_spec (h : RunsSha3) (tr : Std.Array U8 64#usize) (ctx : Slice U8) :
    mid.mldsa.MuHasher.new tr ctx ⦃ r =>
      (ctx.length ≤ 255 → ∃ s, r = .Ok s ∧ SpongeAbsorbed 136 s.s s.used.val
        (bv tr.val ++ integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ bv ctx.val)) ∧
      (255 < ctx.length → r = .Err .WrongLength) ⦄ := by
  unfold mid.mldsa.MuHasher.new
  by_cases hctx : 255#usize < Slice.len ctx
  · have hc : 255 < ctx.length := hctx
    simp only [hctx, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h' => absurd h' (by omega), fun _ => trivial⟩
  · have hc : ¬255 < ctx.length := hctx
    simp only [hctx, ↓reduceIte]
    step with mu_hasher_new_validated_spec h tr ctx (by omega) as ⟨s, hs⟩
    exact ⟨fun _ => ⟨s, rfl, hs⟩, fun h' => absurd h' hc⟩

theorem bv_length (l : List U8) : (bv l).length = l.length := by simp [bv]

theorem format_some (ctx msg : Slice U8) (hc : ctx.length ≤ 255) :
    formatPure (bv ctx.val) (bv msg.val) =
      some (integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ bv ctx.val ++ bv msg.val) := by
  simp [formatPure, bv_length, hc, integerToBytes, List.range_succ]

theorem format_none (ctx msg : Slice U8) (hc : ¬ctx.length ≤ 255) :
    formatPure (bv ctx.val) (bv msg.val) = none := by
  simp [formatPure, bv_length, hc]

/-- `mu`: `μ = H(tr ‖ M′, 64)` for `M′` the message formatted with its
context (Algorithm 3, line 5, and Algorithm 7, line 6), or `WrongLength` for
a context over 255 bytes. -/
theorem mu_spec (h : RunsSha3) (tr : Std.Array U8 64#usize) (ctx msg : Slice U8) :
    mid.mldsa.mu tr ctx msg ⦃ r =>
      (∀ M', formatPure (bv ctx.val) (bv msg.val) = some M' →
        ∃ m, r = .Ok m ∧ bv m.val = messageRep (bv tr.val) M') ∧
      (formatPure (bv ctx.val) (bv msg.val) = none → r = .Err .WrongLength) ⦄ := by
  unfold mid.mldsa.mu
  step with mu_hasher_new_spec h tr ctx as ⟨r, hr1, hr2⟩
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨s, rfl, hs⟩ := hr1 hc
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    unfold mid.mldsa.MuHasher.update
    step with sponge_absorb_spec h (by decide) s _ hs msg as ⟨s1, hs1⟩
    step with finish_spec h s1 _ hs1 as ⟨m, hm⟩
    rw [format_some ctx msg hc]
    refine ⟨fun M' hM' => ⟨m, rfl, ?_⟩, fun hn => by cases hn⟩
    cases Option.some.inj hM'
    rw [hm, messageRep, H]
    simp only [List.append_assoc]
  · rw [hr2 (by omega), format_none ctx msg hc]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `Context::new` keeps a context of at most 255 bytes, and refuses any other. -/
theorem context_new_spec (ctx : Slice U8) :
    high.signature.ml_dsa.Context.new ctx ⦃ r =>
      r = if ctx.length ≤ 255 then .Ok ctx else .Err .WrongLength ⦄ := by
  unfold high.signature.ml_dsa.Context.new
  by_cases hctx : 255#usize < Slice.len ctx
  · have hc : ¬ctx.length ≤ 255 := Nat.not_le.mpr hctx
    simp [hctx, hc]
  · have hc : ctx.length ≤ 255 := Nat.not_lt.mp hctx
    simp [hctx, hc]

/-! ## Verification -/

/-- `VerifyingKey::verify` of a key holding `tr`: `verify_internal`'s verdict
on `μ` when the context formats, and a bad signature when it does not. -/
theorem verifying_key_verify_spec (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X PK SK Sig : Type} (P : mid.mldsa.Operations X PK SK Sig)
    (hverify : ∀ key pk mu sig,
      P.verify () key pk mu sig = mid.mldsa.verify_internal P.ParamsInst pk key.expanded mu sig)
    (self : mid.mldsa.VerifyingKey) (pk ctx msg sig : Slice U8) (R : Prop) [Decidable R]
    (hvi : ∀ (mu : Std.Array U8 64#usize) M', formatPure (bv ctx.val) (bv msg.val) = some M' →
      bv mu.val = messageRep (bv self.tr.val) M' →
      mid.mldsa.verify_internal P.ParamsInst pk self.expanded mu sig ⦃ r =>
        r = if R then .Ok () else .Err .BadSignature ⦄) :
    mid.mldsa.VerifyingKey.verify P self pk ctx msg sig ⦃ r =>
      r = if ctx.length ≤ 255 ∧ R then .Ok () else .Err .BadSignature ⦄ := by
  obtain ⟨e, he⟩ := hent
  unfold mid.mldsa.VerifyingKey.verify
  simp only [he, bind_ok]
  step with mu_spec h self.tr ctx msg as ⟨r, hr1, hr2⟩
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨m, rfl, hm⟩ := hr1 _ (format_some ctx msg hc)
    simp only [core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      hverify]
    refine WP.spec_mono (hvi m _ (format_some ctx msg hc) hm) fun r hr => ?_
    rw [hr]
    by_cases hR : R <;> simp [hR, hc]
  · rw [hr2 (format_none ctx msg hc)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mid.mldsa.VerifyingKey.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once, hc]

/-- `PublicKey::verify` is `VerifyingKey::verify` of its encoding. -/
theorem public_key_verify_eq {X SK Sig : Type} {n : Usize}
    (P : mid.mldsa.Operations X (Std.Array U8 n) SK Sig) (hB : IsBytes P.ParamsInst.utilByteArrayPublicKeyInst)
    (key : mid.mldsa.PublicKey X (Std.Array U8 n) SK Sig) (ctx msg sig : Slice U8) :
    mid.mldsa.PublicKey.verify P key ctx msg sig =
      mid.mldsa.VerifyingKey.verify P key.key key.bytes.to_slice ctx msg sig := by
  unfold mid.mldsa.PublicKey.verify
  simp only [utilByteArrayInst_publicKey, hB.as_ref, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  rfl

/-- `PublicKey::from_bytes`: a key holding `bytes` and `tr = H(bytes, 64)`
when `bytes` has the parameter set's length, and `WrongLength` otherwise. -/
theorem from_bytes_spec (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} {n : Usize} (P : mid.mldsa.Params X (Std.Array U8 n) SK Sig)
    (hB : IsBytes P.utilByteArrayPublicKeyInst) (bytes : Slice U8) :
    mid.mldsa.PublicKey.from_bytes P bytes ⦃ r =>
      (bytes.length = n.val → ∃ key, r = .Ok key ∧ key.bytes.val = bytes.val ∧
        bv key.key.tr.val = pkTr (bv bytes.val) ∧ Owned P key.key.expanded key.bytes.to_slice) ∧
      (bytes.length ≠ n.val → r = .Err (.KeyRejected .WrongLength)) ⦄ := by
  obtain ⟨c, hc, hco⟩ := Owned.new
  unfold mid.mldsa.PublicKey.from_bytes
  simp only [utilByteArrayInst_publicKey, hB.zeroed, hB.as_ref, hB.as_mut,
    Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref,
    Array.Insts.CoreConvertAsMutSlice, bind_ok]
  have hz : (Std.Array.repeat n 0#u8).val.length = n.val := by simp
  split
  · rename_i hne
    simp only [bne_iff_ne, ne_eq] at hne
    have hl : bytes.length ≠ n.val := fun e => hne (by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val]
      simp [Slice.length] at e ⊢
      rw [e])
    simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from, hl]
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, not_not] at heq
    have hl : bytes.length = n.val := by
      have := congrArg UScalar.val heq
      simp only [Slice.len_val] at this
      simpa [Slice.length] using this
    simp only [Array.Insts.CoreConvertAsMutSlice.as_mut, bind_ok]
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ bytes ?_) fun s2 hs2 => ?_
    · rw [Slice.length, Slice.from_val, hz, hl]
    subst s2
    step with tr_spec h hent bytes as ⟨t, ht⟩
    simp only [mid.mldsa.PublicKey.with_tr, mid.mldsa.VerifyingKey.new, hc, bind_ok, WP.spec_ok]
    refine ⟨fun _ => ⟨_, rfl, ?_, ht, hco _ _⟩, fun h' => absurd hl h'⟩
    simp [Slice.length] at hl
    simp [hl]

/-- `PublicKey::new`, for any parameter set: `from_bytes_spec`'s key, or its error. -/
theorem new_spec (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK Sig : Type} {n : Usize} (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) SK Sig)
    (hB : IsBytes P.midmldsaOperationsInst.ParamsInst.utilByteArrayPublicKeyInst) (bytes : Slice U8) :
    high.signature.ml_dsa.PublicKey.new P bytes ⦃ r =>
      (bytes.length = n.val → ∃ key : mid.mldsa.PublicKey X (Std.Array U8 n) SK Sig,
        r = .Ok key ∧ key.bytes.val = bytes.val ∧ bv key.key.tr.val = pkTr (bv bytes.val) ∧
        Owned P.midmldsaOperationsInst.ParamsInst key.key.expanded key.bytes.to_slice) ∧
      (bytes.length ≠ n.val → r = .Err (.KeyRejected .WrongLength)) ⦄ := by
  unfold high.signature.ml_dsa.PublicKey.new
  step with from_bytes_spec h hent _ hB bytes as ⟨r, hr1, hr2⟩
  by_cases hl : bytes.length = n.val
  · obtain ⟨key, rfl, hk1, hk2, hk3⟩ := hr1 hl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
    exact ⟨fun _ => ⟨key, rfl, hk1, hk2, hk3⟩, fun h' => absurd hl h'⟩
  · rw [hr2 hl]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hl]

/-- ML-DSA-44's `PublicKey::new`: a key holding `bytes` and
`tr = H(bytes, 64)` when `bytes` has the public key's length, and
`WrongLength` otherwise. -/
theorem new_44 (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e) (bytes : Slice U8) :
    high.signature.ml_dsa.PublicKey.new p44 bytes ⦃ r =>
      (bytes.length = 1312 → ∃ key : Public44, r = .Ok key ∧ key.bytes.val = bytes.val ∧
        bv key.key.tr.val = pkTr (bv bytes.val) ∧ Owned params44 key.key.expanded key.bytes.to_slice) ∧
      (bytes.length ≠ 1312 → r = .Err (.KeyRejected .WrongLength)) ⦄ :=
  new_spec h hent p44 impl44.pk bytes

/-- ML-DSA-65's `PublicKey::new`, as `new_44`. -/
theorem new_65 (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e) (bytes : Slice U8) :
    high.signature.ml_dsa.PublicKey.new p65 bytes ⦃ r =>
      (bytes.length = 1952 → ∃ key : Public65, r = .Ok key ∧ key.bytes.val = bytes.val ∧
        bv key.key.tr.val = pkTr (bv bytes.val) ∧ Owned params65 key.key.expanded key.bytes.to_slice) ∧
      (bytes.length ≠ 1952 → r = .Err (.KeyRejected .WrongLength)) ⦄ :=
  new_spec h hent p65 impl65.pk bytes

/-- ML-DSA-87's `PublicKey::new`, as `new_44`. -/
theorem new_87 (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e) (bytes : Slice U8) :
    high.signature.ml_dsa.PublicKey.new p87 bytes ⦃ r =>
      (bytes.length = 2592 → ∃ key : Public87, r = .Ok key ∧ key.bytes.val = bytes.val ∧
        bv key.key.tr.val = pkTr (bv bytes.val) ∧ Owned params87 key.key.expanded key.bytes.to_slice) ∧
      (bytes.length ≠ 2592 → r = .Err (.KeyRejected .WrongLength)) ⦄ :=
  new_spec h hent p87 impl87.pk bytes

/-- ML-DSA-87's `PublicKey::verify`, of a key `PublicKey::new` returned, is
FIPS 204's `ML-DSA.Verify(pk, M, σ, ctx)` (Algorithm 3): it accepts exactly
when the context has at most 255 bytes, the signature its length, and
`ML-DSA.Verify_internal` of the formatted message accepts. Whatever the
bounds, it refuses a signature of the wrong length or one failing Algorithm 8's
`‖z‖∞ < γ₁ - β`. -/
theorem verify_87 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public87)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params87 key.key.expanded key.bytes.to_slice)
    (b : Bounds) (ctx msg sig : Slice U8) (v : Bool)
    (hv : ∀ M', formatPure (bv ctx.val) (bv msg.val) = some M' →
      verifyInternal mlDsa87 b (bv key.bytes.val) M' (bv sig.val) = some v ∨
        ((sig.length ≠ 4627 ∨ ¬normR (sigDecode mlDsa87 (bv sig.val)).2.1 < mlDsa87.γ₁ - mlDsa87.β) ∧ v = false)) :
    high.signature.ml_dsa.PublicKey.verify p87 key ctx msg sig ⦃ r =>
      r = if ctx.length ≤ 255 ∧ sig.length = 4627 ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  unfold high.signature.ml_dsa.PublicKey.verify
  simp only [high.signature.ml_dsa.Context.as_bytes, bind_ok]
  rw [public_key_verify_eq _ impl87.pk]
  refine WP.spec_mono (verifying_key_verify_spec h hent _ impl87.verify key.key key.bytes.to_slice ctx msg sig
    (key.bytes.to_slice.length = 2592 ∧ sig.length = 4627 ∧ v = true) fun mu M' hM' hmu => ?_) fun r hr => ?_
  · rw [htr] at hmu
    have hs : key.bytes.to_slice.val = key.bytes.val := Std.Array.val_to_slice _
    have hvv := refused_of_norm (hv M' hM')
    rw [← hs] at hmu hvv
    exact verify_internal_87 h hmcdt b key.bytes.to_slice key.key.expanded hown
      M' mu hmu sig v hvv
  · rw [hr]
    have hl : key.bytes.to_slice.length = 2592 := by simp
    simp only [hl, true_and]

/-- ML-DSA-65's, as `verify_87`. -/
theorem verify_65 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public65)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params65 key.key.expanded key.bytes.to_slice)
    (b : Bounds) (ctx msg sig : Slice U8) (v : Bool)
    (hv : ∀ M', formatPure (bv ctx.val) (bv msg.val) = some M' →
      verifyInternal mlDsa65 b (bv key.bytes.val) M' (bv sig.val) = some v ∨
        ((sig.length ≠ 3309 ∨ ¬normR (sigDecode mlDsa65 (bv sig.val)).2.1 < mlDsa65.γ₁ - mlDsa65.β) ∧ v = false)) :
    high.signature.ml_dsa.PublicKey.verify p65 key ctx msg sig ⦃ r =>
      r = if ctx.length ≤ 255 ∧ sig.length = 3309 ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  unfold high.signature.ml_dsa.PublicKey.verify
  simp only [high.signature.ml_dsa.Context.as_bytes, bind_ok]
  rw [public_key_verify_eq _ impl65.pk]
  refine WP.spec_mono (verifying_key_verify_spec h hent _ impl65.verify key.key key.bytes.to_slice ctx msg sig
    (key.bytes.to_slice.length = 1952 ∧ sig.length = 3309 ∧ v = true) fun mu M' hM' hmu => ?_) fun r hr => ?_
  · rw [htr] at hmu
    have hs : key.bytes.to_slice.val = key.bytes.val := Std.Array.val_to_slice _
    have hvv := refused_of_norm (hv M' hM')
    rw [← hs] at hmu hvv
    exact verify_internal_65 h hmcdt b key.bytes.to_slice key.key.expanded hown
      M' mu hmu sig v hvv
  · rw [hr]
    have hl : key.bytes.to_slice.length = 1952 := by simp
    simp only [hl, true_and]

/-- ML-DSA-44's, as `verify_87`. -/
theorem verify_44 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public44)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params44 key.key.expanded key.bytes.to_slice)
    (b : Bounds) (ctx msg sig : Slice U8) (v : Bool)
    (hv : ∀ M', formatPure (bv ctx.val) (bv msg.val) = some M' →
      verifyInternal mlDsa44 b (bv key.bytes.val) M' (bv sig.val) = some v ∨
        ((sig.length ≠ 2420 ∨ ¬normR (sigDecode mlDsa44 (bv sig.val)).2.1 < mlDsa44.γ₁ - mlDsa44.β) ∧ v = false)) :
    high.signature.ml_dsa.PublicKey.verify p44 key ctx msg sig ⦃ r =>
      r = if ctx.length ≤ 255 ∧ sig.length = 2420 ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  unfold high.signature.ml_dsa.PublicKey.verify
  simp only [high.signature.ml_dsa.Context.as_bytes, bind_ok]
  rw [public_key_verify_eq _ impl44.pk]
  refine WP.spec_mono (verifying_key_verify_spec h hent _ impl44.verify key.key key.bytes.to_slice ctx msg sig
    (key.bytes.to_slice.length = 1312 ∧ sig.length = 2420 ∧ v = true) fun mu M' hM' hmu => ?_) fun r hr => ?_
  · rw [htr] at hmu
    have hs : key.bytes.to_slice.val = key.bytes.val := Std.Array.val_to_slice _
    have hvv := refused_of_norm (hv M' hM')
    rw [← hs] at hmu hvv
    exact verify_internal_44 h hmcdt b key.bytes.to_slice key.key.expanded hown
      M' mu hmu sig v hvv
  · rw [hr]
    have hl : key.bytes.to_slice.length = 1312 := by simp
    simp only [hl, true_and]

/-! ## Verification, without termination

`verify_44` through `verify_87` assume bounds within which `ExpandA` and
`SampleInBall` finish. Those below assume none:
whenever `PublicKey::verify` returns, it refused a context over 255 bytes, or
returns `ML-DSA.Verify_internal`'s verdict on the formatted message within some
bounds, or refused before sampling a signature of the wrong length or one
failing `‖z‖∞ < γ₁ - β`, which `ML-DSA.Verify_internal` rejects within every
bound it finishes in (`VerifyReturns`). -/

/-- `VerifyingKey::verify`, as `verifying_key_verify_spec`, whenever it
returns: given that `verify_internal`'s result satisfies `R M′` for the
formatted message `M′`, so does this, and it refuses a context over 255 bytes. -/
theorem verifying_key_verify_returns (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X PK SK Sig : Type} (P : mid.mldsa.Operations X PK SK Sig)
    (hverify : ∀ key pk mu sig,
      P.verify () key pk mu sig = mid.mldsa.verify_internal P.ParamsInst pk key.expanded mu sig)
    (self : mid.mldsa.VerifyingKey) (pk ctx msg sig : Slice U8)
    (R : List Byte → core.result.Result Unit error.Error → Prop)
    (hvi : ∀ (mu : Std.Array U8 64#usize) M', formatPure (bv ctx.val) (bv msg.val) = some M' →
      bv mu.val = messageRep (bv self.tr.val) M' →
      mid.mldsa.verify_internal P.ParamsInst pk self.expanded mu sig ⦃ r => R M' r ⦄div) :
    mid.mldsa.VerifyingKey.verify P self pk ctx msg sig ⦃ r =>
      (ctx.length ≤ 255 → ∃ M', formatPure (bv ctx.val) (bv msg.val) = some M' ∧ R M' r) ∧
      (¬ctx.length ≤ 255 → r = .Err .BadSignature) ⦄div := by
  obtain ⟨e, he⟩ := hent
  unfold mid.mldsa.VerifyingKey.verify
  simp only [he, bind_ok]
  step with mu_spec h self.tr ctx msg as ⟨r, hr1, hr2⟩
  by_cases hc : ctx.length ≤ 255
  · obtain ⟨m, rfl, hm⟩ := hr1 _ (format_some ctx msg hc)
    simp only [core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      hverify]
    exact WP.dspec_mono (hvi m _ (format_some ctx msg hc) hm) fun r hr =>
      ⟨fun _ => ⟨_, format_some ctx msg hc, hr⟩, fun h' => absurd hc h'⟩
  · rw [hr2 (format_none ctx msg hc)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mid.mldsa.VerifyingKey.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once, hc]

/-- Whenever ML-DSA-87's `PublicKey::verify`, of a key `PublicKey::new`
returned, returns, it refused a context over 255 bytes, or, for the formatted
message `M′`, it returns FIPS 204's `ML-DSA.Verify_internal(pk, M′, σ)`
(Algorithm 8) within some bounds, or refused before sampling a signature of
the wrong length or one failing `‖z‖∞ < γ₁ - β`, which `ML-DSA.Verify_internal`
rejects within every bound it finishes in (`VerifyReturns`). It never fails
otherwise; when a sampler never finishes on a signature that passes those
checks, it runs forever. -/
theorem verify_87_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public87)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params87 key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    high.signature.ml_dsa.PublicKey.verify p87 key ctx msg sig ⦃ r =>
      (ctx.length ≤ 255 → ∃ M', formatPure (bv ctx.val) (bv msg.val) = some M' ∧
        VerifyReturns (fun b => verifyInternal mlDsa87 b (bv key.bytes.val) M' (bv sig.val)) (sig.length = 4627)
          (normR (sigDecode mlDsa87 (bv sig.val)).2.1 < mlDsa87.γ₁ - mlDsa87.β) r) ∧
      (¬ctx.length ≤ 255 → r = .Err .BadSignature) ⦄div := by
  unfold high.signature.ml_dsa.PublicKey.verify
  simp only [high.signature.ml_dsa.Context.as_bytes, bind_ok]
  rw [public_key_verify_eq _ impl87.pk]
  have hs : key.bytes.to_slice.val = key.bytes.val := Std.Array.val_to_slice _
  have hl : key.bytes.to_slice.length = 2592 := by simp
  refine verifying_key_verify_returns h hent _ impl87.verify key.key key.bytes.to_slice ctx msg sig _
    fun mu M' hM' hmu => WP.dspec_mono (verify_internal_87_returns h hmcdt
      key.bytes.to_slice key.key.expanded hown M' mu (by rw [hs, ← htr]; exact hmu) sig) fun r hr => ?_
  rw [hs] at hr
  exact (VerifyReturns.of_iff (by rw [hl]; simp) hr).of_shape

/-- ML-DSA-65's, as `verify_87_returns`. -/
theorem verify_65_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public65)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params65 key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    high.signature.ml_dsa.PublicKey.verify p65 key ctx msg sig ⦃ r =>
      (ctx.length ≤ 255 → ∃ M', formatPure (bv ctx.val) (bv msg.val) = some M' ∧
        VerifyReturns (fun b => verifyInternal mlDsa65 b (bv key.bytes.val) M' (bv sig.val)) (sig.length = 3309)
          (normR (sigDecode mlDsa65 (bv sig.val)).2.1 < mlDsa65.γ₁ - mlDsa65.β) r) ∧
      (¬ctx.length ≤ 255 → r = .Err .BadSignature) ⦄div := by
  unfold high.signature.ml_dsa.PublicKey.verify
  simp only [high.signature.ml_dsa.Context.as_bytes, bind_ok]
  rw [public_key_verify_eq _ impl65.pk]
  have hs : key.bytes.to_slice.val = key.bytes.val := Std.Array.val_to_slice _
  have hl : key.bytes.to_slice.length = 1952 := by simp
  refine verifying_key_verify_returns h hent _ impl65.verify key.key key.bytes.to_slice ctx msg sig _
    fun mu M' hM' hmu => WP.dspec_mono (verify_internal_65_returns h hmcdt
      key.bytes.to_slice key.key.expanded hown M' mu (by rw [hs, ← htr]; exact hmu) sig) fun r hr => ?_
  rw [hs] at hr
  exact (VerifyReturns.of_iff (by rw [hl]; simp) hr).of_shape

/-- ML-DSA-44's, as `verify_87_returns`. -/
theorem verify_44_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (key : Public44)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hown : Owned params44 key.key.expanded key.bytes.to_slice) (ctx msg sig : Slice U8) :
    high.signature.ml_dsa.PublicKey.verify p44 key ctx msg sig ⦃ r =>
      (ctx.length ≤ 255 → ∃ M', formatPure (bv ctx.val) (bv msg.val) = some M' ∧
        VerifyReturns (fun b => verifyInternal mlDsa44 b (bv key.bytes.val) M' (bv sig.val)) (sig.length = 2420)
          (normR (sigDecode mlDsa44 (bv sig.val)).2.1 < mlDsa44.γ₁ - mlDsa44.β) r) ∧
      (¬ctx.length ≤ 255 → r = .Err .BadSignature) ⦄div := by
  unfold high.signature.ml_dsa.PublicKey.verify
  simp only [high.signature.ml_dsa.Context.as_bytes, bind_ok]
  rw [public_key_verify_eq _ impl44.pk]
  have hs : key.bytes.to_slice.val = key.bytes.val := Std.Array.val_to_slice _
  have hl : key.bytes.to_slice.length = 1312 := by simp
  refine verifying_key_verify_returns h hent _ impl44.verify key.key key.bytes.to_slice ctx msg sig _
    fun mu M' hM' hmu => WP.dspec_mono (verify_internal_44_returns h hmcdt
      key.bytes.to_slice key.key.expanded hown M' mu (by rw [hs, ← htr]; exact hmu) sig) fun r hr => ?_
  rw [hs] at hr
  exact (VerifyReturns.of_iff (by rw [hl]; simp) hr).of_shape

end MlDsaApi

end rind.x86_64
