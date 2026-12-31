module
public import Rind.X86_64.RsaOaep
public import Rind.X86_64.RsaLoad
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSAES-OAEP from the x86_64 API

What `EncryptingKey::encrypt` and `DecryptingKey::decrypt` do, over their
translation, `Rind.X86_64.Rsa.Funs`: RFC 8017 section 7.1 with the hash the
key's algorithm names, for the label, MGF1, and the seed alike.
-/

namespace rind.x86_64
open rind.x86_64.rsa

/-- The Rust hash each `OaepHash` names. -/
inductive OaepUses : high.oaep.OaepHash → {Self C S : Type} → high.hash.Hash Self C S → Prop
  | sha1 : OaepUses .Sha1 high.hash.LegacySha1.Insts.RindHighHashHashSha1ContextSha1State
  | sha256 : OaepUses .Sha256 high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State
  | sha384 : OaepUses .Sha384 high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State
  | sha512 : OaepUses .Sha512 high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State

/-- `key`'s algorithm, still held, names the hash `inst`. -/
def OaepBound (key : high.oaep.EncryptingKey) {Self C S : Type} (inst : high.hash.Hash Self C S) : Prop :=
  ∃ a, key.algorithm = some ⟨a⟩ ∧ OaepUses a inst

/-- An operation's output, written at the front of a buffer the API returns. -/
def oaepBuffer (write : Slice U8 → Result (core.result.Result (Slice U8) error.Error × Slice U8)) :
    Result (core.result.Result (high.signature.Buffer 1024#usize) error.Error) := do
  let (r, _) ← write (Array.repeat 1024#usize 0#u8).to_slice
  match r with
  | .Err e => ok (.Err e)
  | .Ok output =>
    let buffer ← high.signature.Buffer.from_slice 1024#usize output
    ok (.Ok buffer)

/-- `encrypt`'s match on the algorithm runs its hash's encryption. -/
theorem oaep_encrypt_eq {Self C S : Type} {inst : high.hash.Hash Self C S} {pk : high.oaep.EncryptingKey}
    (ha : OaepBound pk inst) (message label : Slice U8) :
    pk.encrypt message label =
      oaepBuffer fun out => high.rsa.VerifyingKey.encrypt_oaep inst pk.key out message label := by
  obtain ⟨a, ha, hu⟩ := ha
  have hw : pk.encrypt message label = high.oaep.EncryptingKey.encrypt_with inst pk message label := by
    unfold high.oaep.EncryptingKey.encrypt high.oaep.EncryptingKey.impl.algorithm
    cases hu <;> simp [ha, high.oaep.OaepLabel.as_bytes, rsa.low.generic.zeroise.ZeroableRef.get,
      core.option.Option.expect]
  rw [hw]
  unfold high.oaep.EncryptingKey.encrypt_with oaepBuffer
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  congr 1; funext ⟨r, _⟩
  rcases r with v | e <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- `decrypt`'s match on the algorithm runs its hash's decryption. -/
theorem oaep_decrypt_eq {Self C S : Type} {inst : high.hash.Hash Self C S} {dk : high.oaep.DecryptingKey}
    (ha : OaepBound dk.public inst) (ciphertext label : Slice U8) :
    dk.decrypt ciphertext label = (do
      let _ ← low.entry.Entry.new_secret
      oaepBuffer fun out => high.rsa.SigningKey.decrypt_oaep inst dk.key out ciphertext label) := by
  obtain ⟨a, ha, hu⟩ := ha
  have hw : high.oaep.DecryptingKey.decrypt_with inst dk ciphertext label =
      oaepBuffer fun out => high.rsa.SigningKey.decrypt_oaep inst dk.key out ciphertext label := by
    unfold high.oaep.DecryptingKey.decrypt_with oaepBuffer
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
    congr 1; funext ⟨r, _⟩
    rcases r with v | e <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  rw [← hw]
  unfold high.oaep.DecryptingKey.decrypt high.oaep.DecryptingKey.algorithm high.oaep.EncryptingKey.impl.algorithm
  cases hu <;> simp [ha, high.oaep.OaepLabel.as_bytes, rsa.low.generic.zeroise.ZeroableRef.get,
    core.option.Option.expect]

/-- The caller sees exactly the returned span if the underlying operation
wrote it at the front of the buffer, or the same error. -/
private theorem oaep_write_spec
    (write : Slice U8 → Result (core.result.Result (Slice U8) error.Error × Slice U8))
    (P : core.result.Result (List Byte) error.Error → Prop)
    (hw : ∀ out : Slice U8, out.length = 1024 → write out ⦃ r out' =>
      match r with
      | .Ok s => P (.Ok (bv s.val)) ∧ out'.length = out.length ∧ out'.val.take s.length = s.val
      | .Err e => P (.Err e) ⦄) :
    oaepBuffer write ⦃ (r : core.result.Result (high.signature.Buffer 1024#usize) error.Error) =>
      match r with
      | .Ok b => high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ s => P (.Ok (bv s.val)) ⦄
      | .Err e => P (.Err e) ⦄ := by
  have hz : (Array.repeat 1024#usize 0#u8).to_slice.length = 1024 := by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 1024#usize 0#u8).property
  unfold oaepBuffer
  apply WP.spec_bind (hw _ hz)
  rintro ⟨r, out⟩ h
  cases r with
  | Err e => exact (WP.spec_ok _).mpr h
  | Ok s =>
    obtain ⟨hp, hl, ht⟩ := h
    rw [hz] at hl
    have hs : s.length ≤ 1024 := by
      have h := congrArg List.length ht
      rw [List.length_take] at h
      unfold Slice.length at *
      omega
    apply WP.spec_bind (buffer_from_slice_spec (N := 1024#usize) s hs)
    intro b hb
    simp only [WP.spec_ok]
    exact WP.spec_mono hb fun _ hb => hb ▸ hp

/-- The leading zero octet of a full-width OAEP block puts its representative
below the modulus, even when the top byte of the modulus is only one. -/
private theorem oaep_representative (H : List Byte → List Byte) (L : Nat)
    (hL : 0 < L) (hH : ∀ m, (H m).length = L) (N : Nat) (hn : 0 < N)
    (label message seed EM : List Byte) (hs : seed.length = L)
    (h : emeOaepEncode H L label message seed (octetLen N) = some EM) :
    EM.length = octetLen N ∧ os2ip EM < N := by
  unfold emeOaepEncode at h
  split at h
  · cases h
  · rename_i fits
    cases h
    rw [List.append_assoc]
    generalize ht : List.zipWith _ seed _ ++ _ = tail
    have hl : tail.length = octetLen N - 1 := by
      rw [← ht]
      simp only [List.length_append, List.length_zipWith, mgf1_length H L hL hH, hs, hH,
        List.length_replicate, List.length_singleton]
      omega
    refine ⟨by rw [List.length_append, List.length_singleton, hl]; omega, ?_⟩
    rw [os2ip_append, show os2ip [0x00] = 0 by rfl, zero_mul, zero_add]
    calc os2ip tail < 256 ^ tail.length := os2ip_lt _
      _ = 2 ^ (8 * (octetLen N - 1)) := by rw [hl, pow_mul]; norm_num
      _ ≤ 2 ^ (N.size - 1) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
      _ ≤ N := two_pow_size_le N hn

/-- RSAES-OAEP-ENCRYPT with the actual system draw. Only a fitting message
needs a seed. A draw that fails returns `RngFailed`. -/
def OaepEncrypted (N E : Nat) (H : List Byte → List Byte) (L : Usize)
    (label message : List Byte) (r : core.result.Result (List Byte) error.Error) : Prop :=
  if octetLen N < 2 * L.val + 2 ∨ octetLen N - 2 * L.val - 2 < message.length then
    r = .Err .WrongLength
  else
    ∃ status seed, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill ()
        (Array.repeat L 0#u8).to_slice = ok (status, (), seed) ∧ seed.length = L.val ∧
      match status with
      | .Ok () => ∃ c, r = .Ok c ∧ rsaesOaepEncrypt N E H L.val label message (bv seed.val) = some c
      | .Err _ => r = .Err .RngFailed

/-- `EncryptingKey::max_message_len` is `k - 2hLen - 2`, the longest message
`OaepEncrypted` encrypts, or zero where the modulus fits none. -/
theorem rsa_oaep_max_message_len_spec {Self C S : Type} {inst : high.hash.Hash Self C S} {L : Nat}
    (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄) (hL : L ≤ 64)
    (pk : high.oaep.EncryptingKey) (ha : OaepBound pk inst) (N E : Nat) (hk : KeyLoaded pk.key N E) :
    pk.max_message_len ⦃ r => r.val = octetLen N - 2 * L - 2 ⦄ := by
  obtain ⟨a, ha, hu⟩ := ha
  obtain ⟨hinv, hN, -, -⟩ := hk
  have hbits : pk.key.bits.val = N.size := by rw [← hN]; exact hinv.2.2.2.2.2.2.2.2.2.2
  have hw : pk.max_message_len = (do
      let i ← core.num.Usize.div_ceil pk.key.bits 8#usize
      high.pkcs1.oaep_max_message_len inst i) := by
    unfold high.oaep.EncryptingKey.max_message_len high.oaep.EncryptingKey.impl.algorithm
    cases hu <;> simp [ha, rsa.low.generic.zeroise.ZeroableRef.get, core.option.Option.expect,
      high.rsa.VerifyingKey.modulus_len_bits, mid.rsa_pub.RsaPublicKey.modulus_len_bits]
  rw [hw]
  step with div_ceil_spec pk.key.bits 8#usize (by decide) as ⟨k, hkv⟩
  unfold high.pkcs1.oaep_max_message_len
  step with hz as ⟨d, hd⟩
  step with digest_as_ref_spec d as ⟨s, hsl, _⟩
  rw [hd] at hsl
  have hhl : (Slice.len s).val = L := by rw [Slice.len_val, hsl]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [usize_saturating_sub_val, hi1, hi, hhl, hkv, hbits, octetLen]
  omega

variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

set_option maxHeartbeats 1000000 in
/-- `EncryptingKey::encrypt` returns RFC 8017 section 7.1.1's ciphertext
for the seed drawn, or the length or randomness error. -/
theorem rsa_oaep_encrypt_spec (h : Runs) {L : Usize} (hs : HashSpec inst H B L.val max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L.val ⦄)
    (hL : 0 < L.val) (hmax : 2048 ≤ max) (hf : getrandom.Returns L)
    (pk : high.oaep.EncryptingKey) (ha : OaepBound pk inst)
    (N E : Nat) (hk : KeyLoaded pk.key N E)
-- COPY-BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64)) (hi : IfmaCheckReturns)
-- COPY-END x86_64
    (message label : Slice U8) (hl : label.length ≤ max) :
    pk.encrypt message label ⦃ r =>
      match r with
      | .Ok c => high.oaep.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref c ⦃ s =>
          OaepEncrypted N E H L (bv label.val) (bv message.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepEncrypted N E H L (bv label.val) (bv message.val) (.Err e) ⦄ := by
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  obtain ⟨-, hu, hodd, -, -, -, -, -, hsize, -⟩ := show PubKeyInv pk.key from hinv
  rw [hN] at hodd hsize
  have hn : 0 < N := by omega
  rw [oaep_encrypt_eq ha]
  apply oaep_write_spec
    (fun out => high.rsa.VerifyingKey.encrypt_oaep inst pk.key out message label) (OaepEncrypted N E H L (bv label.val) (bv message.val))
  intro out hout
  simp only [high.rsa.VerifyingKey.encrypt_oaep]
  step with new_secret_spec h
  step with modulus_len_bytes_spec pk.key hinv as ⟨k, hkv⟩
  rw [hN] at hkv
  have hk1024 : k.val ≤ 1024 := by rw [hkv, octetLen]; omega
  step with get_mut_prefix_spec out k (by omega) as ⟨o, back, buf, ho, hbuf, _, hback⟩
  subst o
  step as ⟨em, _, hem, heml, _⟩
  have hzeros (src : Slice U8) (hs : src.val = em.val.slice 1 (1 + L.val)) (hl : src.length = L.val) :
      src.val = List.replicate L.val 0#u8 := by
    rw [hs, hem]
    unfold Slice.length at hl
    rw [hs, hem] at hl
    simp only [List.slice, Array.repeat_val, List.drop_replicate, List.take_replicate,
      List.length_replicate] at hl ⊢
    rw [hl]
  step with encode_oaep_spec hs hnew hz hL hmax mid.rng.SystemRandom.Insts.RindMidRngRandomSource ()
    em (by omega) message label hl (fun src hv hlen => oaep_seed_draw hf src (hzeros src hv hlen))
    as ⟨r, em', hr⟩
  rw [heml, hkv] at hr
  unfold OaepEncrypted
  rw [bv_length]
  have hm : message.length = message.val.length := rfl
  rw [hm] at hr
  split at hr
  · rename_i bad
    rw [hr]
    simp [bad, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · rename_i good
    obtain ⟨src, seed, hsrc, hfill, hlen, henc⟩ := hr
    have hsrc' : src = (Array.repeat L 0#u8).to_slice := by
      apply Slice.ext
      rw [Array.val_to_slice, Array.repeat_val]
      apply hzeros src hsrc
      rw [Slice.length, hsrc, List.slice, List.length_take, List.length_drop]
      change min _ (em.length - 1) = _
      omega
    subst src
    rcases r with ⟨⟩ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨heml', hlt⟩ := oaep_representative H L.val hL hs.out.2.2.2.2 N hn _ _ _ _
        (by rw [bv_length]; exact hlen) henc
      rw [bv_length] at heml'
      rw [os2ip_bv] at hlt
      step with from_secret_bytes_spec em' (by show em'.val.length ≤ 1024; omega)
        as ⟨rm, m, hrm, hmu, hmv⟩
      subst rm
      have hmu' : m.used.val ≤ (128#usize).val := by
        rw [hmu, Slice.length, heml']; change _ ≤ 128; omega
      have hc := clean_of_bytes m em'.val hmv hmu
      have hmz : wordsNat (m.words.val.drop m.used.val) = 0 := by
        rw [PrivKey.clean_drop hc hmu', wordsNat_replicate_zero]
      simp only [bind_ok]
-- COPY-BEGIN x86_64
      step with public_op_spec pk.key hinv (by rw [hused]; exact hp) hi m hmu' hmz as ⟨rc, hrc⟩
-- COPY-END x86_64
-- aarch64:       step with public_op_spec pk.key hinv (mont_products _) m hmu' hmz as ⟨rc, hrc⟩
      have hmval : wordsNat (lowWords m m.used) = beNat em'.val := hc.symm.trans hmv
      cases rc with
      | Err e =>
        simp only [hN, hmval] at hrc
        omega
      | Ok c =>
        obtain ⟨-, hcu, hcv⟩ := hrc
        rw [hmval, hE, hN] at hcv
        simp only [low.ct.into_public, bind_ok]
        step with i2osp_spec c buf (by rw [hcu]; exact hu) as ⟨rx, x, hx, _⟩
        obtain ⟨rfl, hxl, hxv⟩ := hx (by
          rw [hcu, hcv, hbuf, hkv]; exact lt_octetLen _ _ (Nat.mod_lt _ hn))
        rw [hcu, hcv] at hxv
        rw [hbuf] at hxl
        simp only [bind_ok, WP.spec_ok, good, ↓reduceIte]
        refine ⟨⟨.Ok (), seed, hfill, hlen, _, rfl, ?_⟩, ?_, ?_⟩
        · simp only [rsaesOaepEncrypt, henc, Option.bind_some, os2ip_bv, rsavp1, hlt, ↓reduceIte]
          rw [← hxv, ← hkv, ← hxl]; exact i2osp_beNat _
        · rw [Slice.length, hback x hxl, List.length_setSlice!]
        · rw [hback x hxl]
          exact take_setSlice_zero _ _ (show x.length ≤ out.length by omega)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, good, ↓reduceIte]
      exact ⟨.Err e, seed, hfill, hlen, by rw [henc]⟩

/-- The extra fault check precedes decoding. A CRT result that does not
raise back to the input is a fault only for an in-range ciphertext of the
right length. All RFC decryption errors have the same public result. -/
def OaepDecrypted (N E P Q DP DQ QI : Nat) (H : List Byte → List Byte) (L : Nat)
    (label ciphertext : List Byte) (r : core.result.Result (List Byte) error.Error) : Prop :=
  let c := os2ip ciphertext
  if ciphertext.length = octetLen N ∧ c < N ∧ rsasp1Crt P Q DP DQ QI c ^ E % N ≠ c then
    r = .Err .Fault
  else
    r = match rsaesOaepDecrypt N P Q DP DQ QI H L label ciphertext with
      | some message => .Ok message
      | none => .Err .DecryptFailed

set_option maxHeartbeats 1000000 in
/-- `DecryptingKey::decrypt` implements RFC 8017 section 7.1.2 with RSADP
by the CRT, subject to the same fault check as signing. -/
theorem rsa_oaep_decrypt_spec (h : Runs) {L : Nat} (hs : HashSpec inst H B L max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (held : low.entry.Entry.assert_held = ok ())
-- COPY-BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hi : IfmaCheckReturns)
-- COPY-END x86_64
    (dk : high.oaep.DecryptingKey) (ha : OaepBound dk.public inst)
    (N E D P Q DP DQ QI : Nat) (hk : RsaKeysOf dk.key dk.public.key N E D P Q DP DQ QI)
-- COPY-BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64))
    (hcrt : dk.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- COPY-END x86_64
-- aarch64:     (hcrt : dk.key.p.used.val = 16 ∨ dk.key.p.used.val = 32)
    (ciphertext label : Slice U8) (hl : label.length ≤ max) :
    dk.decrypt ciphertext label ⦃ r =>
      match r with
      | .Ok m => high.oaep.Plaintext.Insts.CoreConvertAsRefSliceU8.as_ref m ⦃ s =>
          OaepDecrypted N E P Q DP DQ QI H L (bv label.val) (bv ciphertext.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepDecrypted N E P Q DP DQ QI H L (bv label.val) (bv ciphertext.val) (.Err e) ⦄ := by
  obtain ⟨hinv, hpub, hkl, -, hP, hQ, hDP, hDQ, hQI, hw, -⟩ := hk
  rw [hpub] at hkl
  obtain ⟨-, hN, hE, hused⟩ := hkl
  obtain ⟨-, hu, -, -, -, -, -, -, hsize, -⟩ := hinv.1
  have hkey : ∀ c, keyRsasp1 dk.key c = rsasp1Crt P Q DP DQ QI c := by
    intro c; unfold keyRsasp1; rw [hP, hQ, hDP, hDQ, hQI]
  rw [oaep_decrypt_eq ha]
  step with new_secret_spec h
  apply oaep_write_spec
    (fun out => high.rsa.SigningKey.decrypt_oaep inst dk.key out ciphertext label) (OaepDecrypted N E P Q DP DQ QI H L (bv label.val) (bv ciphertext.val))
  intro out hout
  simp only [high.rsa.SigningKey.decrypt_oaep, mid.rsa_priv.RsaPrivateKey.modulus_len_bytes]
  step with new_secret_spec h
  step with modulus_len_bytes_spec dk.key.public hinv.1 as ⟨k, hkv⟩
  have hk1024 : k.val ≤ 1024 := by rw [hkv, octetLen]; omega
  rw [hN] at hkv
  split
  · rename_i hne
    have hbad : ciphertext.val.length ≠ octetLen N := by
      intro heq
      have : ciphertext.len = k := by rw [UScalar.eq_equiv, hkv, ← heq]; rfl
      simp [this] at hne
    simp [OaepDecrypted, rsaesOaepDecrypt, bv_length, hbad]
  · rename_i heq
    have hlen : ciphertext.val.length = k.val := by simpa [UScalar.eq_equiv] using heq
    step with posint_from_bytes_spec ciphertext (beNat_lt_8192 _ (by omega)) as ⟨rc, c, hrc, hcu, hcz, hcv, _⟩
    subst hrc
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
-- COPY-BEGIN x86_64
    step with private_op_spec h.2.2.2 adx hadx hi dk.key hinv (by rw [hused]; exact hp)
      (by rw [hw]; exact hcrt) c hcu hcz as ⟨rm, hr⟩
-- COPY-END x86_64
-- aarch64:     step with private_op_spec dk.key hinv hcrt c hcu as ⟨rm, hr⟩
    cases rm with
    | Err e =>
      simp only [PrivateOpResult, hcv, hkey, hE, hN] at hr
      rcases hr with ⟨rfl, hge⟩ | ⟨rfl, hlt, hne⟩
      · simp [high.rsa.SigningKey.decrypt_oaep.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          OaepDecrypted, rsaesOaepDecrypt, os2ip_bv, Nat.not_lt.mpr hge]
      · simp [high.rsa.SigningKey.decrypt_oaep.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          OaepDecrypted, bv_length, hlen, hkv, os2ip_bv, hlt, hne]
    | Ok m =>
      obtain ⟨hlt, hmu, hmv, hcheck⟩ := hr
      have hmlt : wordsNat (lowWords m m.used) < N := by
        rw [hmv, ← hN]; exact keyRsasp1_lt dk.key hinv _
      rw [hcv, hN] at hlt
      rw [hcv, hkey] at hmv
      rw [hcv, hkey, hE, hN] at hcheck
      simp only [bind_ok]
      step as ⟨em, _, _, heml, _⟩
      step with i2osp_spec m em (by rw [hmu]; exact hu) as ⟨r, em', hfit, _⟩
      obtain ⟨rfl, heml', hemv⟩ := hfit (by rw [heml, hkv]; exact lt_octetLen _ _ hmlt)
      have hi2 := i2osp_beNat em'.val
      rw [hemv, hmv, ← Slice.length, heml', heml, hkv] at hi2
      simp only [bind_ok]
      step with decode_oaep_spec hs hnew hz hL hmax held em' label out (by omega) hl (by omega)
        as ⟨r, out', _, hd⟩
      simp only [OaepDecrypted, rsaesOaepDecrypt, bv_length, hlen, hkv, os2ip_bv,
        hlt, hcheck, ne_eq, not_true_eq_false, and_false, and_self, ↓reduceIte, hi2, Option.bind_some]
      cases r with
      | Err e =>
        obtain ⟨rfl, hd⟩ := hd
        rw [hd]
      | Ok s =>
        obtain ⟨hd, ho⟩ := hd
        rw [hd]
        exact ⟨rfl, ho⟩

/-- Decryption with a valid key: RSAES-OAEP-DECRYPT, section 7.1.2, with
RSADP as `c^d mod n`, the first form RFC 8017 gives the private key. The
fault check never fails. -/
def OaepDecryptedValid (N D : Nat) (H : List Byte → List Byte) (L : Nat)
    (label ciphertext : List Byte) (r : core.result.Result (List Byte) error.Error) : Prop :=
  r = match (if ciphertext.length = octetLen N ∧ os2ip ciphertext < N then
      (i2osp (os2ip ciphertext ^ D % N) (octetLen N)).bind (emeOaepDecode H L label) else none) with
    | some message => .Ok message
    | none => .Err .DecryptFailed

/-- For prime factors the CRT relations turn RSADP by the CRT into `c^d mod n`
and rule the fault out. -/
theorem OaepDecrypted.valid {N E D P Q DP DQ QI L : Nat} {H : List Byte → List Byte}
    {label ciphertext : List Byte} {r : core.result.Result (List Byte) error.Error}
    (hrel : CrtRelations N P Q D DP DQ QI E) (hP : P.Prime) (hQ : Q.Prime)
    (h : OaepDecrypted N E P Q DP DQ QI H L label ciphertext r) :
    OaepDecryptedValid N D H L label ciphertext r := by
  unfold OaepDecrypted at h
  dsimp only at h
  rw [if_neg fun hf => hf.2.2 (hrel.rsasp1Crt_pow hP hQ hf.2.1)] at h
  rw [OaepDecryptedValid, h, rsaesOaepDecrypt, hrel.rsasp1Crt_eq hP hQ]
  split <;> rename_i heq <;> rw [heq]

/-- `DecryptingKey::decrypt` with a key whose factors are prime, from the CRT
relations its loader checked: RFC 8017 section 7.1.2 with `d`. -/
theorem rsa_oaep_decrypt_valid_spec (h : Runs) {L : Nat} (hs : HashSpec inst H B L max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (held : low.entry.Entry.assert_held = ok ())
-- COPY-BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hi : IfmaCheckReturns)
-- COPY-END x86_64
    (dk : high.oaep.DecryptingKey) (ha : OaepBound dk.public inst)
    (N E D P Q DP DQ QI : Nat) (hk : RsaKeysOf dk.key dk.public.key N E D P Q DP DQ QI)
    (hPp : P.Prime) (hQp : Q.Prime)
-- COPY-BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64))
    (hcrt : dk.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- COPY-END x86_64
-- aarch64:     (hcrt : dk.key.p.used.val = 16 ∨ dk.key.p.used.val = 32)
    (ciphertext label : Slice U8) (hl : label.length ≤ max) :
    dk.decrypt ciphertext label ⦃ r =>
      match r with
      | .Ok m => high.oaep.Plaintext.Insts.CoreConvertAsRefSliceU8.as_ref m ⦃ s =>
          OaepDecryptedValid N D H L (bv label.val) (bv ciphertext.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepDecryptedValid N D H L (bv label.val) (bv ciphertext.val) (.Err e) ⦄ := by
-- COPY-BEGIN x86_64
  apply WP.spec_mono (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held adx hadx hi dk ha N E D P Q DP
    DQ QI hk hp hcrt ciphertext label hl)
-- COPY-END x86_64
-- aarch64:   apply WP.spec_mono (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held dk ha N E D P Q DP
-- aarch64:     DQ QI hk hcrt ciphertext label hl)
  rintro (m | e) hr
  · exact WP.spec_mono hr fun s hs => hs.valid hk.crt hPp hQp
  · exact hr.valid hk.crt hPp hQp

end rind.x86_64
