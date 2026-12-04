import Rind.X86_64.AesGcmAvx512
import Rind.X86_64.AesKw
import Rind.X86_64.VaesKey
import Rind.VgAesGcm
import VerifiedGarbage.Spec.Gcm.Prepared

open Aeneas Aeneas.Std Result rind.vale rind.simd
open VG.Spec.Gcm (KeyRounds PreparedRepr)

namespace rind.x86_64

/-!
# verified-garbage's prepared AES-GCM on x86_64

The axioms restate the functional postconditions of the three imported
routines at the Rust call boundary. The wrapper constructs the initial
context from its AES-NI key, calls prepare, and passes the prepared context
and its round count to seal or open. The open contract permits disclosure
of the authentication result and leaves ciphertext intact on failure.
-/

/-- `vg_aes_gcm_prepare_vpclmul_avx512` preserves the first 256 bytes and
writes the GHASH powers as `prepareContract` specifies:
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Spec/Gcm/Prepared.lean#L90
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Proof/Gcm/X86_64/PrepareScrub.lean#L165 -/
axiom vg_aes_gcm_prepare_vpclmul_avx512_spec (ctx : VG.Mem) :
    vgPrepareContext ctx ⦃ m =>
      VG.Spec.Aes.bytesAt m 0 256 = VG.Spec.Aes.bytesAt ctx 0 256 ∧ PreparedRepr m 0 ⦄

/-- `vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512` encrypts in place and
returns the tag, as `sealPreparedContract` specifies:
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Spec/Gcm/Prepared.lean#L250
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Artifacts/AesGcm/X86_64.lean#L70 -/
axiom vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec
    (vk : low.x86_64.aes_gcm_vg.VgKey) (key : List (BitVec 8))
    (hk : KeyRounds vk.ctx 0 vk.rounds key) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    low.x86_64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        VG.Spec.Gcm.aesGcmEncrypt key 16 (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄

/-- `vg_aes_gcm_open_prepared_vaes_vpclmul_avx512` returns 1 and decrypts
in place on success, or returns 0 and leaves the input intact, as
`openPreparedContract` specifies. Rust returns whether the result is 1.
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Spec/Gcm/Prepared.lean#L266
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Artifacts/AesGcm/X86_64.lean#L75 -/
axiom vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec
    (vk : low.x86_64.aes_gcm_vg.VgKey) (key : List (BitVec 8))
    (hk : KeyRounds vk.ctx 0 vk.rounds key) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.x86_64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
      match VG.Spec.Gcm.openResult (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) 16
          (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val) with
      | some pt => r.1 = true ∧ bvs r.2.val = pt
      | none => r.1 = false ∧ r.2 = inout ⦄

private theorem split_round_keys (l : List Quad32) (n : Nat) (hl : l.length = n + 1)
    (hn : 0 < n) :
    l[0]! :: (l.drop 1).take (n - 1) ++ [l[n]!] = l := by
  cases l with
  | nil => simp at hl
  | cons k ks =>
    have hks : ks.length = n := by simpa using hl
    have e : n - 1 + 1 = n := by omega
    have hi : n - 1 < ks.length := by omega
    have hlast : (k :: ks)[n]! = ks[n - 1] := by
      conv_lhs => rw [← e]
      simp [hi]
    simp only [List.getElem!_cons_zero, List.drop_succ_cons, List.drop_zero, hlast,
      List.cons_append, List.cons.injEq]
    rw [List.take_append_getElem hi, e, List.take_of_length_le hks.le]
    exact ⟨trivial, rfl⟩

/-- The Rust context takes its round count and complete schedule from the
AES-NI key, and preserves them and the hash subkey across preparation. -/
theorem vg_get_context (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hk : HwKeyIs alg kw key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ vk =>
      vk.rounds = nr alg ∧ PreparedRepr vk.ctx 0 ∧
      VG.Spec.Aes.bytesAt vk.ctx 0 256 =
        VG.Spec.Aes.bytesAt (vgInitialContext (keyToRoundKeys alg kw) (aesEncrypt alg kw 0)) 0 256 ⦄ := by
  have hkeys : key.round_keys.1 :: key.round_keys.2.1 ++ [key.round_keys.2.2] =
      keyToRoundKeys alg kw ∧ key.round_keys.2.1.length + 1 = nr alg := by
    cases key with
    | Aes128 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 10 (by simp) (by decide), by simp [low.x86_64.aes.HwKey.round_keys, nr]⟩
    | Aes192 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 12 (by simp) (by decide), by simp [low.x86_64.aes.HwKey.round_keys, nr]⟩
    | Aes256 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 14 (by simp) (by decide), by simp [low.x86_64.aes.HwKey.round_keys, nr]⟩
  simp only [low.x86_64.aes_gcm_vg.LazyVgKey.get, encrypt_eq key alg kw hk, bind_ok, hkeys.1]
  apply WP.spec_bind (vg_aes_gcm_prepare_vpclmul_avx512_spec _)
  intro m hm
  simp only [WP.spec_ok, hkeys.2, hm.1, hm.2, and_self]

private theorem take_context (m : VG.Mem) (n : Nat) (hn : n ≤ 256) :
    (VG.Spec.Aes.bytesAt m 0 256).take n = VG.Spec.Aes.bytesAt m 0 n := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt, min_eq_left hn])
  intro i _ _
  simp only [VG.Spec.Aes.bytesAt, List.getElem_take, List.getElem_map, List.getElem_range]

private theorem drop_context (m : VG.Mem) :
    (VG.Spec.Aes.bytesAt m 0 256).drop 240 = VG.Spec.Aes.bytesAt m 240 16 := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt])
  intro i _ _
  simp only [VG.Spec.Aes.bytesAt, List.getElem_drop, List.getElem_map, List.getElem_range,
    zero_add, BitVec.ofNat_add, BitVec.add_comm]
  rfl

private theorem initial_schedule (ks : List Quad32) (h : Quad32) (hn : 16 * ks.length ≤ 240) :
    VG.Spec.Aes.bytesAt (vgInitialContext ks h) 0 (16 * ks.length) = leSeqQuad32ToBytes ks := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt, length_leSeqQuad32ToBytes])
  intro i hi hj
  have hi' : i < 240 := by
    simp only [VG.Spec.Aes.bytesAt, List.length_map, List.length_range] at hi
    omega
  have hi64 : i < 2 ^ 64 := by omega
  simp only [VG.Spec.Aes.bytesAt, List.getElem_map, List.getElem_range, zero_add, vgInitialContext,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.not_le.mpr hi', false_and, ite_false,
    getElem!_pos (leSeqQuad32ToBytes ks) i hj]

private theorem initial_hash_key (ks : List Quad32) (h : Quad32) :
    VG.Spec.Aes.bytesAt (vgInitialContext ks h) 240 16 = leQuad32ToBytes h := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt, leQuad32ToBytes])
  intro i hi _
  have hi' : i < 16 := by simpa [VG.Spec.Aes.bytesAt] using hi
  have hi64 : 240 + i < 2 ^ 64 := by omega
  have ha : (240 + BitVec.ofNat 64 i).toNat = 240 + i := by
    change (BitVec.ofNat 64 240 + BitVec.ofNat 64 i).toNat = _
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  simp only [VG.Spec.Aes.bytesAt, leQuad32ToBytes, List.getElem_map, List.getElem_range, vgInitialContext,
    ha, show 240 ≤ 240 + i by omega, show 240 + i < 256 by omega, true_and, ite_true,
    Nat.add_sub_cancel_left, byte]

/-- A Rust-created prepared context meets VG's key contract. -/
theorem vg_get_key_rounds (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) key) (hlen : raw.length = 4 * nk alg) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ vk =>
      KeyRounds vk.ctx 0 vk.rounds raw ∧ PreparedRepr vk.ctx 0 ⦄ := by
  let kw := seqNat8ToSeqNat32LE raw
  let ks := keyToRoundKeys alg kw
  let hash := aesEncrypt alg kw 0
  have hr : VG.Spec.Aes.rounds (raw.length / 4) = nr alg := by
    rw [hlen]
    cases alg <;> rfl
  have hl : raw.length = 16 ∨ raw.length = 24 ∨ raw.length = 32 := by
    rw [hlen]
    cases alg <;> decide
  have hks : ks.length = nr alg + 1 := by simp [ks, keyToRoundKeys_eq]
  have hsize : 16 * ks.length ≤ 240 := by rw [hks]; cases alg <;> decide
  have hcipher : reverseBytesQuad32 (VG.Spec.Gcm.aes raw 0) = hash := by
    rw [vg.aes_eq alg raw hlen, s2n.rev_zero]
  apply WP.spec_mono (vg_get_context cell key alg kw hw)
  rintro vk ⟨hrv, hprep, hctx⟩
  change VG.Spec.Aes.bytesAt vk.ctx 0 256 = VG.Spec.Aes.bytesAt (vgInitialContext ks hash) 0 256 at hctx
  refine ⟨⟨hl, hrv.trans hr.symm, ?_, ?_⟩, hprep⟩
  · rw [hr, ← hks, ← take_context _ _ (by omega), hctx, take_context _ _ (by omega), initial_schedule _ _ hsize]
    exact (vg.expandKey_eq alg raw hlen).symm
  · rw [VG.Spec.Gcm.ctxH, VG.Spec.Gcm.blockAt, zero_add, ← drop_context, hctx, drop_context,
      initial_hash_key, vg.ofBytes_eq _ (by simp [leQuad32ToBytes]), leBytesToQuad32_leQuad32ToBytes,
      ← hcipher, reverseBytesQuad32_involutive]

/-- The prepared VG wrapper encrypts in place and returns Vale's full tag. -/
theorem vg_seal_spec (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) key) (hlen : raw.length = 4 * nk alg)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (ha : 8 * aad.length < 2 ^ 64) (hi : 8 * inout.length < 2 ^ 64) :
    (do let vk ← low.x86_64.aes_gcm_vg.LazyVgKey.get cell key
        low.x86_64.aes_gcm_vg.VgKey.seal vk nonce aad inout) ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  apply WP.spec_bind (vg_get_key_rounds cell key alg raw hw hlen)
  rintro vk ⟨hk, hp⟩
  apply WP.spec_mono (vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec vk raw hk hp nonce aad inout)
  intro r hr
  rw [VG.Spec.Gcm.aesGcmEncrypt, vg.encrypt_eq alg raw _ (vg.aes_eq alg raw hlen)
    (bvs nonce.val) (bvs inout.val) (bvs aad.val) (by simp [bvs]) (by simpa [bvs] using ha)
    (by simpa [bvs] using hi)] at hr
  exact hr

/-- The prepared VG wrapper returns Vale's authentication result and leaves
the ciphertext intact if the tag does not match. -/
theorem vg_open_spec (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) key) (hlen : raw.length = 4 * nk alg)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (ha : 8 * aad.length < 2 ^ 64) (hi : 8 * inout.length < 2 ^ 64) :
    (do let vk ← low.x86_64.aes_gcm_vg.LazyVgKey.get cell key
        low.x86_64.aes_gcm_vg.VgKey.open vk nonce aad inout tag) ⦃ r =>
      r.2.length = inout.length ∧
      let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
      if o.2 then r.1 = true ∧ bvs r.2.val = o.1 else r.1 = false ∧ r.2 = inout ⦄ := by
  apply WP.spec_bind (vg_get_key_rounds cell key alg raw hw hlen)
  rintro vk ⟨hk, hp⟩
  apply WP.spec_mono (vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vk raw hk hp nonce aad inout tag)
  rintro r ⟨hl, ho⟩
  rw [vg.openResult_eq alg raw _ (vg.aes_eq alg raw hlen) _ _ _ _
    (by simp) (by simpa using ha) (by simpa using hi)] at ho
  refine ⟨hl, ?_⟩
  dsimp only at ho ⊢
  split at ho <;> simp_all

/-- A Zen 5 constructor sets up an AES-NI key and a table with a lazy VG
context. Both are used by the VG branch of the seal and open dispatcher. -/
theorem aes_gcm_new_vg (h : RunsAesHw) (alg : Algorithm) (key : Slice U8)
    (hlen : key.length = 4 * nk alg)
    (token : low.x86_64.cpu.HaveAvx512ForAesGcm) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (h512 : low.x86_64.cpu.HaveAvx512ForAesGcm.check = ok (some token))
    (hzen : low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5 token = ok true)
    (hvg : core.bool.Bool.then
      low.x86_64.ghash.GhashTableAvx512.new.closure.Insts.CoreOpsFunctionFnOnceTupleLazyVgKey
      true token = ok (some cell)) :
    mid.aes_gcm.AesGcm.new key ⦃ g =>
      ∃ hk table, g.key = .Hw hk ∧ g.gh = .Avx512 table ∧ table.vg = some cell ∧
        HwKeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) hk ⦄ := by
  obtain ⟨e, he⟩ := h.1
  obtain ⟨hw, hhw⟩ := h.2.1
  have hlen' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    cases alg <;> simp_all [nk]
  unfold mid.aes_gcm.AesGcm.new
  rw [he, bind_ok, expand_key_eq key hlen']
  apply WP.spec_bind (aes_key_new_spec h alg key hlen)
  rintro _ ⟨-, hk, rfl, hkey⟩
  let hash := core.num.U128.from_be_bytes
    (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE (bvs key.val)) (mkfour 0 0 0 0)))
  obtain ⟨table, ht, -, -, -, hcell⟩ := avx512_new_tables hash hw token true (some cell) hzen hvg
  simp only [encrypt_zero _ _ _ hkey, lift, bind_ok, low.x86_64.ghash.GhashTable.new, hhw, h512, ht,
    WP.spec_ok, hash]
  exact ⟨hk, table, rfl, rfl, hcell, hkey⟩

/-- On the VG branch, the Rust seal dispatcher returns Vale's ciphertext and tag. -/
theorem seal_vg_dispatch (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hvg : 6144 ≤ inout.length) (ha : 8 * aad.length < 2 ^ 64) (hi : 8 * inout.length < 2 ^ 64) :
    low.x86_64.aes_gcm.seal (.Hw hk) (.Avx512 table) nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  have h : inout.len ≥ low.x86_64.aes_gcm.VG_FROM := by
    simpa [low.x86_64.aes_gcm.VG_FROM, Slice.len_val] using hvg
  unfold low.x86_64.aes_gcm.seal
  apply WP.spec_bind (vale_avx512_none true hk table aad inout)
  rintro _ rfl
  simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left h, Std.bind_assoc, bind_ok]
  exact vg_seal_spec cell hk alg raw hw hlen nonce aad inout ha hi

/-- On the VG branch, the Rust open dispatcher authenticates Vale's tag. -/
theorem open_vg_dispatch (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvg : 6144 ≤ inout.length) (ha : 8 * aad.length < 2 ^ 64) (hi : 8 * inout.length < 2 ^ 64) :
    low.x86_64.aes_gcm.open (.Hw hk) (.Avx512 table) nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
      let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
      if o.2 then r.1 = true ∧ bvs r.2.val = o.1 else r.1 = false ∧ r.2 = inout ⦄ := by
  have h : inout.len ≥ low.x86_64.aes_gcm.VG_FROM := by
    simpa [low.x86_64.aes_gcm.VG_FROM, Slice.len_val] using hvg
  unfold low.x86_64.aes_gcm.open
  apply WP.spec_bind (vale_avx512_none false hk table aad inout)
  rintro _ rfl
  simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left h, Std.bind_assoc, bind_ok]
  exact vg_open_spec cell hk alg raw hw hlen nonce aad inout tag ha hi

/-- The VG sealing branch preserves the buffers on a bad length and otherwise
produces AES-GCM's ciphertext and tag. -/
theorem aes_gcm_encrypt_vg (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : 6144 ≤ inout.length) :
    mid.aes_gcm.AesGcm.encrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes_gcm.AesGcm.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  · simp only [hl, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (seal_vg_dispatch hk alg raw hw hlen table cell hcell nonce aad inout hvg
      (by omega) (by omega))
    rintro ⟨tg, out⟩ ⟨hout, htag⟩
    simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair,
      Array.from_slice_self, bind_ok, lift]
    step*

/-- The VG opening branch refuses bad lengths and zeroes the buffer if the
tag fails authentication. -/
theorem aes_gcm_decrypt_vg (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : 6144 ≤ inout.length) :
    mid.aes_gcm.AesGcm.decrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
        if o.2 then r.1 = .Ok () ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes_gcm.AesGcm.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  · simp only [hl, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (open_vg_dispatch hk alg raw hw hlen table cell hcell nonce aad inout tag hvg
      (by omega) (by omega))
    rintro ⟨valid, out⟩ ⟨hout, htag⟩
    dsimp only at htag ⊢
    split at htag
    · rename_i ht
      obtain ⟨rfl, hp⟩ := htag
      simp only [ht, ite_true]
      simp only [low.ct.into_public, low.ct.public_slice, bind_ok]
      step*
    · rename_i ht
      obtain ⟨rfl, rfl⟩ := htag
      simp only [ht, Bool.false_eq_true, ite_false]
      simp only [low.ct.into_public, bind_ok]
      step*

private theorem vg_cases (table : low.x86_64.ghash.GhashTableAvx512) (inout : Slice U8) :
    (table.vg = none ∨ inout.len < low.x86_64.aes_gcm.VG_FROM) ∨
    ∃ cell, table.vg = some cell ∧ 6144 ≤ inout.length := by
  cases h : table.vg with
  | none => exact .inl (.inl rfl)
  | some cell =>
    by_cases hlen : inout.len < low.x86_64.aes_gcm.VG_FROM
    · exact .inl (.inr hlen)
    · exact .inr ⟨cell, rfl, by
        simpa [low.x86_64.aes_gcm.VG_FROM, Slice.len_val] using le_of_not_gt hlen⟩

/-- AVX-512 sealing composes VG, both intrinsic paths, and the VAES wrapper
at the lengths where the Rust dispatcher selects them. -/
theorem aes_gcm_encrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hkey : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table.clmul)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : Avx512UpdateSpec true hk alg (seqNat8ToSeqNat32LE raw) table inout) :
    mid.aes_gcm.AesGcm.encrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  rcases vg_cases table inout with hv | ⟨cell, hcell, hv⟩
  · simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_encrypt_avx512_tagged he hk alg (seqNat8ToSeqNat32LE raw) hkey table ht htc nonce aad inout tag hv hvaes
  · exact aes_gcm_encrypt_vg he hk alg raw hkey hlen table cell hcell nonce aad inout tag hv

/-- AVX-512 opening composes the same dispatcher and clears the buffer if
authentication fails on any branch. -/
theorem aes_gcm_decrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hkey : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table.clmul)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : Avx512UpdateSpec false hk alg (seqNat8ToSeqNat32LE raw) table inout) :
    mid.aes_gcm.AesGcm.decrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
        if o.2 then r.1 = .Ok () ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  rcases vg_cases table inout with hv | ⟨cell, hcell, hv⟩
  · simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_decrypt_avx512_tagged he hheld hk alg (seqNat8ToSeqNat32LE raw) hkey table ht htc nonce aad inout tag hv hvaes
  · exact aes_gcm_decrypt_vg he hk alg raw hkey hlen table cell hcell nonce aad inout tag hv

/-- Separate-tag seal rejects invalid lengths and otherwise implements AES-GCM. -/
abbrev AesGcmSealSpec (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad inout : Slice U8) : Prop :=
    aead.Key.seal_in_place_separate_tag (.AesGcm g) nonce aad inout ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        ∃ tag, r.1 = .Ok tag ∧ r.2.length = inout.length ∧
          (bvs r.2.val, bvs tag.bytes.val) =
            gcmEncrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) ⦄

/-- Lift the mid-level encryption contract to the separate-tag AEAD API. -/
theorem aes_gcm_seal_of_encrypt (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad inout : Slice U8)
    (hencrypt : ∀ tag, g.encrypt nonce.bytes aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
          (bvs r.2.1.val, bvs r.2.2.val) = gcmEncrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) ⦄) :
    AesGcmSealSpec g alg raw nonce aad inout := by
  unfold AesGcmSealSpec
  unfold aead.Key.seal_in_place_separate_tag aead.Sealer.seal
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (hencrypt _)
  rintro ⟨r, out, tag⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    exact (WP.spec_ok _).2 (by rw [ite_eq_left (by assumption)]; exact ⟨rfl, rfl⟩)
  · obtain ⟨rfl, hl, henc⟩ := hr
    exact (WP.spec_ok _).2 (by rw [ite_eq_right (by assumption)]; exact ⟨⟨tag⟩, rfl, hl, henc⟩)

/-- Separate-tag open implements AES-GCM and clears the buffer on authentication failure. -/
abbrev AesGcmOpenSpec (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8) : Prop :=
    aead.Key.open_in_place_separate_tag (.AesGcm g) nonce aad tag inout ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) (bvs tag.bytes.val)
        if o.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄

/-- Lift the mid-level decryption contract to the separate-tag AEAD API. -/
theorem aes_gcm_open_of_decrypt (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8)
    (hdecrypt : g.decrypt nonce.bytes aad inout tag.bytes ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) (bvs tag.bytes.val)
        if o.2 then r.1 = .Ok () ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄) :
    AesGcmOpenSpec g alg raw nonce aad tag inout := by
  unfold AesGcmOpenSpec
  unfold aead.Key.open_in_place_separate_tag aead.Sealer.open
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.open]
  apply WP.spec_bind hdecrypt
  rintro ⟨r, out⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    exact (WP.spec_ok _).2 (by simp_all)
  · split at hr <;> obtain ⟨rfl, hout⟩ := hr <;>
      exact (WP.spec_ok _).2 (by simp_all)

/-- The separate-tag AEAD seal follows the prepared VG branch at its dispatch
length on a key with a VG context. -/
theorem aes_gcm_seal_vg (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (nonce : aead.Nonce) (aad inout : Slice U8) (hvg : 6144 ≤ inout.length) :
    AesGcmSealSpec ⟨.Hw hk, .Avx512 table⟩ alg raw nonce aad inout :=
  aes_gcm_seal_of_encrypt ⟨.Hw hk, .Avx512 table⟩ alg raw nonce aad inout
    (fun tag => aes_gcm_encrypt_vg he hk alg raw hw hlen table cell hcell nonce.bytes aad inout tag hvg)

/-- The separate-tag AEAD open follows the prepared VG branch, including
clearing the output on failed authentication. -/
theorem aes_gcm_open_separate_tag_vg (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (inout : Slice U8) (hvg : 6144 ≤ inout.length) :
    AesGcmOpenSpec ⟨.Hw hk, .Avx512 table⟩ alg raw nonce aad tag inout :=
  aes_gcm_open_of_decrypt ⟨.Hw hk, .Avx512 table⟩ alg raw nonce aad tag inout
    (aes_gcm_decrypt_vg he hk alg raw hw hlen table cell hcell nonce.bytes aad inout tag.bytes hvg)

end rind.x86_64
