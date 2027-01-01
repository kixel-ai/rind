module
public import Rind.X86_64.Generated.AesKeyLayout
public import Rind.X86_64.Ghash
public import Rind.X86_64.AesNiBridge
public import Rind.X86_64.AesNohwKey
public import Rind.X86_64.VpaesFfi
public import Rind.X86_64.ValeAesGcm
public import Rind.Aes
import Rind.CallDescProof
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64
open rind.x86_64.aes

/-! ## Key expansion -/

/-- A key whose every round key `round_keys!` copied from the schedule holds the schedule. -/
theorem copied {N : Usize} {k s : Std.Array (Std.Array U8 16#usize) N} (h : ∀ i < N.val, k.val[i]! = s.val[i]!) :
    k = s := by
  rw [Std.Array.eq_iff]
  refine List.ext_getElem (by rw [k.property, s.property]) fun i h1 h2 => ?_
  have := h i (by rw [← k.property]; exact h1)
  rwa [getElem!_pos _ i h1, getElem!_pos _ i h2] at this

theorem index_key {N : Usize} (s : Std.Array (Std.Array U8 16#usize) N) (i : Usize) (hi : i.val < N.val) :
    Std.Array.index_usize s i = ok s.val[i.val]! := by
  have hi' : i.val < s.val.length := by rw [s.property]; exact hi
  have found : s[i]? = some s.val[i.val]! := by
    rw [getElem!_pos s.val i.val hi']
    exact List.getElem?_eq_getElem hi'
  rw [Std.Array.index_usize, found]

theorem update_key {N : Usize} (s : Std.Array (Std.Array U8 16#usize) N) (i : Usize) (b : Std.Array U8 16#usize)
    (hi : i.val < N.val) : Std.Array.update s i b = ok (s.set i b) := by
  have hi' : i.val < s.val.length := by rw [s.property]; exact hi
  have found : s[i]? = some s.val[i.val]! := by
    rw [getElem!_pos s.val i.val hi']
    exact List.getElem?_eq_getElem hi'
  rw [Std.Array.update, found]
  rfl

/-- Each copy of `round_keys!` extends the round keys copied by one. -/
theorem copy_next {N : Usize} {k s : Std.Array (Std.Array U8 16#usize) N} {i : Usize} {n : Nat} (hi : i.val < N.val)
    (hn : n = i.val + 1) (h : ∀ j < i.val, k.val[j]! = s.val[j]!) :
    ∀ j < n, (k.set i s.val[i.val]!).val[j]! = s.val[j]! := by
  intro j hj
  have hk : j < k.val.length := by rw [k.property]; omega
  rw [Std.Array.set_val_eq, getElem!_pos _ j (by rwa [List.length_set]), List.getElem_set]
  split
  · next e => rw [e]
  · next e => rw [← getElem!_pos k.val j hk]; exact h j (by omega)

/-- The schedule's round keys, copied in order from the first. -/
macro "round_keys_copied" : tactic =>
  `(tactic| (refine copied ?_; repeat refine copy_next (by decide) (by decide) ?_
             exact fun _ h => absurd h (Nat.not_lt_zero _)))

theorem aes128_new_spec (key : Std.Array U8 16#usize) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.AesKey128.new key hw ⦃ k =>
      k.round_keys.val.map decodeKeyBlock = keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (bvs key.val)) ∧
      k.rounds = 9#u32 ⦄ := by
  unfold low.x86_64.aes.AesKey128.new
  apply WP.spec_bind (aesNi.aes128_expand_spec _ key)
  intro s hs
  simp (discharger := decide) only [index_key, update_key, bind_ok, lift]
  rw [WP.spec_ok]
  refine ⟨Eq.trans ?_ hs, rfl⟩
  refine congrArg (fun k : Std.Array (Std.Array U8 16#usize) 11#usize => k.val.map decodeKeyBlock) ?_
  round_keys_copied

theorem aes192_new_spec (key : Std.Array U8 24#usize) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.AesKey192.new key hw ⦃ k =>
      k.round_keys.val.map decodeKeyBlock = keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (bvs key.val)) ∧
      k.rounds = 11#u32 ⦄ := by
  unfold low.x86_64.aes.AesKey192.new
  apply WP.spec_bind (aesNi.aes192_expand_spec _ key)
  intro s hs
  simp (discharger := decide) only [index_key, update_key, bind_ok, lift]
  rw [WP.spec_ok]
  refine ⟨Eq.trans ?_ hs, rfl⟩
  refine congrArg (fun k : Std.Array (Std.Array U8 16#usize) 13#usize => k.val.map decodeKeyBlock) ?_
  round_keys_copied

theorem aes256_new_spec (key : Std.Array U8 32#usize) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.AesKey256.new key hw ⦃ k =>
      k.round_keys.val.map decodeKeyBlock = keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (bvs key.val)) ∧
      k.rounds = 13#u32 ⦄ := by
  unfold low.x86_64.aes.AesKey256.new
  apply WP.spec_bind (aesNi.aes256_expand_spec _ key)
  intro s hs
  simp (discharger := decide) only [index_key, update_key, bind_ok, lift]
  rw [WP.spec_ok]
  refine ⟨Eq.trans ?_ hs, rfl⟩
  refine congrArg (fun k : Std.Array (Std.Array U8 16#usize) 15#usize => k.val.map decodeKeyBlock) ?_
  round_keys_copied

/-! ## The block cipher -/

theorem load_zero : loadBytes (Std.Array.repeat 16#usize 0#u8).val = mkfour 0 0 0 0 := by
  simp only [loadBytes, Std.Array.repeat_val]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_leBytesToQuad32 _ hk]
  have : k / 8 < 16 := by omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_replicate]
  rw [ite_eq_left (by simpa using this)]
  simp [mkfour]

/-- A block read big-endian, as `u128::from_be_bytes` reads `storeBytes`'s bytes, is
Vale's `reverse_bytes_quad32` of it. -/
theorem from_be_bytes_store (q : BitVec 128) :
    (core.num.U128.from_be_bytes (storeBytes q)).bv = reverseBytesQuad32 q := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have e : (storeBytes q).val.map U8.bv = leQuad32ToBytes q := by
    simp [storeBytes, Std.Array.from_val, Function.comp_def]
  simp only [core.num.U128.from_be_bytes, reverseBytesQuad32, leBytesToQuad32, rind.exec.packLE_eq, BitVec.fromBEBytes]
  rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_cast, BitVec.getLsbD_cast, e]


/-! ## The equivalent inverse cipher -/

/-- `KeyExpansionEIC`'s round keys, reversed as AES-NI's routines read them. -/
theorem aes128_new_inverse_spec (key : Std.Array U8 16#usize) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.AesKey128.new_inverse key hw ⦃ d =>
      (d.round_keys.val.map decodeKeyBlock).reverse =
        eqInvRoundKeys .AES_128 (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (bvs key.val))) ∧
      d.rounds = 9#u32 ⦄ := by
  unfold low.x86_64.aes.AesKey128.new_inverse
  simp only [lift, bind_ok]
  apply WP.spec_bind (aesNi.aes128_expand_spec _ key)
  intro s hs
  apply WP.spec_bind (aesNi.aes128_invert_spec _ s)
  intro r hr
  simp (discharger := decide) only [index_key, update_key, bind_ok]
  rw [WP.spec_ok]
  refine ⟨Eq.trans ?_ (hr.trans (congrArg _ hs)), rfl⟩
  refine congrArg (fun k : Std.Array (Std.Array U8 16#usize) 11#usize => (k.val.map decodeKeyBlock).reverse) ?_
  round_keys_copied

theorem aes192_new_inverse_spec (key : Std.Array U8 24#usize) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.AesKey192.new_inverse key hw ⦃ d =>
      (d.round_keys.val.map decodeKeyBlock).reverse =
        eqInvRoundKeys .AES_192 (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (bvs key.val))) ∧
      d.rounds = 11#u32 ⦄ := by
  unfold low.x86_64.aes.AesKey192.new_inverse
  simp only [lift, bind_ok]
  apply WP.spec_bind (aesNi.aes192_expand_spec _ key)
  intro s hs
  apply WP.spec_bind (aesNi.aes192_invert_spec _ s)
  intro r hr
  simp (discharger := decide) only [index_key, update_key, bind_ok]
  rw [WP.spec_ok]
  refine ⟨Eq.trans ?_ (hr.trans (congrArg _ hs)), rfl⟩
  refine congrArg (fun k : Std.Array (Std.Array U8 16#usize) 13#usize => (k.val.map decodeKeyBlock).reverse) ?_
  round_keys_copied

theorem aes256_new_inverse_spec (key : Std.Array U8 32#usize) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.AesKey256.new_inverse key hw ⦃ d =>
      (d.round_keys.val.map decodeKeyBlock).reverse =
        eqInvRoundKeys .AES_256 (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (bvs key.val))) ∧
      d.rounds = 13#u32 ⦄ := by
  unfold low.x86_64.aes.AesKey256.new_inverse
  simp only [lift, bind_ok]
  apply WP.spec_bind (aesNi.aes256_expand_spec _ key)
  intro s hs
  apply WP.spec_bind (aesNi.aes256_invert_spec _ s)
  intro r hr
  simp (discharger := decide) only [index_key, update_key, bind_ok]
  rw [WP.spec_ok]
  refine ⟨Eq.trans ?_ (hr.trans (congrArg _ hs)), rfl⟩
  refine congrArg (fun k : Std.Array (Std.Array U8 16#usize) 15#usize => (k.val.map decodeKeyBlock).reverse) ?_
  round_keys_copied

/-! ## `AesKey`: its CPU check, key expansion, and block cipher -/

/-- The feature checks needed by the AES-NI key constructors. -/
def AesHwChecks : Prop :=
  (∃ hw, low.x86_64.cpu.HaveAesHardware.check = ok (some hw)) ∧
  (∃ s, low.x86_64.cpu.HaveSsse3.check = ok s)

/-- Without SSSE3 the hardware check and the vpaes check both return None. -/
def AesSse2Checks : Prop :=
  low.x86_64.cpu.HaveAesHardware.check = ok none ∧
  low.x86_64.cpu.HaveSsse3.check = ok none

/-- SSSE3 selects vpaes whenever the full hardware feature set is missing. -/
def AesSsse3Checks : Prop :=
  low.x86_64.cpu.HaveAesHardware.check = ok none ∧
  ∃ ss, low.x86_64.cpu.HaveSsse3.check = ok (some ss)

/-- The entry guard passes and the CPU selects a verified AES backend. -/
def RunsAes : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (AesHwChecks ∨ AesSse2Checks ∨ AesSsse3Checks)

/-- rind runs its AES-NI key expansion and block cipher on this CPU: its entry
guard passes, and its CPU-feature checks find AES-NI, PCLMULQDQ, SSSE3, and
SSE4.1. None reads an input. -/
def RunsAesHw : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ AesHwChecks

/-- `expand_key` of a key of 16 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_16_eq (key : Slice U8) (hk : key.length = 16) :
    mid.aes.expand_key key = mid.aes.expand_copy 16#usize key := by
  have hv : key.len.val = 16 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 16#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `expand_key` of a key of 24 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_24_eq (key : Slice U8) (hk : key.length = 24) :
    mid.aes.expand_key key = mid.aes.expand_copy 24#usize key := by
  have hv : key.len.val = 24 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 24#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `expand_key` of a key of 32 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_32_eq (key : Slice U8) (hk : key.length = 32) :
    mid.aes.expand_key key = mid.aes.expand_copy 32#usize key := by
  have hv : key.len.val = 32 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 32#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `mid::aes::expand_dec_key` passes `AesDecKey::new` its key unchanged. -/
theorem expand_dec_key_eq (key : Slice U8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    mid.aes.expand_dec_key key = low.x86_64.aes.AesDecKey.new key := by
  rcases hk with hk | hk | hk <;>
    simp (config := { decide := true }) [mid.aes.expand_dec_key, mid.aes.copy_dec_key,
      core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice, low.ct.secret_slice, hk]
  all_goals
    split
    · simp only [bind_ok]
    · rename_i hne
      exact absurd (by apply UScalar.eq_of_val_eq; simp [hk]) hne

theorem expand_key128_mode_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 16) :
    mid.aes.expand_key key ⦃ k => ∃ k128, k = .Hw (.Aes128 k128) ∧
      (k128.round_keys.val.map decodeKeyBlock) = keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (bvs key.val)) ∧
      k128.rounds = 9#u32 ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩, ⟨ss, hss⟩⟩ := h
  rw [expand_key_16_eq key hk]
  unfold mid.aes.expand_copy low.x86_64.aes.AesKey.new
  step*
  have hl : copy_key1.len.val = 16 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 16#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, hss, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap]
  apply WP.spec_bind (aes128_new_spec _ hw)
  intro k ⟨hrk, rounds⟩
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_, rounds⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

theorem expand_key256_mode_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 32) :
    mid.aes.expand_key key ⦃ k => ∃ k256, k = .Hw (.Aes256 k256) ∧
      (k256.round_keys.val.map decodeKeyBlock) = keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (bvs key.val)) ∧
      k256.rounds = 13#u32 ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩, ⟨ss, hss⟩⟩ := h
  rw [expand_key_32_eq key hk]
  unfold mid.aes.expand_copy low.x86_64.aes.AesKey.new
  step*
  have hl : copy_key1.len.val = 32 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 32#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, hss, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap]
  apply WP.spec_bind (aes256_new_spec _ hw)
  intro k ⟨hrk, rounds⟩
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_, rounds⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

theorem expand_key192_mode_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 24) :
    mid.aes.expand_key key ⦃ k => ∃ k192, k = .Hw (.Aes192 k192) ∧
      (k192.round_keys.val.map decodeKeyBlock) = keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (bvs key.val)) ∧
      k192.rounds = 11#u32 ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩, ⟨ss, hss⟩⟩ := h
  rw [expand_key_24_eq key hk]
  unfold mid.aes.expand_copy low.x86_64.aes.AesKey.new
  step*
  have hl : copy_key1.len.val = 24 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 24#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, hss, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap]
  apply WP.spec_bind (aes192_new_spec _ hw)
  intro k ⟨hrk, rounds⟩
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_, rounds⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

/-- The first bytes of the AES-NI key are the round keys, in forward order. -/
def hwRoundKeys : low.x86_64.aes.HwKey → List Quad32
  | .Aes128 k => (k.round_keys.val.map decodeKeyBlock)
  | .Aes192 k => (k.round_keys.val.map decodeKeyBlock)
  | .Aes256 k => (k.round_keys.val.map decodeKeyBlock)

private theorem block_bytes (b : Std.Array U8 16#usize) : leQuad32ToBytes (decodeKeyBlock b) = abi.bytes b := by
  refine (leQuad32ToBytes_leBytesToQuad32' _ (by simp)).trans (abi.flatMap_u8 b.val).symm

/-- The record that assembly reads begins with the bytes of the round keys. -/
theorem hwKeyBytes_schedule (k : low.x86_64.aes.HwKey) :
    (hwKeyBytes k).take (16 * (vgCtrRounds k + 1)) = (hwRoundKeys k).flatMap leQuad32ToBytes := by
  have first {n : Usize} (keys : Std.Array (Std.Array U8 16#usize) n) (rest : List (BitVec 8)) :
      (abi.bytes keys ++ rest).take (16 * n.val) = (keys.val.map decodeKeyBlock).flatMap leQuad32ToBytes := by
    rw [List.take_left' (by simp), List.flatMap_map]
    exact List.flatMap_congr fun b _ => (block_bytes b).symm
  cases k with
  | Aes128 k => exact first k.round_keys _
  | Aes192 k => exact first k.round_keys _
  | Aes256 k => exact first k.round_keys _

/-- The AES-NI key holds Vale's round keys of the AES key `kw` for `alg`. -/
def HwKeyIs (alg : Algorithm) (kw : List (BitVec 32)) : low.x86_64.aes.HwKey → Prop
  | .Aes128 k => alg = .AES_128 ∧ (k.round_keys.val.map decodeKeyBlock) = keyToRoundKeys .AES_128 kw
  | .Aes192 k => alg = .AES_192 ∧ (k.round_keys.val.map decodeKeyBlock) = keyToRoundKeys .AES_192 kw
  | .Aes256 k => alg = .AES_256 ∧ (k.round_keys.val.map decodeKeyBlock) = keyToRoundKeys .AES_256 kw

theorem hwkey_encrypt_block (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwKeyIs alg kw hk) (b : Std.Array U8 16#usize) :
    low.x86_64.aes.HwKey.encrypt_block hk b = ok (storeBytes (aesEncrypt alg kw (loadBytes b.val))) := by
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.x86_64.aes.HwKey.encrypt_block, low.x86_64.aes.AesKey128.encrypt_block, aesNi.aes128_encrypt_eq,
      hrk, aesEncrypt]
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.x86_64.aes.HwKey.encrypt_block, low.x86_64.aes.AesKey192.encrypt_block, aesNi.aes192_encrypt_eq,
      hrk, aesEncrypt]
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.x86_64.aes.HwKey.encrypt_block, low.x86_64.aes.AesKey256.encrypt_block, aesNi.aes256_encrypt_eq,
      hrk, aesEncrypt]

/-- `AesKey::encrypt_block` calls the same routines itself. -/
theorem hw_encrypt_block (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwKeyIs alg kw hk) (b : Std.Array U8 16#usize) :
    low.x86_64.aes.AesKey.encrypt_block (.Hw hk) b =
      ok (storeBytes (aesEncrypt alg kw (loadBytes b.val))) := by
  rw [← hwkey_encrypt_block hk alg kw h b]
  cases hk <;> rfl

/-- `AesKey::encrypt_words` differs only in how it passes AES-NI the block. -/
theorem encrypt_words_eq (k : low.x86_64.aes.AesKey) (b : Std.Array U8 16#usize) :
    low.x86_64.aes.AesKey.encrypt_words k b = low.x86_64.aes.AesKey.encrypt_block k b := by
  cases k with
  | Hw k =>
    cases k <;> simp only [low.x86_64.aes.AesKey.encrypt_words, low.x86_64.aes.AesKey.encrypt_block,
      aesNi.aes128_encrypt_words_eq, aesNi.aes128_encrypt_eq, aesNi.aes192_encrypt_words_eq,
      aesNi.aes192_encrypt_eq, aesNi.aes256_encrypt_words_eq, aesNi.aes256_encrypt_eq]
  | Vpaes k => rfl
  | Nohw k => rfl

/-- The AES-NI decryption key holds `KeyExpansionEIC`'s round keys for the AES
key `kw` and `alg`, in reverse. -/
def HwDecKeyIs (alg : Algorithm) (kw : List (BitVec 32)) : low.x86_64.aes.HwDecKey → Prop
  | .Aes128 k => alg = .AES_128 ∧ (k.round_keys.val.map decodeKeyBlock).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)
  | .Aes192 k => alg = .AES_192 ∧ (k.round_keys.val.map decodeKeyBlock).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)
  | .Aes256 k => alg = .AES_256 ∧ (k.round_keys.val.map decodeKeyBlock).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)

/-- `AesDecKey::decrypt_block` replaces the block with FIPS 197's decryption of it. -/
theorem hw_decrypt_block_spec (hk : low.x86_64.aes.HwDecKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwDecKeyIs alg kw hk) (b : Std.Array U8 16#usize) :
    low.x86_64.aes.AesDecKey.decrypt_block (.Hw hk) b = ok (storeBytes (aesDecrypt alg kw (loadBytes b.val))) := by
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.x86_64.aes.AesDecKey.decrypt_block, lift, aesNi.aes128_decrypt_eq, bind_ok, hrk, aesDecrypt]
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.x86_64.aes.AesDecKey.decrypt_block, lift, aesNi.aes192_decrypt_eq, bind_ok, hrk, aesDecrypt]
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.x86_64.aes.AesDecKey.decrypt_block, lift, aesNi.aes256_decrypt_eq, bind_ok, hrk, aesDecrypt]

/-- An AES-NI encryption key's `rounds`, its `AES_KEY`'s round count. -/
def hwRounds : low.x86_64.aes.HwKey → Nat
  | .Aes128 k => k.rounds.val
  | .Aes192 k => k.rounds.val
  | .Aes256 k => k.rounds.val

/-- An AES-NI decryption key's `rounds`, its `AES_KEY`'s round count. -/
def hwDecRounds : low.x86_64.aes.HwDecKey → Nat
  | .Aes128 k => k.rounds.val
  | .Aes192 k => k.rounds.val
  | .Aes256 k => k.rounds.val

/-- SSE2 holds compact round keys. The vpaes and AES-NI layouts include
the round count read by the respective assembly routines. -/
def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesKey) : Prop :=
  key.length = 4 * nk alg ∧
    ((∃ nk, k = .Nohw nk ∧ low.x86_64.aes_nohw.KeyIs alg (seqNat8ToSeqNat32LE key) nk) ∨
      (∃ vk, k = .Vpaes vk ∧ vpaes.KeyIs alg (seqNat8ToSeqNat32LE key) vk) ∨
      ∃ hk, k = .Hw hk ∧ HwKeyIs alg (seqNat8ToSeqNat32LE key) hk ∧ hwRounds hk = nr alg - 1)

/-- SSE2 uses the forward keys in reverse. The vpaes and AES-NI keys use the equivalent
inverse round keys and the round count read by aws-lc's routines. -/
def AesDecIs (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesDecKey) : Prop :=
  key.length = 4 * nk alg ∧
    ((∃ nk, k = .Nohw nk ∧ low.x86_64.aes_nohw.KeyIs alg (seqNat8ToSeqNat32LE key) nk) ∨
      (∃ vk, k = .Vpaes vk ∧ vpaes.DecKeyIs alg (seqNat8ToSeqNat32LE key) vk) ∨
      ∃ hk, k = .Hw hk ∧ HwDecKeyIs alg (seqNat8ToSeqNat32LE key) hk ∧ hwDecRounds hk = nr alg - 1)

/-- `expand_key` of a key of `alg`'s length holds its round keys and round
count for aws-lc's AES-NI routines. -/
theorem expand_hw_mode_spec (h : RunsAesHw) (alg : Algorithm) (key : Slice U8)
    (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => ∃ hw, k = .Hw hw ∧
      HwKeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) hw ∧ hwRounds hw = nr alg - 1 ⦄ := by
  cases alg
  · exact WP.spec_mono (expand_key128_mode_spec h key (by simpa [nk] using hk))
      fun k ⟨k128, hk1, hk2, hk3⟩ => ⟨_, hk1, ⟨rfl, hk2⟩, by simp [hwRounds, hk3, nr]⟩
  · exact WP.spec_mono (expand_key192_mode_spec h key (by simpa [nk] using hk))
      fun k ⟨k192, hk1, hk2, hk3⟩ => ⟨_, hk1, ⟨rfl, hk2⟩, by simp [hwRounds, hk3, nr]⟩
  · exact WP.spec_mono (expand_key256_mode_spec h key (by simpa [nk] using hk))
      fun k ⟨k256, hk1, hk2, hk3⟩ => ⟨_, hk1, ⟨rfl, hk2⟩, by simp [hwRounds, hk3, nr]⟩

/-- Without SSSE3 the expanded key has the compact FIPS 197 schedule. -/
theorem expand_sse2_key_spec (h : AesSse2Checks) (alg : Algorithm) (key : Slice U8)
    (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => ∃ nk, k = .Nohw nk ∧
      low.x86_64.aes_nohw.KeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) nk ⦄ := by
  obtain ⟨hhw, hss⟩ := h
  have hcopy : mid.aes.expand_key key = mid.aes.expand_copy key.len key := by
    cases alg <;> simp [nk] at hk <;>
      simp only [mid.aes.expand_key, Slice.len_val, hk] <;> congr 1 <;> scalar_tac
  rw [hcopy]
  unfold mid.aes.expand_copy
  have hn : key.length ≤ 32 := by rw [hk]; cases alg <;> decide
  step*
  simp only [low.ct.secret_slice, copy_key1_post, low.x86_64.aes.AesKey.new, hhw, hss, bind_ok, Slice.len_val, hk]
  cases alg <;> simp only [nk, Nat.reduceMul]
  all_goals
    step with low.x86_64.aes_nohw.new_spec _ key hk as ⟨k, h⟩
    exact ⟨k, rfl, h⟩

/-- SSSE3 key expansion produces the rotated vpaes schedule. -/
theorem expand_ssse3_key_spec (h : AesSsse3Checks) (alg : Algorithm) (key : Slice U8)
    (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => ∃ vk, k = .Vpaes vk ∧
      vpaes.KeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) vk ⦄ := by
  obtain ⟨hhw, ss, hss⟩ := h
  have hcopy : mid.aes.expand_key key = mid.aes.expand_copy key.len key := by
    cases alg <;> simp [nk] at hk <;>
      simp only [mid.aes.expand_key, Slice.len_val, hk] <;> congr 1 <;> scalar_tac
  rw [hcopy]
  unfold mid.aes.expand_copy
  have hn : key.length ≤ 32 := by rw [hk]; cases alg <;> decide
  step*
  simp only [low.ct.secret_slice, copy_key1_post, low.x86_64.aes.AesKey.new, hhw, hss, bind_ok, Slice.len_val, hk]
  cases alg <;> simp only [nk, Nat.reduceMul]
  all_goals
    step with vpaes.new_spec _ key hk ss as ⟨k, h⟩
    exact ⟨k, rfl, h⟩

/-- Key expansion selects the same AES implementation as the CPU checks. -/
theorem expand_key_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8)
    (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => AesIs alg (bvs key.val) k ⦄ := by
  have hl : (bvs key.val).length = 4 * nk alg := by simpa using hk
  rcases h with ⟨he, hw | hs | hv⟩
  · exact WP.spec_mono (expand_hw_mode_spec ⟨he, hw⟩ alg key hk) fun _ h => ⟨hl, .inr (.inr h)⟩
  · exact WP.spec_mono (expand_sse2_key_spec hs alg key hk) fun _ h => ⟨hl, .inl h⟩
  · exact WP.spec_mono (expand_ssse3_key_spec hv alg key hk) fun _ h => ⟨hl, .inr (.inl h)⟩

/-- Decryption uses the same CPU checks and key size as encryption. -/
theorem dec_key_new_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8)
    (hk : key.length = 4 * nk alg) :
    low.x86_64.aes.AesDecKey.new key ⦃ k => AesDecIs alg (bvs key.val) k ⦄ := by
  have hb : (bvs key.val).length = 4 * nk alg := by simpa using hk
  rcases h.2 with ⟨⟨hw, hhw⟩, ⟨ss, hss⟩⟩ | ⟨hhw, hss⟩ | ⟨hhw, ss, hss⟩
  case inr.inl =>
    simp only [low.x86_64.aes.AesDecKey.new, hhw, hss, bind_ok, Slice.len_val, hk]
    cases alg <;> simp only [nk, Nat.reduceMul]
    all_goals
      step with low.x86_64.aes_nohw.new_spec _ key hk as ⟨k, h⟩
      exact ⟨hb, .inl ⟨k, rfl, h⟩⟩
  case inr.inr =>
    simp only [low.x86_64.aes.AesDecKey.new, hhw, hss, bind_ok, Slice.len_val, hk]
    cases alg <;> simp only [nk, Nat.reduceMul]
    all_goals
      step with vpaes.dec_new_spec _ key hk ss as ⟨k, h⟩
      exact ⟨hb, .inr (.inl ⟨k, rfl, h⟩)⟩
  have hl : key.len.val = 4 * nk alg := by simpa using hk
  unfold low.x86_64.aes.AesDecKey.new
  cases alg
  · have hl' : key.len = 16#usize := by simp [nk] at hl; scalar_tac
    have hv : key.len.val = 16 := by simp [nk] at hl; exact hl
    simp only [hhw, hss, bind_ok, hl', show ((16#usize : Usize) : Nat) = 16 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte,
      core.result.Result.unwrap]
    apply WP.spec_bind (aes128_new_inverse_spec _ hw)
    intro d ⟨hd, hr⟩
    rw [WP.spec_ok]
    refine ⟨hb, .inr (.inr ⟨_, rfl, ⟨rfl, ?_⟩, by simp [hwDecRounds, hr, nr]⟩)⟩
    rw [hd, Std.Array.from_val]
  · have hl' : key.len = 24#usize := by simp [nk] at hl; scalar_tac
    have hv : key.len.val = 24 := by simp [nk] at hl; exact hl
    simp only [hhw, hss, bind_ok, hl', show ((24#usize : Usize) : Nat) = 24 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte,
      core.result.Result.unwrap]
    apply WP.spec_bind (aes192_new_inverse_spec _ hw)
    intro d ⟨hd, hr⟩
    rw [WP.spec_ok]
    refine ⟨hb, .inr (.inr ⟨_, rfl, ⟨rfl, ?_⟩, by simp [hwDecRounds, hr, nr]⟩)⟩
    rw [hd, Std.Array.from_val]
  · have hl' : key.len = 32#usize := by simp [nk] at hl; scalar_tac
    have hv : key.len.val = 32 := by simp [nk] at hl; exact hl
    simp only [hhw, hss, bind_ok, hl', show ((32#usize : Usize) : Nat) = 32 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte,
      core.result.Result.unwrap]
    apply WP.spec_bind (aes256_new_inverse_spec _ hw)
    intro d ⟨hd, hr⟩
    rw [WP.spec_ok]
    refine ⟨hb, .inr (.inr ⟨_, rfl, ⟨rfl, ?_⟩, by simp [hwDecRounds, hr, nr]⟩)⟩
    rw [hd, Std.Array.from_val]

private theorem result_eq {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases m with
  | ret r => exact congrArg ok ((WP.spec_ok r).mp h)
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem aes_encrypt (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesKey)
    (hk : AesIs alg key k)
    (b : Std.Array U8 16#usize) :
    low.x86_64.aes.AesKey.encrypt_block k b =
      ok (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (bvs b.val)))) := by
  rcases hk.2 with ⟨nk, rfl, h⟩ | ⟨vk, rfl, h⟩ | ⟨hwk, rfl, hwk_is, -⟩
  · exact result_eq (h.encrypt b)
  · exact result_eq (h.encrypt b)
  · exact hw_encrypt_block hwk alg _ hwk_is b

/-- Decryption under a key returned by this backend agrees with FIPS 197. -/
theorem aes_decrypt (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (b : Std.Array U8 16#usize) :
    low.x86_64.aes.AesDecKey.decrypt_block k b =
      ok (storeBytes (aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val))) := by
  rcases hk.2 with ⟨nk, rfl, h⟩ | ⟨vk, rfl, h⟩ | ⟨hwk, rfl, hwk_is, -⟩
  · exact result_eq (h.decrypt b)
  · exact result_eq (h.decrypt b)
  · exact hw_decrypt_block_spec hwk alg _ hwk_is b

/-- The hardware GCM kernels use only the key schedule, independently of the round count. -/
theorem expand_hw_key_spec (h : RunsAesHw) (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length) :
    mid.aes.expand_key key ⦃ k => ∃ hwk, k = .Hw hwk ∧ HwKeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) hwk ⦄ := by
  have hl : key.length = 4 * nk alg := by
    rcases hk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> exact hl
  exact WP.spec_mono (expand_hw_mode_spec h alg key hl) fun _ ⟨hwk, he, hs, _⟩ => ⟨hwk, he, hs⟩

end rind.x86_64
