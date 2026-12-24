module
public import Rind.X86_64.Generated.VgAesGcm
public import Rind.X86_64.AesGcmAvx512
public import Rind.X86_64.AesKw
public import Rind.X86_64.VaesKey
public import Rind.LazyBox
import all Rind.LazyBox
public import Rind.Loop
public import Rind.VgGcm
public import VerifiedGarbage.Spec.Gcm.Prepared
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd
open VG.Spec.Gcm (KeyRounds PreparedRepr)

namespace rind.x86_64
open rind.x86_64.aes

/-!
# verified-garbage's prepared AES-GCM on x86_64

On Zen 5, `GhashTableAvx512::new` gives each key a `LazyVgKey`, a cell that
the key's first long message fills with the context `VgKey::new` makes and
later messages reuse. Aeneas translates all of it but the box that holds the
context (`Rind.LazyBox`) and the three assembly calls, whose contracts the
generated bridges state. This module alone opens the box's contract, and
defines the one invariant of a cell's box, `VgCellFor`: it keeps only
contexts of the key it is beside. `Rind.X86_64.AesGcmVaes` carries it from
`AesGcm::new`, where `LazyVgKey::with` makes the table's cell.

`VgKey::new` builds the initial context from its AES-NI key (`VgCtxOf`) and
calls prepare, and `seal` and `open` pass the prepared context and its round
count to VG's. The open contract permits disclosure of the authentication
result and leaves ciphertext intact on failure.

The three calls:

```rust
unsafe fn prepare(ctx: &mut [u64; 129]) {
    // SAFETY: The caller supplies a valid key context and CPU features.
    // The references bound all buffers passed to assembly.
    unsafe { asm_call!(unsafe extern "sysv64" vg_aes_gcm_prepare_vpclmul_avx512(ctx)) }
}

unsafe fn seal_call(
    ctx: &[u64; 129],
    rounds: usize,
    nonce: &[u8; 12],
    aad: &[u8],
    data: &mut [u8],
    tag: &mut [u8; 16],
) {
    // SAFETY: The caller supplies a valid key context and CPU features.
    // The references bound all buffers passed to assembly.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512(ctx, rounds, nonce.as_ptr(), nonce.len(), aad.as_ptr(), aad.len(), data.as_mut_ptr(), data.as_mut_ptr(), data.len(), tag))
    }
}

unsafe fn open_call(
    ctx: &[u64; 129],
    rounds: usize,
    nonce: &[u8; 12],
    aad: &[u8],
    data: &mut [u8],
    tag: &[u8; 16],
) -> u32 {
    // SAFETY: The caller supplies a valid key context and CPU features.
    // The references bound all buffers passed to assembly.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_aes_gcm_open_prepared_vaes_vpclmul_avx512(ctx, rounds, nonce.as_ptr(), nonce.len(), aad.as_ptr(), aad.len(), data.as_mut_ptr(), data.len(), tag.as_ptr(), tag.len()))
    }
}

```
-/

/-- The context bytes before VG computes the powers. x86 stores each round
key and the hash subkey least significant byte first. -/
def vgInitialContext (roundKeys : List Quad32) (hashKey : Quad32) : VG.Mem :=
  fun a =>
    if 240 ≤ a.toNat ∧ a.toNat < 256 then byte hashKey (a.toNat - 240)
    else (leSeqQuad32ToBytes roundKeys)[a.toNat]!

/-- The `VgKey` is one for `key`: it has its round count, and its context's
first 256 bytes are the round keys from byte 0, zeros, and the zero block's
encryption at bytes 240 to 255. -/
def VgCtxOf (key : low.x86_64.aes.HwKey) (vk : low.x86_64.aes_gcm_vg.VgKey) : Prop :=
  vk.rounds.val = key.splitKeys.2.1.length + 1 ∧
  ∃ h, low.x86_64.aes_gcm.encrypt 0 key.splitKeys.1 key.splitKeys.2.1 key.splitKeys.2.2 = ok h ∧
    VG.Spec.Aes.bytesAt (vgCtxMem vk.ctx) 0 256 = VG.Spec.Aes.bytesAt
      (vgInitialContext (key.splitKeys.1 :: key.splitKeys.2.1 ++ [key.splitKeys.2.2]) h) 0 256

/-- The cell's invariant for the key it belongs to: every context its box
keeps is that key's, with the powers its count says it has. Other modules
cannot see what it is (`Rind.LazyBox`). -/
@[no_expose] def VgCellFor (c : low.x86_64.aes_gcm_vg.LazyVgKey) (key : low.x86_64.aes.HwKey) : Prop :=
  rind.lazyBox.Owns c.ctx fun vk => VgCtxOf key vk ∧ PreparedRepr (vgCtxMem vk.ctx) 0

/-- `LazyVgKey::with` makes a cell any key can have. -/
theorem VgCellFor.with {token : low.x86_64.cpu.HaveAvx512ForVgAesGcm} {c : low.x86_64.aes_gcm_vg.LazyVgKey}
    (h : low.x86_64.aes_gcm_vg.LazyVgKey.with token = ok c) (key : low.x86_64.aes.HwKey) : VgCellFor c key := by
  obtain ⟨b, hb⟩ := rind.lazyBox.empty_ok low.x86_64.aes_gcm_vg.VgKey
  simp only [low.x86_64.aes_gcm_vg.LazyVgKey.with, hb, bind_ok, ok.injEq] at h
  subst h
  exact rind.lazyBox.Owns.empty hb _

/-- A clone of a key's cell is one of the same key. -/
theorem VgCellFor.clone {c : low.x86_64.aes_gcm_vg.LazyVgKey} {key : low.x86_64.aes.HwKey} (hc : VgCellFor c key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone c ⦃ c' => VgCellFor c' key ⦄ := by
  unfold low.x86_64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone
  apply WP.spec_bind (rind.lazyBox.Owns.get hc)
  rintro (_ | vk) hr
  · obtain ⟨b, hb⟩ := rind.lazyBox.empty_ok low.x86_64.aes_gcm_vg.VgKey
    simp only [hb, bind_ok, WP.spec_ok]
    exact rind.lazyBox.Owns.empty hb _
  · simp only [low.x86_64.aes_gcm_vg.VgKey.Insts.CoreCloneClone.clone, bind_ok]
    apply WP.spec_bind (rind.lazyBox.full_spec
      (fun vk => VgCtxOf key vk ∧ PreparedRepr (vgCtxMem vk.ctx) 0) vk (hr vk rfl))
    intro b hb
    rw [WP.spec_ok]
    exact hb

/-! ## `VgKey::new` -/

/-- Bytes `16 * j` to `16 * j + 15` of the context. -/
private def ctxBlock (ctx : Std.Array U64 129#usize) (j : Nat) : Quad32 :=
  (ctx.val[2 * j + 1]!).bv ++ (ctx.val[2 * j]!).bv

private theorem mem_block (ctx : Std.Array U64 129#usize) (a : BitVec 64) :
    vgCtxMem ctx a = byte (ctxBlock ctx (a.toNat / 16)) (a.toNat % 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_byte _ _ hk, vgCtxMem, BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and, ctxBlock]
  erw [BitVec.getLsbD_append]
  by_cases h : a.toNat % 16 < 8
  · rw [show a.toNat / 8 = 2 * (a.toNat / 16) by omega, show a.toNat % 8 = a.toNat % 16 by omega]
    simp only [show 8 * (a.toNat % 16) + k < 64 by omega, ite_true]
  · rw [show a.toNat / 8 = 2 * (a.toNat / 16) + 1 by omega]
    simp only [show ¬ 8 * (a.toNat % 16) + k < 64 by omega, ite_false]
    congr 1
    omega

/-- The context's 64 whole blocks are `l`, then zeros. -/
private def Holds (ctx : Std.Array U64 129#usize) (l : List Quad32) : Prop :=
  ∀ j < 64, ctxBlock ctx j = l[j]?.getD 0

/-- Setting a block's two words sets that block and no other. -/
private theorem ctxBlock_set (ctx : Std.Array U64 129#usize) (i1 i4 : Usize) (lo up : U64) (i : Nat)
    (hi : i < 64) (h1 : i1.val = 2 * i) (h4 : i4.val = 2 * i + 1) (j : Nat) :
    ctxBlock ((ctx.set i1 lo).set i4 up) j = if j = i then (up.bv ++ lo.bv : Quad32) else ctxBlock ctx j := by
  have hl : ctx.val.length = 129 := by simp
  have e (k : Nat) : ((ctx.val.set (2 * i) lo).set (2 * i + 1) up)[k]! =
      if 2 * i + 1 = k then up else if 2 * i = k then lo else ctx.val[k]! := by
    rw [rind.vale.getElem!_set (ctx.val.set (2 * i) lo) k up (by rw [List.length_set]; omega),
      rind.vale.getElem!_set ctx.val k lo (by omega)]
  simp only [ctxBlock, Std.Array.set_val_eq, h1, h4]
  rw [e (2 * j + 1), e (2 * j)]
  by_cases h : j = i
  · rw [ite_eq_left (show 2 * i + 1 = 2 * j + 1 by omega), ite_eq_right (show ¬ 2 * i + 1 = 2 * j by omega),
      ite_eq_left (show 2 * i = 2 * j by omega), ite_eq_left h]
  · rw [ite_eq_right (show ¬ 2 * i + 1 = 2 * j + 1 by omega), ite_eq_right (show ¬ 2 * i = 2 * j + 1 by omega),
      ite_eq_right (show ¬ 2 * i + 1 = 2 * j by omega), ite_eq_right (show ¬ 2 * i = 2 * j by omega),
      ite_eq_right h]

/-- A block is its high word above its low one. -/
private theorem block_halves (b : BitVec 128) : ((b >>> 64).setWidth 64 ++ b.setWidth 64) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  first | rw [BitVec.getLsbD_append] | erw [BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hlt : i < 64
  · simp [hlt, hi]
  · simp [hlt, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- The two words `set_block` stores are the block's. -/
private theorem block_words (x y : U128) (hy : y.bv = x.bv >>> 64) :
    ((UScalar.cast .U64 y).bv ++ (UScalar.cast .U64 x).bv : Quad32) = x.bv := by
  change (y.bv.setWidth 64 ++ x.bv.setWidth 64 : Quad32) = x.bv
  rw [hy]
  exact block_halves x.bv

private theorem set_block_spec (ctx : Std.Array U64 129#usize) (i : Usize) (b : Std.Array U8 16#usize)
    (hi : i.val < 64) :
    low.x86_64.aes_gcm_vg.set_block ctx i b ⦃ r =>
      ∀ j < 64, ctxBlock r j = if j = i.val then decodeKeyBlock b else ctxBlock ctx j ⦄ := by
  have hb : (core.num.U128.from_le_bytes b).bv = decodeKeyBlock b := from_le_bytes_bv b
  unfold low.x86_64.aes_gcm_vg.set_block
  step*
  have hblock : block1.bv = decodeKeyBlock b :=
    block1_post.trans (Eq.trans (by first | rfl | simp [core.num.U128.from_le_bytes]) hb)
  have hw : (i5.bv ++ i2.bv : Quad32) = decodeKeyBlock b := by
    rw [i5_post, i2_post]
    exact (block_words block1 i3 i3_post1).trans hblock
  rw [r_post, ctx1_post, ctxBlock_set ctx i1 i4 i2 i5 i.val hi (by omega) (by omega) j, hw]

private theorem Holds.push {ctx r : Std.Array U64 129#usize} {l : List Quad32} {x : Quad32} (h : Holds ctx l)
    (hr : ∀ j < 64, ctxBlock r j = if j = l.length then x else ctxBlock ctx j) : Holds r (l ++ [x]) := by
  intro j hj
  rw [hr j hj]
  split_ifs with e
  · subst e; simp
  · rw [h j hj]
    rcases Nat.lt_or_gt_of_ne e with e | e
    · rw [List.getElem?_append_left e]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem Holds.zero : Holds (Std.Array.repeat 129#usize 0#u64) [] := by
  intro j hj
  simp only [ctxBlock, Std.Array.repeat_val, List.getElem?_nil, Option.getD_none]
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega), List.getElem_replicate,
    List.getElem_replicate]
  decide

private theorem new_loop_spec (middle : Slice (Std.Array U8 16#usize)) (first : Quad32)
    (hm : middle.length ≤ 13) (iter : core.ops.range.Range Usize) (ctx : Std.Array U64 129#usize)
    (hs : iter.start.val ≤ middle.length) (he : iter.end.val = middle.length)
    (h : Holds ctx (first :: (middle.val.take iter.start.val).map decodeKeyBlock)) :
    low.x86_64.aes_gcm_vg.VgKey.new_loop iter ctx middle ⦃ r =>
      Holds r (first :: middle.val.map decodeKeyBlock) ⦄ := by
  unfold low.x86_64.aes_gcm_vg.VgKey.new_loop
  apply loop.spec_decr_nat (fun x => middle.length - x.1.start.val)
    (fun x => x.1.start.val ≤ middle.length ∧ x.1.end.val = middle.length ∧
      Holds x.2 (first :: (middle.val.take x.1.start.val).map decodeKeyBlock))
  · rintro ⟨it, ctx⟩ ⟨hs, he, h⟩
    simp only at hs he h ⊢
    have hv : middle.val.length = middle.length := rfl
    unfold low.x86_64.aes_gcm_vg.VgKey.new_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      have hl : it.start.val < middle.val.length := by omega
      step as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      apply WP.spec_bind (set_block_spec ctx i1 a (by omega))
      intro r hr
      rw [WP.spec_ok]
      have next : Holds r (first :: (middle.val.take it'.start.val).map decodeKeyBlock) := by
        have ha' : a = middle.val[it.start.val] := by first | exact ha | simpa using ha
        have hlen : (first :: (middle.val.take it.start.val).map decodeKeyBlock).length = i1.val := by
          rw [List.length_cons, List.length_map, List.length_take, hi1]
          omega
        rw [hst, List.take_succ_eq_append_getElem hl, List.map_append, ← List.cons_append, List.map_singleton, ← ha']
        apply h.push
        intro j hj
        rw [hr j hj, hlen]
      exact ⟨show it'.start.val ≤ middle.length by omega, show it'.end.val = middle.length by rw [hen]; exact he,
        next, show middle.length - it'.start.val < middle.length - it.start.val by omega⟩
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      rw [WP.spec_ok]
      rwa [List.take_of_length_le (by simp only [Slice.length] at he ⊢; omega)] at h
  · exact ⟨hs, he, h⟩

private theorem byte_zero (i : Nat) : byte 0 i = 0 := by simp [byte]

private theorem schedule_byte : ∀ (l : List Quad32) (a : Nat),
    (leSeqQuad32ToBytes l)[a]! = byte (l[a / 16]?.getD 0) (a % 16)
  | [], a => by
    simp [leSeqQuad32ToBytes]
    exact (show (default : BitVec 8) = 0 by decide).trans (byte_zero (a % 16)).symm
  | q :: l, a => by
    have hq : (leQuad32ToBytes q).length = 16 := by simp [leQuad32ToBytes]
    rw [leSeqQuad32ToBytes, List.flatMap_cons, ← leSeqQuad32ToBytes, List.getElem!_eq_getElem?_getD]
    by_cases h : a < 16
    · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD, leQuad32ToBytes_getElem! q h,
        show a / 16 = 0 by omega, show a % 16 = a by omega]
      rfl
    · rw [List.getElem?_append_right (by omega), hq, ← List.getElem!_eq_getElem?_getD, schedule_byte l (a - 16),
        show a / 16 = (a - 16) / 16 + 1 by omega, show a % 16 = (a - 16) % 16 by omega, List.getElem?_cons_succ]

/-- The key schedule in the first blocks and H in block 15 are the initial context. -/
private theorem initial_context {ctx : Std.Array U64 129#usize} {l : List Quad32} {h : Quad32}
    (hc : ∀ j < 64, ctxBlock ctx j = if j = 15 then h else l[j]?.getD 0) :
    VG.Spec.Aes.bytesAt (vgCtxMem ctx) 0 256 = VG.Spec.Aes.bytesAt (vgInitialContext l h) 0 256 := by
  apply List.map_congr_left
  intro a ha
  have ha : a < 256 := List.mem_range.1 ha
  have e : ((0 : BitVec 64) + BitVec.ofNat 64 a).toNat = a := by simp; omega
  rw [mem_block, vgInitialContext, e, hc _ (by omega)]
  by_cases h15 : 240 ≤ a
  · rw [ite_eq_left (show a / 16 = 15 by omega), ite_eq_left (show 240 ≤ a ∧ a < 256 from ⟨h15, ha⟩),
      show a % 16 = a - 240 by omega]
  · rw [ite_eq_right (show ¬ a / 16 = 15 by omega), ite_eq_right (show ¬ (240 ≤ a ∧ a < 256) by omega), schedule_byte]

/-- A bind that returns ran its first step to a value. -/
private theorem ok_of_bind {α β : Type} {m : Result α} {k : α → Result β} {y : β} (h : Std.bind m k = ok y) :
    ∃ x, m = ok x ∧ k x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k' =>
    have : WP.spec (Std.bind (vis e k') k) (fun _ => True) := by rw [h]; simp [WP.spec_ok]
    rw [bind_vis, WP.spec_vis] at this; exact this.elim
  | div =>
    have : WP.spec (Std.bind div k) (fun _ => True) := by rw [h]; simp [WP.spec_ok]
    rw [bind_div, WP.spec_div] at this; exact this.elim

/-- `HwKey::round_keys`' round keys are the ones the AES round proofs view. -/
private theorem round_keys_split (key : low.x86_64.aes.HwKey) :
    ∃ first middle last, key.round_keys = ok (first, middle, last) ∧ middle.length ≤ 13 ∧
      key.splitKeys = (decodeKeyBlock first, middle.val.map decodeKeyBlock, decodeKeyBlock last) := by
  have h := readKeys_eq key
  have hn : key.splitKeys.2.1.length ≤ 13 := by
    cases key <;> simp [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds]
  unfold readKeys at h
  obtain ⟨⟨first, middle, last⟩, hk, h⟩ := ok_of_bind h
  have h : (decodeKeyBlock first, middle.val.map decodeKeyBlock, decodeKeyBlock last) = key.splitKeys :=
    Result.ok_injective h
  refine ⟨first, middle, last, hk, ?_, h.symm⟩
  rw [← h] at hn
  have hn : (middle.val.map decodeKeyBlock).length ≤ 13 := hn
  rw [List.length_map] at hn
  exact hn

/-- `HwKey::encrypt_block` runs the rounds the model's `encrypt` does. -/
private theorem encrypt_zero_block (key : low.x86_64.aes.HwKey) :
    ∃ h, low.x86_64.aes_gcm.encrypt 0 key.splitKeys.1 key.splitKeys.2.1 key.splitKeys.2.2 = ok h ∧
      low.x86_64.aes.HwKey.encrypt_block key (Std.Array.repeat 16#usize 0#u8) = ok (storeBytes h) := by
  have hz : loadBytes (Std.Array.repeat 16#usize 0#u8).val = 0 := by rw [load_zero]; decide
  cases key with
  | Aes128 k =>
    refine ⟨evalCipher .AES_128 0 (k.round_keys.val.map decodeKeyBlock), ?_, by
      simp only [low.x86_64.aes.HwKey.encrypt_block, low.x86_64.aes.AesKey128.encrypt_block, aes128_block_spec, hz]⟩
    have hl := k.round_keys.property
    simp only [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds]
    generalize k.round_keys.val = l at hl ⊢
    match l, hl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _ =>
      simp [low.x86_64.aes_gcm.encrypt, aesenc_eq, aesenclast_eq, List.foldlM,
        core.core_arch.x86.sse2._mm_xor_si128, evalCipher, evalRounds, nr]
  | Aes192 k =>
    refine ⟨evalCipher .AES_192 0 (k.round_keys.val.map decodeKeyBlock), ?_, by
      simp only [low.x86_64.aes.HwKey.encrypt_block, low.x86_64.aes.AesKey192.encrypt_block,
        aes_block_eq (N := 13#usize) .AES_192 rfl, hz]⟩
    have hl := k.round_keys.property
    simp only [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds]
    generalize k.round_keys.val = l at hl ⊢
    match l, hl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12], _ =>
      simp [low.x86_64.aes_gcm.encrypt, aesenc_eq, aesenclast_eq, List.foldlM,
        core.core_arch.x86.sse2._mm_xor_si128, evalCipher, evalRounds, nr]
  | Aes256 k =>
    refine ⟨evalCipher .AES_256 0 (k.round_keys.val.map decodeKeyBlock), ?_, by
      simp only [low.x86_64.aes.HwKey.encrypt_block, low.x86_64.aes.AesKey256.encrypt_block, aes256_block_spec, hz]⟩
    have hl := k.round_keys.property
    simp only [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds]
    generalize k.round_keys.val = l at hl ⊢
    match l, hl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14], _ =>
      simp [low.x86_64.aes_gcm.encrypt, aesenc_eq, aesenclast_eq, List.foldlM,
        core.core_arch.x86.sse2._mm_xor_si128, evalCipher, evalRounds, nr]

/-- `VgKey::new` makes its key's context. -/
theorem vg_key_new_spec (key : low.x86_64.aes.HwKey) (token : low.x86_64.cpu.HaveAvx512ForVgAesGcm) :
    low.x86_64.aes_gcm_vg.VgKey.new key token ⦃ vk =>
      VgCtxOf key vk ∧ PreparedRepr (vgCtxMem vk.ctx) 0 ⦄ := by
  obtain ⟨first, middle, last, hkeys, hm, hsplit⟩ := round_keys_split key
  obtain ⟨h, henc, hblock⟩ := encrypt_zero_block key
  have hlen : (Slice.len middle).val = middle.length := Slice.len_val middle
  unfold low.x86_64.aes_gcm_vg.VgKey.new
  simp only [hkeys, bind_ok]
  step as ⟨rounds, hrounds⟩
  apply WP.spec_bind (set_block_spec _ 0#usize first (by decide))
  intro c0 h0
  have hv : middle.val.length = middle.length := rfl
  have hr : rounds.val = middle.length + 1 := by omega
  have h0' : Holds c0 (decodeKeyBlock first :: (middle.val.take (0#usize : Usize).val).map decodeKeyBlock) := by
    have h := Holds.push Holds.zero h0
    first | exact h | simpa using h
  have hloop := new_loop_spec middle (decodeKeyBlock first) hm { start := 0#usize, «end» := Slice.len middle } c0
    (by simp) hlen h0'
  apply WP.spec_bind hloop
  intro c1 h1
  apply WP.spec_bind (set_block_spec c1 rounds last (by omega))
  intro c2 h2
  have hl : (decodeKeyBlock first :: middle.val.map decodeKeyBlock).length = rounds.val := by
    rw [List.length_cons, List.length_map]
    omega
  have h2' := h1.push (r := c2) (x := decodeKeyBlock last) (by
    intro j hj
    rw [h2 j hj, hl])
  simp only [hblock, bind_ok]
  apply WP.spec_bind (set_block_spec c2 15#usize (storeBytes h) (by decide))
  intro c3 h3
  apply WP.spec_bind (vg_aes_gcm_prepare_vpclmul_avx512_ffi c3)
  intro ctx post
  rw [WP.spec_ok]
  have hcount : rounds.val = key.splitKeys.2.1.length + 1 := by
    rw [hsplit]
    show rounds.val = (middle.val.map decodeKeyBlock).length + 1
    rw [List.length_map]
    exact hr
  have hinit : VG.Spec.Aes.bytesAt (vgCtxMem c3) 0 256 = VG.Spec.Aes.bytesAt
      (vgInitialContext (key.splitKeys.1 :: key.splitKeys.2.1 ++ [key.splitKeys.2.2]) h) 0 256 := by
    rw [hsplit]
    refine initial_context fun j hj => ?_
    have e := h3 j hj
    rw [decode_store, h2' j hj] at e
    exact e
  exact ⟨⟨hcount, h, henc, post.1.trans hinit⟩, post.2.1⟩

theorem vg_aes_gcm_prepare_vpclmul_avx512_spec (c : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (hc : VgCellFor c key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get c key ⦃ vk => VgCtxOf key vk ∧ PreparedRepr (vgCtxMem vk.ctx) 0 ⦄ := by
  unfold low.x86_64.aes_gcm_vg.LazyVgKey.get
  apply WP.spec_bind (rind.lazyBox.Owns.get hc)
  rintro (_ | vk) hr
  · simp only [low.x86_64.aes_gcm_vg.LazyVgKey.init]
    apply WP.spec_bind (vg_key_new_spec key c.token)
    exact fun vk hvk => rind.lazyBox.Owns.publish hc hvk
  · rw [WP.spec_ok]
    exact hr vk rfl

/-! ## `VgKey::seal` and `VgKey::open` -/

private theorem rounds_fit {vk : low.x86_64.aes_gcm_vg.VgKey} {key : List (BitVec 8)}
    (hk : KeyRounds (vgCtxMem vk.ctx) 0 vk.rounds.val key) : vk.rounds.val < 2 ^ 64 := by
  rw [hk.2.1]
  rcases hk.1 with h | h | h <;> rw [h] <;> decide

theorem vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_spec
    (vk : low.x86_64.aes_gcm_vg.VgKey) (key : List (BitVec 8))
    (hk : KeyRounds (vgCtxMem vk.ctx) 0 vk.rounds.val key) (hp : PreparedRepr (vgCtxMem vk.ctx) 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    low.x86_64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        VG.Spec.Gcm.aesGcmEncrypt key 16 (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  unfold low.x86_64.aes_gcm_vg.VgKey.seal
  apply WP.spec_bind (vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ffi vk.ctx vk.rounds nonce aad inout
    (Std.Array.repeat 16#usize 0#u8) (rounds_fit hk) (by
    intro rounds iv a an d n t he
    refine ⟨?_, hp⟩
    change rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14
    rw [he]
    rw [hk.2.1]
    rcases hk.1 with h | h | h <;> rw [h] <;> decide))
  rintro ⟨out, tg⟩ ⟨hl, iv, a, d, t, m, m', rounds, an, n, he, _, _, hs, hh, hi, ha, hd, ho, ht, post⟩
  have hround := he.trans hk.2.1
  have hkey : VG.Spec.Gcm.KeyRounds m 0 rounds.toNat key := by
    rw [hround] at hs
    exact ⟨hk.1, hround, hs.trans hk.2.2.1, hh.trans hk.2.2.2⟩
  have h := post key hkey
  rw [show (12 : BitVec 64).toNat = 12 from rfl, hi, ha, hd, ho, ht] at h
  exact (WP.spec_ok (tg, out)).2 ⟨hl, h.symm⟩

theorem vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec
    (vk : low.x86_64.aes_gcm_vg.VgKey) (key : List (BitVec 8))
    (hk : KeyRounds (vgCtxMem vk.ctx) 0 vk.rounds.val key) (hp : PreparedRepr (vgCtxMem vk.ctx) 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.x86_64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
      match VG.Spec.Gcm.openResult (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) 16
          (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val) with
      | some pt => r.1 = true ∧ bvs r.2.val = pt
      | none => r.1 = false ∧ r.2 = inout ⦄ := by
  unfold low.x86_64.aes_gcm_vg.VgKey.open
  apply WP.spec_bind (vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ffi vk.ctx vk.rounds nonce aad inout tag
    (rounds_fit hk) (by
    intro rounds iv a an d n t he
    refine ⟨?_, hp⟩
    change rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14
    rw [he]
    rw [hk.2.1]
    rcases hk.1 with h | h | h <;> rw [h] <;> decide))
  rintro ⟨valid, out⟩ ⟨hl, iv, a, d, t, m, m', rounds, an, n, v, he, _, _, hs, hh, hi, ha, hd, ho, ht, hv, post⟩
  have hround := he.trans hk.2.1
  have hkey : VG.Spec.Gcm.KeyRounds m 0 rounds.toNat key := by
    rw [hround] at hs
    exact ⟨hk.1, hround, hs.trans hk.2.2.1, hh.trans hk.2.2.2⟩
  have h := post key hkey
  rw [show (12 : BitVec 64).toNat = 12 from rfl, hi, ha, hd, ho, show (16 : BitVec 64).toNat = 16 from rfl, ht] at h
  have hvalid : valid = 1#u32 ↔ v = 1 := by
    rw [← hv]
    first | exact UScalar.eq_equiv_bv_eq valid 1#u32 | simp [UScalar.eq_equiv_bv_eq]
  refine (WP.spec_ok (decide (valid = 1#u32), out)).2 ⟨hl, ?_⟩
  unfold bvs
  split at h <;> rename_i heq <;> rw [heq]
  · exact ⟨decide_eq_true (hvalid.2 h.1), h.2⟩
  · have hne : ¬ valid = 1#u32 := fun e => by
      have h0 : v = (0 : BitVec 32) := h.1
      exact absurd (h0.symm.trans (hvalid.1 e)) (by decide)
    refine ⟨decide_eq_false hne, Slice.ext _ _ ?_⟩
    have inj : Function.Injective (fun x : U8 => x.bv) := by
      intro x y e
      cases x; cases y; simpa using e
    exact List.map_injective_iff.2 inj h.2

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
    (hk : HwKeyIs alg kw key) (hc : VgCellFor cell key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ vk =>
      vk.rounds.val = nr alg ∧ PreparedRepr (vgCtxMem vk.ctx) 0 ∧
      VG.Spec.Aes.bytesAt (vgCtxMem vk.ctx) 0 256 =
        VG.Spec.Aes.bytesAt (vgInitialContext (keyToRoundKeys alg kw) (aesEncrypt alg kw 0)) 0 256 ⦄ := by
  have hkeys : key.splitKeys.1 :: key.splitKeys.2.1 ++ [key.splitKeys.2.2] =
      keyToRoundKeys alg kw ∧ key.splitKeys.2.1.length + 1 = nr alg := by
    cases key with
    | Aes128 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 10 (by simp [vgSchedule]) (by decide), by simp [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds, nr]⟩
    | Aes192 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 12 (by simp [vgSchedule]) (by decide), by simp [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds, nr]⟩
    | Aes256 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 14 (by simp [vgSchedule]) (by decide), by simp [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds, nr]⟩
  apply WP.spec_mono (vg_aes_gcm_prepare_vpclmul_avx512_spec cell key hc)
  rintro vk ⟨⟨hr, h, he, hctx⟩, hp⟩
  rw [encrypt_eq key alg kw hk, ok.injEq] at he
  subst he
  rw [hkeys.1] at hctx
  exact ⟨hr.trans hkeys.2, hp, hctx⟩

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
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) key) (hlen : raw.length = 4 * nk alg)
    (hc : VgCellFor cell key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ vk =>
      KeyRounds (vgCtxMem vk.ctx) 0 vk.rounds.val raw ∧ PreparedRepr (vgCtxMem vk.ctx) 0 ⦄ := by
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
    rw [vg.gcm_aes_eq alg raw hlen, reverseBytesQuad32_involutive, vg.rev_zero]
  apply WP.spec_mono (vg_get_context cell key alg kw hw hc)
  rintro vk ⟨hrv, hprep, hctx⟩
  change VG.Spec.Aes.bytesAt (vgCtxMem vk.ctx) 0 256 = VG.Spec.Aes.bytesAt (vgInitialContext ks hash) 0 256 at hctx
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
    (hc : VgCellFor cell key) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    (do let vk ← low.x86_64.aes_gcm_vg.LazyVgKey.get cell key
        low.x86_64.aes_gcm_vg.VgKey.seal vk nonce aad inout) ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  apply WP.spec_bind (vg_get_key_rounds cell key alg raw hw hlen hc)
  rintro vk ⟨hk, hp⟩
  apply WP.spec_mono (vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_spec vk raw hk hp nonce aad inout)
  intro r hr
  rw [VG.Spec.Gcm.aesGcmEncrypt, VG.Spec.Gcm.encrypt_eq,
    vg.encryptWith_eq alg raw _ _ _ hlen (by simp [bvs])] at hr
  exact hr

/-- The prepared VG wrapper returns Vale's authentication result and leaves
the ciphertext intact if the tag does not match. -/
theorem vg_open_spec (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) key) (hlen : raw.length = 4 * nk alg)
    (hc : VgCellFor cell key) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) :
    (do let vk ← low.x86_64.aes_gcm_vg.LazyVgKey.get cell key
        low.x86_64.aes_gcm_vg.VgKey.open vk nonce aad inout tag) ⦃ r =>
      r.2.length = inout.length ∧
      let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
      if o.2 then r.1 = true ∧ bvs r.2.val = o.1 else r.1 = false ∧ r.2 = inout ⦄ := by
  apply WP.spec_bind (vg_get_key_rounds cell key alg raw hw hlen hc)
  rintro vk ⟨hk, hp⟩
  apply WP.spec_mono (vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vk raw hk hp nonce aad inout tag)
  rintro r ⟨hl, ho⟩
  rw [VG.Spec.Gcm.openResult, ite_eq_left (by decide), vg.decryptWith_eq alg raw _ _ _ _ hlen (by simp)] at ho
  refine ⟨hl, ?_⟩
  dsimp only at ho ⊢
  split at ho <;> simp_all

/-- On the VG branch, the Rust seal dispatcher returns Vale's ciphertext and tag. -/
theorem seal_vg_dispatch (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (hc : VgCellFor cell hk) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
    low.x86_64.aes_gcm.seal (.Hw hk) (.Avx512 table) nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  unfold low.x86_64.aes_gcm.seal
  apply WP.spec_bind (vale_avx512_none true hk table aad inout)
  rintro _ rfl
  simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left hvg, Std.bind_assoc, bind_ok]
  exact vg_seal_spec cell hk alg raw hw hlen hc nonce aad inout

/-- On the VG branch, the Rust open dispatcher authenticates Vale's tag. -/
theorem open_vg_dispatch (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (hc : VgCellFor cell hk) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
    low.x86_64.aes_gcm.open (.Hw hk) (.Avx512 table) nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
      let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
      if o.2 then r.1 = true ∧ bvs r.2.val = o.1 else r.1 = false ∧ r.2 = inout ⦄ := by
  unfold low.x86_64.aes_gcm.open
  apply WP.spec_bind (vale_avx512_none false hk table aad inout)
  rintro _ rfl
  simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left hvg, Std.bind_assoc, bind_ok]
  exact vg_open_spec cell hk alg raw hw hlen hc nonce aad inout tag

/-- The VG sealing branch preserves the buffers on a bad length and otherwise
produces AES-GCM's ciphertext and tag. -/
theorem aes_gcm_encrypt_vg (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (hc : VgCellFor cell hk) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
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
    apply WP.spec_bind (seal_vg_dispatch hk alg raw hw hlen table cell hcell hc nonce aad inout hvg)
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
    (hcell : table.vg = some cell) (hc : VgCellFor cell hk) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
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
    apply WP.spec_bind (open_vg_dispatch hk alg raw hw hlen table cell hcell hc nonce aad inout tag hvg)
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
    ∃ cell, table.vg = some cell ∧ low.x86_64.aes_gcm.VG_FROM ≤ inout.len := by
  cases h : table.vg with
  | none => exact .inl (.inl rfl)
  | some cell =>
    by_cases hlen : inout.len < low.x86_64.aes_gcm.VG_FROM
    · exact .inl (.inr hlen)
    · exact .inr ⟨cell, rfl, le_of_not_gt hlen⟩

/-- AVX-512 sealing composes VG, both intrinsic paths, and the VAES wrapper
at the lengths where the Rust dispatcher selects them. -/
theorem aes_gcm_encrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hkey : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table.vaes.lowPowers)
    (hvgc : ∀ c, table.vg = some c → VgCellFor c hk)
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
  · exact aes_gcm_encrypt_vg he hk alg raw hkey hlen table cell hcell (hvgc cell hcell) nonce aad inout tag hv

/-- AVX-512 opening composes the same dispatcher and clears the buffer if
authentication fails on any branch. -/
theorem aes_gcm_decrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hkey : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table.vaes.lowPowers)
    (hvgc : ∀ c, table.vg = some c → VgCellFor c hk)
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
  · exact aes_gcm_decrypt_vg he hk alg raw hkey hlen table cell hcell (hvgc cell hcell) nonce aad inout tag hv

end rind.x86_64
