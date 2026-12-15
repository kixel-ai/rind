module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Streaming
public import Rind.Argon2.HashSpec
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2
open rind.argon2.mid.blake2b rind.argon2.mid.argon2

theorem le32_word (x : U32) : (core.num.U32.to_le_bytes x).val = le32 x.val := by
  have h := core.num.U32.to_le_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [h, le32]
  simp

theorem le32_len (n : Usize) : (core.num.U32.to_le_bytes (UScalar.cast .U32 n)).val = le32 n.val := by
  have hc : UScalar.cast .U32 n = ⟨BitVec.ofNat 32 n.val⟩ := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; rfl
  have h := core.num.U32.to_le_bytes.step_spec (UScalar.cast .U32 n)
  simp only [lift, WP.spec_ok, hc] at h
  rw [hc]
  exact h

theorem update_prefixed_spec {ctx : Blake2b} {n : Nat} {msg : List U8}
    (h : Hashes ctx n msg) (input : Slice U8) :
    update_len_prefixed ctx input ⦃ next => Hashes next n (msg ++ prefixed input.val) ⦄ := by
  simp only [update_len_prefixed, lift, bind_ok]
  step with blake2b_update_spec h _ as ⟨c, hc⟩
  rw [Array.val_to_slice, le32_len, Slice.len_val] at hc
  simpa only [prefixed, Slice.length, List.append_assoc] using blake2b_update_spec hc input

theorem long_hash_init_spec (n : Usize) (hn : 0 < n.val) :
    long_hash_init n ⦃ ctx => Hashes ctx (min n.val 64) (le32 n.val) ⦄ := by
  unfold long_hash_init MAX_OUT_LEN
  step as ⟨size, hs⟩
  have hv : size.val = min n.val 64 := by rw [hs, core.cmp.impls.OrdUsize.min_val]; rfl
  step with blake2b_new_spec size (by omega) (by omega) as ⟨ctx, hc⟩
  simp only [lift, bind_ok]
  apply WP.spec_mono (blake2b_update_spec hc _)
  intro _ h
  simpa only [List.nil_append, Array.val_to_slice, le32_len, hv] using h

private theorem prefixes_spec (out : Slice U8) (v : Std.Array U8 64#usize)
    (hn : 64 < out.length) :
    long_hash_finish_loop out v 0#usize ⦃ dst last written =>
      dst.length = out.length ∧ written.val < out.length ∧ out.length - written.val ≤ 64 ∧
      dst.val.take written.val ++ Blake.hash (out.length - written.val) last.val =
        prefixes out.length v.val ⦄ := by
  unfold long_hash_finish_loop
  apply loop.spec_decr_nat (fun x => out.length - x.2.2.val)
    (fun x => x.1.length = out.length ∧ x.2.2.val + 64 < out.length ∧
      x.1.val.take x.2.2.val ++ prefixes (out.length - x.2.2.val) x.2.1.val =
        prefixes out.length v.val)
  · rintro ⟨dst, cur, written⟩ ⟨hl, hw, hp⟩
    simp only at hl hw hp ⊢
    unfold long_hash_finish_loop.body MAX_OUT_LEN
    step as ⟨stop, hs⟩
    step as ⟨s, back, _, hlen, hb⟩
    step as ⟨src, hsrc, hsrcl⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s src (by omega) as ⟨part, hc⟩
    have hdst : (back part).length = out.length := by rw [hb, Slice.setSlice!_length, hl]
    have hwritten : (back part).val.take stop.val = dst.val.take written.val ++ cur.val.take 32 := by
      change src.val.length = 32 at hsrcl
      have ht := rind.spec.take_setSlice! dst.val src.val written.val
        (by change written.val + src.val.length ≤ dst.length; omega)
      rw [hsrcl] at ht
      rw [hb, hc, Slice.setSlice!_val, hs, ht, hsrc, Array.val_to_slice]
      simp [List.slice]
    step as ⟨left, hleft⟩
    rw [Slice.len_val, hdst] at hleft
    rw [prefixes, ← List.append_assoc, ← hwritten, Nat.sub_sub, ← hs] at hp
    split
    · rename_i hlast
      have hle : out.length - stop.val ≤ 64 := by scalar_tac
      rw [ite_eq_left hle] at hp
      simp only [WP.spec_ok]
      exact ⟨hdst, by omega, hle, hp⟩
    · rename_i hmore
      have hgt : ¬out.length - stop.val ≤ 64 := by scalar_tac
      rw [ite_eq_right hgt] at hp
      step with blake2b_new_spec 64#usize (by decide) (by decide) as ⟨ctx, hctx⟩
      simp only [lift, bind_ok, Array.to_slice_mut]
      step with blake2b_update_spec hctx _ as ⟨ctx', hctx'⟩
      step with blake2b_finish_spec hctx' cur.to_slice (by simp) (by decide) as ⟨next, hl', hv⟩
      refine ⟨hdst, by omega, ?_, by omega⟩
      rw [Array.from_slice_val _ _ hl', hv, List.nil_append, Array.val_to_slice]
      exact hp
  · simpa using hn

theorem long_hash_finish_spec {ctx : Blake2b} {msg : List U8} (out : Slice U8)
    (h : Hashes ctx (min out.length 64) (le32 out.length ++ msg)) :
    long_hash_finish ctx out ⦃ r => r.length = out.length ∧ r.val = longHash out.length msg ⦄ := by
  simp only [long_hash_finish, MAX_OUT_LEN, UScalar.le_equiv, Slice.len_val, lift, bind_ok,
    Array.to_slice_mut, longHash, show (64#usize).val = 64 by rfl]
  split
  · rename_i hle
    rw [min_eq_left hle] at h
    exact blake2b_finish_spec h out rfl hle
  · rename_i hgt
    have hn : 64 < out.length := by omega
    rw [min_eq_right (by omega)] at h
    step with blake2b_finish_spec h (Array.repeat 64#usize 0#u8).to_slice (by simp) (by decide) as ⟨v, hl, hv⟩
    step with prefixes_spec _ _ hn as ⟨dst, last, written, hd, hw, hleft, hp⟩
    rw [Array.from_slice_val _ _ hl, hv] at hp
    step as ⟨left, hs⟩
    rw [Slice.len_val, hd] at hs
    step with blake2b_new_spec left (by omega) (by omega) as ⟨ctx', hc⟩
    step with blake2b_update_spec hc _ as ⟨final, hf⟩
    step as ⟨tail, back, _, ht, hb⟩
    step with blake2b_finish_spec hf tail (by omega) (by omega) as ⟨digest, hlen, he⟩
    have hdg : digest.val.length = left.val := hlen
    have hdl : dst.val.length = out.length := hd
    constructor
    · simp [Slice.length, hb, hdl]
    · rw [hb, set_tail _ _ _ (by omega), he, List.nil_append, Array.val_to_slice, hs]
      exact hp

/-- Each call to seed_block runs to completion and returns H′ of the
initial digest followed by the column and lane numbers, in that order. -/
theorem seed_block_spec (h0 : Std.Array U8 64#usize) (column lane : U32) :
    seed_block h0 column lane ⦃ block => block = seed h0.val column.val lane.val ⦄ := by
  simp only [seed_block, lift, bind_ok, Array.to_slice_mut]
  generalize Array.repeat 1024#usize 0#u8 = buf
  step with long_hash_init_spec buf.to_slice.len (by simp) as ⟨ctx, hc⟩
  step with blake2b_update_spec hc _ as ⟨ctx1, h1⟩
  step with blake2b_update_spec h1 _ as ⟨ctx2, h2⟩
  step with blake2b_update_spec h2 _ as ⟨ctx3, h3⟩
  have h : Hashes ctx3 (min 1024 64) (le32 1024 ++ (h0.val ++ le32 column.val ++ le32 lane.val)) := by
    simpa [le32_word, List.append_assoc] using h3
  step with long_hash_finish_spec buf.to_slice (msg := h0.val ++ le32 column.val ++ le32 lane.val)
    (by simpa using h) as ⟨bytes, hl, hb⟩
  step with block_from_le_bytes_spec _ as ⟨block, hblock⟩
  rw [hblock, Array.from_slice_val _ _ (by simpa using hl), hb]
  simp [seed]

end Rind.Argon2
