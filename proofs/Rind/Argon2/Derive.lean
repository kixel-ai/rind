module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Api
public import Rind.Argon2.Final
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2
open rind.argon2 rind.argon2.low.generic.argon2

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

variable {params : high.argon2.Params} {cost : mid.argon2.Cost} {geometry : mid.argon2.Geometry}
  {g : low.Argon2Kernel} {memory : Argon2Memory}

/-- Follow the Rust driver on a successful allocation, from the requested
cost in H₀ through the rounded geometry to the tag from the last column. -/
theorem argon2id_spec (hp : Legal params) (h64 : System.Platform.numBits = 64)
    (hc : params.cost = ok cost) (hg : mid.argon2.Geometry.new cost = ok geometry)
    (ha : Argon2Memory.new (UScalar.cast .Usize cost.lanes) geometry.lane_len = ok (.Ok memory))
    (hk : low.Argon2Kernel.new = ok g) (password salt secret data out : Slice U8)
    (hn : 0 < out.length) :
    mid.argon2.argon2id cost password salt secret data out ⦃ status result =>
      status = .Ok () ∧ result.length = out.length ∧
      Tag cost geometry g memory password.val salt.val secret.val data.val out.length result.val ⦄ := by
  have hv := geometry_valid params hp
  rw [hc, WP.spec_ok, hg, WP.spec_ok] at hv
  obtain ⟨hv, hlanes, hp', hseg, hpasses⟩ := hv
  have hcost := hc
  simp only [high.argon2.Params.cost, ok.injEq] at hcost
  have hl : (UScalar.cast .Usize cost.lanes).val = geometry.lanes.val := by
    rw [U32.cast_Usize_val_eq, hlanes, ← hcost]
  have hmem := new_holds hl ha
  simp only [mid.argon2.argon2id, low.mcdt.Mcdt.enter, lift, bind_ok, hg, ha,
    core.result.Result.Insts.CoreOpsTry.branch, mid.blake2b.MAX_OUT_LEN, Array.to_slice_mut, hk]
  step with blake2b_new_spec 64#usize (by decide) (by decide) as ⟨ctx, h⟩
  step with blake2b_update_spec h _ as ⟨c1, h1⟩
  step with blake2b_update_spec h1 _ as ⟨c2, h2⟩
  step with blake2b_update_spec h2 _ as ⟨c3, h3⟩
  step with blake2b_update_spec h3 _ as ⟨c4, h4⟩
  step with blake2b_update_spec h4 _ as ⟨c5, h5⟩
  step with blake2b_update_spec h5 _ as ⟨c6, h6⟩
  step with update_prefixed_spec h6 password as ⟨c7, h7⟩
  step with update_prefixed_spec h7 salt as ⟨c8, h8⟩
  step with update_prefixed_spec h8 secret as ⟨c9, h9⟩
  step with update_prefixed_spec h9 data as ⟨c10, h10⟩
  let buf := Array.repeat 64#usize 0#u8
  step with blake2b_finish_spec h10 buf.to_slice (by simp [buf]) (by decide) as ⟨digest, hd, hh⟩
  let h0 := buf.from_slice digest
  have hh0 : h0.val = initialHash cost.lanes.val out.length cost.memory_kib.val cost.passes.val
      password.val salt.val secret.val data.val := by
    rw [show h0.val = digest.val from Array.from_slice_val _ _ hd]
    simp only [Array.val_to_slice, List.nil_append, le32_len, Slice.len_val] at hh
    simp only [le32_word, mid.argon2.VERSION, mid.argon2.ARGON2ID] at hh
    exact hh
  obtain ⟨filled, hf, hfilled⟩ := returned (fill_spec geometry hv h64 hpasses g memory h0 hmem)
  simp only [h0, buf] at hf
  rw [hf, bind_ok]
  step with final_block_spec hv hfilled _ hl as ⟨last, hlast⟩
  step with block_to_le_bytes_spec last as ⟨bytes, hb⟩
  step with long_hash_init_spec out.len (by rwa [Slice.len_val]) as ⟨c, hinit⟩
  step with blake2b_update_spec hinit _ as ⟨c', hfinal⟩
  rw [Slice.len_val, Array.val_to_slice] at hfinal
  step with long_hash_finish_spec out hfinal as ⟨result, hlen, htag⟩
  refine ⟨hlen, h0, filled, hh0, by rw [← hcost]; exact hlanes, by rw [← hcost]; exact hp',
    by rw [← hcost]; exact hseg, hv.lane_len, hf, hfilled, ?_⟩
  rw [htag, hb, hlast, hl]

variable {password salt : Slice U8}

/-- A successful public derivation has empty secret and associated data. -/
theorem derive_spec (hp : Legal params) (h64 : System.Platform.numBits = 64)
    (hc : params.cost = ok cost) (hg : mid.argon2.Geometry.new cost = ok geometry)
    (ha : Argon2Memory.new (UScalar.cast .Usize cost.lanes) geometry.lane_len = ok (.Ok memory))
    (hk : low.Argon2Kernel.new = ok g) (out : Slice U8)
    (h : password.length ≤ U32.max ∧ salt.length ≤ U32.max ∧ out.length ≤ U32.max ∧
      8 ≤ salt.length ∧ 4 ≤ out.length) :
    high.argon2.Secret.derive (some password) params salt out ⦃ status result =>
      status = .Ok () ∧ result.length = out.length ∧
      Tag cost geometry g memory password.val salt.val [] [] out.length result.val ⦄ := by
  simp only [high.argon2.Secret.derive, low.entry.Entry.new_secret, bind_ok, check_lengths_spec,
    Slice.len_val, h, and_self, ite_true, core.result.Result.Insts.CoreOpsTry.branch,
    hc, password_eq, lift]
  exact argon2id_spec hp h64 hc hg ha hk password salt (Std.Array.empty U8).to_slice
    (Std.Array.empty U8).to_slice out (by omega)

/-- Verification compares the complete newly derived tag and reports
BadSignature on a mismatch, assuming comparison and wiping meet their contracts. -/
theorem verify_spec (hp : Legal params) (h64 : System.Platform.numBits = 64)
    (hc : params.cost = ok cost) (hg : mid.argon2.Geometry.new cost = ok geometry)
    (ha : Argon2Memory.new (UScalar.cast .Usize cost.lanes) geometry.lane_len = ok (.Ok memory))
    (hk : low.Argon2Kernel.new = ok g) (tag : Slice U8)
    (h : password.length ≤ U32.max ∧ salt.length ≤ U32.max ∧ tag.length ≤ U32.max ∧
      8 ≤ salt.length ∧ 4 ≤ tag.length)
    (hr : reserveSucceeds 0 tag.length = true)
    (hcmp : ∀ x y : Slice U8, low.generic.ct_equal.ct_equal x y ⦃ b => b = decide (x.val = y.val) ⦄)
    (hwipe : ∀ s : Slice U8, low.generic.zeroise.zeroise U8.Insts.RindLowGenericZeroiseZeroable s
      ⦃ _ => True ⦄) :
    high.argon2.Secret.verify (some password) params salt tag ⦃ status =>
      ∃ key, Tag cost geometry g memory password.val salt.val [] [] tag.length key ∧
        status = if key = tag.val then .Ok () else .Err .BadSignature ⦄ := by
  have hlen : (alloc.vec.Vec.new U8).val.length = 0 := by rfl
  simp only [high.argon2.Secret.verify, low.entry.Entry.new_secret, bind_ok, check_lengths_spec,
    Slice.len_val, h, and_self, ite_true, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.try_reserve_exact, hlen, hr, core.result.Result.is_err,
    hc, password_eq, lift, alloc.vec.Vec.deref_mut]
  simp
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 _ _ 0#u8 rfl as ⟨buf, hb⟩
  have hl : buf.slice.length = tag.length := by
    change buf.val.length = tag.length
    simp [hb]
  step with argon2id_spec hp h64 hc hg ha hk password salt (Std.Array.empty U8).to_slice
    (Std.Array.empty U8).to_slice buf.slice (by omega) as ⟨status, key, hs, _, ht⟩
  rw [hl] at ht
  subst status
  simp only [low.ct.into_public, bind_ok]
  step with hcmp _ _ as ⟨b, hcmp'⟩
  step with hwipe _
  simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hcmp'
  simp only [hcmp', decide_eq_true_eq]
  split <;> rename_i he <;> simp only [WP.spec_ok] <;> exact ⟨key.val, ht, by simp [he]⟩

end Rind.Argon2
