module
public import Rind.Aarch64.GhashPmull
public import Rind.Aarch64.VpaesFfi
public import Rind.AesModesBytes
public import Rind.Iter
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

namespace rind.aarch64
open rind.aarch64.aes

local notation "P" => Polynomial (ZMod 2)

/-- A GHASH table for H on either backend. NEON stores one twisted key,
whereas PMULL also stores its powers. -/
def GhashFor (H : P) : low.aarch64.ghash.GhashTable → Prop
  | .Pmull t => pmull.TableFor H t
  | .Neon t => ∃ h, toPoly h = H ∧ ghashNeon.pair t = rind.s2n.ghashTwist h

namespace ghashNeon
open rind.aarch64.aes.low.aarch64.ghash_neon_armv8

theorem chunksOf_flatMap : ∀ bs : List vpaes.Block, chunksOf 16 (bs.flatMap (·.val)) = bs.map (·.val)
  | [] => rfl
  | b :: bs => by
    rw [List.flatMap_cons, chunksOf_append (by omega) 1 _ _ (by simp), chunksOf_self _ (by omega) (by simp),
      chunksOf_flatMap bs, List.map_cons, List.singleton_append]

/-- `neon_add` folds the whole blocks, then the zero-padded tail if any. -/
theorem neon_add_spec (h : BitVec 128) (t : NeonTable) (ht : pair t = rind.s2n.ghashTwist h) (xi : vpaes.Block)
    (bytes : Slice U8) (hb : bytes.length < 2 ^ 63) :
    low.aarch64.ghash.neon_add t xi bytes ⦃ r =>
      toPoly (blockBE r.val) = ghashPoly (toPoly h) (toPoly (blockBE xi.val)) ((padBlocks bytes.val).map toPoly) ⦄ := by
  unfold low.aarch64.ghash.neon_add
  step with _root_.rind.as_chunks_spec 16#usize (by decide) bytes as ⟨bs, rest, hcat, hrl⟩
  have hlen : 16 * bs.length + rest.length = bytes.length := by
    simp only [Slice.length, ← hcat, List.length_append, rind.modes.length_flatMap16]
  have hj : (bs.val.flatMap (·.val)).length = 16 * bs.length := rind.modes.length_flatMap16 _
  have hrest : chunksRest 16 bytes.val = rest.val := by
    rw [← hcat, chunksRest_append (by omega) _ _ _ hj, chunksRest_of_lt (by simp only [Slice.length] at hrl ⊢; omega)]
  have hsplit : padBlocks bytes.val = bs.val.map (fun b => blockBE b.val) ++
      if rest.val = [] then [] else [tailBlock rest.val] := by
    rw [padBlocks, hrest, ← hcat, chunksOf_append (by omega) _ _ _ hj, chunksOf_flatMap,
      chunksOf_of_lt (by simp only [Slice.length] at hrl ⊢; omega), List.append_nil, List.map_map]
    rfl
  step with ghash_spec h t ht xi bs (by omega) as ⟨x1, hx1⟩
  have hpoly : ∀ z : vpaes.Block, toPoly (blockBE z.val) = ghashPoly (toPoly h) (toPoly (blockBE x1.val))
      ((if rest.val = [] then [] else [tailBlock rest.val]).map toPoly) →
      toPoly (blockBE z.val) = ghashPoly (toPoly h) (toPoly (blockBE xi.val)) ((padBlocks bytes.val).map toPoly) := by
    intro z hz
    rw [hz, hx1, rind.s2n.toPoly_nistGhash, hsplit, List.map_append, ghashPoly_append, List.map_map]
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i he
    have he : rest.val = [] := by simpa [Slice.length] using he
    simp only [WP.spec_ok]
    exact hpoly x1 (by simp [he, ghashPoly_nil])
  · rename_i he
    have he : rest.val ≠ [] := by intro e; apply he; simp [e]
    have hrl' : rest.val.length < 16 := by simp only [Slice.length] at hrl ⊢; omega
    step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
      { «end» := rest.len } (by scalar_tac) as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s rest (by rw [hsl]; simp) as ⟨s1, hs1⟩
    simp only [lift, bind_ok]
    apply WP.spec_mono (ghash_spec h t ht x1 _ (by simp [Slice.length]))
    intro z hz
    refine hpoly z ?_
    have hlast : (back s1).val = rest.val ++ List.replicate (16 - rest.val.length) 0#u8 := by
      have hrep : (Std.Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := rfl
      rw [hback, hs1, hrep, List.setSlice!]
      simp only [List.take_zero, List.length_replicate, Nat.sub_zero, Nat.min_eq_left hrl'.le,
        List.take_of_length_le le_rfl, Nat.zero_add, List.drop_replicate, List.nil_append]
    rw [hz, rind.s2n.toPoly_nistGhash, ite_eq_right he]
    simp [Std.Array.make, hlast, tailBlock]

end ghashNeon

/-- The whole-block call and the optional zero-padded tail implement a
single GHASH on the padded input, including an empty input. Rust bounds the
input as the NEON binding requires. -/
theorem add_dispatch (H : P) (hH : Small H) (t : low.aarch64.ghash.GhashTable) (ht : GhashFor H t)
    (x : Quad32) (bytes : Slice U8) (hb : bytes.length < 2 ^ 63) :
    ∃ y, low.aarch64.ghash.Ghash.add ⟨t, x⟩ bytes = ok ⟨t, y⟩ ∧
      toPoly y = ghashPoly H (toPoly x) ((padBlocks bytes.val).map toPoly) := by
  cases t with
  | Pmull t => exact pmull.ghash_add_spec H hH t ht x bytes
  | Neon t =>
    obtain ⟨h, rfl, ht⟩ := ht
    obtain ⟨r, hr, hp⟩ := vpaes.ok_of_spec (ghashNeon.neon_add_spec h t ht
      (core.num.U128.to_be_bytes ⟨x⟩) bytes hb)
    refine ⟨(core.num.U128.from_be_bytes r).bv, ?_, ?_⟩
    · simp [low.aarch64.ghash.Ghash.add, low.aarch64.ghash.Ghash.state, low.aarch64.ghash.to_u128,
        low.aarch64.ghash.Ghash.set_state, low.aarch64.ghash.from_u128, lift, hr]
    · rw [from_be_blockBE, hp, blockBE_to_be]

end rind.aarch64
