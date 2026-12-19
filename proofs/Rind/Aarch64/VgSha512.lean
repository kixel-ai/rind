module
public import Rind.Aarch64.Generated.VgSha512
public import Rind.Aarch64.Abi
public import Rind.VgPbkdf2
public import Rind.Sha2Lemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.aarch64

/-- The hardware path's Rust-level contract, independent of VG's memory spec. -/
def RunsSha512Hw : Prop :=
  ∀ (c : low.aarch64.cpu.HaveSha3) (state : Std.Array U64 8#usize)
    (blocks : Slice U8) (hm : blocks.length % 128 = 0),
    low.aarch64.sha512.compress_hw c state blocks ⦃ r =>
      r.val = compress state.val blocks.val ⦄

open VG.Spec.Sha512 in
private theorem blocks_eq (m : VG.Mem) (p : VG.Addr) (len : Nat) (H : HashValue)
    (n : Nat) (hn : n * 128 ≤ len) :
    compressBlocks H m p n = compressList H (bytesAt m p len) n := by
  induction n with
  | zero => simp only [compressBlocks, compressList, List.range_zero, List.foldl_nil]
  | succ n ih =>
    unfold compressBlocks compressList at *
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    apply congrArg (VG.Spec.Sha512.compress _)
    funext j
    have h (k : Nat) (hk : k < 128) :
        (bytesAt m p len).getD (128 * n + k) 0 =
          m (p + BitVec.ofNat 64 (128 * n) + BitVec.ofNat 64 k) := by
      have hpos : 128 * n + k < len := by omega
      simp [bytesAt, List.getD_eq_getElem?_getD, hpos, BitVec.add_assoc, ← BitVec.ofNat_add_ofNat]
    simp only [blockAt, parseBlock]
    simp only [h (8 * j) (by omega), h (8 * j + 1) (by omega), h (8 * j + 2) (by omega),
      h (8 * j + 3) (by omega), h (8 * j + 4) (by omega), h (8 * j + 5) (by omega),
      h (8 * j + 6) (by omega), h (8 * j + 7) (by omega)]

theorem vg_sha512_compress_sha512_spec (run : sha512_compress_exec)
    (c : low.aarch64.cpu.HaveSha3)
    (state : Std.Array U64 8#usize) (blocks : Slice U8) (H : VG.Spec.Sha512.HashValue)
    (hH : H.toList = state.val.map (·.bv)) (hm : blocks.length % 128 = 0) :
    low.aarch64.sha512.compress_hw c state blocks ⦃ r =>
      r.val.map (·.bv) =
        (VG.Spec.Sha512.compressList H (blocks.val.map (·.bv)) (blocks.val.length / 128)).toList ⦄ := by
  apply WP.spec_mono (vg_sha512_compress_sha512_ffi run c state blocks hm
    (aapcs64_call (.vg (.sha512_compress c state blocks hm))))
  rintro r ⟨s, p, n, m, m', hn, hs, hb, hr, post⟩
  change (VG.Spec.Sha512.stateAt m s).toList = state.val.map (·.bv) at hs
  change VG.Spec.Sha512.bytesAt m p blocks.length = blocks.val.map (·.bv) at hb
  change (VG.Spec.Sha512.stateAt m' s).toList = r.val.map (·.bv) at hr
  have he := Vector.toList_inj.mp (hs.trans hH.symm)
  rw [← hr, post, hn, he, blocks_eq _ _ blocks.length _ _ (Nat.div_mul_le_self _ _), hb]

private theorem map_bv_injective : Function.Injective (List.map (fun x : U64 => x.bv)) :=
  List.map_injective_iff.2 fun x y h => by cases x; cases y; simp_all

/-- The wrapper computes rind's `compress`. -/
@[step]
theorem compress_hw_spec (run : sha512_compress_exec) (c : low.aarch64.cpu.HaveSha3)
    (state : Std.Array U64 8#usize)
    (blocks : Slice U8) (hm : blocks.length % 128 = 0) :
    low.aarch64.sha512.compress_hw c state blocks ⦃ r => r.val = compress state.val blocks.val ⦄ := by
  apply WP.spec_mono (vg_sha512_compress_sha512_spec run c state blocks
    ⟨(state.val.map (·.bv)).toArray, by simp⟩ rfl hm)
  intro r hr
  apply map_bv_injective
  rw [hr]
  exact vg.sha512_compressList blocks.val state.val _ rfl

end rind.aarch64
