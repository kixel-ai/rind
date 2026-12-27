module
public import Rind.Aarch64.Abi.Sha256
public import Rind.Aarch64.ShaCall
public import Rind.Aarch64.Sha256Sail
public import Rind.S2nSha256
public import Rind.Sha2Lemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.abi rind.aarch64.model

/-!
# SHA-256's block function on AArch64

`Sha256Sail` lifts the assembly theorems in `Sha256HwAsm` and
`Sha256ScalarAsm` to Arm's Sail model, and `aapcs64_call.sha256` carries them
to the Rust wrappers. Both routines compute s2n-bignum's
`sha256_hash_blocks`, which `S2nSha256` proves implements FIPS 180-4.
Each theorem also proves the trace depends only on the argument registers,
stack pointer and table address. The scalar routine saves 144 bytes below
the stack pointer, feeds forward after each block, and reads K256's final
zero. The hardware routine saves 16 bytes, writes back once and reads
only the constants.

The rule names the release build's own words, and `sha256hw.released` and
`sha256Scalar.released` prove that each routine's program is those.
`admin/assembly-wrapper-bindings` describes the calls from the Rust.
`admin/apple-bytes` compares Apple's copy and `admin/prove vg` cosimulates
the instructions and branch conditions except the linker-filled ADRP/ADD and
final RET.
-/

namespace rind.aarch64

theorem sha256hw.released : object release.sha256.sha256_block_data_order_hw.body =
    ⟨Rind.AArch64.function Rind.AArch64.Sha256Hw.prog⟩ := by release_words

theorem sha256Scalar.released : object release.sha256.sha256_block_data_order_nohw.body =
    ⟨Rind.AArch64.function Rind.AArch64.Sha256Scalar.prog⟩ := by release_words

theorem sha256hw.statics : release.sha256.sha256_block_data_order_hw.statics.map (fun t => (t.symbol, t.bytes)) =
    [(Rind.AArch64.Sha256Hw.kName, le s2n.constants)] := by decide +kernel

theorem sha256Scalar.statics : release.sha256.sha256_block_data_order_nohw.statics.map (fun t => (t.symbol, t.bytes)) =
    [(Rind.AArch64.Sha256Hw.kName, le Rind.AArch64.Sha256Scalar.table)] := by decide +kernel

/-- `sha256_block_data_order_hw_correct`: for `n` blocks, at least one, the
state's eight words, read little-endian, become `sha256_hash_blocks` of the
blocks, each's words read big-endian, from them. -/
@[step]
theorem sha256_block_data_order_hw_spec (c : low.aarch64.cpu.HaveCryptoExt)
    (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hs : blocks.length < 2 ^ 63) :
    low.aarch64.sha256.compress_hw c state blocks ⦃ r =>
      words r.val = s2n.hashBlocks (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄ := by
  refine ((aapcs64_call.sha256 (.sha256Hw c state blocks hs (by omega))).sail sha256hw.released) _ ?_
  intro s h
  obtain ⟨a, rd, wr, constants, apart, -⟩ := shaCall.entry h rfl sha256hw.statics hm hs
  obtain ⟨t, u, run, post⟩ := sha256hw.sha256_block_data_order_hw_sail.1 s
    { n := fun e => by have : 0 = blocks.length / 64 := by { rw [← a.count, e]; rfl }; omega
      sp := a.align
      rd := rd
      wr := wr
      disjoint := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨a.stateFrame, a.dataFrame, apart⟩
      table := constants }
  exact ⟨t, u, run, shaCall.exit rfl rfl rfl post.abi post.x29 post.dit post.mem (post.state.trans
    ((shaCall.hashBlocks_held a _).trans (congrArg (s2n.hashBlocks _ · _) a.state)))⟩

/-- The scalar assembly compares the input pointer with its one-past-end address. -/
@[step]
theorem sha256_block_data_order_nohw_spec (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 64 = 0) (hn : blocks.length ≠ 0) (hs : blocks.length < 2 ^ 63) :
    low.aarch64.sha256.compress_nohw state blocks ⦃ r =>
      words r.val = s2n.hashBlocks (fun i => rind.spec.words (((bv blocks.val).drop (64 * i)).take 64))
        (words state.val) (blocks.length / 64) ⦄ := by
  refine ((aapcs64_call.sha256 (.sha256Nohw state blocks hs (by omega))).sail sha256Scalar.released) _ ?_
  intro s h
  obtain ⟨a, rd, wr, constants, tableFrame, tableState⟩ := shaCall.entry h rfl sha256Scalar.statics hm hs
  have fp : sha256Scalar.fp s - 16 = s.vg.sp - 144 := by unfold sha256Scalar.fp; bv_omega
  have all (r : VG.Region) : r.Contains r.base r.len := by simp [VG.Region.Contains]
  obtain ⟨t, u, run, post⟩ := sha256Scalar.sha256_block_data_order_nohw_sail.1 s
    { len := by unfold sha256Scalar.blocks; rw [a.count]; omega
      size := by unfold sha256Scalar.blocks; rw [a.count]; omega
      align := a.align
      out := wr ▸ ⟨_, .tail _ (.head _), all _⟩
      frame := by rw [fp, wr]; exact ⟨_, .head _, all _⟩
      input := rd ▸ ⟨_, .head _, all _⟩
      constants := rd ▸ ⟨_, .tail _ (.head _), all _⟩
      stateFrame := by rw [fp]; exact a.stateFrame
      dataFrame := by rw [fp]; exact a.dataFrame
      tableFrame := by rw [fp]; exact tableFrame
      dataState := a.dataState
      tableState := tableState
      k := fun j hj => constants j (Nat.lt_succ_of_le hj) }
  refine ⟨t, u, run, shaCall.exit rfl rfl rfl post.abi post.x29 post.dit (fun x hs hf => post.mem x hs ?_)
    (post.hash.trans ((shaCall.hashBlocks_held a _).trans (congrArg (s2n.hashBlocks _ · _) a.state)))⟩
  rw [fp]
  exact hf

/-- Either CPU check result selects a verified routine. Empty input
leaves the digest unchanged before the check. -/
theorem sha256_compress_blocks_spec (hc : ∃ c, low.aarch64.cpu.HaveCryptoExt.check = ok c)
    (h : Std.Array U32 8#usize) (s : Slice U8) (hl : s.length % 64 = 0) (hs : s.length < 2 ^ 63) :
    low.aarch64.sha256.sha256_compress_blocks h s ⦃ h' =>
      words h'.val = (blocks 64 (bv s.val)).foldl sha256.compress (words h.val) ⦄ := by
  obtain ⟨c, hc⟩ := hc
  unfold low.aarch64.sha256.sha256_compress_blocks
  step*
  · have hs : s.val = [] := by
      rw [← List.length_eq_zero_iff]; simp_all
    rw [hs, show bv ([] : List U8) = [] from rfl, blocks]
    simp
  · rw [hc]
    cases c
    · step with sha256_block_data_order_nohw_spec as ⟨r, hr⟩
      rw [hr]
      simpa [bv] using s2n.hashBlocks_eq (words h.val) (by simp [words]) (bv s.val)
    · step with sha256_block_data_order_hw_spec as ⟨r, hr⟩
      rw [hr]
      simpa [bv] using s2n.hashBlocks_eq (words h.val) (by simp [words]) (bv s.val)

end rind.aarch64
