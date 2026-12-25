module
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.AesGcm8x192Sail
public import Rind.Aarch64.GhashCall
public import Rind.Aarch64.S2nAesGcm
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# rind's copies of aws-lc's eight-way AES-192-GCM kernels on aarch64

`low::aarch64::aes_gcm::stitched` runs rind's structured copies of aws-lc's
`aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192` for an AES-192 key on a
table with `eight_way`, which cores with SHA3 build, on its whole blocks in
place.

The two wrapper theorems use the shared AAPCS64 rule, which names the words
of rind's release build, with `sail` in `Rind/Aarch64/AesGcm8x192Sail.lean`.
The kernel compares those words with `encProg` and `decProg`. Lean establishes
the table, round keys, counter, tag and input blocks from the Rust arguments.
Apple's build assembles its own copies, each in a Mach-O section of its
own, and `admin/apple-bytes` (run by `admin/prove bytes`) checks they hold the
Linux build's bytes.

The theorems' precondition, `KernelPre`, holds for every call `stitched`
makes, which is on `0 < n` blocks, `n < 2^57`: it passes the blocks as both
input and output, `128 n` as their length in bits, the tag, the counter
block, the 13 round keys and the 12-entry table; the routine may read the
keys and table and write the blocks, the tag, the counter block, and the 80
bytes below the stack pointer it saves `d8` to `d15` and the reduction
constant to; the blocks overlap none of the others, nor the counter block
the tag or the table, as distinct Rust objects do not, and none of them
overlaps those 80 bytes, as the free stack below the stack pointer does not;
a Rust slice does not wrap the address space; and the ABI keeps the stack
pointer 16-byte aligned. `KernelPost` gives each block, the tag, and the
counter block in lane order, the 16 bytes little endian as `loadBytes` reads
them: `keystream_eq` shows its keystream is `aesCtrBlock aes192Cipher` under
the round keys `GcmKernelIn` names, and its hash key `H` is
`aes192Cipher 0 rk`, whose twisted powers' `htable8` the table holds.
-/

namespace rind.aarch64
open rind.aarch64.aes

open VG rind.s2n rind.simd rind.aarch64.gcm8x192 rind.vale rind.abi rind.aarch64.asm
open rind.aarch64.aesFfi (Points read_block block_flat block_one)

/-- What the kernels' proof reads of a state is all that a machine holds, so its regions may be listed in any order. -/
private theorem reorder {c : VG.Prog I} {s u : S} {t} {rd wr : List Region}
    (reads : ∀ r ∈ rd, r ∈ s.vg.rd) (writes : ∀ r ∈ wr, r ∈ s.vg.wr) (run : ArmPilot.Routine.SailRun c { s with vg := { s.vg with rd, wr } } t u) : ArmPilot.Routine.SailRun c s t u :=
  fun loaded rel syms => run loaded ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩
    ⟨syms.syms, fun p ⟨r, m, h⟩ => syms.loads p ⟨r, by
      rcases List.mem_append.mp m with m | m
      · exact List.mem_append_left _ (reads r m)
      · exact List.mem_append_right _ (writes r m), h⟩, fun p ⟨r, m, h⟩ => syms.stores p ⟨r, writes r m, h⟩⟩

private theorem kernel_spec (enc : Bool) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map fun k => loadBytes k.val) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes192Cipher 0#128 rk))).map wordsOf)
    {rust : Result low.aarch64.aes_gcm.KernelOut} {d : model.CallDesc low.aarch64.aes_gcm.KernelOut}
    (call : abi.Sound (d.sailWith rust (kernelProg enc) (fun out (_ : Unit) => out) [(.x2, .x0)]))
    (args : d.args = [(.x0, .refMut (bytes blocks)), (.x1, .imm (BitVec.ofNat 64 (blocks.length * 128))),
      (.x3, .refMut (bytes tag)), (.x4, .refMut (bytes ivec)), (.x5, .ref (bytes keys)), (.x6, .ref (bytes htable))])
    (stack : d.stack = 80) (clobbers : d.clobbers = model.volatile) (vectors : d.vectors = model.volatileV) :
    rust ⦃ r => GcmKernelOut aes192Cipher (if enc then nistCipherBlock aes192Cipher c nonce rk inblock
        else nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ := by
  refine call _ ?_
  rintro s ⟨h, copy⟩
  have size : blocks.val.length = blocks.length := rfl
  have owned : d.owned s.vg.gpr s.vg.sp = [frameR s, bufR s blocks.length, xiR s, ivecR s] := by
    simp [Operands.owned, args, stack, refMuts, frameR, bufR, xiR, ivecR]
  have shared : refs d.args s.vg.gpr = [keysR s, tableR s] := by simp [args, refs, keysR, tableR]
  have apart := owned ▸ h.owned
  have const := shared ▸ owned ▸ h.shared
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    List.Pairwise.nil] at apart const
  obtain ⟨⟨frameBuf, frameXi, frameIvec⟩, ⟨bufXi, bufIvec⟩, xiIvec⟩ := apart
  obtain ⟨⟨keysFrame, keysBuf, keysXi, keysIvec⟩, tableFrame, tableBuf, tableXi, tableIvec⟩ := const
  have hrk : rk.length = 13 := by
    have hlen := congrArg List.length hin.key
    simpa using hlen.symm
  have points {r bs} (m : (r, Arg.ref bs) ∈ d.args ∨ (r, Arg.refMut bs) ∈ d.args) := (Points.held ⟨1, m⟩ h).1
  have input (i) (hi : i < blocks.length) : block s.vg.mem (s.vg.gpr .x0) i = inblock i := by
    rw [block, read_block (points (r := .x0) (bs := bytes blocks) (.inr (by simp [args]))) (by simp; omega)]
    exact (block_flat blocks.val hi).trans (hin.input i hi)
  have one {r b} (m : (r, Arg.refMut (bytes (b : aesFfi.Block))) ∈ d.args) :
      s.vg.mem.read (s.vg.gpr r) 16 = loadBytes b.val := by
    have := read_block (i := 0) (points (.inr m)) (by simp)
    rwa [Nat.mul_zero, BitVec.add_zero, block_one] at this
  let k := fun j : Nat => reverseBytesQuad32 rk[j]!
  have pre : KernelPre { s with vg := { s.vg with
      rd := [keysR s, tableR s], wr := [bufR s blocks.length, xiR s, ivecR s, frameR s] } }
      blocks.length nonce c k (aes192Cipher 0 rk) tag0 := by
    refine ⟨h0, hn, ?_, ?_, copy (.x2, .x0) (by simp), h.align, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_comm]
      exact h.args (.x1, .imm _) (by simp [args])
    · have := h.whole (bufR s blocks.length) (List.mem_append_right _ (by simp [args, refMuts, bufR]))
      exact this
    · intro i hi
      have hi' : i < rk.length := hrk.symm ▸ hi
      refine (read_block (points (r := .x5) (bs := bytes keys) (.inl (by simp [args]))) (by simp; omega)).trans
        ((block_flat keys.val (by simpa using hi)).trans ?_)
      have hkey := congrArg (fun l => l[i]!) hin.key
      have hkey' : loadBytes keys.val[i]!.val = (rk.map (wordReversefields 8))[i]! := by
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_map, hi, hi'] using hkey
      rw [hkey']
      simp [k, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi', wordReversefields8]
    · intro i hi
      refine (read_block (points (r := .x6) (bs := bytes htable) (.inl (by simp [args]))) (by simp; omega)).trans
        ((ghashNeon.block_pairs htable.val (by simpa using hi)).trans ?_)
      let ts := htable8 (ghashTwist (aes192Cipher 0 rk))
      have ht : i < ts.length := hi
      rw [hh, tab]
      change ghashNeon.pair (ts.map wordsOf)[i]! = ts[i]!
      rw [getElem!_pos (ts.map wordsOf) i (by rw [List.length_map]; exact ht),
        List.getElem_map, getElem!_pos ts i ht]
      exact BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64) (x := ts[i])
    · exact (one (r := .x4) (b := ivec) (by simp [args])).trans (by rw [hin.ivec, wordReversefields8, ctrLane])
    · exact (one (r := .x3) (b := tag) (by simp [args])).trans (by rw [hin.tag, wordReversefields8])
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨frameBuf.symm, frameXi.symm, frameIvec.symm, keysFrame, tableFrame⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨bufXi, bufIvec, keysBuf.symm, tableBuf.symm⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨xiIvec.symm, tableIvec.symm⟩
  obtain ⟨t, u, run, post⟩ := (sail enc).1 ⟨blocks.length, nonce, c, k, aes192Cipher 0 rk, tag0⟩ _ pre
  refine ⟨t, u, reorder (t := t) (by simp [h.rd, shared]) (by simp [h.wr, owned]) run, .of_abi clobbers vectors post.abi post.x29 post.dit fun a away => ?_, ?_⟩
  · rw [owned] at away
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at away
    exact post.mem a away.2.1 away.2.2.1 away.2.2.2 away.1
  rintro out ⟨_, back, rfl⟩
  have wrote : refMuts d.args s.vg.gpr = [bufR s blocks.length, xiR s, ivecR s] := (List.cons.inj owned).2
  change bytes out = contents u.vg.mem (refMuts d.args s.vg.gpr) at back
  rw [wrote] at back
  obtain ⟨first, rest⟩ := contents_pair back (.inr (by simp [xiR, ivecR]))
  obtain ⟨second, last⟩ := contents_pair rest (.inl (by simp [xiR]))
  have last := contents_one last
  have len : out.1.length = blocks.length := by
    have := congrArg List.length first
    simp only [slice_length, memoryBytes_length, bufR] at this
    simp at this
    exact this
  have tagOut := read_block (i := 0) second.symm (by simp [xiR])
  have ctrOut := read_block (i := 0) last.symm (by simp [ivecR])
  rw [Nat.mul_zero, BitVec.add_zero, block_one] at tagOut ctrOut
  have output (i) (hi : i < blocks.length) :
      loadBytes out.1.val[i]!.val = u.vg.mem.read (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 := by
    rw [read_block (p := s.vg.gpr .x0) first.symm (by simp only [bufR]; omega)]
    exact (block_flat out.1.val (hi.trans_eq len.symm)).symm
  have stream (i) : keystream nonce c k i = aesCtrBlock aes192Cipher c nonce rk i :=
    keystream_eq nonce c rk hrk i
  refine ⟨len, ?_, ?_, ?_⟩
  · intro i hi
    exact (output i hi).trans ((post.out i hi).trans (by
      change block s.vg.mem (s.vg.gpr .x0) i ^^^ _ = _
      rw [input i hi, stream, BitVec.xor_comm]))
  · refine tagOut.symm.trans (post.tag.trans ?_)
    rw [wordReversefields8]
    congr 2
    apply List.map_congr_left
    intro i hi
    have hi' := input i (List.mem_range.mp hi)
    cases enc <;> simp only [hashBlock, Bool.false_eq_true, ↓reduceIte, nistCipherBlock,
      nistInputBlock, cipherBlock, hi', stream, wordReversefields8, BitVec.xor_comm]
  · refine ctrOut.symm.trans (post.ctr.trans ?_)
    rw [ctrLane, wordReversefields8, Nat.add_comm c]

theorem enc_released : object release.aes_gcm.aesv8_gcm_8x_enc_192.body =
    ⟨Rind.AArch64.function (kernelProg true)⟩ := by release_words
theorem dec_released : object release.aes_gcm.aesv8_gcm_8x_dec_192.body =
    ⟨Rind.AArch64.function (kernelProg false)⟩ := by release_words

/-- `enc_correct`: from a state `KernelPre` holds of, `encProg` ends in one
`KernelPost` relates it to, where the blocks in place become their AES-192
CTR encryption, the tag the GHASH of the ciphertext from `tag0`, and the
counter block advances by the blocks. -/
theorem aes192_gcm_enc_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map fun k => loadBytes k.val) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes192Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes_gcm.aes192_gcm_enc blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes192Cipher (nistCipherBlock aes192Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄ :=
  kernel_spec true blocks tag ivec keys htable tag0 nonce c rk inblock h0 hn hin hh
    ((aapcs64_call.aesgcm (.gcm192Enc blocks tag ivec keys htable hn h0)).sailWith enc_released) rfl rfl rfl rfl

/-- `dec_correct`: from a state `KernelPre` holds of, `decProg` ends in one
`KernelPost` relates it to, where the blocks in place become their AES-192
CTR decryption, the tag the GHASH of the ciphertext it was given from
`tag0`, and the counter block advances by the blocks. -/
theorem aes192_gcm_dec_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map fun k => loadBytes k.val) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes192Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes_gcm.aes192_gcm_dec blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes192Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ :=
  kernel_spec false blocks tag ivec keys htable tag0 nonce c rk inblock h0 hn hin hh
    ((aapcs64_call.aesgcm (.gcm192Dec blocks tag ivec keys htable hn h0)).sailWith dec_released) rfl rfl rfl rfl

end rind.aarch64
