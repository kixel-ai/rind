import Rind.X86_64.AesGcmAvx2Reduce
import Rind.X86_64.Mul4xRun

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open rind.x86_64.mul4x (load128_of store128_of)
open Rind.X86_64.AesGcmAvx2

namespace rind.x86_64.aesgcmavx2asm

/-- The direction-dependent one-block tail. -/
def xorOneBlock (ENC : Bool) : List Ins :=
  if ENC then EncUpdate.xorOneBlock else DecUpdate.xorOneBlock

/-- The direction-dependent two-block tail. -/
def xorTwoBlocks (ENC : Bool) : List Ins :=
  if ENC then EncUpdate.xorTwoBlocks else DecUpdate.xorTwoBlocks

private theorem tail_one_split (ENC : Bool) :
    xorOneBlock ENC = EncUpdate.xorOneBlock.take 3 ++ (xorOneBlock ENC).drop 3 := by
  cases ENC <;> rfl

/-- The one-block tail stores its GCTR result and prepares the ciphertext
and key power for GHASH, with lane one cleared by the 128-bit operations. -/
theorem xor_one_block (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 16)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16)
    (hsep : 16 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧ 16 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : s.vg.lane .xmm0 0 = 0x000102030405060708090a0b0c0d0e0f#128) :
    let input := s.vg.mem.readW (s.vg.gpr .rdi) 128
    let p := s.vg.mem.readW (s.vg.gpr .r8) 128
    let result := s.vg.lane .xmm12 0 ^^^ input
    ∃ out trace, execBlock I (xorOneBlock ENC) s = some (out, trace) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) result ∧
      out.vg.lane .xmm12 0 = reverseBytesQuad32 (if ENC then result else input) ^^^ s.vg.lane .xmm1 0 ∧
      out.vg.lane .xmm12 1 = 0 ∧ out.vg.lane .xmm2 0 = p ∧ out.vg.lane .xmm2 1 = 0 ∧
      (∀ r ∉ [.xmm2, .xmm12], ∀ i, out.vg.lane r i = s.vg.lane r i) := by
  let input := s.vg.mem.readW (s.vg.gpr .rdi) 128
  let p := s.vg.mem.readW (s.vg.gpr .r8) 128
  let result := s.vg.lane .xmm12 0 ^^^ input
  let dm := s.vg.mem.writeW (s.vg.gpr .rsi) result
  let loaded := s.vg.setV .l128 .xmm2 input 0
  let ciphered := loaded.setV .l128 .xmm12 result 0
  let mid : S := { s with vg := setMem ciphered dm }
  have hl : s.vg.load128 (s.vg.ea (m .rdi 0)) = some input := by
    simpa [m, State.ea, input] using load128_of s.vg hr
  have hst : ciphered.store128 (ciphered.ea (m .rsi 0)) result = some (setMem ciphered dm) := by
    simpa [m, State.ea, ciphered, loaded, dm] using store128_of ciphered (v := result) (by simpa [ciphered, loaded] using hw)
  have hp' : mid.vg.load128 (mid.vg.ea (m .r8 0)) = some p := by
    rw [show mid.vg.ea (m .r8 0) = s.vg.gpr .r8 by simp [mid, m, State.ea, ciphered, loaded]]
    have hr' : InRegions (mid.vg.rd ++ mid.vg.wr) (s.vg.gpr .r8) 16 := by simpa [mid, ciphered, loaded] using hp
    rw [load128_of _ hr', Option.some.injEq]
    change dm.readW (s.vg.gpr .r8) 128 = p
    exact readW_writeW_disj _ _ _ _ _ hsep
  have hhead : execBlock I (EncUpdate.xorOneBlock.take 3) s =
      some (mid, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi)]) := by
    run_block [EncUpdate.xorOneBlock, List.take_succ_cons, List.take_zero, v, hl]
    simp only [VOp.exec, VBinOp.sse, lane_setV_ne _ _ _ _ _ (by decide : .xmm12 ≠ .xmm2),
      lane_setV_0, eval_pxor]
    change execAcc (Option.map (fun g => { s with vg := g })
      (ciphered.store128 (ciphered.ea (m .rsi 0)) (ciphered.lane .xmm12 0))) _ [] = _
    rw [lane_setV_0, hst]
    simp [mid, m, State.ea, ciphered, loaded, Option.map_some, execAcc_nil, BitVec.add_zero]
  let cipherText := if ENC then result else input
  let x := reverseBytesQuad32 cipherText ^^^ s.vg.lane .xmm1 0
  let swapped := mid.vg.setV .l128 .xmm12 (reverseBytesQuad32 cipherText) 0
  let pre := swapped.setV .l128 .xmm12 x 0
  let out : S := { s with vg := pre.setV .l128 .xmm2 p 0 }
  have hfold : execBlock I (((xorOneBlock ENC).drop 3).take 2) mid =
      some ({ s with vg := pre }, []) := by
    cases ENC
    all_goals
      run_block [xorOneBlock, EncUpdate.xorOneBlock, DecUpdate.xorOneBlock, v,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        ite_true, ite_false, Bool.false_eq_true]
      lanes [pre, swapped, x, cipherText, mid, ciphered, loaded, hm, vaes.pshufb_bswap,
        ite_true, ite_false, Bool.false_eq_true]
      rfl
  have hp'' : pre.load128 (pre.ea (m .r8 0)) = some p := by
    change mid.vg.load128 (mid.vg.ea (m .r8 0)) = some p
    exact hp'
  have hlast : execBlock I (((xorOneBlock ENC).drop 3).drop 2) { s with vg := pre } =
      some (out, [.addr (s.vg.gpr .r8)]) := by
    have code : ((xorOneBlock ENC).drop 3).drop 2 = [.vg (.vmovdquLoad .l128 .xmm2 (m .r8 0))] := by
      cases ENC <;> rfl
    run_block [code, hp'']
    simp [out, pre, swapped, mid, ciphered, loaded, State.ea, m]
  have hrun : execBlock I ((xorOneBlock ENC).drop 3) mid = some (out, [.addr (s.vg.gpr .r8)]) := by
    have e := execBlock_app hfold hlast
    rwa [List.take_append_drop] at e
  dsimp only
  refine ⟨out, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi), .addr (s.vg.gpr .r8)], ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tail_one_split]
    exact execBlock_app hhead hrun
  · exact ⟨rfl,
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_gpr, gpr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_rd, rd_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_wr, wr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_mxcsr, mxcsr_setMem']⟩
  · lanes [out, pre, x, cipherText, input, result]
  · lanes [out, pre]
  · lanes [out, p]
  · lanes [out]
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₂, h₁₂⟩ := hr
    lanes [out, pre, swapped, mid, ciphered, loaded]

/-- The one-block tail writes only the cipher result. Its GHASH includes
the incoming accumulator and any products held over from the four-block tail. -/
theorem last_one_block (ENC : Bool) (s : S) (h : Quad32)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 16)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16)
    (hsep : 16 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧
      16 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : s.vg.lane .xmm0 0 = 0x000102030405060708090a0b0c0d0e0f#128)
    (hh : s.vg.mem.readW (s.vg.gpr .r8) 128 = pw h 1) :
    let input := s.vg.mem.readW (s.vg.gpr .rdi) 128
    let ciphered := s.vg.lane .xmm12 0 ^^^ input
    let ct := reverseBytesQuad32 (if ENC then ciphered else input)
    ∃ out trace, execBlock I (xorOneBlock ENC ++ EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, trace) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) ciphered ∧
      toPoly (out.vg.lane .xmm1 0) =
        toPoly (foldLane (s.vg.lane .xmm5 0) (s.vg.lane .xmm6 0) (s.vg.lane .xmm7 0) ^^^
          foldLane (s.vg.lane .xmm5 1) (s.vg.lane .xmm6 1) (s.vg.lane .xmm7 1)) +
        ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0)) [toPoly ct] := by
  dsimp only
  obtain ⟨a, t, ha, ka, ma, hv, hz, hk, -, hf⟩ := xor_one_block ENC s hr hw hp hsep hm
  obtain ⟨out, he, ke, me, hg⟩ := ghash_one_block_pending a h (s.vg.lane .xmm1 0)
    (reverseBytesQuad32 (if ENC then s.vg.lane .xmm12 0 ^^^ s.vg.mem.readW (s.vg.gpr .rdi) 128
                                    else s.vg.mem.readW (s.vg.gpr .rdi) 128))
    (hv.trans (BitVec.xor_comm _ _)) hz (hk.trans hh)
  refine ⟨out, t ++ [.addr 0], ?_, ka.trans ke, me.trans ma, ?_⟩
  · rw [List.append_assoc]
    exact execBlock_app ha he
  · simpa only [hf .xmm5 (by decide), hf .xmm6 (by decide), hf .xmm7 (by decide)] using hg

private theorem load256_of (s : G) (a : Addr) (h : InRegions (s.rd ++ s.wr) a 32) :
    s.load256 a = some (s.mem.readW a 256) := by simp [State.load256, h]

set_option maxHeartbeats 600000 in
/-- The two-block tail stores both GCTR lanes and loads the matching hash
powers. Opening supplies the original ciphertext to GHASH. -/
theorem xor_two_blocks (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 32)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 32)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 32)
    (hsep : 32 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧
      32 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let result := fun i => s.vg.lane .xmm12 i ^^^ pairLane s.vg .rdi 0 i
    ∃ out trace, execBlock I (xorTwoBlocks ENC) s = some (out, trace) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) (result 1 ++ result 0) ∧
      (∀ i < 2, out.vg.lane .xmm12 i =
        reverseBytesQuad32 (if ENC then result i else pairLane s.vg .rdi 0 i) ^^^ s.vg.lane .xmm1 i ∧
        out.vg.lane .xmm2 i = pairLane s.vg .r8 0 i) ∧
      (∀ r ∉ [.xmm2, .xmm12], ∀ i, out.vg.lane r i = s.vg.lane r i) := by
  let input := fun i => pairLane s.vg .rdi 0 i
  let p := fun i => pairLane s.vg .r8 0 i
  let result := fun i => s.vg.lane .xmm12 i ^^^ input i
  let dm := s.vg.mem.writeW (s.vg.gpr .rsi) (result 1 ++ result 0)
  let loaded := s.vg.setV .l256 .xmm2 (input 0) (input 1)
  let ciphered := loaded.setV .l256 .xmm12 (result 0) (result 1)
  let a : S := { s with vg := loaded }
  let b : S := { s with vg := ciphered }
  let mid : S := { s with vg := setMem ciphered dm }
  have ea0 (g : G) (r : Reg) : g.ea (m r 0) = g.gpr r := by simp [m, State.ea]
  have hl := load256_of s.vg _ hr
  have hst := store256_of ciphered (v := result 1 ++ result 0)
    (a := s.vg.gpr .rsi) (by simpa only [ciphered, loaded, setV_wr] using hw)
  have hy : ciphered.ymm .xmm12 = result 1 ++ result 0 := by
    change (ciphered.lane .xmm12 1 ++ ciphered.lane .xmm12 0) = (result 1 ++ result 0)
    lanes [ciphered]
  have hload : execBlock I [.vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0))] s =
      some (a, [.addr (s.vg.gpr .rdi)]) := by
    run_block [ea0, hl]
    simp only [a, loaded, input, pairLane, ea0, Nat.reduceMul]
  have hxor : execBlock I [v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2)] a = some (b, []) := by
    run_block [v]
    simp only [a, b, ciphered, VOp.exec, VBinOp.sse, eval_pxor, result]
    lanes [loaded]
  have hs : b.vg.store256 (b.vg.ea (m .rsi 0)) (b.vg.ymm .xmm12) = some (setMem ciphered dm) := by
    simp only [b, ea0, hy, ciphered, loaded, setV_gpr]
    exact hst
  have hstore : execBlock I [.vg (.vmovdquStore .l256 (m .rsi 0) .xmm12)] b =
      some (mid, [.addr (s.vg.gpr .rsi)]) := by
    rw [ea0] at hs
    run_block [ea0, hs]
    simp only [mid, b, ciphered, loaded, setV_gpr]
  have hhead : execBlock I (EncUpdate.xorTwoBlocks.take 3) s =
      some (mid, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi)]) := by
    exact execBlock_app (execBlock_app hload hxor) hstore
  let ct := fun i => reverseBytesQuad32 (if ENC then result i else input i)
  let swapped := mid.vg.setV .l256 .xmm12 (ct 0) (ct 1)
  let pre := swapped.setV .l256 .xmm12 (ct 0 ^^^ s.vg.lane .xmm1 0) (ct 1 ^^^ s.vg.lane .xmm1 1)
  let out : S := { s with vg := pre.setV .l256 .xmm2 (p 0) (p 1) }
  have hfold : execBlock I (((xorTwoBlocks ENC).drop 3).take 2) mid = some ({ s with vg := pre }, []) := by
    have code : ((xorTwoBlocks ENC).drop 3).take 2 =
        [v (.vbin .vpshufb .l256 .xmm12 (if ENC then .xmm12 else .xmm2) .xmm0),
         v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1)] := by cases ENC <;> rfl
    run_block [code, v]
    cases ENC <;>
      lanes [pre, swapped, mid, ciphered, loaded, ct, hm 0 (by decide), hm 1 (by decide),
        vaes.pshufb_bswap, Bool.false_eq_true, ite_false]
  have hp' : pre.load256 (pre.ea (m .r8 0)) = some (s.vg.mem.readW (s.vg.gpr .r8) 256) := by
    rw [ea0, show pre.gpr = s.vg.gpr from rfl, load256_of pre _ (by exact hp), Option.some.injEq]
    exact readW_writeW_disj _ _ _ _ _ hsep
  have hlast : execBlock I (((xorTwoBlocks ENC).drop 3).drop 2) { s with vg := pre } =
      some (out, [.addr (s.vg.gpr .r8)]) := by
    have code : ((xorTwoBlocks ENC).drop 3).drop 2 = [.vg (.vmovdquLoad .l256 .xmm2 (m .r8 0))] := by
      cases ENC <;> rfl
    rw [ea0] at hp'
    run_block [code, ea0, hp']
    simp only [out, p, pairLane, ea0, Nat.reduceMul, pre, swapped, mid, ciphered, loaded, setV_gpr, gpr_setMem']
  have hsplit : xorTwoBlocks ENC = EncUpdate.xorTwoBlocks.take 3 ++
      (((xorTwoBlocks ENC).drop 3).take 2 ++ ((xorTwoBlocks ENC).drop 3).drop 2) := by
    cases ENC <;> rfl
  dsimp only
  refine ⟨out, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi), .addr (s.vg.gpr .r8)],
    hsplit ▸ execBlock_app hhead (execBlock_app hfold hlast), ?_, rfl, ?_, ?_⟩
  · exact ⟨rfl,
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_gpr, gpr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_rd, rd_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_wr, wr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_mxcsr, mxcsr_setMem']⟩
  · intro i hi
    interval_cases i <;> lanes [out, pre, ct, result, input, p, and_self]
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₂, h₁₂⟩ := hr
    lanes [out, pre, swapped, mid, ciphered, loaded]

/-- The two-block tail advances GHASH from the incoming accumulator with
one reduction shared by the two new blocks and the previous pending terms. -/
theorem last_two_blocks (ENC : Bool) (s : S) (h : Quad32)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 32)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 32)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 32)
    (hsep : 32 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧
      32 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hz : s.vg.lane .xmm1 1 = 0#128)
    (hh₀ : pairLane s.vg .r8 0 0 = pw h 2) (hh₁ : pairLane s.vg .r8 0 1 = pw h 1) :
    let input := fun i => pairLane s.vg .rdi 0 i
    let ciphered := fun i => s.vg.lane .xmm12 i ^^^ input i
    let ct := fun i => reverseBytesQuad32 (if ENC then ciphered i else input i)
    ∃ out trace, execBlock I (xorTwoBlocks ENC ++ EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, trace) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) (ciphered 1 ++ ciphered 0) ∧
      toPoly (out.vg.lane .xmm1 0) =
        toPoly (foldLane (s.vg.lane .xmm5 0) (s.vg.lane .xmm6 0) (s.vg.lane .xmm7 0) ^^^
          foldLane (s.vg.lane .xmm5 1) (s.vg.lane .xmm6 1) (s.vg.lane .xmm7 1)) +
        ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0)) [toPoly (ct 0), toPoly (ct 1)] := by
  intro input ciphered ct
  obtain ⟨a, t, ha, ka, ma, hv, hf⟩ := xor_two_blocks ENC s hr hw hp hsep hm
  obtain ⟨x₀, k₀⟩ := hv 0 (by decide)
  obtain ⟨x₁, k₁⟩ := hv 1 (by decide)
  obtain ⟨out, he, ke, me, hg⟩ := ghash_two_blocks_pending a h (s.vg.lane .xmm1 0) (ct 0) (ct 1)
    (x₀.trans (BitVec.xor_comm _ _)) (by simpa only [hz, BitVec.xor_zero] using x₁) (k₀.trans hh₀) (k₁.trans hh₁)
  refine ⟨out, t ++ [.addr 0], ?_, ka.trans ke, me.trans ma, ?_⟩
  · rw [List.append_assoc]
    exact execBlock_app ha he
  · simpa only [hf .xmm5 (by decide), hf .xmm6 (by decide), hf .xmm7 (by decide)] using hg

end rind.x86_64.aesgcmavx2asm
