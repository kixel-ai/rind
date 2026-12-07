module
public import Rind.X86_64.AesGcmAvx512Tail
public import Rind.X86_64.AesGcmAvx512Rounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale
open rind.simd

/-!
# A full AVX-512 tail vector

After the main loop, both AVX-512 kernels cipher and hash what remains a
whole 64-byte vector at a time: the counter lanes' last AES round, the
input XORed in and the result stored, and the four ciphertext blocks'
products with the powers at `r8` added to the three unreduced accumulators,
the first vector carrying the GHASH accumulator in.
-/

namespace rind.x86_64.aesgcmavx512asm

/-- A register's 512 bits are its four lanes. -/
theorem zmm_ofLanes (g : G) (r : XReg) : g.zmm r = ofLanes128 (g.zlane r) := by
  rw [zmm_lanes]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes128]
  simp only [BitVec.getLsbD_append]
  by_cases h0 : k < 128
  · simp [h0, hk, Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]; intro; omega
  by_cases h1 : k < 256
  · simp [h0, h1, hk, show k / 128 = 1 by omega, show k % 128 = k - 128 by omega]
  by_cases h2 : k < 384
  · simp [h1, hk, show k / 128 = 2 by omega, show k % 128 = k - 256 by omega]; intro; omega
  · simp [h1, hk, show k / 128 = 3 by omega, show k % 128 = k - 256 - 128 by omega]; intro; omega

theorem vz_setMem (g : G) (M : Mem) (r : VReg) (i : Nat) : (setMem g M).vz r i = g.vz r i := by
  cases g; cases r <;> rfl

theorem setZH_mem (g : G) (r : HReg) (a b c d : Quad32) : (g.setZH r a b c d).mem = g.mem := by
  cases g; rfl

/-- The full tail vector's loads, store, and hashing inputs, before its products. -/
def fullInputs (ENC : Bool) : List Ins :=
  (if ENC then EncUpdate.vaesencLoopTailFullVec_1 else DecUpdate.vaesencLoopTailFullVec_1).take 7

set_option maxHeartbeats 800000 in
/-- A full tail vector finishes its four AES lanes, writes them XORed with
the input, and sets up the byte-reversed ciphertext, the accumulator XORed
into it, and the four powers from `r8` for the products. -/
theorem full_inputs (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 64)
    (hw : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 64)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 64)
    (hb : ∀ i < 4, s.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let src := s.vg.ea (m .rdi 0)
    let dst := s.vg.ea (m .rsi 0)
    let tab := s.vg.ea (m .r8 0)
    let input := s.vg.mem.readW src 512
    let lane := fun i => (subBytes (shiftRows (s.vg.vz r0 i)) ^^^ s.vg.vz r14 i) ^^^ lane128 input i
    let mem := s.vg.mem.writeW dst (ofLanes128 lane)
    let ct := if ENC then ofLanes128 lane else input
    ∃ out, execBlock I (fullInputs ENC) s = some (out, [.addr src, .addr dst, .addr tab]) ∧
      Keeps s out ∧ out.k = s.k ∧ out.vg.mem = mem ∧
      (∀ r ∉ [r0, r1, r30], ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i < 4, out.vg.vz r0 i = reverseBytesQuad32 (lane128 ct i) ^^^ s.vg.vz r10 i ∧
        out.vg.vz r30 i = lane128 (mem.readW tab 512) i := by
  intro src dst tab input lane mem ct
  obtain ⟨a, fin, ka, akm, amem, aframe, alane⟩ := last_round s
  have aea (r : Reg) : a.vg.ea (m r 0) = s.vg.ea (m r 0) := by simp only [State.ea, ka.gpr]
  -- The source vector.
  let b : S := { a with vg := Rind.X86_64.setZv a.vg r1 input }
  have hload : execBlock I [.vmovdqu8Load r1 (m .rdi 0)] a = some (b, [.addr src]) := by
    have l : a.vg.load512 (s.vg.ea (m .rdi 0)) = some input := by
      simp only [State.load512, ka.rd, ka.wr, hr, ite_true, amem, input, src]
    run_block [aea, l]
    rfl
  -- XOR it into the keystream.
  let c : S := { b with vg := (Rind.X86_64.ZVOp.bin .vpxord r0 r0 r1).exec b.vg }
  have hxor : execBlock I [.zv (.bin .vpxord r0 r0 r1)] b = some (c, []) := rfl
  have clane (i : Nat) (hi : i < 4) : c.vg.vz r0 i = lane i := by
    have l1 : b.vg.vz r1 i = lane128 input i := by
      interval_cases i <;> simp only [b, Rind.X86_64.setZv, vz_set0, vz_set1, vz_set2, vz_set3, lane128]
    have l0 : b.vg.vz r0 i = a.vg.vz r0 i := by
      simp (disch := reg_ne) only [b, Rind.X86_64.setZv, vz_set_ne]
    have hc : c.vg.vz r0 i = b.vg.vz r0 i ^^^ b.vg.vz r1 i := by
      interval_cases i <;> simp only [c, Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2, vz_set3,
        zbin_pxord, eval_pxor]
    rw [hc, l0, l1, alane i hi]
  have cframe (r : VReg) (h₀ : r ≠ r0) (h₁ : r ≠ r1) (i : Nat) : c.vg.vz r i = s.vg.vz r i := by
    have : c.vg.vz r i = a.vg.vz r i := by
      simp (disch := reg_ne) only [c, b, Rind.X86_64.ZVOp.exec, Rind.X86_64.setZv, vz_set_ne]
    rw [this, aframe r h₀ i]
  -- Store the result.
  have result : c.vg.zmm .xmm0 = ofLanes128 lane := by
    rw [zmm_ofLanes]
    exact ofLanes128_ext _ _ clane
  let d : S := { c with vg := setMem c.vg mem }
  have hstore : execBlock I [.vmovdqu8Store (m .rsi 0) .xmm0] c = some (d, [.addr dst]) := by
    have cea : c.vg.ea (m .rsi 0) = dst := aea .rsi
    have st : c.vg.store512 dst (c.vg.zmm .xmm0) = some (setMem c.vg mem) := by
      rw [store512_of _ (by rw [show c.vg.wr = s.vg.wr from ka.wr]; exact hw), result]
      simp only [mem, show c.vg.mem = s.vg.mem from amem]
    run_block [cea, st]
    rfl
  have kab : Keeps a b := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have kbc : Keeps b c := ⟨rfl, zvexec_gpr _ _, zvexec_rd _ _, zvexec_wr _ _, zvexec_mxcsr _ _⟩
  have kcd : Keeps c d := ⟨rfl, gpr_setMem' _ _, rd_setMem' _ _, wr_setMem' _ _, mxcsr_setMem' _ _⟩
  have ksd := ka.trans (kab.trans (kbc.trans kcd))
  -- The powers for the four blocks.
  let e : S := { d with vg := Rind.X86_64.setZv d.vg r30 (mem.readW tab 512) }
  have hpow : execBlock I [.vmovdqu8Load r30 (m .r8 0)] d = some (e, [.addr tab]) := by
    have dea : d.vg.ea (m .r8 0) = s.vg.ea (m .r8 0) := by simp only [State.ea, ksd.gpr]
    have l : d.vg.load512 (s.vg.ea (m .r8 0)) = some (mem.readW tab 512) := by
      have hp' : InRegions (d.vg.rd ++ d.vg.wr) (s.vg.ea (m .r8 0)) 64 := by
        rw [ksd.rd, ksd.wr]; exact hp
      simp only [State.load512, hp', ite_true, d, mem_setMem']
      rfl
    run_block [dea, l]
    rfl
  -- Reverse the ciphertext's bytes and XOR in the accumulator.
  let src' : VReg := if ENC then r0 else r1
  have ect (i : Nat) (hi : i < 4) : e.vg.vz src' i = lane128 ct i := by
    have de : e.vg.vz src' i = c.vg.vz src' i := by
      cases ENC <;> simp (disch := reg_ne) only [src', e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem,
        Bool.false_eq_true, ite_false, ite_true]
    rw [de]
    cases ENC
    · simp only [src', Bool.false_eq_true, ite_false, ct]
      interval_cases i <;> simp only [c, b, Rind.X86_64.ZVOp.exec, Rind.X86_64.setZv, vz_set_ne _
        (show r1 ≠ r0 by decide), vz_set0, vz_set1, vz_set2, vz_set3, lane128]
    · simp only [src', ite_true, ct, clane i hi, lane128_ofLanes128 _ _ hi]
  let lane' := fun i => reverseBytesQuad32 (lane128 ct i)
  let f : S := { e with vg := e.vg.setVz r0 (lane' 0) (lane' 1) (lane' 2) (lane' 3) }
  have hshuf : execBlock I [.zv (.bin .vpshufb r0 src' r8)] e = some (f, []) := by
    have he8 (i : Nat) (hi : i < 4) : e.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128 := by
      simp (disch := reg_ne) only [e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem]
      rw [cframe r8 (by decide) (by decide), hb i hi]
    have shuf (x : Quad32) :
        ZBinOp.vpshufb.sse.eval x 0x000102030405060708090a0b0c0d0e0f#128 = reverseBytesQuad32 x :=
      vaes.pshufb_bswap x
    run_block
    simp only [f, Rind.X86_64.ZVOp.exec, he8 0 (by decide), he8 1 (by decide), he8 2 (by decide),
      he8 3 (by decide), shuf, ect 0 (by decide), ect 1 (by decide), ect 2 (by decide), ect 3 (by decide),
      lane']
  let term := fun i => lane' i ^^^ s.vg.vz r10 i
  let out : S := { f with vg := f.vg.setVz r0 (term 0) (term 1) (term 2) (term 3) }
  have hacc : execBlock I [.zv (.bin .vpxord r0 r0 r10)] f = some (out, []) := by
    have f10 (i : Nat) : f.vg.vz r10 i = s.vg.vz r10 i := by
      simp (disch := reg_ne) only [f, e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem]
      exact cframe r10 (by decide) (by decide) i
    run_block
    simp (disch := reg_ne) only [out, f, Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2, vz_set3,
      zbin_pxord, eval_pxor, f10, term]
  have hcode : fullInputs ENC = [.zv (.bin .vaesenclast r0 r0 r14)] ++ [.vmovdqu8Load r1 (m .rdi 0)] ++
      [.zv (.bin .vpxord r0 r0 r1)] ++ [.vmovdqu8Store (m .rsi 0) .xmm0] ++ [.vmovdqu8Load r30 (m .r8 0)] ++
      [.zv (.bin .vpshufb r0 src' r8)] ++ [.zv (.bin .vpxord r0 r0 r10)] := by
    cases ENC <;> rfl
  have kdo : Keeps d out := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hcode]
  refine ⟨out, execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app
    (execBlock_app fin hload) hxor) hstore) hpow) hshuf) hacc, ka.trans (kab.trans (kbc.trans
    (kcd.trans kdo))), akm, ?_, ?_, ?_⟩
  · simp only [out, f, e, Rind.X86_64.setZv, State.setVz, setZ_mem, setZH_mem, d, mem_setMem']
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₀, h₁, h₃₀⟩ := hr
    simp (disch := reg_ne) only [out, f, e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem]
    exact cframe r h₀ h₁ i
  · intro i hi
    constructor
    · interval_cases i <;> simp only [out, vz_set0, vz_set1, vz_set2, vz_set3, term, lane']
    · simp (disch := reg_ne) only [out, f, vz_set_ne]
      interval_cases i <;> simp only [e, Rind.X86_64.setZv, vz_set0, vz_set1, vz_set2, vz_set3, lane128]

/-- The full tail vector's last instructions, after its products. -/
def fullAdvance : List Ins := EncUpdate.vaesencLoopTailFullVec_1.drop 14

theorem full_advance_blocks : fullAdvance = DecUpdate.vaesencLoopTailFullVec_1.drop 14 := rfl

/-- A full tail vector clears the accumulator, advances the table, source,
and destination by a vector, and compares what remains with a vector. -/
theorem full_advance (s : S) : ∃ out, execBlock I fullAdvance s = some (out, []) ∧
    out.vg.gpr .r8 = s.vg.gpr .r8 + 64#64 ∧ out.vg.gpr .rdi = s.vg.gpr .rdi + 64#64 ∧
    out.vg.gpr .rsi = s.vg.gpr .rsi + 64#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 64#64 ∧
    (∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx] → out.vg.gpr r = s.vg.gpr r) ∧
    out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
    out.lo = s.lo ∧ out.k = s.k ∧
    (∀ r ≠ r10, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧ (∀ i, out.vg.vz r10 i = 0) ∧
    I.eval (.vg .ae) out = some (decide (64 ≤ (s.vg.gpr .rdx - 64#64).toNat)) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [fullAdvance, EncUpdate.vaesencLoopTailFullVec_1, List.drop_succ_cons, List.drop_zero,
      readSrc, srcAddrs, execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hr
      simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, h₁, h₂, h₃, h₄, ite_false]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro r hr i
      change (VOp.exec (.vbin .vpxor .l128 .xmm10 .xmm10 .xmm10) s.vg).vz r i = s.vg.vz r i
      cases r with
      | lo x =>
        have hx : x ≠ .xmm10 := fun h => hr (by rw [h])
        simp (disch := reg_ne) only [State.vz, VOp.exec, VBinOp.sse, zlane_setV_ne]
      | hi x => rfl
    · intro i
      change (VOp.exec (.vbin .vpxor .l128 .xmm10 .xmm10 .xmm10) s.vg).vz r10 i = 0
      simp only [State.vz, VOp.exec, VBinOp.sse, eval_pxor, BitVec.xor_self, State.zlane, State.lane,
        State.setV, ite_true]
      split_ifs <;> simp
    · simp only [Rind.X86_64.eval, VG.X86_64.eval]
      change Option.map (fun b => !b) (some (decide ((s.vg.gpr .rdx - 64#64).toNat < 64))) = _
      simp only [Option.map_some, Option.some.injEq]
      simp

/-- One full tail vector: the AES output of four counter lanes XORed with
the input is written over the destination, and the GHASH products of the
ciphertext blocks, byte-reversed, with the four powers at `r8` are added to
the unreduced accumulators, the accumulator in `xmm10` folded into the
first lane and then cleared. -/
theorem full_vector (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 64)
    (hw : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 64)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 64)
    (hb : ∀ i < 4, s.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let src := s.vg.ea (m .rdi 0)
    let dst := s.vg.ea (m .rsi 0)
    let tab := s.vg.ea (m .r8 0)
    let input := s.vg.mem.readW src 512
    let lane := fun i => (subBytes (shiftRows (s.vg.vz r0 i)) ^^^ s.vg.vz r14 i) ^^^ lane128 input i
    let mem := s.vg.mem.writeW dst (ofLanes128 lane)
    let ct := if ENC then ofLanes128 lane else input
    ∃ out tr, execBlock I (if ENC then EncUpdate.vaesencLoopTailFullVec_1
        else DecUpdate.vaesencLoopTailFullVec_1) s = some (out, tr) ∧
      out.vg.gpr .r8 = s.vg.gpr .r8 + 64#64 ∧ out.vg.gpr .rdi = s.vg.gpr .rdi + 64#64 ∧
      out.vg.gpr .rsi = s.vg.gpr .rsi + 64#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 64#64 ∧
      (∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx] → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ out.k = s.k ∧
      (∀ r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, r10, r30], ∀ i,
        out.vg.vz r i = s.vg.vz r i) ∧
      (∀ i, out.vg.vz r10 i = 0) ∧
      (∀ i < 4, reduceTail out.vg i = reduceTail s.vg i ^^^
        mulModel (reverseBytesQuad32 (lane128 ct i) ^^^ s.vg.vz r10 i) (lane128 (mem.readW tab 512) i)) ∧
      I.eval (.vg .ae) out = some (decide (64 ≤ (s.vg.gpr .rdx - 64#64).toNat)) := by
  intro src dst tab input lane mem ct
  obtain ⟨a, ha, ka, akm, amem, aframe, alanes⟩ := full_inputs ENC s hr hw hp hb
  obtain ⟨b, hb', kb, bkm, bmem, bframe, btail⟩ := accumulate_tail a
  obtain ⟨out, ho, o8, odi, osi, odx, ogpr, omem, ord, owr, omx, olo, okm, oframe, o10, oeval⟩ :=
    full_advance b
  have hcode : (if ENC then EncUpdate.vaesencLoopTailFullVec_1 else DecUpdate.vaesencLoopTailFullVec_1) =
      fullInputs ENC ++ tailProducts ++ fullAdvance := by
    cases ENC <;> rfl
  have g : b.vg.gpr = s.vg.gpr := kb.gpr.trans ka.gpr
  rw [hcode]
  refine ⟨out, _, execBlock_app (execBlock_app ha hb') ho, by rw [o8, g], by rw [odi, g], by rw [osi, g],
    by rw [odx, g], fun r hr => by rw [ogpr r hr, g], by rw [omem, bmem, amem], by rw [ord, kb.rd, ka.rd],
    by rw [owr, kb.wr, ka.wr], by rw [omx, kb.mxcsr, ka.mxcsr], by rw [olo, kb.lo, ka.lo],
    by rw [okm, bkm, akm], ?_, o10, ?_, by rw [oeval, congrFun g .rdx]⟩
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₁₀, h₃₀⟩ := hr
    rw [oframe r h₁₀ i, bframe r (by simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇]) i,
      aframe r (by simp [h₀, h₁, h₃₀]) i]
  · intro i hi
    have keep : reduceTail out.vg i = reduceTail b.vg i := by
      simp only [reduceTail, oframe r4 (by decide) i, oframe r5 (by decide) i, oframe r6 (by decide) i]
    have before : reduceTail a.vg i = reduceTail s.vg i := by
      simp only [reduceTail, aframe r4 (by decide) i, aframe r5 (by decide) i, aframe r6 (by decide) i]
    rw [keep, btail i hi, before, (alanes i hi).1, (alanes i hi).2]
