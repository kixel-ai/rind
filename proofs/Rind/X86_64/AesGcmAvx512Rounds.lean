import Rind.X86_64.GcmInitAvx512
import Rind.X86_64.AesGcmAvx2Rounds
import RindIsa.X86_64.AesGcmAvx512

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512 rind.vale
open Rind.X86_64.AesGcmAvx512
open rind.x86_64.aesgcmavx2asm (roundAddr schedule_loop cmp_eq shiftRows_subBytes)

namespace rind.x86_64.aesgcmavx512asm

/-- The common transformations before the first and subsequent 16-block batches. -/
def counterBatch : List Ins := EncUpdate.cryptLoop4x.take 12

theorem bulk_counter_batches :
    counterBatch = (EncUpdate.begin_1.drop 4).take 12 ∧
    counterBatch = (DecUpdate.cryptLoop4x.drop 4).take 12 := ⟨rfl, rfl⟩

private def counterRegs : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3]

/-- The four counter vectors hold consecutive GCTR blocks after their first
key XOR. The saved vector advances by 16 blocks. -/
theorem bulk_counter_batch (s : S) (icb : Quad32) (j : Nat) (key : Quad32)
    (hm : ∀ i < 4, s.vg.zlane .xmm8 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hc : ∀ i < 4, s.vg.zlane .xmm12 i = inc32 icb (j + i))
    (hd : ∀ i < 4, s.vg.zlane .xmm11 i = 0#96 ++ 4#32)
    (hk : ∀ i < 4, s.vg.zlane .xmm13 i = key) :
    ∃ out, execBlock I counterBatch s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i < 4, out.vg.zlane .xmm12 i = inc32 icb (j + 16 + i)) ∧
      ∀ k < 4, ∀ i < 4,
        out.vg.zlane counterRegs[k]! i = reverseBytesQuad32 (inc32 icb (j + 4 * k + i)) ^^^ key := by
  have step (x : Quad32) : ZBinOp.vpaddd.sse.eval x (0#96 ++ 4#32) = inc32 x 4 := vaes.paddd_inc32 x 4
  have shuffle (x : Quad32) : ZBinOp.vpshufb.sse.eval x 0x000102030405060708090a0b0c0d0e0f#128 =
      reverseBytesQuad32 x := vaes.pshufb_bswap x
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [counterBatch, EncUpdate.cryptLoop4x, List.take_succ_cons, List.take_zero]
    rfl
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [zvexec_gpr]
    · simp only [zvexec_rd]
    · simp only [zvexec_wr]
    · simp only [zvexec_mxcsr]
    · simp only [zvexec_mem]
    · intro i hi
      interval_cases i <;>
        zlanes [Rind.X86_64.ZVOp.exec, hc, hd, step, inc32_inc32]
    · intro k hki i hi
      interval_cases k <;> interval_cases i <;>
        zlanes [counterRegs, List.getElem!_cons_zero, List.getElem!_cons_succ, Rind.X86_64.ZVOp.exec,
          hc, hd, hm, hk, step, inc32_inc32, shuffle]

/-- The vector round registers for the initial batch or one tail vector. -/
def roundRegs (bulk : Bool) : List XReg := if bulk then counterRegs else [.xmm0]

private def vectorRounds (bulk : Bool) : List Ins :=
  (roundRegs bulk).map (fun r => .zv (.bin .vaesenc (.lo r) (.lo r) (.lo .xmm9)))

private def stepCursor : List Ins := [.vg (.alu .add .rax (.imm 16)), .vg (.alu .cmp .r11 (.reg .rax))]

/-- The broadcast, lane rounds, and cursor update shared by the schedule loops. -/
def roundBody (bulk : Bool) : List Ins :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0))] ++ vectorRounds bulk ++ stepCursor

theorem first_round_body : roundBody true = EncUpdate.vaesencLoopFirst4Vecs := rfl

theorem tail_round_bodies :
    roundBody false = EncUpdate.vaesencLoopTailFullVec ∧ roundBody false = EncUpdate.vaesencLoopTailPartialvec ∧
    roundBody false = DecUpdate.vaesencLoopTailFullVec ∧ roundBody false = DecUpdate.vaesencLoopTailPartialvec :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem ea_rax (s : G) : s.ea (m .rax 0) = s.gpr .rax := by simp [m, State.ea]

private theorem load_round_key (s : G) (hp : InRegions (s.rd ++ s.wr) (s.gpr .rax) 16) :
    s.load128 (s.gpr .rax) = some (s.mem.readW (s.gpr .rax) 128) := by simp [State.load128, hp]

private theorem broadcast_round_key (s : S) (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rax) 16) :
    let key := s.vg.mem.readW (s.vg.gpr .rax) 128
    execBlock I [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0))] s =
      some ({ s with vg := s.vg.setZ .xmm9 key key key key }, [.addr (s.vg.gpr .rax)]) := by
  run_block [ea_rax, load_round_key _ hr]

private theorem vector_rounds (bulk : Bool) (s : S) (k : Quad32)
    (hk : ∀ i < 4, s.vg.zlane .xmm9 i = k) :
    ∃ out, execBlock I (vectorRounds bulk) s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ roundRegs bulk, ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      ∀ r ∈ roundRegs bulk, ∀ i < 4, out.vg.zlane r i = evalRound (s.vg.zlane r i) k := by
  have roundEq (x k : Quad32) : ZBinOp.vaesenc.sse.eval x k = evalRound x k := by
    change XBinOp.eval .aesenc x k = _
    rw [vaes.aesenc_eq, evalRound, shiftRows_subBytes]
  cases bulk <;> refine ⟨?_, ?_, ?_⟩
  case false.refine_2 | true.refine_2 =>
    run_block [vectorRounds, roundRegs, counterRegs, List.map_cons, List.map_nil, ite_true, ite_false,
      Bool.false_eq_true]
    rfl
  all_goals
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [zvexec_gpr]
    · simp only [zvexec_rd]
    · simp only [zvexec_wr]
    · simp only [zvexec_mxcsr]
    · simp only [zvexec_mem]
    · intro r hr i
      simp [roundRegs, counterRegs, not_or] at hr
      try obtain ⟨h0, h1, h2, h3⟩ := hr
      zlanes [Rind.X86_64.ZVOp.exec]
    · intro r hr i hi
      simp [roundRegs, counterRegs] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        interval_cases i <;> zlanes [Rind.X86_64.ZVOp.exec, roundEq, hk]

private theorem advance_cursor (s : S) :
    ∃ out, execBlock I stepCursor s = some (out, []) ∧
      out.vg.gpr .rax = s.vg.gpr .rax + 16#64 ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      I.eval (.vg .ne) out = some (s.vg.gpr .r11 != s.vg.gpr .rax + 16#64) ∧
      ∀ r i, out.vg.zlane r i = s.vg.zlane r i := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [stepCursor, execAlu, readSrc, Option.bind_some, gpr_arithFlags, gpr_setReg]
    rfl
  · refine ⟨by simp, ?_, rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
    · intro r hr
      simp [gpr_setReg, hr]
    · simp only [Rind.X86_64.eval, VG.X86_64.eval, zf_arithFlags, Option.map_some, cmp_eq, bne,
        show Reg.r11 ≠ Reg.rax by decide, ite_false]
      rfl

private theorem round_step (bulk : Bool) (s : S) (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rax) 16) :
    ∃ out, execBlock I (roundBody bulk) s = some (out, [.addr (s.vg.gpr .rax)]) ∧
      out.vg.gpr .rax = s.vg.gpr .rax + 16#64 ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      I.eval (.vg .ne) out = some (s.vg.gpr .r11 != s.vg.gpr .rax + 16#64) ∧
      (∀ r ∉ .xmm9 :: roundRegs bulk, ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      ∀ r ∈ roundRegs bulk, ∀ i < 4,
        out.vg.zlane r i = evalRound (s.vg.zlane r i) (s.vg.mem.readW (s.vg.gpr .rax) 128) := by
  let k := s.vg.mem.readW (s.vg.gpr .rax) 128
  let a := { s with vg := s.vg.setZ .xmm9 k k k k }
  have ka : Keeps s a := ⟨rfl, setZ_gpr _ _ _ _ _ _, setZ_rd _ _ _ _ _ _, setZ_wr _ _ _ _ _ _, setZ_mxcsr _ _ _ _ _ _⟩
  obtain ⟨b, hb, kb, mb, ob, lb⟩ := vector_rounds bulk a k (by
    intro i hi; interval_cases i <;> simp only [a, zlane_setZ_0, zlane_setZ_1, zlane_setZ_2, zlane_setZ_3])
  obtain ⟨out, hc, cax, cg, cm, cr, cw, cc, cl⟩ := advance_cursor b
  have kp := ka.trans kb
  have run := execBlock_app (execBlock_app (broadcast_round_key s hp) hb) hc
  rw [List.append_assoc] at run
  refine ⟨out, run, ?_, ?_, cm.trans mb, cr.trans kp.rd, cw.trans kp.wr, ?_, ?_, ?_⟩
  · rw [cax, kp.gpr]
  · intro r hr; rw [cg r hr, kp.gpr]
  · rw [cc, kp.gpr]
  · intro r hr i
    rw [List.mem_cons, not_or] at hr
    rw [cl, ob r hr.2 i]
    exact zlane_setZ_ne _ _ _ _ _ _ hr.1
  · intro r hr i hi
    have h9 : r ≠ .xmm9 := by
      rintro rfl
      cases bulk <;> simp [roundRegs, counterRegs] at hr
    rw [cl, lb r hr i hi, zlane_setZ_ne _ _ _ _ _ _ h9]

/-- All AES key sizes run the exact middle-round schedule on each tail lane
and on every lane of the initial encrypting batch. -/
theorem round_loop (bulk : Bool) (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hfirst : s.vg.gpr .rax = roundAddr base 1) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ j, 1 ≤ j → j < nr alg →
      InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16)
    (hkey : ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = ks[j]!) :
    ∃ out, Exec I (.loop (.block (roundBody bulk)) (.vg .ne)) s
        (loopTrace (fun j => [.addr (roundAddr base (j + 1))]) 1 0 (nr alg - 2)) out ∧
      out.vg.gpr .rax = roundAddr base (nr alg) ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      (∀ r ∉ .xmm9 :: roundRegs bulk, ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      ∀ r ∈ roundRegs bulk, ∀ i < 4, out.vg.zlane r i = evalRounds (s.vg.zlane r i) ks (nr alg - 1) :=
  schedule_loop (fun st => st.vg.zlane) (roundRegs bulk) .xmm9 4 (roundBody bulk) (round_step bulk)
    s base alg ks hfirst hlast hread hkey

end rind.x86_64.aesgcmavx512asm
