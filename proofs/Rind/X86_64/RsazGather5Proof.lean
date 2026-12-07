module
public import RindIsa.X86_64.RsazGather5
public import Rind.X86_64.RsazAsm
@[expose] public section

/-!
# aws-lc's `rsaz_1024_gather5_avx2`, proven

`rsaz_1024_gather5_avx2_correct`: the routine `RindIsa/X86_64/RsazGather5.lean` gives as `prog`, which
`admin/prove lean` checks is the machine code of rind's naked function
`low::x86_64::rsaz::rsaz_1024_gather5_avx2` as rind's Linux release build emits it, run in rind's extension of
VG's x86_64 model from a state `Pre` holds of, terminates in one `Post` relates it to, on the trace `trace` of its
pointers, its static, and its stack pointer alone. It loads entry `i` of RSAZ's table, which
`rsaz_1024_scatter5_avx2` stores: for each row `r` of the 9, the 32 bytes at `out + 32 r` become entry `i`'s 16
bytes of row `r` (`entry`) spread to the low doublewords of four words (`spread`), and the 32 bytes after them
become zero; no byte outside those and its frame below the stack pointer changes.

`constant_time`: its trace depends only on its pointers, its static, and the stack pointer, not on the secret `i`:
it reads every entry and selects by mask.

The proof runs the setup in three stages (`head_ok`, `masks_ok`, `fin_ok`), each row's block (`body_ok`), and the
tail (`tail_ok`) symbolically (`RsazAsm`), on the loop's invariant (`Inv`): the rows below `r` hold their entry,
the frame holds the masks, and every other byte is as it was.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_gather5

open Rind.X86_64.RsazGather5 in
/-- The first seven instructions: the frame, `r10`, `rax`, and `xmm4`. -/
def head : List Ins := setup.take 7

/-- `rsp` rounded down to 32 bytes. -/
theorem and_frame (x : BitVec 64) : (x &&& (0xFFFFFFE0 : BitVec 32).signExtend 64).toNat = x.toNat / 32 * 32 := by
  have e : (0xFFFFFFE0 : BitVec 32).signExtend 64 = BitVec.allOnes 64 <<< 5 := by decide
  have e2 : x &&& BitVec.allOnes 64 <<< 5 = (x >>> 5) <<< 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h : i < 5
    · simp [h]
    · simp [h, show 5 + (i - 5) = i by omega]; omega
  rw [e, e2, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The frame: `rsp` less 256, rounded down to 32 bytes. -/
def frame (sp : Addr) : Addr := (sp + 18446744073709551360#64) &&& (0xFFFFFFE0 : BitVec 32).signExtend 64

/-- Not `rfl`, so that `simp` rewrites by it rather than by unfolding. -/
theorem frame_eq (sp : Addr) : (sp + 18446744073709551360#64 &&& (4294967264 : BitVec 32).signExtend 64) = frame sp := by
  rw [frame]

theorem sub256 (sp : Addr) (h : 256 ≤ sp.toNat) : (sp + 18446744073709551360#64).toNat = sp.toNat - 256 := by
  have e : sp + 18446744073709551360#64 = sp - 256#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h)]
  rfl

theorem frame_toNat {sp : Addr} (h : 256 ≤ sp.toNat) : (frame sp).toNat = (sp.toNat - 256) / 32 * 32 := by
  rw [frame, and_frame, sub256 _ h]

/-- `vzeroupper`'s result, folded. -/
def upper0 (g : VG.X86_64.State) : VG.X86_64.State := { g with ymmHi := fun _ => 0, zmmHi := fun _ => 0 }

theorem vzeroupper_eq (g : VG.X86_64.State) : VOp.exec .vzeroupper g = upper0 g := rfl

section
variable (g : VG.X86_64.State)
@[simp] theorem gpr_upper0 : (upper0 g).gpr = g.gpr := rfl
@[simp] theorem mem_upper0 : (upper0 g).mem = g.mem := rfl
@[simp] theorem rd_upper0 : (upper0 g).rd = g.rd := rfl
@[simp] theorem wr_upper0 : (upper0 g).wr = g.wr := rfl
@[simp] theorem xmm_upper0 : (upper0 g).xmm = g.xmm := rfl
@[simp] theorem syms_upper0 : (upper0 g).syms = g.syms := rfl
@[simp] theorem zf_upper0 : (upper0 g).zf = g.zf := rfl
@[simp] theorem syms_setReg (d : Reg) (v : BitVec 64) : (g.setReg d v).syms = g.syms := rfl
@[simp] theorem syms_setFlags (a b c d : Option Bool) : (g.setFlags a b c d).syms = g.syms := rfl
@[simp] theorem syms_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags g x c o).syms = g.syms := rfl
@[simp] theorem syms_setV (len : VLen) (r : XReg) (x y : BitVec 128) : (g.setV len r x y).syms = g.syms := rfl
@[simp] theorem syms_setMem (m : Mem) : (setMem g m).syms = g.syms := rfl
end

/-- `scatter_permd`'s address. -/
def tblP (s : S) : Addr := s.vg.syms Rind.X86_64.RsazScatter5.scatterPermdName

/-- The head's result: the frame at `rsp`, claimed down to it; `rsp` saved in `r11`; `r10` at the
counters; `rax` 128 bytes below the frame; and `i` in `xmm4`. -/
structure Head (s s' : S) (n : Nat) (rest : List Region) : Prop where
  rsp : s'.vg.gpr .rsp = frame (s.vg.gpr .rsp)
  r11 : s'.vg.gpr .r11 = s.vg.gpr .rsp
  r10 : s'.vg.gpr .r10 = tblP s + 64#64
  rax : s'.vg.gpr .rax = frame (s.vg.gpr .rsp) + 18446744073709551488#64
  x4 : s'.vg.xmm .xmm4 = ((s.vg.gpr .rdx).setWidth 32).setWidth 128
  wr : s'.vg.wr = ⟨frame (s.vg.gpr .rsp), n + ((s.vg.gpr .rsp).toNat - (frame (s.vg.gpr .rsp)).toNat)⟩ :: rest
  mem : s'.vg.mem = s.vg.mem
  rd : s'.vg.rd = s.vg.rd
  lo : s'.lo = s.lo
  syms : s'.vg.syms = s.vg.syms
  gpr : ∀ r, r ∉ [.rsp, .r11, .r10, .rax] → s'.vg.gpr r = s.vg.gpr r

theorem aluRsp_and (s : S) (v : BitVec 32) : Rind.X86_64.exec (.aluRsp .and v) s =
    Rind.X86_64.moveSp { s with vg := (s.vg.setFlags (some false) (some false)
      (some ((s.vg.gpr .rsp &&& v.signExtend 64) == 0)) (some (s.vg.gpr .rsp &&& v.signExtend 64).msb)) }
      (s.vg.gpr .rsp &&& v.signExtend 64) := rfl

theorem head_ok (s : S) (n : Nat) (rest : List Region)
    (hwr : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest) (hlo : s.lo.toNat + 288 ≤ (s.vg.gpr .rsp).toNat) :
    ∃ s', execBlock I head s = some (s', []) ∧ Head s s' n rest := by
  have hF := frame_toNat (sp := s.vg.gpr .rsp) (by omega)
  have hV := sub256 (s.vg.gpr .rsp) (by omega)
  have hb : s.lo.toNat ≤ (s.vg.gpr .rsp + 18446744073709551360#64).toNat := by omega
  have hc : (s.vg.gpr .rsp + 18446744073709551360#64).toNat ≤ (s.vg.gpr .rsp).toNat := by omega
  have h1 : s.lo.toNat ≤ (frame (s.vg.gpr .rsp)).toNat := by omega
  have h2 : (frame (s.vg.gpr .rsp)).toNat ≤ (s.vg.gpr .rsp + 18446744073709551360#64).toNat := by omega
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [head, Rind.X86_64.RsazGather5.setup, List.take, execAcc_cons, Rind.X86_64.exec, Rind.X86_64.addrs,
      VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, vzeroupper_eq, Rind.X86_64.RsazGather5.m,
      Rind.X86_64.RsazScatter5.vop, State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceToNat, readSrc,
      srcAddrs, List.map_nil, List.append_nil]
    rw [moveSp_down (n := n) (rest := rest) _ _ ?a ?b ?c]
    simp only [execAcc_cons]
    rw [aluRsp_and]
    simp only [Rind.X86_64.addrs, gpr_setReg, gpr_setStack, gpr_setFlags, gpr_upper0, reduceCtorEq, ↓reduceIte,
      List.map_nil, List.append_nil]
    rw [moveSp_down (n := n + ((s.vg.gpr .rsp).toNat - (s.vg.gpr .rsp + 18446744073709551360#64).toNat))
      (rest := rest) _ _ ?d ?e ?f]
    simp only [execAcc_cons, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, gpr_setReg, gpr_setStack,
      reduceCtorEq, ↓reduceIte, Option.map_some, List.map_nil, List.append_nil, execAcc_nil, Rind.X86_64.Mem.ea,
      Rind.X86_64.RsazGather5.counters, State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceToNat,
      ea_setStack, frame_eq]
    rfl
    case a => simpa using hwr
    case b => exact hb
    case c => exact hc
    case d => rfl
    case e => exact h1
    case f => exact h2
  · rfl
  · constructor
    all_goals simp only [gpr_setReg, gpr_setStack, gpr_setFlags, gpr_arithFlags, gpr_upper0, gpr_setV, xmm_setV,
      xmm_setReg, xmm_setStack, xmm_setFlags', xmm_arithFlags, xmm_upper0, wr_setReg, wr_setStack, wr_setFlags,
      wr_setV, mem_setReg, mem_setStack, mem_setFlags, mem_setV, rd_setReg, rd_setStack, rd_setFlags, rd_setV,
      rd_upper0, syms_setReg, syms_setStack, syms_setFlags, syms_setV, syms_upper0, frame_eq, tblP, reduceCtorEq,
      ↓reduceIte, mem_upper0, List.cons.injEq, and_true, true_and]
    case wr => rw [hV] at h2 ⊢; simp only [Region.mk.injEq, true_and]; omega
    case gpr =>
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr]

/-! ## The masks -/

/-- Discharges a load's or store's region: an assumption, through the state's updates. -/
macro "rsaz_disch" : tactic =>
  `(tactic| ((try simp only [wr_setV, wr_setReg, rd_setV, rd_setReg, wr_setMem, rd_setMem, wr_storeW, rd_storeW])
    <;> assumption))

open Rind.X86_64.RsazGather5 in
/-- The masks: the setup's next 42 instructions. -/
def masks : List Ins := (setup.drop 7).take 42

/-- Entry `e`'s mask for `i`: all ones if `e` is `i`, as `vpcmpeqd` computes it. -/
def mk (i e : Nat) : BitVec 128 := if BitVec.ofNat 32 e = BitVec.ofNat 32 i then -1 else 0

/-- Entries `e` and `e + 1`'s masks, the second in the upper lane. -/
def pair (i e : Nat) : BitVec 256 := mk i (e + 1) ++ mk i e

/-- The frame's eight pairs of masks, stored. -/
def frameMem (m : Mem) (F : Addr) (i : Nat) : Mem :=
  (((((((m.writeW (F + 0#64) (pair i 0)).writeW (F + 32#64) (pair i 2)).writeW (F + 64#64) (pair i 4)).writeW (F + 96#64)
    (pair i 6)).writeW (F + 128#64) (pair i 8)).writeW (F + 160#64) (pair i 10)).writeW (F + 192#64)
    (pair i 12)).writeW (F + 224#64) (pair i 14)

theorem lo_app (a b : BitVec 128) : (a ++ b).extractLsb' 0 128 = b :=
  BitVec.extractLsb'_append_eq_right (a := a) (b := b)

theorem hi_app (a b : BitVec 128) : (a ++ b).extractLsb' 128 128 = a :=
  BitVec.extractLsb'_append_eq_left (a := a) (b := b)

theorem dword_setWidth (v : BitVec 32) : dword (v.setWidth 128) 0 = v := by
  simp only [dword]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj, show j < 128 by omega]

/-- The masks' trace: the three loads of the counters and the eight stores of the frame. -/
def masksTrace (P F : Addr) : List Leak :=
  [.addr (P + 64#64), .addr (P + 96#64), .addr (P + 128#64), .addr F, .addr (F + 32#64), .addr (F + 64#64),
    .addr (F + 96#64), .addr (F + 128#64), .addr (F + 160#64), .addr (F + 192#64), .addr (F + 224#64)]

/-- The last 8 pairs of masks, which `ymm8` to `ymm15` keep. -/
structure HiMasks (g : VG.X86_64.State) (i : Nat) : Prop where
  x8 : g.xmm .xmm8 = mk i 16
  h8 : g.ymmHi .xmm8 = mk i 17
  x9 : g.xmm .xmm9 = mk i 18
  h9 : g.ymmHi .xmm9 = mk i 19
  x10 : g.xmm .xmm10 = mk i 20
  h10 : g.ymmHi .xmm10 = mk i 21
  x11 : g.xmm .xmm11 = mk i 22
  h11 : g.ymmHi .xmm11 = mk i 23
  x12 : g.xmm .xmm12 = mk i 24
  h12 : g.ymmHi .xmm12 = mk i 25
  x13 : g.xmm .xmm13 = mk i 26
  h13 : g.ymmHi .xmm13 = mk i 27
  x14 : g.xmm .xmm14 = mk i 28
  h14 : g.ymmHi .xmm14 = mk i 29
  x15 : g.xmm .xmm15 = mk i 30
  h15 : g.ymmHi .xmm15 = mk i 31

/-- `HiMasks` survives what keeps `ymm8` to `ymm15`. -/
theorem HiMasks.of_eq {g g' : VG.X86_64.State} {i : Nat} (h : HiMasks g i)
    (e : ∀ v, v ∉ [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm7] → g'.xmm v = g.xmm v ∧ g'.ymmHi v = g.ymmHi v) :
    HiMasks g' i := by
  have e8 := e .xmm8 (by simp); have e9 := e .xmm9 (by simp); have e10 := e .xmm10 (by simp)
  have e11 := e .xmm11 (by simp); have e12 := e .xmm12 (by simp); have e13 := e .xmm13 (by simp)
  have e14 := e .xmm14 (by simp); have e15 := e .xmm15 (by simp)
  exact ⟨e8.1.trans h.x8, e8.2.trans h.h8, e9.1.trans h.x9, e9.2.trans h.h9, e10.1.trans h.x10, e10.2.trans h.h10,
    e11.1.trans h.x11, e11.2.trans h.h11, e12.1.trans h.x12, e12.2.trans h.h12, e13.1.trans h.x13,
    e13.2.trans h.h13, e14.1.trans h.x14, e14.2.trans h.h14, e15.1.trans h.x15, e15.2.trans h.h15⟩

/-- The masks' result. -/
structure Masks (s₁ s₂ : S) (F : Addr) (i : Nat) : Prop where
  mem : s₂.vg.mem = frameMem s₁.vg.mem F i
  hm : HiMasks s₂.vg i
  gpr : s₂.vg.gpr = s₁.vg.gpr
  rd : s₂.vg.rd = s₁.vg.rd
  wr : s₂.vg.wr = s₁.vg.wr
  lo : s₂.lo = s₁.lo
  syms : s₂.vg.syms = s₁.vg.syms

theorem masks_ok (s : S) (F P : Addr) (i : Nat)
    (hr10 : s.vg.gpr .r10 = P + 64#64) (hrax : s.vg.gpr .rax = F + 18446744073709551488#64)
    (hx4 : s.vg.xmm .xmm4 = (BitVec.ofNat 32 i).setWidth 128)
    (a64 : (P + 64#64).toNat % 32 = 0) (a96 : (P + 96#64).toNat % 32 = 0) (a128 : (P + 128#64).toNat % 32 = 0)
    (r64 : InRegions (s.vg.rd ++ s.vg.wr) (P + 64#64) 32) (r96 : InRegions (s.vg.rd ++ s.vg.wr) (P + 96#64) 32)
    (r128 : InRegions (s.vg.rd ++ s.vg.wr) (P + 128#64) 32)
    (m64 : s.vg.mem.readW (P + 64#64) 256 = ctr 1 ++ ctr 0) (m96 : s.vg.mem.readW (P + 96#64) 256 = ctr 3 ++ ctr 2)
    (m128 : s.vg.mem.readW (P + 128#64) 256 = ctr 4 ++ ctr 4)
    (f0 : F.toNat % 32 = 0) (f32 : (F + 32#64).toNat % 32 = 0) (f64 : (F + 64#64).toNat % 32 = 0)
    (f96 : (F + 96#64).toNat % 32 = 0) (f128 : (F + 128#64).toNat % 32 = 0) (f160 : (F + 160#64).toNat % 32 = 0)
    (f192 : (F + 192#64).toNat % 32 = 0) (f224 : (F + 224#64).toNat % 32 = 0)
    (w0 : InRegions s.vg.wr F 32) (w32 : InRegions s.vg.wr (F + 32#64) 32) (w64 : InRegions s.vg.wr (F + 64#64) 32)
    (w96 : InRegions s.vg.wr (F + 96#64) 32) (w128 : InRegions s.vg.wr (F + 128#64) 32)
    (w160 : InRegions s.vg.wr (F + 160#64) 32) (w192 : InRegions s.vg.wr (F + 192#64) 32)
    (w224 : InRegions s.vg.wr (F + 224#64) 32) :
    ∃ s', execBlock I masks s = some (s', masksTrace P F) ∧ Masks s s' F i := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := rsaz_disch) only [masks, Rind.X86_64.RsazGather5.setup, List.drop, List.take, execAcc_cons, execAcc_nil, Rind.X86_64.exec,
      Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, VOp.exec,
      Rind.X86_64.RsazGather5.m, Rind.X86_64.RsazGather5.vbin, Rind.X86_64.RsazScatter5.vop, Rind.X86_64.Mem.ea,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceToNat, hr10, hrax, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.add_zero, gpr_setV, gpr_setMem, a64, a96, a128, f0, f32, f64, f96, f128, f160, f192,
      f224, Nat.reduceMod, ↓reduceIte, load256_of, store256W_of, mem_storeW, gpr_storeW, xmm_storeW, ymmHi_storeW, wr_storeW, rd_storeW, mem_setV, mem_setMem, m64, m96, m128, lo_app, hi_app,
      State.lane, State.ymm, xmm_setV, ymmHi_setV_256, xmm_setMem, ymmHi_setMem, reduceCtorEq, VBinOp.sse, hx4,
      dword_setWidth, paddd_ctr, pcmpeqd_ctr, Nat.reduceAdd, Nat.zero_ne_one, Nat.one_ne_zero]
    rfl
  · simp only [masksTrace, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Nat.reduceAdd, BitVec.add_zero, xmm_setV, ymmHi_setV_256, xmm_setMem, ymmHi_setMem, mem_setMem,
      mem_setV, gpr_setV, gpr_setMem, rd_setV, rd_setMem, wr_setV, wr_setMem, syms_setV, syms_setMem, reduceCtorEq, ↓reduceIte, frameMem,
      pair, mk, mem_storeW, gpr_storeW, xmm_storeW, ymmHi_storeW, wr_storeW, rd_storeW, syms_storeW]

/-! ## The setup's last three instructions -/

open Rind.X86_64.RsazGather5 in
def fin : List Ins := setup.drop 49

/-- The gather's permutation, `scatterPermd`'s second 32 bytes: doublewords `0, 7, 1, 7, 2, 7, 3, 7`. -/
def gperm : BitVec 256 := 0x0000000700000003000000070000000200000007000000010000000700000000

theorem fin_ok (s : S) (P : Addr) (hr10 : s.vg.gpr .r10 = P + 64#64) (a32 : (P + 32#64).toNat % 32 = 0)
    (r32 : InRegions (s.vg.rd ++ s.vg.wr) (P + 32#64) 32) (m32 : s.vg.mem.readW (P + 32#64) 256 = gperm) :
    ∃ s', execBlock I fin s = some (s', [.addr (P + 32#64)]) ∧
      s'.vg.ymmHi .xmm7 ++ s'.vg.xmm .xmm7 = gperm ∧ s'.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧
      (s'.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 (9 - 0) ∧ s'.vg.mem = s.vg.mem ∧ s'.vg.rd = s.vg.rd ∧
      s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo ∧ s'.vg.syms = s.vg.syms ∧
      (∀ r, r ∉ [.rsi, .rdx] → s'.vg.gpr r = s.vg.gpr r) ∧
      (∀ x, x ≠ .xmm7 → s'.vg.xmm x = s.vg.xmm x ∧ s'.vg.ymmHi x = s.vg.ymmHi x) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := rsaz_disch) only [fin, Rind.X86_64.RsazGather5.setup, List.drop, execAcc_cons, execAcc_nil,
      Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some,
      Rind.X86_64.RsazGather5.m, Rind.X86_64.Mem.ea, State.ea, ofInt_lit, Int.reducePow, Int.reduceMod,
      Int.reduceToNat, hr10, BitVec.add_assoc, BitVec.reduceAdd, a32, Nat.reduceMod, ↓reduceIte, load256_of,
      readSrc32, gpr_setV, List.map_nil, List.append_nil]
    rfl
  · simp [Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [xmm_setV, ymmHi_setV_256, gpr_setV, gpr_setReg, mem_setV, mem_setReg, rd_setV, rd_setReg,
      wr_setV, wr_setReg, syms_setV, syms_setReg, setReg32_eq, reduceCtorEq, ↓reduceIte, m32, hi_app, lo_app,
      xmm_setReg, ymmHi_setReg, extract_append_lanes]
    · rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr]
    · intro x hx
      simp [hx]

/-! ## A row -/

/-- Four doublewords to the low halves of four words. -/
def spread (v : BitVec 128) : BitVec 256 :=
  0#32 ++ dword v 3 ++ 0#32 ++ dword v 2 ++ 0#32 ++ dword v 1 ++ 0#32 ++ dword v 0

theorem perm_spread (v : BitVec 128) : permDwords gperm ((0 : BitVec 128) ++ v) = spread v := by
  have e : ∀ j, j < 8 → (gperm.extractLsb' (32 * j) 3).toNat = [0, 7, 1, 7, 2, 7, 3, 7].getD j 0 := by decide
  simp only [permDwords, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega), List.getD_cons_zero, List.getD_cons_succ, spread, dword]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  split_ifs <;> simp_all <;> omega

theorem ones128 : (340282366920938463463374607431768211455#128) = BitVec.allOnes 128 := by decide

theorem and_m1 (x : BitVec 128) : x &&& 340282366920938463463374607431768211455#128 = x := by
  rw [ones128, BitVec.and_allOnes]

theorem m1_and (x : BitVec 128) : 340282366920938463463374607431768211455#128 &&& x = x := by
  rw [ones128, BitVec.allOnes_and]

/-- A row's trace: its 16 loads of the table, its 8 of the frame, and its store. -/
def bodyTrace (T F O : Addr) : List Leak :=
  [.addr T, .addr (T + 32#64), .addr (T + 64#64), .addr (T + 96#64), .addr F, .addr (F + 32#64),
    .addr (F + 64#64), .addr (F + 96#64), .addr (T + 128#64), .addr (T + 160#64), .addr (T + 192#64),
    .addr (T + 224#64), .addr (F + 128#64), .addr (F + 160#64), .addr (F + 192#64), .addr (F + 224#64),
    .addr (T + 256#64), .addr (T + 288#64), .addr (T + 320#64), .addr (T + 352#64), .addr (T + 384#64),
    .addr (T + 416#64), .addr (T + 448#64), .addr (T + 480#64), .addr O]

theorem body_ok (s : S) (T F O : Addr) (i r : Nat) (x : Nat → BitVec 128) (hi : i < 32)
    (hrsi : s.vg.gpr .rsi = T + 128#64) (hrdi : s.vg.gpr .rdi = O) (hrax : s.vg.gpr .rax = F + 18446744073709551488#64)
    (hrdx : (s.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 (9 - r))
    (h7 : s.vg.ymmHi .xmm7 ++ s.vg.xmm .xmm7 = gperm)
    (hm : HiMasks s.vg i)
    (fr : ∀ k < 8, s.vg.mem.readW (F + BitVec.ofNat 64 (32 * k)) 256 = pair i (2 * k))
    (rF : ∀ k < 8, InRegions (s.vg.rd ++ s.vg.wr) (F + BitVec.ofNat 64 (32 * k)) 32)
    (tb : ∀ k < 16, s.vg.mem.readW (T + BitVec.ofNat 64 (32 * k)) 256 = x (2 * k + 1) ++ x (2 * k))
    (rT : ∀ k < 16, InRegions (s.vg.rd ++ s.vg.wr) (T + BitVec.ofNat 64 (32 * k)) 32)
    (aT : ∀ k < 8, (T + BitVec.ofNat 64 (32 * k)).toNat % 32 = 0)
    (rO : InRegions s.vg.wr O 32) :
    ∃ s', execBlock I Rind.X86_64.RsazGather5.body s = some (s', bodyTrace T F O) ∧
      s'.vg.mem = s.vg.mem.writeW O (spread (x i)) ∧ s'.vg.gpr .rsi = (T + 512#64) + 128#64 ∧
      s'.vg.gpr .rdi = O + 32#64 ∧ (s'.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 (9 - r) - 1 ∧
      s'.vg.zf = some (BitVec.ofNat 32 (9 - r) - 1 == 0) ∧
      (∀ g, g ∉ [.rsi, .rdi, .rdx] → s'.vg.gpr g = s.vg.gpr g) ∧
      (∀ v, v ∉ [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5] → s'.vg.xmm v = s.vg.xmm v ∧ s'.vg.ymmHi v = s.vg.ymmHi v)
      ∧ s'.vg.rd = s.vg.rd ∧ s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo := by
  obtain ⟨x8, h8, x9, h9, x10, h10, x11, h11, x12, h12, x13, h13, x14, h14, x15, h15⟩ := hm
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := (⟨fr 0 (by omega), fr 1 (by omega), fr 2 (by omega), fr 3 (by omega),
    fr 4 (by omega), fr 5 (by omega), fr 6 (by omega), fr 7 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := (⟨rF 0 (by omega), rF 1 (by omega), rF 2 (by omega), rF 3 (by omega),
    rF 4 (by omega), rF 5 (by omega), rF 6 (by omega), rF 7 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := (⟨tb 0 (by omega), tb 1 (by omega), tb 2 (by omega), tb 3 (by omega),
    tb 4 (by omega), tb 5 (by omega), tb 6 (by omega), tb 7 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨t8, t9, t10, t11, t12, t13, t14, t15⟩ := (⟨tb 8 (by omega), tb 9 (by omega), tb 10 (by omega),
    tb 11 (by omega), tb 12 (by omega), tb 13 (by omega), tb 14 (by omega), tb 15 (by omega)⟩ :
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := (⟨rT 0 (by omega), rT 1 (by omega), rT 2 (by omega), rT 3 (by omega),
    rT 4 (by omega), rT 5 (by omega), rT 6 (by omega), rT 7 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨u8, u9, u10, u11, u12, u13, u14, u15⟩ := (⟨rT 8 (by omega), rT 9 (by omega), rT 10 (by omega),
    rT 11 (by omega), rT 12 (by omega), rT 13 (by omega), rT 14 (by omega), rT 15 (by omega)⟩ :
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := (⟨aT 0 (by omega), aT 1 (by omega), aT 2 (by omega), aT 3 (by omega),
    aT 4 (by omega), aT 5 (by omega), aT 6 (by omega), aT 7 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  simp only [Nat.reduceMul, Nat.reduceAdd, ofNat_zero, BitVec.add_zero, add_zero'] at *
  have h7' := h7
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := rsaz_disch) only [Rind.X86_64.RsazGather5.body, execAcc_cons, execAcc_nil, Rind.X86_64.exec,
      Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, VOp.exec,
      Rind.X86_64.RsazGather5.m, Rind.X86_64.RsazGather5.vbin, Rind.X86_64.RsazGather5.vand,
      Rind.X86_64.RsazScatter5.vop, Rind.X86_64.Mem.ea, State.ea, ofInt_lit, Int.reducePow, Int.reduceMod,
      Int.reduceToNat, hrsi, hrax, hrdi, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, add_zero', ofNat_zero,
      gpr_setV, gpr_setReg, a0, a1, a2, a3, a4, a5, a6, a7, Nat.reduceMod, ↓reduceIte, load256_of, store256W_of,
      mem_setV, mem_setReg, f0, f1, f2, f3, f4, f5, f6, f7, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12,
      t13, t14, t15, lo_app, hi_app, State.lane, State.ymm, xmm_setV, ymmHi_setV_256, ymmHi_setV_128, xmm_setReg,
      ymmHi_setReg, reduceCtorEq, VBinOp.sse, x8, x9, x10, x11, x12, x13, x14, x15, h8, h9, h10, h11, h12, h13, h14,
      h15, h7, extract_append_lanes, pair, Nat.zero_ne_one, Nat.one_ne_zero, List.map_nil, List.append_nil,
      Nat.reduceAdd, show (1 : BitVec 8).getLsbD 0 = true from rfl]
    rfl
  · simp only [bodyTrace, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals simp only [xmm_setV, ymmHi_setV_256, ymmHi_setV_128, gpr_setV, gpr_setReg, mem_setV, mem_setReg,
      rd_setV, rd_setReg, wr_setV, wr_setReg, syms_setV, syms_setReg, setReg32_eq, reduceCtorEq, ↓reduceIte,
      xmm_setReg, ymmHi_setReg, mem_storeW, gpr_storeW, xmm_storeW, ymmHi_storeW, wr_storeW, rd_storeW, syms_storeW,
      mem_arithFlags, gpr_arithFlags, zf_arithFlags, rd_arithFlags, wr_arithFlags]
    · rw [perm_spread]
      refine congrArg (fun v => s.vg.mem.writeW O (spread v)) ?_
      simp only [XBinOp.eval]
      interval_cases i <;> simp [mk, and_m1, m1_and]
    · rw [BitVec.add_assoc]; rfl
    · rw [hrdi]
    · rw [hrdx]; apply BitVec.eq_of_toNat_eq; simp
    · simp only [zf_setReg, zf_arithFlags, gpr_setV, gpr_setReg, gpr_storeW, reduceCtorEq, ↓reduceIte, hrdx]
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
      simp [hv]

/-! ## The tail -/

theorem zero_app : 0#128 ++ 0#128 = 0#256 := by decide

theorem vbin_eq (g : VG.X86_64.State) (op : VBinOp) (len : VLen) (d a b : XReg) : VOp.exec (.vbin op len d a b) g =
    g.setV len d (op.sse.eval (g.lane a 0) (g.lane b 0)) (op.sse.eval (g.lane a 1) (g.lane b 1)) := rfl

theorem tail_ok (s : S) (O sp : Addr) (n : Nat) (rest : List Region) (hrdi : s.vg.gpr .rdi = O)
    (hr11 : s.vg.gpr .r11 = sp) (hwr : s.vg.wr = ⟨s.vg.gpr .rsp, n + (sp.toNat - (s.vg.gpr .rsp).toNat)⟩ :: rest)
    (hlt : (s.vg.gpr .rsp).toNat < sp.toNat) (rO : InRegions s.vg.wr O 32) :
    ∃ s', execBlock I Rind.X86_64.RsazGather5.tail s = some (s', [.addr O]) ∧
      s'.vg.mem = lose (s.vg.mem.writeW O 0#256) (s.vg.gpr .rsp) (sp.toNat - (s.vg.gpr .rsp).toNat)
        s.vg.unknowns ∧
      s'.vg.gpr .rsp = sp ∧ s'.vg.wr = ⟨sp, n⟩ :: rest ∧ s'.vg.rd = s.vg.rd ∧ s'.lo = s.lo ∧
      (∀ g, g ≠ .rsp → s'.vg.gpr g = s.vg.gpr g) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := rsaz_disch) only [Rind.X86_64.RsazGather5.tail, execAcc_cons, Rind.X86_64.exec,
      Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, vbin_eq,
      Rind.X86_64.RsazGather5.m, Rind.X86_64.RsazGather5.vbin, Rind.X86_64.RsazScatter5.vop, State.ea, ofInt_lit,
      Int.reducePow, Int.reduceMod, Int.reduceToNat, hrdi, hr11, gpr_setV, gpr_storeW, gpr_upper0, ofNat_zero, add_zero', BitVec.add_zero,
      store256W_of, State.lane, State.ymm, xmm_setV, ymmHi_setV_256, reduceCtorEq, ↓reduceIte, VBinOp.sse,
      XBinOp.eval, BitVec.xor_self, zero_app, vzeroupper_eq, List.map_nil, List.append_nil]
    rw [moveSp_up (n := n + (sp.toNat - (s.vg.gpr .rsp).toNat)) (rest := rest) _ _ ?a ?b ?c]
    simp only [execAcc_nil]
    rfl
    case a => exact hwr
    case b => exact hlt
    case c => simp only [gpr_upper0, gpr_storeW, gpr_setV]; omega
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [gpr_setStack, gpr_setReg, mem_setStack, wr_setStack, rd_setStack, gpr_upper0, mem_upper0,
      rd_upper0, wr_upper0, gpr_storeW, mem_storeW, rd_storeW, wr_storeW, gpr_setV, mem_setV, rd_setV, wr_setV,
      reduceCtorEq, ↓reduceIte, rd_setReg]
    · rfl
    · simp only [List.cons.injEq, Region.mk.injEq, true_and, and_true]; omega
    · intro g hg; simp [hg]

/-! ## Addresses and memory -/

theorem toNat_off (a : Addr) (k : Nat) (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem off_off (a : Addr) (j k : Nat) : a + BitVec.ofNat 64 j + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (j + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem readW256_self (m : Mem) (a : Addr) (v : BitVec 256) : (m.writeW a v).readW a 256 = v :=
  readW_writeW_self' m a v (by norm_num) (by norm_num)

/-- A 32-byte read is its two 16-byte halves, high first. -/
theorem readW256_lanes (m : Mem) (a : Addr) : m.readW a 256 = m.readW (a + 16#64) 128 ++ m.readW a 128 := by
  have e := extract_append_lanes (m.readW a 256)
  rw [readW_lane0, readW_lane1] at e
  exact e.symm

/-- A read of slot `a` of the frame past a write of slot `b`. -/
theorem frame_other (m : Mem) (F : Addr) (hF : F.toNat + 256 ≤ 2 ^ 64) (a b : Nat) (ha : a + 32 ≤ 256)
    (hb : b + 32 ≤ 256) (hab : a + 32 ≤ b ∨ b + 32 ≤ a) (v : BitVec 256) :
    (m.writeW (F + BitVec.ofNat 64 b) v).readW (F + BitVec.ofNat 64 a) 256 = m.readW (F + BitVec.ofNat 64 a) 256 := by
  apply readW_writeW_disj
  have e1 := toNat_off F a (by omega); have e2 := toNat_off F b (by omega)
  constructor <;> rw [BitVec.toNat_sub] <;> omega

theorem frame_read (m : Mem) (F : Addr) (i : Nat) (hF : F.toNat + 256 ≤ 2 ^ 64) :
    ∀ k < 8, (frameMem m F i).readW (F + BitVec.ofNat 64 (32 * k)) 256 = pair i (2 * k) := by
  intro k hk
  interval_cases k <;> simp (disch := omega) only [frameMem, Nat.reduceMul, frame_other _ F hF, readW256_self]

theorem frame_keep (m : Mem) (F y : Addr) (i : Nat) (hF : F.toNat + 256 ≤ 2 ^ 64) (hy : 256 ≤ (y - F).toNat) :
    frameMem m F i y = m y := by
  have h : ∀ b, b + 32 ≤ 256 → 256 / 8 ≤ (y - (F + BitVec.ofNat 64 b)).toNat := by
    intro b hb; have := toNat_off F b (by omega); rw [BitVec.toNat_sub] at hy ⊢; omega
  simp only [frameMem]
  rw [writeW_other _ _ _ _ (h 224 (by omega)), writeW_other _ _ _ _ (h 192 (by omega)),
    writeW_other _ _ _ _ (h 160 (by omega)), writeW_other _ _ _ _ (h 128 (by omega)),
    writeW_other _ _ _ _ (h 96 (by omega)), writeW_other _ _ _ _ (h 64 (by omega)),
    writeW_other _ _ _ _ (h 32 (by omega)), writeW_other _ _ _ _ (h 0 (by omega))]

/-! ## The static -/

/-- Words, little-endian, the first lowest. -/
def bitsOf : List (BitVec 64) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * bitsOf ws

/-- `scatterPermd`'s 160 bytes. -/
def permdBits : BitVec 1280 := BitVec.ofNat 1280 (bitsOf Rind.X86_64.RsazScatter5.scatterPermd)

theorem static_32 (m : Mem) (P : Addr) (h : m.readW P 1280 = permdBits) (j : Nat) (hj : j < 5) :
    m.readW (P + BitVec.ofNat 64 (32 * j)) 256 = permdBits.extractLsb' (256 * j) 256 := by
  have e := readW_extract m P 1280 (32 * j) 32 (by norm_num) (by omega)
  rw [h, show 8 * (32 * j) = 256 * j by omega] at e
  exact e.symm

/-! ## The routine -/

/-- Entry `e` of row `r` of the table at `tbl`. -/
def entry (m : Mem) (tbl : Addr) (r e : Nat) : BitVec 128 := m.readW (tbl + BitVec.ofNat 64 (512 * r + 16 * e)) 128

/-- The routine's entry: `val` at `rdi`, whose 320 bytes it may write; the table at `rsi`, 32-byte aligned,
whose 4608 bytes it may read; the entry `i` in `edx`, below 32; `scatter_permd`'s 160 bytes, 32-byte aligned,
readable; the stack claimed at the head of `wr`, with 288 bytes below `rsp` free; and neither the table nor `val`
nor the static in those 288 bytes, nor `val` in the table. -/
structure Pre (s : S) (out tbl : Addr) (i n : Nat) (rest : List Region) : Prop where
  i32 : i < 32
  rdi : s.vg.gpr .rdi = out
  rsi : s.vg.gpr .rsi = tbl
  edx : (s.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 i
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest
  lo : s.lo.toNat + 288 ≤ (s.vg.gpr .rsp).toNat
  rO : ⟨out, 320⟩ ∈ rest
  rT : ⟨tbl, 4608⟩ ∈ s.vg.rd ++ rest
  rP : ⟨tblP s, 160⟩ ∈ s.vg.rd
  hout : out.toNat + 320 ≤ 2 ^ 64
  htbl : tbl.toNat + 4608 ≤ 2 ^ 64
  hP : (tblP s).toNat + 160 ≤ 2 ^ 64
  aT : tbl.toNat % 32 = 0
  aP : (tblP s).toNat % 32 = 0
  static : s.vg.mem.readW (tblP s) 1280 = permdBits
  sepO : out.toNat + 320 + 288 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ out.toNat
  sepT : tbl.toNat + 4608 + 288 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ tbl.toNat
  sepP : (tblP s).toNat + 160 + 288 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ (tblP s).toNat
  sepOT : out.toNat + 320 ≤ tbl.toNat ∨ tbl.toNat + 4608 ≤ out.toNat

/-- The routine's result: each of `val`'s 9 rows of 32 bytes holds entry `i` of the table's row, its four
doublewords spread to the low halves of four words, and the 32 bytes after them are zero; memory outside `val`
and the 288 bytes below `rsp` is as it was; the stack is as it was; and the general registers but `rax`, `rdx`,
`rsi`, `rdi`, `r10`, and `r11` are as they were. -/
structure Post (s s' : S) (out tbl : Addr) (i n : Nat) (rest : List Region) : Prop where
  rows : ∀ r < 9, s'.vg.mem.readW (out + BitVec.ofNat 64 (32 * r)) 256 = spread (entry s.vg.mem tbl r i)
  zero : s'.vg.mem.readW (out + 288#64) 256 = 0#256
  keeps : ∀ y, 320 ≤ (y - out).toNat → y.toNat + 288 < (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
    s'.vg.mem y = s.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rdx, .rsi, .rdi, .r10, .r11] → s'.vg.gpr g = s.vg.gpr g
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest
  lo : s'.lo = s.lo

/-- The loop's invariant after `r` rows. -/
structure Inv (s₀ s : S) (out tbl F : Addr) (i n : Nat) (rest : List Region) (r : Nat) : Prop where
  rsi : s.vg.gpr .rsi = tbl + BitVec.ofNat 64 (512 * r) + 128#64
  rdi : s.vg.gpr .rdi = out + BitVec.ofNat 64 (32 * r)
  rax : s.vg.gpr .rax = F + 18446744073709551488#64
  rdx : (s.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 (9 - r)
  h7 : s.vg.ymmHi .xmm7 ++ s.vg.xmm .xmm7 = gperm
  hm : HiMasks s.vg i
  fr : ∀ k < 8, s.vg.mem.readW (F + BitVec.ofNat 64 (32 * k)) 256 = pair i (2 * k)
  done : ∀ q < r, s.vg.mem.readW (out + BitVec.ofNat 64 (32 * q)) 256 = spread (entry s₀.vg.mem tbl q i)
  keeps : ∀ y, (∀ q < r, 32 ≤ (y - (out + BitVec.ofNat 64 (32 * q))).toNat) → 256 ≤ (y - F).toNat →
    s.vg.mem y = s₀.vg.mem y
  rsp : s.vg.gpr .rsp = F
  r11 : s.vg.gpr .r11 = s₀.vg.gpr .rsp
  gpr : ∀ g, g ∉ [.rax, .rdx, .rsi, .rdi, .r10, .r11, .rsp] → s.vg.gpr g = s₀.vg.gpr g
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = ⟨F, n + ((s₀.vg.gpr .rsp).toNat - F.toNat)⟩ :: rest
  lo : s.lo = s₀.lo

/-- Facts about the frame `F` below `sp`. -/
theorem frame_facts {sp : Addr} (h : 288 ≤ sp.toNat) :
    (frame sp).toNat % 32 = 0 ∧ (frame sp).toNat + 256 ≤ sp.toNat ∧ sp.toNat ≤ (frame sp).toNat + 288 := by
  have := frame_toNat (sp := sp) (by omega); omega

theorem mem_wr {rd rest : List Region} {r h : Region} (hr : r ∈ rd ++ rest) : r ∈ rd ++ h :: rest := by
  simp only [List.mem_append, List.mem_cons] at hr ⊢; tauto

theorem step_ok (s₀ s : S) (out tbl : Addr) (i n : Nat) (rest : List Region) (r : Nat)
    (h : Pre s₀ out tbl i n rest) (hr : r < 9) (hI : Inv s₀ s out tbl (frame (s₀.vg.gpr .rsp)) i n rest r) :
    ∃ s', Exec I (.block Rind.X86_64.RsazGather5.body) s
        (bodyTrace (tbl + BitVec.ofNat 64 (512 * r)) (frame (s₀.vg.gpr .rsp)) (out + BitVec.ofNat 64 (32 * r))) s' ∧
      I.eval (.vg .ne) s' = some (!decide (r + 1 = 9)) ∧
      Inv s₀ s' out tbl (frame (s₀.vg.gpr .rsp)) i n rest (r + 1) := by
  have hi := h.i32; have hlo := h.lo; have ho := h.hout; have ht := h.htbl; have hsO := h.sepO; have hsT := h.sepT
  have hsOT := h.sepOT; have haT := h.aT
  obtain ⟨fa, fb, fc⟩ := frame_facts (sp := s₀.vg.gpr .rsp) (by omega)
  generalize hF : frame (s₀.vg.gpr .rsp) = F at hI fa fb fc ⊢
  have rF : ∀ k < 8, InRegions (s.vg.rd ++ s.vg.wr) (F + BitVec.ofNat 64 (32 * k)) 32 := by
    intro k hk; rw [hI.wr]
    refine inR (List.mem_append_right _ List.mem_cons_self) ?_
    simp only [add_sub_left, BitVec.toNat_ofNat]; omega
  have rT : ∀ k < 16, InRegions (s.vg.rd ++ s.vg.wr) (tbl + BitVec.ofNat 64 (512 * r) + BitVec.ofNat 64 (32 * k)) 32 := by
    intro k hk; rw [hI.wr, hI.rd]
    refine inR (mem_wr h.rT) ?_
    dsimp only; rw [off_off, add_sub_left, BitVec.toNat_ofNat]; omega
  have aT : ∀ k < 8, (tbl + BitVec.ofNat 64 (512 * r) + BitVec.ofNat 64 (32 * k)).toNat % 32 = 0 := by
    intro k hk; rw [off_off, toNat_off _ _ (by omega)]; omega
  have rO : InRegions s.vg.wr (out + BitVec.ofNat 64 (32 * r)) 32 := by
    rw [hI.wr]; refine inR (List.mem_cons_of_mem _ h.rO) ?_
    simp only [add_sub_left, BitVec.toNat_ofNat]; omega
  have tb : ∀ k < 16, s.vg.mem.readW (tbl + BitVec.ofNat 64 (512 * r) + BitVec.ofNat 64 (32 * k)) 256 =
      entry s₀.vg.mem tbl r (2 * k + 1) ++ entry s₀.vg.mem tbl r (2 * k) := by
    intro k hk
    rw [readW_congr s₀.vg.mem s.vg.mem _ _ fun j hj => hI.keeps _ ?_ ?_, readW256_lanes]
    · simp only [entry, off_off]
      rw [show 512 * r + 32 * k + 16 = 512 * r + 16 * (2 * k + 1) by omega,
        show 512 * r + 32 * k = 512 * r + 16 * (2 * k) by omega]
    · intro q hq
      rw [off_off, off_off, BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]; omega
    · rw [off_off, off_off, BitVec.toNat_sub, toNat_off _ _ (by omega)]; omega
  obtain ⟨s', hx, hM, hsi, hdi, hdx, hzf, hg, hv, hrd, hwr, hlo'⟩ :=
    body_ok s _ F _ i r (entry s₀.vg.mem tbl r) hi hI.rsi hI.rdi hI.rax hI.rdx hI.h7 hI.hm hI.fr rF tb rT aT rO
  have g' : ∀ g : Reg, g ∉ [.rax, .rdx, .rsi, .rdi, .r10, .r11, .rsp] → g ∉ [.rsi, .rdi, .rdx] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg ⊢
    exact ⟨hg.2.2.1, hg.2.2.2.1, hg.2.1⟩
  refine ⟨s', Exec.block hx, ?_, ⟨?_, ?_, ?_, ?_, ?_, hI.hm.of_eq fun v hv' => hv v ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrd.trans hI.rd, hwr.trans hI.wr, hlo'.trans hI.lo⟩⟩
  · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, hzf, Option.map_some]
    interval_cases r <;> rfl
  · rw [hsi, off_off, off_off, off_off]; congr 2
  · rw [hdi, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_off]; congr 2
  · rw [hg .rax (by simp)]; exact hI.rax
  · rw [hdx]; interval_cases r <;> rfl
  · have := (hv .xmm7 (by simp)); rw [this.1, this.2]; exact hI.h7
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv' ⊢
    exact ⟨hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2.1⟩
  · intro k hk
    rw [hM, readW_writeW_disj _ _ _ _ _ ?_, hI.fr k hk]
    rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]; omega
  · intro q hq
    rw [hM]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · rw [readW_writeW_disj _ _ _ _ _ ?_, hI.done q hq]
      rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]; omega
    · rw [readW256_self]
  · intro y hy hyF
    rw [hM, writeW_other _ _ _ _ (hy r (by omega)), hI.keeps y (fun q hq => hy q (by omega)) hyF]
  · rw [hg .rsp (by simp)]; exact hI.rsp
  · rw [hg .r11 (by simp)]; exact hI.r11
  · intro g hg''; rw [hg g (g' g hg'')]; exact hI.gpr g hg''

theorem lose_other (m : Mem) (a y : Addr) (n : Nat) (u : Nat → BitVec 64) (h : n ≤ (y - a).toNat) :
    lose m a n u y = m y := by
  simp only [lose]; split <;> first | rfl | omega

theorem setup_split : Rind.X86_64.RsazGather5.setup = head ++ (masks ++ fin) := rfl

/-- The routine's trace, of its pointers, the stack pointer, and the static's address alone. -/
def trace (out tbl P F : Addr) : List Leak :=
  ([] ++ (masksTrace P F ++ [.addr (P + 32#64)])) ++
    (loopTrace (fun r => bodyTrace (tbl + BitVec.ofNat 64 (512 * r)) F (out + BitVec.ofNat 64 (32 * r))) 1 0 8 ++
      [.addr (out + 288#64)])

/-- `rsaz_1024_gather5_avx2` meets its contract, on `trace`. -/
theorem rsaz_1024_gather5_avx2_correct (s : S) (out tbl : Addr) (i n : Nat) (rest : List Region)
    (h : Pre s out tbl i n rest) :
    ∃ s', Exec I Rind.X86_64.RsazGather5.prog s (trace out tbl (tblP s) (frame (s.vg.gpr .rsp))) s' ∧
      Post s s' out tbl i n rest := by
  have hi := h.i32; have hlo := h.lo; have ho := h.hout; have ht := h.htbl; have hP := h.hP; have hsO := h.sepO
  have hsP := h.sepP; have haP := h.aP; have stat₀ := h.static; have rP₀ := h.rP
  obtain ⟨fa, fb, fc⟩ := frame_facts (sp := s.vg.gpr .rsp) (by omega)
  -- The head.
  obtain ⟨s₁, hx₁, ⟨Hrsp, Hr11, Hr10, Hrax, Hx4, Hwr, Hmem, Hrd, Hlo, Hsyms, Hgpr⟩⟩ := head_ok s n rest h.wr h.lo
  generalize hF : frame (s.vg.gpr .rsp) = F at *
  generalize hPd : tblP s = P at *
  have hr10 : s₁.vg.gpr .r10 = P + 64#64 := Hr10
  have rP : ∀ c, c + 32 ≤ 160 → InRegions (s₁.vg.rd ++ s₁.vg.wr) (P + BitVec.ofNat 64 c) 32 := by
    intro c hc; rw [Hrd]
    refine inR (List.mem_append_left _ rP₀) ?_
    dsimp only; rw [add_sub_left, BitVec.toNat_ofNat]; omega
  have aP : ∀ c, c % 32 = 0 → c < 160 → (P + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    intro c hc hc'; rw [toNat_off _ _ (by omega)]; omega
  have stat : s₁.vg.mem.readW P 1280 = permdBits := by rw [Hmem]; exact stat₀
  have m64 := static_32 _ P stat 2 (by omega)
  have m96 := static_32 _ P stat 3 (by omega)
  have m128 := static_32 _ P stat 4 (by omega)
  simp only [Nat.reduceMul] at m64 m96 m128
  rw [show permdBits.extractLsb' 512 256 = ctr 1 ++ ctr 0 by decide +kernel] at m64
  rw [show permdBits.extractLsb' 768 256 = ctr 3 ++ ctr 2 by decide +kernel] at m96
  rw [show permdBits.extractLsb' 1024 256 = ctr 4 ++ ctr 4 by decide +kernel] at m128
  have wF : ∀ c, c + 32 ≤ 256 → InRegions s₁.vg.wr (F + BitVec.ofNat 64 c) 32 := by
    intro c hc; rw [Hwr]
    refine inR List.mem_cons_self ?_
    dsimp only; rw [add_sub_left, BitVec.toNat_ofNat]; omega
  have aF : ∀ c, c % 32 = 0 → c < 256 → (F + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    intro c hc hc'; rw [toNat_off _ _ (by omega)]; omega
  have w0 := wF 0 (by omega)
  simp only [ofNat_zero, add_zero'] at w0
  have hx4 : s₁.vg.xmm .xmm4 = (BitVec.ofNat 32 i).setWidth 128 := by rw [Hx4, h.edx]
  -- The masks.
  obtain ⟨s₂, hx₂, hM⟩ := masks_ok s₁ F P i hr10 Hrax hx4 (aP 64 (by omega) (by omega)) (aP 96 (by omega) (by omega))
    (aP 128 (by omega) (by omega)) (rP 64 (by omega)) (rP 96 (by omega)) (rP 128 (by omega)) m64 m96 m128 fa
    (aF 32 (by omega) (by omega)) (aF 64 (by omega) (by omega)) (aF 96 (by omega) (by omega))
    (aF 128 (by omega) (by omega)) (aF 160 (by omega) (by omega)) (aF 192 (by omega) (by omega))
    (aF 224 (by omega) (by omega)) w0 (wF 32 (by omega)) (wF 64 (by omega)) (wF 96 (by omega)) (wF 128 (by omega))
    (wF 160 (by omega)) (wF 192 (by omega)) (wF 224 (by omega))
  -- The setup's last three.
  have m32 : s₂.vg.mem.readW (P + 32#64) 256 = gperm := by
    rw [hM.mem, readW_congr s₁.vg.mem _ _ _ fun k hk => frame_keep _ F _ i (by omega) ?_]
    · have e := static_32 _ P stat 1 (by omega)
      simp only [Nat.reduceMul] at e
      rw [e]; decide +kernel
    · rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_off, BitVec.toNat_sub,
        toNat_off _ _ (by omega)]
      omega
  obtain ⟨s₃, hx₃, h7, hsi₃, hdx₃, hm₃, hrd₃, hwr₃, hlo₃, hsy₃, hg₃, hv₃⟩ :=
    fin_ok s₂ P (by rw [hM.gpr]; exact hr10) (aP 32 (by omega) (by omega))
      (by rw [hM.rd, hM.wr]; exact rP 32 (by omega)) m32
  have hsetup : execBlock I Rind.X86_64.RsazGather5.setup s = some (s₃, [] ++ (masksTrace P F ++ [.addr (P + 32#64)]))
      := by
    rw [setup_split, execBlock_append, hx₁, Option.bind_some, execBlock_append, hx₂, Option.bind_some, hx₃]; rfl
  -- The loop.
  have gH : ∀ g, g ∉ [Reg.rax, .rdx, .rsi, .rdi, .r10, .r11, .rsp] → s₃.vg.gpr g = s.vg.gpr g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [hg₃ g (by simp [hg.2.1, hg.2.2.1]), hM.gpr, Hgpr g (by simp [hg.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
      hg.2.2.2.2.2.2])]
  have hI₀ : Inv s s₃ out tbl F i n rest 0 := by
    refine ⟨?_, ?_, ?_, by simpa using hdx₃, h7, hM.hm.of_eq fun v hv => ?_, ?_, fun q hq => absurd hq (by omega),
      ?_, ?_, ?_, gH, ?_, ?_, ?_⟩
    · rw [hsi₃, hM.gpr, Hgpr .rsi (by simp), h.rsi]; simp only [Nat.mul_zero, ofNat_zero, add_zero']
    · rw [hg₃ .rdi (by simp), hM.gpr, Hgpr .rdi (by simp), h.rdi]; simp only [Nat.mul_zero, ofNat_zero, add_zero']
    · rw [hg₃ .rax (by simp), hM.gpr]; exact Hrax
    · exact hv₃ v (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv; exact hv.2.2.2.2.2.2)
    · rw [hm₃, hM.mem]; exact frame_read _ F i (by omega)
    · intro y _ hy; rw [hm₃, hM.mem, frame_keep _ F y i (by omega) hy, Hmem]
    · rw [hg₃ .rsp (by simp), hM.gpr]; exact Hrsp
    · rw [hg₃ .r11 (by simp), hM.gpr]; exact Hr11
    · rw [hrd₃, hM.rd, Hrd]
    · rw [hwr₃, hM.wr, Hwr]
    · rw [hlo₃, hM.lo, Hlo]
  have hstep : ∀ r s', Inv s s' out tbl F i n rest r → r < 9 → ∃ s'', Exec I (.block Rind.X86_64.RsazGather5.body) s'
      (bodyTrace (tbl + BitVec.ofNat 64 (512 * r)) F (out + BitVec.ofNat 64 (32 * r))) s'' ∧
      I.eval (.vg .ne) s'' = some (!decide (r + 1 = 9)) ∧ Inv s s'' out tbl F i n rest (r + 1) := by
    intro r s' hI hr; rw [← hF] at hI ⊢; exact step_ok s s' out tbl i n rest r h hr hI
  obtain ⟨s₄, hx₄, hI₉⟩ := loop_ok (fun r s' => Inv s s' out tbl F i n rest r) (fun r => r < 9)
    (fun r => !decide (r + 1 = 9))
    (fun r => bodyTrace (tbl + BitVec.ofNat 64 (512 * r)) F (out + BitVec.ofNat 64 (32 * r))) 1
    hstep 8 0 s₃ hI₀ (fun j hj => by omega) (fun j hj => by simp; omega) (by simp)
  simp only [Nat.zero_add, Nat.one_mul, show 8 + 1 = 9 by rfl] at hI₉
  -- The tail.
  have hdi₄ : s₄.vg.gpr .rdi = out + 288#64 := by rw [hI₉.rdi]
  have hwr₄ : s₄.vg.wr = ⟨s₄.vg.gpr .rsp, n + ((s.vg.gpr .rsp).toNat - (s₄.vg.gpr .rsp).toNat)⟩ :: rest := by
    rw [hI₉.wr, hI₉.rsp]
  have rO : InRegions s₄.vg.wr (out + 288#64) 32 := by
    rw [hI₉.wr]; refine inR (List.mem_cons_of_mem _ h.rO) ?_
    dsimp only; rw [add_sub_left]; simp
  obtain ⟨s₅, hx₅, hm₅, hsp₅, hwr₅, hrd₅, hlo₅, hg₅⟩ :=
    tail_ok s₄ (out + 288#64) (s.vg.gpr .rsp) n rest hdi₄ hI₉.r11 hwr₄ (by rw [hI₉.rsp]; omega) rO
  rw [hI₉.rsp] at hm₅
  -- Bytes outside the 288 below `rsp` are kept through the frame's release.
  have hlose : ∀ y, y.toNat + 288 < (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
      s₅.vg.mem y = (s₄.vg.mem.writeW (out + 288#64) 0#256) y := by
    intro y hy; rw [hm₅, lose_other _ _ _ _ _ (by rw [BitVec.toNat_sub]; omega)]
  have hrow : ∀ c, c < 320 → (out + BitVec.ofNat 64 c).toNat + 288 < (s.vg.gpr .rsp).toNat ∨
      (s.vg.gpr .rsp).toNat ≤ (out + BitVec.ofNat 64 c).toNat := by
    intro c hc; rw [toNat_off _ _ (by omega)]; omega
  refine ⟨s₅, Exec.seq (Exec.block hsetup) (Exec.seq hx₄ (Exec.block hx₅)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    rw [readW_congr s₄.vg.mem _ _ _ fun k hk => ?_, hI₉.done r hr]
    rw [off_off, hlose _ (hrow _ (by omega)), writeW_other _ _ _ _ ?_]
    rw [BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]
    omega
  · rw [readW_congr (s₄.vg.mem.writeW (out + 288#64) 0#256) _ _ _ fun k hk => ?_, readW256_self]
    rw [show (288#64 : BitVec 64) = BitVec.ofNat 64 288 from rfl, off_off, hlose _ (hrow _ (by omega))]
  · intro y hy hy'
    have hyo : ∀ c, c + 32 ≤ 320 → 32 ≤ (y - (out + BitVec.ofNat 64 c)).toNat := by
      intro c hc; rw [BitVec.toNat_sub, toNat_off _ _ (by omega)]; rw [BitVec.toNat_sub] at hy; omega
    have hyF : 256 ≤ (y - F).toNat := by rw [BitVec.toNat_sub]; omega
    rw [hlose y hy', writeW_other _ _ _ _ (hyo 288 (by omega)),
      hI₉.keeps y (fun q hq => hyo (32 * q) (by omega)) hyF]
  · intro g hg
    by_cases e : g = .rsp
    · rw [e, hsp₅]
    · rw [hg₅ g e]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      exact hI₉.gpr g (by simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, e])
  · rw [hrd₅, hI₉.rd]
  · rw [hwr₅]
  · rw [hlo₅, hI₉.lo]

/-- Some value, table, entry, and stack the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ out tbl i n rest, Pre s out tbl i n rest

/-- The routine's public inputs: its pointers, the stack pointer, and the static's address. Not the entry's
index: the routine reads every entry, so its trace does not depend on it. -/
def Pub (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧ s₁.vg.gpr .rsp = s₂.vg.gpr .rsp ∧
    tblP s₁ = tblP s₂

/-- The routine's trace depends only on its public inputs, not on the secret entry's index. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.RsazGather5.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨o₁, b₁, i₁, n₁, r₁, h₁⟩ ⟨o₂, b₂, i₂, n₂, r₂, h₂⟩ ⟨edi, esi, esp, esy⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := rsaz_1024_gather5_avx2_correct s₁ o₁ b₁ i₁ n₁ r₁ h₁
  obtain ⟨_, y₂, -⟩ := rsaz_1024_gather5_avx2_correct s₂ o₂ b₂ i₂ n₂ r₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1, ← h₁.rdi, ← h₂.rdi, ← h₁.rsi, ← h₂.rsi, edi, esi, esp, esy]

end rind.x86_64.rsaz_gather5

/-- info: 'rind.x86_64.rsaz_gather5.rsaz_1024_gather5_avx2_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_gather5.rsaz_1024_gather5_avx2_correct

/-- info: 'rind.x86_64.rsaz_gather5.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_gather5.constant_time
