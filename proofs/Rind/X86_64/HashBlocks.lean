module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.HashBlocksLayout
public import RindIsa.X86_64.GhashClmul
public import Rind.X86_64.Asm
public import Rind.X86_64.Taint
public import Rind.X86_64.GcmInitAvx2
public import Rind.X86_64.VaesRound
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# `ghash::hash_blocks`, proven

`hash_blocks_correct`: the block continues GHASH from the state at RDI over the
`n` blocks at RDX, for any key whose powers up to H^min(8, n) are at RSI. It
writes only the state, and its time depends on its pointers and `n` alone.

A batch of `k` blocks sums the Karatsuba terms of each times H^(k-i)
(`Sums`), which `reduceAll` folds once. `batch_value` proves that is Horner's
rule on the batch, and `Inv` chains the batches.
-/

open VG VG.X86_64 Polynomial rind.vale rind.x86_64.asm
open rind.x86_64.taint hiding step
open Rind.X86_64.GhashClmul (enter group load step fold reduce batch leave prog)

namespace rind.x86_64.hashBlocks

local notation "P" => Polynomial (ZMod 2)

/-! ## A batch, on polynomials -/

/-- The powers `n` blocks take, H^n down to H. -/
def powers (row : Nat → BitVec 128) (n : Nat) : List (BitVec 128) :=
  (List.range n).map fun i => row (8 - n + i)

theorem powers_succ (row : Nat → BitVec 128) {n : Nat} (hn : n < 8) :
    powers row (n + 1) = row (7 - n) :: powers row n := by
  simp only [powers, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨congrArg row (by omega), List.map_congr_left fun i _ => ?_⟩
  simp only [Function.comp_apply]
  exact congrArg row (by omega)

theorem sum_powers {H : P} (hH : vale.Small H) {n : Nat} {row : Nat → BitVec 128} (ht : Powers H n row) :
    ∀ xs : List (BitVec 128), xs.length ≤ min 8 n →
      ((xs.zip (powers row xs.length)).map fun p => toPoly (mulModel p.1 p.2)).sum = sumPow H (xs.map toPoly)
  | [], _ => by simp [sumPow_nil]
  | x :: xs, hl => by
    have hl : xs.length < min 8 n := hl
    rw [List.length_cons, powers_succ row (by omega), List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_powers hH ht xs (by omega), List.map_cons, sumPow_cons, List.length_map,
      mul_data _ _ _ (small_gPower H hH _) (ht xs.length hl)]

/-- One reduction of the products' sum continues the hash over all of the batch. -/
theorem batch_value {H : P} (hH : vale.Small H) {n : Nat} {row : Nat → BitVec 128} (ht : Powers H n row)
    {y : BitVec 128} {bs : List (BitVec 128)} (h0 : bs ≠ []) (h8 : bs.length ≤ min 8 n) :
    toPoly (reduceAll ((tailInputs y bs).zip (powers row bs.length))) = ghashPoly H (toPoly y) (bs.map toPoly) := by
  have h := sum_powers hH ht (tailInputs y bs) (by rwa [length_tailInputs])
  rw [length_tailInputs] at h
  rw [toPoly_reduceAll, h, sumPow_tailInputs H y bs h0]

theorem clmul_comm (a b : BitVec 64) : rind.simd.clmul a b = rind.simd.clmul b a := by
  apply toPoly_inj
  rw [toPoly_clmul, toPoly_clmul, mul_comm]

/-! ## Single instructions -/

/-- What no instruction here but the last store writes. -/
def fixed (s : S) := (s.vg.mem, s.vg.rd, s.vg.wr, rest s)

/-- `u` differs from `s` at most in the general registers `gs`, the vector registers `xs`, and flags. -/
structure Only (gs : List Reg) (xs : List XReg) (s u : S) : Prop where
  gpr : ∀ r, r ∉ gs → u.vg.gpr r = s.vg.gpr r
  xmm : ∀ r, r ∉ xs → u.vg.xmm r = s.vg.xmm r
  fixed : fixed u = fixed s

theorem Only.trans {gs gs' xs xs'} {s t u : S} (h : Only gs xs s t) (h' : Only gs' xs' t u) :
    Only (gs ++ gs') (xs ++ xs') s u where
  gpr r hr := (h'.gpr r fun m => hr (List.mem_append_right _ m)).trans (h.gpr r fun m => hr (List.mem_append_left _ m))
  xmm r hr := (h'.xmm r fun m => hr (List.mem_append_right _ m)).trans (h.xmm r fun m => hr (List.mem_append_left _ m))
  fixed := h'.fixed.trans h.fixed

/-- `s` with the general, vector and flag registers and the memory of `g`. The
instructions below keep a run's state in this form, so its terms stay small. -/
def on (s : S) (g : VG.X86_64.State) : S := { s with vg := g }

@[simp] theorem vg_on (s : S) (g : VG.X86_64.State) : (on s g).vg = g := rfl

theorem start {is : List Ins} {s : S} {p : S → Prop} (h : ∃ t, runBlock I is (on s s.vg) = some t ∧ p t) :
    WP I (.block is) s p := WP.of_runBlock h

theorem run_x (op : XOp) (is : List Ins) (s : S) (g : VG.X86_64.State) :
    runBlock I (.vg (.xop op) :: is) (on s g) = runBlock I is (on s (op.exec g)) := by rw [runBlock]; rfl

theorem run_nil (s : S) : runBlock I [] s = some s := by rw [runBlock]

theorem run_load {g : VG.X86_64.State} {r : Reg} {d : XReg} {v : BitVec 128} (h : g.load128 (g.gpr r) = some v)
    (is : List Ins) (s : S) : runBlock I (.vg (.movdquLoad d (Rind.X86_64.GhashClmul.m r 0)) :: is) (on s g) =
      runBlock I is (on s (g.setXmm d v)) := by
  have : I.exec (.vg (.movdquLoad d (Rind.X86_64.GhashClmul.m r 0))) (on s g) = some (on s (g.setXmm d v)) := by
    change ((g.load128 (g.gpr r + BitVec.ofInt 64 0)).map _).map _ = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, h]
    rfl
  rw [runBlock, this]
  rfl

theorem run_imm (r : Reg) (v : BitVec 64) (is : List Ins) (s : S) (g : VG.X86_64.State) :
    runBlock I (.vg (.movImm64 r v) :: is) (on s g) = runBlock I is (on s (g.setReg r v)) := by rw [runBlock]; rfl

/-- `add r, n` and `sub r, n`. -/
def added (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) : VG.X86_64.State :=
  (arithFlags g (g.gpr r + b) (2 ^ 64 ≤ (g.gpr r).toNat + b.toNat) (addOverflow (g.gpr r) b (g.gpr r + b))).setReg r
    (g.gpr r + b)
def subbed (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) : VG.X86_64.State :=
  (arithFlags g (g.gpr r - b) ((g.gpr r).toNat < b.toNat) (subOverflow (g.gpr r) b (g.gpr r - b))).setReg r
    (g.gpr r - b)

/-- `cmp r, b`. -/
def compared (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) : VG.X86_64.State :=
  arithFlags g (g.gpr r - b) ((g.gpr r).toNat < b.toNat) (subOverflow (g.gpr r) b (g.gpr r - b))

/-- `test r, r`. -/
def tested (g : VG.X86_64.State) (r : Reg) : VG.X86_64.State := arithFlags g (g.gpr r &&& g.gpr r) false false

/-- `shl r, n`, for an `n` from 2 to 63. -/
def shifted (g : VG.X86_64.State) (r : Reg) (n : Nat) : VG.X86_64.State :=
  let v := g.gpr r <<< n
  (g.setFlags (some ((g.gpr r).getLsbD (64 - n))) none (some (v == 0)) (some v.msb)).setReg r v

theorem run_add (r : Reg) (n : BitVec 32) (is : List Ins) (s : S) (g : VG.X86_64.State) :
    runBlock I (Rind.X86_64.GhashClmul.alu .add r (.imm n) :: is) (on s g) =
      runBlock I is (on s (added g r (n.signExtend 64))) := by rw [runBlock]; rfl
theorem run_sub (r : Reg) (n : BitVec 32) (is : List Ins) (s : S) (g : VG.X86_64.State) :
    runBlock I (Rind.X86_64.GhashClmul.alu .sub r (.imm n) :: is) (on s g) =
      runBlock I is (on s (subbed g r (n.signExtend 64))) := by rw [runBlock]; rfl
theorem run_subr (r r' : Reg) (is : List Ins) (s : S) (g : VG.X86_64.State) :
    runBlock I (Rind.X86_64.GhashClmul.alu .sub r (.reg r') :: is) (on s g) =
      runBlock I is (on s (subbed g r (g.gpr r'))) := by rw [runBlock]; rfl

@[simp] theorem gpr_bin (op : XBinOp) (d r : XReg) (g : VG.X86_64.State) : ((XOp.bin op d r).exec g).gpr = g.gpr := rfl
@[simp] theorem gpr_clmul (d r : XReg) (n : BitVec 8) (g : VG.X86_64.State) :
    ((XOp.pclmulqdq d r n).exec g).gpr = g.gpr := rfl
@[simp] theorem gpr_shuf (d r : XReg) (n : BitVec 8) (g : VG.X86_64.State) :
    ((XOp.pshufd d r n).exec g).gpr = g.gpr := rfl
@[simp] theorem gpr_movq (d : XReg) (r : Reg) (g : VG.X86_64.State) : ((XOp.movq d r).exec g).gpr = g.gpr := rfl
@[simp] theorem xmm_bin (op : XBinOp) (d r q : XReg) (g : VG.X86_64.State) :
    ((XOp.bin op d r).exec g).xmm q = if q = d then op.eval (g.xmm d) (g.xmm r) else g.xmm q := rfl
@[simp] theorem xmm_clmul (d r q : XReg) (n : BitVec 8) (g : VG.X86_64.State) :
    ((XOp.pclmulqdq d r n).exec g).xmm q = if q = d then pclmul (g.xmm d) (g.xmm r) n else g.xmm q := rfl
@[simp] theorem xmm_shuf (d r q : XReg) (n : BitVec 8) (g : VG.X86_64.State) :
    ((XOp.pshufd d r n).exec g).xmm q = if q = d then shufDwords (g.xmm r) n else g.xmm q := rfl
@[simp] theorem xmm_movq (d q : XReg) (r : Reg) (g : VG.X86_64.State) :
    ((XOp.movq d r).exec g).xmm q = if q = d then (0 : BitVec 64) ++ g.gpr r else g.xmm q := rfl
@[simp] theorem zf_bin (op : XBinOp) (d r : XReg) (g : VG.X86_64.State) : ((XOp.bin op d r).exec g).zf = g.zf := rfl
@[simp] theorem gpr_added (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) (r' : Reg) :
    (added g r b).gpr r' = if r' = r then g.gpr r + b else g.gpr r' := rfl
@[simp] theorem gpr_subbed (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) (r' : Reg) :
    (subbed g r b).gpr r' = if r' = r then g.gpr r - b else g.gpr r' := rfl
@[simp] theorem gpr_compared (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) : (compared g r b).gpr = g.gpr := rfl
@[simp] theorem xmm_compared (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) : (compared g r b).xmm = g.xmm := rfl
@[simp] theorem gpr_tested (g : VG.X86_64.State) (r : Reg) : (tested g r).gpr = g.gpr := rfl
@[simp] theorem xmm_tested (g : VG.X86_64.State) (r : Reg) : (tested g r).xmm = g.xmm := rfl
@[simp] theorem zf_tested (g : VG.X86_64.State) (r : Reg) : (tested g r).zf = some (g.gpr r == 0) := by
  simp [tested, arithFlags, VG.X86_64.State.setFlags]
@[simp] theorem gpr_shifted (g : VG.X86_64.State) (r : Reg) (n : Nat) (r' : Reg) :
    (shifted g r n).gpr r' = if r' = r then g.gpr r <<< n else g.gpr r' := rfl
@[simp] theorem xmm_shifted (g : VG.X86_64.State) (r : Reg) (n : Nat) : (shifted g r n).xmm = g.xmm := rfl
@[simp] theorem xmm_added (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) : (added g r b).xmm = g.xmm := rfl
@[simp] theorem xmm_subbed (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) : (subbed g r b).xmm = g.xmm := rfl
@[simp] theorem zf_subbed (g : VG.X86_64.State) (r : Reg) (b : BitVec 64) :
    (subbed g r b).zf = some (g.gpr r - b == 0) := rfl
@[simp] theorem xmm_setXmm (g : VG.X86_64.State) (d r : XReg) (v : BitVec 128) :
    (g.setXmm d v).xmm r = if r = d then v else g.xmm r := rfl
@[simp] theorem gpr_setXmm (g : VG.X86_64.State) (d : XReg) (v : BitVec 128) : (g.setXmm d v).gpr = g.gpr := rfl

section
variable (s : S) (g : VG.X86_64.State)
@[simp] theorem fixed_start : fixed (on s s.vg) = fixed s := rfl
@[simp] theorem fixed_bin (op : XBinOp) (d r : XReg) : fixed (on s ((XOp.bin op d r).exec g)) = fixed (on s g) := rfl
@[simp] theorem fixed_clmul (d r : XReg) (n : BitVec 8) :
    fixed (on s ((XOp.pclmulqdq d r n).exec g)) = fixed (on s g) := rfl
@[simp] theorem fixed_shuf (d r : XReg) (n : BitVec 8) : fixed (on s ((XOp.pshufd d r n).exec g)) = fixed (on s g) := rfl
@[simp] theorem fixed_movq (d : XReg) (r : Reg) : fixed (on s ((XOp.movq d r).exec g)) = fixed (on s g) := rfl
@[simp] theorem fixed_setXmm (d : XReg) (v : BitVec 128) : fixed (on s (g.setXmm d v)) = fixed (on s g) := rfl
@[simp] theorem fixed_setReg (d : Reg) (v : BitVec 64) : fixed (on s (g.setReg d v)) = fixed (on s g) := rfl
@[simp] theorem fixed_added (r : Reg) (b : BitVec 64) : fixed (on s (added g r b)) = fixed (on s g) := rfl
@[simp] theorem fixed_subbed (r : Reg) (b : BitVec 64) : fixed (on s (subbed g r b)) = fixed (on s g) := rfl
@[simp] theorem fixed_compared (r : Reg) (b : BitVec 64) : fixed (on s (compared g r b)) = fixed (on s g) := rfl
@[simp] theorem fixed_tested (r : Reg) : fixed (on s (tested g r)) = fixed (on s g) := rfl
@[simp] theorem fixed_shifted (r : Reg) (n : Nat) : fixed (on s (shifted g r n)) = fixed (on s g) := rfl
end

/-- The immediates' 64-bit values. -/
theorem imm_1 : (1 : BitVec 32).signExtend 64 = 1#64 := by decide
theorem imm_8 : (8 : BitVec 32).signExtend 64 = 8#64 := by decide
theorem imm_16 : (16 : BitVec 32).signExtend 64 = 16#64 := by decide

theorem eval_ne (s : S) : I.eval (.vg .ne) s = s.vg.zf.map (!·) := rfl
theorem eval_e (s : S) : I.eval (.vg .e) s = s.vg.zf := rfl

theorem pxor_eq (a b : BitVec 128) : XBinOp.eval .pxor a b = a ^^^ b := rfl
theorem movdqa_eq (a b : BitVec 128) : XBinOp.eval .movdqa a b = b := rfl

/-- The `pshufb` mask that reverses a register's bytes. -/
def mask : BitVec 128 := 0x000102030405060708090a0b0c0d0e0f#128

theorem pshufb_mask (v : BitVec 128) : XBinOp.eval .pshufb v mask = reverseBytesQuad32 v := vaes.pshufb_bswap v

/-! ## Groups of instructions -/

/-- The sums of the products' low, middle and high thirds. -/
def sums (s : S) : BitVec 128 × BitVec 128 × BitVec 128 := (s.vg.xmm .xmm3, s.vg.xmm .xmm4, s.vg.xmm .xmm5)

theorem load_spec {s : S} {v : BitVec 128} (h : s.vg.load128 (s.vg.gpr .rdx) = some v)
    (hm : s.vg.xmm .xmm0 = mask) : WP I (.block load) s fun t =>
      Only [] [.xmm6] s t ∧ t.vg.xmm .xmm6 = reverseBytesQuad32 v := by
  apply start
  simp only [load, Rind.X86_64.GhashClmul.x]
  rw [run_load h, run_x, run_nil]
  refine ⟨_, rfl, ⟨fun _ _ => rfl, fun r hr => ?_, by simp⟩, ?_⟩
  · simp only [List.mem_singleton] at hr
    simp [hr]
  · simp [hm, pshufb_mask]

theorem step_spec {s : S} {v : BitVec 128} (h : s.vg.load128 (s.vg.gpr .r8) = some v) :
    WP I (.block step) s fun t =>
      Only [.rax, .rdx, .r8] [.xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8] s t ∧
      sums t = accum (sums s) [(s.vg.xmm .xmm6, v)] ∧
      t.vg.gpr .rdx = s.vg.gpr .rdx + 16#64 ∧ t.vg.gpr .r8 = s.vg.gpr .r8 + 16#64 ∧
      t.vg.gpr .rax = s.vg.gpr .rax - 1#64 ∧ t.vg.zf = some (s.vg.gpr .rax - 1#64 == 0) := by
  apply start
  simp only [step, Rind.X86_64.GhashClmul.x, Rind.X86_64.GhashClmul.clmul, Rind.X86_64.GhashClmul.swap]
  rw [run_load h]
  repeat first | rw [run_x] | rw [run_add] | rw [run_sub] | rw [run_nil]
  rw [imm_1, imm_16]
  refine ⟨_, rfl, ⟨fun r hr => ?_, fun r hr => ?_, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · simp only [sums, accum, karaTerms, vg_on, xmm_subbed, xmm_added, xmm_bin, xmm_clmul,
      xmm_shuf, xmm_setXmm, ite_true, reduceCtorEq, ite_false, pxor_eq, movdqa_eq, gcm_init_avx2.pclmul_00,
      gcm_init_avx2.pclmul_11, gcm_init_avx2.shuf_4e, BitVec.xor_comm]
  all_goals simp

theorem fold_run {s : S} (hc : lo (s.vg.xmm .xmm1) = c64) :
    WP I (.block fold) s fun t =>
      Only [] [.xmm2, .xmm3, .xmm4] s t ∧ t.vg.xmm .xmm2 = reduceModel (sums s).1 (sums s).2.1 (sums s).2.2 := by
  apply start
  simp only [fold, Rind.X86_64.GhashClmul.x, Rind.X86_64.GhashClmul.clmul, Rind.X86_64.GhashClmul.swap]
  repeat first | rw [run_x] | rw [run_nil]
  refine ⟨_, rfl, ⟨fun r hr => ?_, fun r hr => ?_, by simp⟩, ?_⟩
  · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · simp only [sums, reduceModel, vg_on, xmm_bin, xmm_clmul, xmm_shuf, ite_true, reduceCtorEq, ite_false, pxor_eq,
      gcm_init_avx2.pclmul_00, gcm_init_avx2.shuf_4e, hc, clmul_comm _ c64]
    ac_rfl

theorem reduce_run {s : S} (hc : lo (s.vg.xmm .xmm1) = c64) :
    WP I (.block reduce) s fun t =>
      Only [] [.xmm2, .xmm3, .xmm4] s t ∧
      t.vg.xmm .xmm2 = reduceModel (sums s).1 (sums s).2.1 (sums s).2.2 ∧
      t.vg.zf = some (s.vg.gpr .rcx == 0) := by
  have test (t : S) : runBlock I [Rind.X86_64.GhashClmul.alu .test .rcx (.reg .rcx)] (on t t.vg) =
      some (on t (tested t.vg .rcx)) := by rw [runBlock]; rfl
  apply WP.block_append
  refine WP.mono (fold_run hc) fun t ⟨o, value⟩ => start ⟨_, test t, ⟨o.gpr, o.xmm, o.fixed⟩, value, ?_⟩
  rw [vg_on, zf_tested, o.gpr _ (by simp)]

theorem cmov_eq {g : VG.X86_64.State} {c : Bool} (h : g.cf = some c) (d r : Reg) :
    execCmov .b d (.reg r) g = some (g.setReg d (if c then g.gpr r else g.gpr d)) := by
  simp only [execCmov, readSrc, VG.X86_64.eval, h, Option.bind_some, Option.map_some, Option.some.injEq]
  cases c
  · simp only [Bool.false_eq_true, ite_false, VG.X86_64.State.setReg]
    rw [show (fun r' => if r' = d then g.gpr d else g.gpr r') = g.gpr by funext r'; split <;> simp_all]
  · rfl

theorem group_spec {s : S} {r : Nat} (hr : r < 2 ^ 64) (hc : s.vg.gpr .rcx = BitVec.ofNat 64 r) :
    WP I (.block group) s fun t =>
      Only [.rax, .rcx, .r8, .r9] [.xmm3, .xmm4, .xmm5] s t ∧ sums t = (0, 0, 0) ∧
      t.vg.gpr .rax = BitVec.ofNat 64 (min 8 r) ∧ t.vg.gpr .rcx = BitVec.ofNat 64 (r - min 8 r) ∧
      t.vg.gpr .r8 = s.vg.gpr .rsi + BitVec.ofNat 64 (16 * (8 - min 8 r)) := by
  have mov32 (is : List Ins) (g : VG.X86_64.State) : runBlock I (.vg (.mov32 .rax (.imm 8)) :: is) (on s g) =
      runBlock I is (on s (g.setReg .rax 8#64)) := by rw [runBlock]; rfl
  have cmp (is : List Ins) (g : VG.X86_64.State) :
      runBlock I (Rind.X86_64.GhashClmul.alu .cmp .rcx (.imm 8) :: is) (on s g) =
        runBlock I is (on s (compared g .rcx 8#64)) := by rw [runBlock]; rfl
  have cmov (is : List Ins) (g : VG.X86_64.State) (c : Bool) (h : g.cf = some c) :
      runBlock I (.vg (.cmov .b .rax (.reg .rcx)) :: is) (on s g) =
        runBlock I is (on s (g.setReg .rax (if c then g.gpr .rcx else g.gpr .rax))) := by
    have : I.exec (.vg (.cmov .b .rax (.reg .rcx))) (on s g) =
        some (on s (g.setReg .rax (if c then g.gpr .rcx else g.gpr .rax))) := by
      change (execCmov .b .rax (.reg .rcx) g).map _ = _
      rw [cmov_eq h]; rfl
    rw [runBlock, this]; rfl
  have mov (is : List Ins) (g : VG.X86_64.State) : runBlock I (.vg (.mov .r9 (.reg .rax)) :: is) (on s g) =
      runBlock I is (on s (g.setReg .r9 (g.gpr .rax))) := by rw [runBlock]; rfl
  have shl (is : List Ins) (g : VG.X86_64.State) : runBlock I (.vg (.shift .shl .r9 4) :: is) (on s g) =
      runBlock I is (on s (shifted g .r9 4)) := by rw [runBlock]; rfl
  have lea (is : List Ins) (g : VG.X86_64.State) :
      runBlock I (.lea .r8 (Rind.X86_64.GhashClmul.m .rsi 128) :: is) (on s g) =
        runBlock I is (on s (g.setReg .r8 (g.gpr .rsi + 128#64))) := by rw [runBlock]; rfl
  have k : (if decide ((s.vg.gpr .rcx).toNat < 8) = true then s.vg.gpr .rcx else 8#64) = BitVec.ofNat 64 (min 8 r) := by
    rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
    simp only [decide_eq_true_eq]
    split
    · rw [Nat.min_eq_right (by omega)]
    · rw [Nat.min_eq_left (by omega)]
  apply start
  simp only [group, Rind.X86_64.GhashClmul.x]
  rw [mov32, cmp, cmov _ _ _ rfl, run_subr, mov]
  rw [shl, lea, run_subr]
  repeat first | rw [run_x] | rw [run_nil]
  refine ⟨_, rfl, ⟨fun r hr => ?_, fun r hr => ?_, by simp⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · simp [sums, pxor_eq]
  · simpa using k
  · have : s.vg.gpr .rcx - BitVec.ofNat 64 (min 8 r) = BitVec.ofNat 64 (r - min 8 r) := by
      rw [hc]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [← this, ← k]
    simp
  · have : s.vg.gpr .rsi + 128#64 - BitVec.ofNat 64 (min 8 r) <<< 4 =
        s.vg.gpr .rsi + BitVec.ofNat 64 (16 * (8 - min 8 r)) := by
      have : BitVec.ofNat 64 (min 8 r) <<< 4 = BitVec.ofNat 64 (16 * min 8 r) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      rw [this]
      have h8 : min 8 r ≤ 8 := Nat.min_le_left ..
      generalize min 8 r = k at h8
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [← this, ← k]
    simp

/-! ## The loops -/

/-- A loop whose pass `t` runs again while `t < N`. -/
theorem loop_wp {body : Prog I} {c : Rind.X86_64.Cond} (Inv : Nat → S → Prop) (N : Nat)
    (hstep : ∀ t s, t ≤ N → Inv t s → WP I body s fun u => I.eval c u = some (decide (t < N)) ∧ Inv (t + 1) u)
    {s : S} (h : Inv 0 s) : WP I (.loop body c) s (Inv (N + 1)) := by
  obtain ⟨u, tr, run, hu⟩ := loop_run Inv (· ≤ N) (fun t => decide (t < N))
    (fun t s hi ht => let ⟨tr, u, run, e, i⟩ := hstep t s ht hi; ⟨u, tr, run, e, i⟩) N 0 s h
    (fun i hi => by simpa using hi) (fun i hi => by simpa using hi) (by simp)
  exact ⟨tr, u, run, by simpa using hu⟩

/-- What every state inside the block keeps of its entry `e`. -/
structure Keep (e s : S) : Prop where
  gpr : ∀ r, r ∉ [Reg.rax, .r8, .r9, .rcx, .rdx] → s.vg.gpr r = e.vg.gpr r
  fixed : fixed s = fixed e
  rev : s.vg.xmm .xmm0 = mask
  poly : lo (s.vg.xmm .xmm1) = c64

theorem Keep.mem {e s : S} (h : Keep e s) : s.vg.mem = e.vg.mem := congrArg (·.1) h.fixed
theorem Keep.rd {e s : S} (h : Keep e s) : s.vg.rd = e.vg.rd := congrArg (·.2.1) h.fixed
theorem Keep.wr {e s : S} (h : Keep e s) : s.vg.wr = e.vg.wr := congrArg (·.2.2.1) h.fixed
theorem Keep.rest {e s : S} (h : Keep e s) : rest s = rest e := congrArg (·.2.2.2) h.fixed

theorem Keep.only {e s u : S} (h : Keep e s) {gs xs} (o : Only gs xs s u)
    (hg : ∀ r ∈ gs, r ∈ [Reg.rax, .r8, .r9, .rcx, .rdx]) (h0 : XReg.xmm0 ∉ xs) (h1 : XReg.xmm1 ∉ xs) : Keep e u where
  gpr r hr := (o.gpr r fun m => hr (hg r m)).trans (h.gpr r hr)
  fixed := o.fixed.trans h.fixed
  rev := (o.xmm _ h0).trans h.rev
  poly := by rw [o.xmm _ h1]; exact h.poly

/-- A 16-byte row of the memory Rust shares. -/
theorem Keep.load {e s : S} (h : Keep e s) {a : Addr} {len i : Nat} (hr : ⟨a, len⟩ ∈ e.vg.rd) (hi : 16 * i + 16 ≤ len) :
    s.vg.load128 (a + BitVec.ofNat 64 (16 * i)) = some (row e.vg.mem a i) := by
  have : InRegions (s.vg.rd ++ s.vg.wr) (a + BitVec.ofNat 64 (16 * i)) 16 := by
    rw [h.rd]
    exact inRegions_sub (len := len) ⟨_, List.mem_append_left _ hr, by simp [Region.Contains]⟩ hi
  simp only [State.load128, this, ↓reduceIte, h.mem, row]

/-- Before a batch, `j` of the entry `e`'s blocks are in the hash. -/
structure Inv (n : Nat) (e : S) (j : Nat) (s : S) : Prop extends Keep e s where
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (n - j)
  rdx : s.vg.gpr .rdx = e.vg.gpr .rdx + BitVec.ofNat 64 (16 * j)
  hash : ∀ H, vale.Small H → Powers H n (row e.vg.mem (e.vg.gpr .rsi)) →
    toPoly (s.vg.xmm .xmm2) = ghashPoly H (toPoly (reverseBytesQuad32 (e.vg.mem.readW (e.vg.gpr .rdi) 128)))
      ((blocks e.vg.mem (e.vg.gpr .rdx) j).map toPoly)

/-- A batch's `k` blocks, after the first `j`. -/
def nextBlocks (e : S) (j k : Nat) : List (BitVec 128) :=
  (List.range k).map fun i => reverseBytesQuad32 (row e.vg.mem (e.vg.gpr .rdx) (j + i))

/-- Each of them, the first with the hash `y` added, beside its power. -/
def pairs (e : S) (j k : Nat) (y : BitVec 128) : List (BitVec 128 × BitVec 128) :=
  (tailInputs y (nextBlocks e j k)).zip (powers (row e.vg.mem (e.vg.gpr .rsi)) k)

theorem blocks_add (e : S) (j k : Nat) :
    blocks e.vg.mem (e.vg.gpr .rdx) (j + k) = blocks e.vg.mem (e.vg.gpr .rdx) j ++ nextBlocks e j k := by
  simp only [blocks, nextBlocks, List.range_add, List.map_append, List.map_map]
  rfl

theorem pairs_get (e : S) (j k : Nat) (y : BitVec 128) {i : Nat} (hi : i < k) :
    (pairs e j k y)[i]? = some
      ((if i = 0 then y else 0) ^^^ reverseBytesQuad32 (row e.vg.mem (e.vg.gpr .rdx) (j + i)),
        row e.vg.mem (e.vg.gpr .rsi) (8 - k + i)) := by
  have hp : (powers (row e.vg.mem (e.vg.gpr .rsi)) k)[i]? = some (row e.vg.mem (e.vg.gpr .rsi) (8 - k + i)) := by
    simp [powers, hi]
  have ht : (tailInputs y (nextBlocks e j k))[i]? =
      some ((if i = 0 then y else 0) ^^^ reverseBytesQuad32 (row e.vg.mem (e.vg.gpr .rdx) (j + i))) := by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases i with
    | zero => simp [nextBlocks, List.range_succ_eq_map, tailInputs]
    | succ i => simp [nextBlocks, List.range_succ_eq_map, tailInputs, show i < k by omega]
  exact List.getElem?_zip_eq_some.mpr ⟨ht, hp⟩

/-- After `i` of a batch's `k` blocks, with `r` left for later batches. -/
structure Sums (e : S) (j k r : Nat) (y : BitVec 128) (i : Nat) (s : S) : Prop extends Keep e s where
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 r
  rdx : s.vg.gpr .rdx = e.vg.gpr .rdx + BitVec.ofNat 64 (16 * (j + i))
  r8 : s.vg.gpr .r8 = e.vg.gpr .rsi + BitVec.ofNat 64 (16 * (8 - k + i))
  rax : s.vg.gpr .rax = BitVec.ofNat 64 (k - i)
  acc : sums s = accum (0, 0, 0) ((pairs e j k y).take i)

theorem next_row (a : Addr) (i : Nat) :
    a + BitVec.ofNat 64 (16 * i) + 16#64 = a + BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; rfl

theorem count_down {k i : Nat} (hi : i < k) (hk : k ≤ 8) :
    BitVec.ofNat 64 (k - i) - 1#64 = BitVec.ofNat 64 (k - (i + 1)) ∧
      (BitVec.ofNat 64 (k - i) - 1#64 == 0) = decide (k = i + 1) := by
  have e : BitVec.ofNat 64 (k - i) - 1#64 = BitVec.ofNat 64 (k - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨e, ?_⟩
  rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
  omega

section
variable {n : Nat} {e : S} (he : Pre n e) {j k r : Nat} {y : BitVec 128}

include he in
/-- One block's products, once its value `x` is in XMM6. -/
theorem sum_step (h8 : k ≤ 8) {i : Nat} (hi : i < k) {s : S} (h : Sums e j k r y i s)
    {t : S} (o : Only [] [.xmm6] s t)
    (hx : t.vg.xmm .xmm6 = (if i = 0 then y else 0) ^^^ reverseBytesQuad32 (row e.vg.mem (e.vg.gpr .rdx) (j + i))) :
    WP I (.block step) t fun u => Sums e j k r y (i + 1) u ∧ u.vg.zf = some (decide (k = i + 1)) ∧
      u.vg.xmm .xmm2 = t.vg.xmm .xmm2 := by
  have ht : Keep e t := h.toKeep.only o (by simp) (by simp) (by simp)
  have hg : t.vg.gpr = s.vg.gpr := funext fun r => o.gpr r (by simp)
  have hl : t.vg.load128 (t.vg.gpr .r8) = some (row e.vg.mem (e.vg.gpr .rsi) (8 - k + i)) := by
    rw [hg, h.r8]
    exact ht.load (len := 128) (by rw [he.rd]; simp) (by omega)
  refine WP.mono (step_spec hl) ?_
  rintro u ⟨o', acc, rdx, r8, rax, zf⟩
  obtain ⟨down, last⟩ := count_down hi h8
  refine ⟨⟨ht.only o' (by simp) (by simp) (by simp), ?_, ?_, ?_, ?_, ?_⟩, ?_, o'.xmm _ (by simp)⟩
  · rw [o'.gpr _ (by simp), hg, h.rcx]
  · rw [rdx, hg, h.rdx, next_row]; rfl
  · rw [r8, hg, h.r8, next_row]; rfl
  · rw [rax, hg, h.rax, down]
  · rw [acc, hx, List.take_add_one, pairs_get e j k y hi, Option.toList_some, accum_append, ← h.acc]
    congr 1
    simp only [sums, o.xmm _ (show XReg.xmm3 ∉ [XReg.xmm6] by simp), o.xmm _ (show XReg.xmm4 ∉ [XReg.xmm6] by simp),
      o.xmm _ (show XReg.xmm5 ∉ [XReg.xmm6] by simp)]
  · rw [zf, hg, h.rax, last]

include he in
theorem batch_spec {s : S} (h : Inv n e j s) (hj : j < n) :
    WP I batch s fun t => I.eval (.vg .ne) t = some (decide (j + min 8 (n - j) < n)) ∧
      Inv n e (j + min 8 (n - j)) t := by
  have small := he.small
  have h8 : min 8 (n - j) ≤ 8 := Nat.min_le_left ..
  have hk : 0 < min 8 (n - j) := by omega
  have hn : j + min 8 (n - j) ≤ n := by omega
  have hr : n - j - min 8 (n - j) = n - (j + min 8 (n - j)) := by omega
  have groupOk := group_spec (r := n - j) (by omega) h.rcx
  rw [hr] at groupOk
  generalize min 8 (n - j) = k at *
  let y := s.vg.xmm .xmm2
  -- What the inner loop keeps, and the hash waiting in XMM2.
  let Mid (i : Nat) (t : S) := Sums e j k (n - (j + k)) y i t ∧ t.vg.xmm .xmm2 = y
  have hin : ⟨e.vg.gpr .rdx, 16 * n⟩ ∈ e.vg.rd := by rw [he.rd]; simp
  have first : WP I (.block (group ++ load ++ [Rind.X86_64.GhashClmul.x .pxor .xmm6 .xmm2] ++ step)) s fun t =>
      Mid 1 t ∧ t.vg.zf = some (decide (k = 1)) := by
    apply WP.block_append
    apply WP.block_append
    apply WP.block_append
    refine WP.mono groupOk ?_
    rintro a ⟨oa, zero, rax, rcx, r8⟩
    have ka : Keep e a := h.toKeep.only oa (by simp) (by simp) (by simp)
    have sa : Sums e j k (n - (j + k)) y 0 a :=
      ⟨ka, rcx, by rw [oa.gpr _ (by simp), h.rdx]; rfl, by rw [r8, h.gpr _ (by simp)]; rfl, rax, by
        rw [zero, List.take_zero]; rfl⟩
    refine WP.mono (load_spec (by rw [sa.rdx]; exact ka.load hin (by omega)) ka.rev) ?_
    rintro b ⟨ob, hb⟩
    apply start
    rw [Rind.X86_64.GhashClmul.x, run_x, run_nil]
    refine ⟨_, rfl, ?_⟩
    have y2 : b.vg.xmm .xmm2 = y := by rw [ob.xmm _ (by simp), oa.xmm _ (by simp)]
    refine WP.mono (sum_step he h8 hk sa (t := on b ((XOp.bin .pxor .xmm6 .xmm2).exec b.vg))
      ⟨fun r hr => ob.gpr r hr, fun r hr => ?_, ob.fixed⟩ ?_) ?_
    · rw [vg_on, xmm_bin, ite_eq_right (by simpa using hr)]
      exact ob.xmm r hr
    · rw [vg_on, xmm_bin, ite_eq_left rfl, pxor_eq, hb, y2, BitVec.xor_comm]
      rfl
    · rintro u ⟨su, zf, x2⟩
      refine ⟨⟨su, ?_⟩, zf⟩
      rw [x2]
      simpa using y2
  have others {t : S} (ht : Mid 1 t) (zf : t.vg.zf = some (decide (k = 1))) :
      WP I (.ite (.vg .e) (.block []) (.loop (.block (load ++ step)) (.vg .ne))) t (Mid k) := by
    refine WP.ite (decide (k = 1)) (by rw [eval_e, zf]) (fun one => WP.block_nil ?_) (fun more => ?_)
    · rw [of_decide_eq_true one]; exact ht
    · have more : k ≠ 1 := of_decide_eq_false more
      have := loop_wp (body := .block (load ++ step)) (c := .vg .ne) (fun i => Mid (i + 1)) (k - 2) (s := t) ?_ ht
      · rwa [show k - 2 + 1 + 1 = k by omega] at this
      · rintro i a hi ⟨sa, x2⟩
        apply WP.block_append
        refine WP.mono (load_spec (by rw [sa.rdx]; exact sa.load hin (by omega)) sa.rev) ?_
        rintro b ⟨ob, hb⟩
        refine WP.mono (sum_step he h8 (i := i + 1) (by omega) sa ob (by rw [hb]; simp)) ?_
        rintro u ⟨su, zf, x2'⟩
        refine ⟨?_, su, by rw [x2', ob.xmm _ (by simp), x2]⟩
        rw [eval_ne, zf, Option.map_some, ← decide_not]
        exact congrArg some (decide_eq_decide.mpr (by omega))
  apply WP.seq
  refine WP.mono first fun t ⟨ht, zf⟩ => WP.seq (WP.mono (others ht zf) ?_)
  rintro u ⟨su, -⟩
  refine WP.mono (reduce_run su.poly) ?_
  rintro v ⟨ov, value, zf⟩
  refine ⟨?_, su.toKeep.only ov (by simp) (by simp) (by simp), ?_, ?_, fun H hH ht => ?_⟩
  · rw [eval_ne, zf, su.rcx, Option.map_some, Option.some.injEq, Bool.eq_iff_iff, Bool.not_eq_true',
      beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  · rw [ov.gpr _ (by simp), su.rcx]
  · rw [ov.gpr _ (by simp), su.rdx]
  · have len : (pairs e j k y).length ≤ k := by simp [pairs, powers, length_tailInputs, nextBlocks]
    have lk : (nextBlocks e j k).length = k := by simp [nextBlocks]
    have hv := batch_value hH ht (y := y) (bs := nextBlocks e j k) (fun no => by rw [no] at lk; simp at lk; omega)
      (by omega)
    rw [lk] at hv
    rw [blocks_add, List.map_append, ghashPoly_append, ← h.hash H hH ht, ← hv, value, su.acc,
      List.take_of_length_le len]
    rfl
end

/-! ## The block -/

theorem enter_spec {n : Nat} {e : S} (he : Pre n e) : WP I (.block enter) e (Inv n e 0) := by
  have hl (g : VG.X86_64.State) (hg : g.gpr .rdi = e.vg.gpr .rdi) (hr : g.rd = e.vg.rd) (hw : g.wr = e.vg.wr)
      (hm : g.mem = e.vg.mem) : g.load128 (g.gpr .rdi) = some (e.vg.mem.readW (e.vg.gpr .rdi) 128) := by
    have : InRegions (e.vg.rd ++ e.vg.wr) (e.vg.gpr .rdi) 16 :=
      ⟨⟨e.vg.gpr .rdi, 16⟩, by rw [he.wr]; simp, by simp [Region.Contains]⟩
    simp only [State.load128, hg, hr, hw, hm, this, ↓reduceIte]
  have hmask : XBinOp.eval .punpcklqdq ((0 : BitVec 64) ++ 0x08090a0b0c0d0e0f#64) ((0 : BitVec 64) ++ 0x0001020304050607#64) =
      mask := by decide
  apply start
  simp only [enter, Rind.X86_64.GhashClmul.x]
  repeat first | rw [run_x] | rw [run_imm]
  rw [run_load (v := e.vg.mem.readW (e.vg.gpr .rdi) 128) (hl _ ?_ ?_ ?_ ?_), run_x, run_nil]
  any_goals rfl
  refine ⟨_, rfl, ⟨fun r hr => ?_, by simp, ?_, ?_⟩, ?_, ?_, fun H _ _ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · simpa using hmask
  · have : lo ((0 : BitVec 64) ++ 0xc200000000000000#64) = c64 := lo_append _ _
    simpa using this
  · simpa using he.len
  · simp
  · rw [blocks, List.range_zero, List.map_nil, List.map_nil, ghashPoly_nil, ← pshufb_mask, ← hmask]
    simp

theorem leave_spec {n : Nat} {e s : S} (he : Pre n e) (h : Inv n e n s) : WP I (.block leave) s (Post n e) := by
  have hdi : s.vg.gpr .rdi = e.vg.gpr .rdi := h.gpr _ (by simp)
  have hin : InRegions s.vg.wr (s.vg.gpr .rdi) 16 := by
    rw [h.wr, hdi, he.wr]; exact ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩
  have store (g : VG.X86_64.State) (hw : g.wr = s.vg.wr) (hg : g.gpr .rdi = s.vg.gpr .rdi) :
      runBlock I [.vg (.movdquStore (Rind.X86_64.GhashClmul.m .rdi 0) .xmm2)] (on s g) =
        some (on s { g with mem := g.mem.writeW (e.vg.gpr .rdi) (g.xmm .xmm2) }) := by
    have : I.exec (.vg (.movdquStore (Rind.X86_64.GhashClmul.m .rdi 0) .xmm2)) (on s g) =
        some (on s { g with mem := g.mem.writeW (e.vg.gpr .rdi) (g.xmm .xmm2) }) := by
      change (g.store128 (g.gpr .rdi + BitVec.ofInt 64 0) (g.xmm .xmm2)).map _ = _
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, State.store128, ite_eq_left (by rwa [hw, hg]), hg, hdi]
      rfl
    rw [runBlock, this]; rfl
  apply start
  rw [leave, Rind.X86_64.GhashClmul.x, run_x, store ((XOp.bin .pshufb .xmm2 .xmm0).exec s.vg) rfl rfl]
  refine ⟨_, rfl, h.gpr, h.rest, fun a ha => ?_, fun H hH ht => ?_⟩
  · have ha := ha _ (List.mem_singleton_self _)
    simp only [Region.Contains] at ha
    change s.vg.mem.writeW _ _ a = _
    rw [← h.mem, Mem.writeW]
    exact rind.asm.write_other _ _ _ _ _ (by omega)
  · change toPoly (reverseBytesQuad32 ((s.vg.mem.writeW (e.vg.gpr .rdi)
      (XBinOp.eval .pshufb (s.vg.xmm .xmm2) (s.vg.xmm .xmm0))).readW (e.vg.gpr .rdi) 128)) = _
    rw [Mem.readW_writeW_self _ _ 16 _ (by decide), h.rev, pshufb_mask, reverseBytesQuad32_involutive]
    exact h.hash H hH ht

theorem run {n : Nat} {e : S} (he : Pre n e) : WP I prog e (Post n e) := by
  have pos := he.pos
  apply WP.seq
  refine WP.mono (enter_spec he) fun s hs => ?_
  apply WP.seq
  have loop := loop_wp (body := batch) (c := .vg .ne) (fun t => Inv n e (min n (8 * t))) ((n - 1) / 8) (s := s) ?_
    (by simpa using hs)
  · refine WP.mono loop fun u hu => leave_spec he ?_
    rwa [Nat.min_eq_left (by omega)] at hu
  · intro t a ht ha
    rw [Nat.min_eq_right (by omega)] at ha
    refine WP.mono (batch_spec he ha (by omega)) fun u ⟨more, hu⟩ => ?_
    have next : 8 * t + min 8 (n - 8 * t) = min n (8 * (t + 1)) := by omega
    rw [next] at more hu
    refine ⟨more.trans (congrArg some (decide_eq_decide.mpr (by omega))), hu⟩

/-! ## Constant time -/

/-- The registers `Public` says agree. -/
def pointers : Taint := entry [.rdi, .rsi, .rdx, .rcx]

set_option maxRecDepth 100000 in
theorem checked : (check [] prog pointers).isSome = true := by decide +kernel

theorem agree {s t : S} (h : Public s t) : Agree [] pointers s t := by
  obtain ⟨hdi, hsi, hdx, hcx⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), fun _ hn => absurd hn (by simp)⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

theorem constant_time (n : Nat) : ConstantTime I (Pre n) Public prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp checked
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial (agree hp) e₁ e₂

/-- A state Rust can enter with, all of its memory zero. -/
def initial (n : Nat) : S where
  vg := {
    gpr := fun r => if r = .rcx then BitVec.ofNat 64 n else 0
    cf := none, zf := none, of := none, sf := none
    mem := fun _ => 0
    rd := [⟨0, 128⟩, ⟨0, 16 * n⟩]
    wr := [⟨0, 16⟩] }
  lo := 0

theorem hash_blocks_correct {n : Nat} (pos : 0 < n) (small : 16 * n < 2 ^ 64) :
    (∀ s, Pre n s → ∃ t u, Exec I prog s t u ∧ Post n s u) ∧ ConstantTime I (Pre n) Public prog ∧ ∃ s, Pre n s :=
  ⟨fun _ h => run h, constant_time n, initial n, rfl, rfl, rfl, pos, small⟩

/-- info: 'rind.x86_64.hashBlocks.hash_blocks_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hash_blocks_correct

end rind.x86_64.hashBlocks
