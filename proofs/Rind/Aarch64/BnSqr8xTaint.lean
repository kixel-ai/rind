module
public import Rind.Aarch64.BnSqr8xRow
public import Rind.Aarch64.Taint
@[expose] public section

/-! Public dispatch, pointer spills and the jump into the middle of the zeroing loop. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn

/-! The taint checker independently covers the straight-line blocks for arbitrary
widths. The graph proof below also checks the branches and the stack spills. -/
section
open Rind.AArch64 rind.aarch64.taint

def sqr8xStart : Taint := ⟨0x3f, false⟩

def sqr8xPrologue : Prog Rind.AArch64.isa := .seq (.block sqrTest) (.block sqrHead)

private theorem checked {p : Prog Rind.AArch64.isa} (h : (check [] p sqr8xStart).isSome = true) :
    ConstantTime Rind.AArch64.isa (fun _ => True) (Agree [] sqr8xStart) p := by
  obtain ⟨_, ok⟩ := Option.isSome_iff_exists.mp h
  exact constantTime_of_check ok

theorem sqr8x_prologue_constant_time :
    ConstantTime Rind.AArch64.isa (fun _ => True) (Agree [] sqr8xStart) sqr8xPrologue :=
  checked (by decide +kernel)

theorem sqr8x_head_constant_time :
    ConstantTime Rind.AArch64.isa (fun _ => True) (Agree [] sqr8xStart) (.block sqrHead) :=
  checked (by decide +kernel)

theorem sqr8x_test_constant_time :
    ConstantTime Rind.AArch64.isa (fun _ => True) (Agree [] sqr8xStart) (.block sqrTest) :=
  checked (by decide +kernel)

end
namespace sqr
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {p : Args} {u : S} {i j r c : Nat}

def Entry (p : Args) (u : S) := args u = p ∧ Access p u.vg.rd u.vg.wr

theorem dispatch (v : Width p) (same : p.x = p.y) : Flow .start .sqrHead (Entry p) (Entry p) := by
  refine ⟨[.branch true, .branch false], ?_⟩
  rintro s ⟨hp, acc⟩
  have eight : (s.vg.gpr .x5).toNat % 8 = 0 := by rw [← hp] at v; exact v.eight
  have equal : s.vg.gpr .x1 = s.vg.gpr .x2 := by rw [← hp] at same; exact same
  let a := masked s 3
  let b : S := {a with vg := a.vg.flagsAdd (a.vg.gpr .x1) (~~~(a.vg.gpr .x2)) true}
  have z : b.vg.zf = true := by
    apply decide_eq_true
    change s.vg.gpr .x1 + ~~~(s.vg.gpr .x2) + 1#64 = 0
    rw [equal]; bv_omega
  refine ⟨b, ?_, hp, acc⟩
  refine Walk.trans (r := .sqrTest) (t := [.branch true]) (t' := [.branch false]) (u := a) ?_ ?_
  · exact start8 eight
  · apply Walk.one (t := []) (b := [.branch false]) rfl
    change (some (!b.vg.zf)).map (fun x => ([Leak.branch x], some (if x then Label.mulHead else .sqrHead))) = _
    rw [z]; rfl

def Zero (p : Args) (i j : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x 0 ∧
    u.vg.gpr .x2 = ptr (low p) (2*j) ∧ u.vg.gpr .x27 = bytes (p.k-(i+8))

theorem head (v : Width p) : Flow .sqrHead .sqrZeroStart (Entry p) (Zero p 0 0) := by
  apply Flow.block (b := [])
  rintro u ⟨hp, acc⟩
  have z : u.vg.gpr .x0 = p.z := by rw [← hp]; rfl
  have x : u.vg.gpr .x1 = ptr p.x 0 := by rw [ptr_zero, ← hp]; rfl
  have m : u.vg.gpr .x3 = p.m := by rw [← hp]; rfl
  have inv : u.vg.gpr .x4 = p.inv := by rw [← hp]; rfl
  have k : u.vg.gpr .x5 = BitVec.ofNat 64 p.k := by rw [← hp]; simp [args]
  have sp : u.vg.sp = p.sp := by rw [← hp]; rfl
  have frame : p.sp - 128#64 = ptr (low p) (2*p.k) := fp_eq p
  have size : BitVec.ofNat 64 p.k <<< 4 = bytes (2*p.k) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, bytes, show 8*(2*p.k) = p.k*16 by omega, BitVec.ofNat_mul]
    rfl
  have dec : bytes p.k - 64#64 = bytes (p.k-8) := dec_bytes v.small
  have := v.small
  apply ex_of_eq
  · sqr_run [sqrHead, off3, z, x, m, inv, k, sp, frame, size, sh_width, ptr_rewind0, dec, v.align, v.af,
      show (8 : Fin 33).val = 8 from rfl, show (4 : Fin 5).val = 4 from rfl]
  · rfl
  · refine ⟨rfl, ⟨⟨acc, rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
    all_goals four_out [x, k, sh_width, dec]
    exact save v _

theorem zero_start (v : Width p) (hi : i+8 ≤ p.k) :
    Flow .sqrZeroStart (atLoop .sqrZero .sqrInit (i+8) p.k) (Zero p i i) (Zero p i (i+8)) := by
  apply Flow.block (b := [.branch (decide (i+8 < p.k))])
  rintro u ⟨h, sv, x, t, n⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrZeroStart, t]
  · rfl
  · refine ⟨nz_exit (n := .x27) v.big hi ?_, ?_⟩
    · four_out [n]
    · simp only [Zero, gpr_write, gpr_setMem, mem_write, mem_setMem, reduceCtorEq, ↓reduceIte,
        x, n, show 2*(i+8) = 2*i+16 by omega, and_true]
      constructor
      · apply Base.mk
        · simp only [rd_write, wr_write, rd_setMem, wr_setMem]; exact acc
        · exact h.fp
        · simp only [sp_write, sp_setMem]; exact h.sp
        · four_out [h.width]
      · repeat' (refine Saved.put v (by omega) ?_)
        exact sv

theorem zero_step (v : Width p) (hi : i+16 ≤ p.k) :
    Flow .sqrZero .sqrZeroStart (Zero p i (i+8)) (Zero p (i+8) (i+8)) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, x, t, n⟩
  have acc := h.access
  have dec : bytes (p.k-(i+8)) - 64#64 = bytes (p.k-(i+8+8)) := by
    rw [show 64#64 = bytes 8 from rfl, dec_bytes (by omega), Nat.sub_sub]
  apply ex_of_eq
  · sqr_run [sqrZero, t, n, dec]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x,t,n,dec]

theorem prepare (v : Width p) (same : p.x = p.y) : Flow .start .sqrInit (Entry p) (Init p) := by
  have := v.eight
  have := v.small
  have loop : Flow .sqrZeroStart .sqrZeroStart (Zero p 0 0) (Zero p (p.k-8) (p.k-8)) := by
    apply Flow.stride (fun i => Zero p i i) (by omega) (by omega)
    intro i _ hi _
    have a := zero_start (i := i) v (by omega)
    rw [atLoop, ite_eq_left (by omega)] at a
    exact a.trans (zero_step v (by omega))
  have last := zero_start (i := p.k-8) v (by omega)
  rw [atLoop, ite_eq_right (by omega)] at last
  obtain ⟨t, run⟩ := (dispatch v same).trans ((head v).trans (loop.trans last))
  refine ⟨t, fun s hs => ?_⟩
  obtain ⟨w, hw, h, sv, x, _⟩ := run s hs
  exact ⟨w, hw, h, sv, x⟩

end sqr
end rind.aarch64.bn
