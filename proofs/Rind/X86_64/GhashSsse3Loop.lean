module
public import Rind.X86_64.GhashSsse3Reduce
public import Rind.X86_64.Ssse3Exec
import VerifiedGarbage.Proof.Gcm.X86_64.Rev
import Std.Tactic.BVDecide
@[expose] public section

/-!
# The three inner loops of gcm_ghash_ssse3

RSI advances by one aligned row per iteration. RAX counts down within
a group. XMM2 and XMM3 together represent the polynomial obtained by
folding every row visited so far, even across group boundaries.
-/

namespace rind.x86_64.ssse3
open VG Rind.X86_64 Rind.X86_64.GhashSsse3
open Rind.X86_64.Ssse3 (run_vector run_nil xmm_set ReadRow load)
open VG.X86_64 (XReg XOp XBinOp XShiftOp Reg arithFlags subOverflow)
open rind.vale

/-- The two static rows checked against the emitted object. -/
def rev : Quad32 := reverseBytes[1]! ++ reverseBytes[0]!
def mask : Quad32 := low4Mask[1]! ++ low4Mask[0]!

/-- Memory, permissions, static addresses, and the registers outside the
SysV scratch set used by the routine. -/
def frame (s : State) : State :=
  { s with vg := { s.vg with
    gpr := fun r => match r with
      | .rax | .rcx | .rdx | .rsi => 0
      | _ => s.vg.gpr r
    cf := none, zf := none, sf := none, of := none
    xmm := fun r => match r with
      | .xmm0 | .xmm1 | .xmm2 | .xmm3 | .xmm4 | .xmm5 | .xmm6 | .xmm10 | .xmm11 => 0
      | _ => s.vg.xmm r } }

/-- The table base and the current position in the input. -/
structure Cursor where
  start : State
  table : Nat → Quad32
  data : Addr
  len : Addr

def Cursor.ptr (c : Cursor) (i : Nat) := c.start.vg.gpr .rsi + BitVec.ofNat 64 (16 * i)

def Cursor.Readable (c : Cursor) := ∀ i < 16, ReadRow c.start (c.ptr i) (c.table i)

/-- State shared across all sixteen row loads. -/
structure Live (c : Cursor) (v : Quad32) (i n : Nat) (s : State) : Prop where
  keep : frame s = frame c.start
  src : s.vg.gpr .rdx = c.data
  len : s.vg.gpr .rcx = c.len
  ptr : s.vg.gpr .rsi = c.ptr i
  reverse : s.vg.xmm .xmm10 = rev
  mask : s.vg.xmm .xmm11 = ssse3.mask
  low : s.vg.xmm .xmm0 = nibbles v 0
  high : s.vg.xmm .xmm1 = nibbles v 4
  bound : s.vg.xmm .xmm3 <<< (8 * n) = 0
  val : folded (s.vg.xmm .xmm2) (s.vg.xmm .xmm3) = rows (contribution c.table v) i

theorem load_frame {s t : State} (e : frame s = frame t) (a : Addr) :
    s.vg.load128 a = t.vg.load128 a :=
  congrArg (fun u => u.vg.load128 a) e

theorem ptr_next (c : Cursor) (i : Nat) : c.ptr i + 16 = c.ptr (i + 1) := by
  rw [Cursor.ptr, Cursor.ptr, BitVec.add_assoc, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  rfl

private theorem read_row {s : State} {c : Cursor} {i n : Nat} {v : Quad32}
    (hs : Live c v i n s) (ht : c.Readable) (hi : i < 16) :
    ReadRow s (s.vg.ea (m .rsi 0)) (c.table i) := by
  change ReadRow s (s.vg.gpr .rsi + 0#64) _
  rw [BitVec.add_zero, hs.ptr, ReadRow, load_frame hs.keep]
  exact ht i hi

private theorem dec_rax (s : State) :
    runBlock isa ([.vg (.alu .sub .rax (.imm 1))] : List Instr) s =
      let a := s.vg.gpr .rax
      some { s with vg := (arithFlags s.vg (a - 1) (a.toNat < 1)
        (subOverflow a 1 (a - 1))).setReg .rax (a - 1) } := rfl

private theorem row_spec {s : State} {c : Cursor} {i n : Nat} {v : Quad32}
    (hs : Live c v i n s) (ht : c.Readable) (hi : i < 16) (hn : n < 6) :
    WP isa (.block row) s fun t =>
      Live c v (i + 1) (n + 1) t ∧ t.vg.gpr .rax = s.vg.gpr .rax - 1 ∧
        t.vg.zf = some (s.vg.gpr .rax - 1 == 0) := by
  unfold row x
  refine WP.block_cons_iff.mpr ⟨_, load (read_row hs ht hi), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.of_runBlock
  simp only [run_vector]
  rw [dec_rax]
  simp only [XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    show ∀ a b, XBinOp.eval .movdqa a b = b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pxor a b = a ^^^ b from fun _ _ => rfl,
    high_eq, spill_eq]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · refine Eq.trans ?_ hs.keep
    simp only [frame, VG.X86_64.State.setReg, VG.X86_64.State.setXmm, arithFlags,
      VG.X86_64.State.setFlags]
    congr 2 <;> funext r <;> cases r <;> rfl
  · exact hs.src
  · exact hs.len
  · change s.vg.gpr .rsi + 16 = _
    rw [hs.ptr, ptr_next]
  · exact hs.reverse
  · exact hs.mask
  · exact hs.low
  · exact hs.high
  all_goals
    simp only [VG.X86_64.State.setReg, VG.X86_64.State.setFlags, arithFlags,
      xmm_set, ite_true, reduceCtorEq, ite_false]
  · exact spill_bound _ _ _ _ hn hs.bound
  · rw [fold_row _ _ _ _ (spill_clear _ _ (by omega) hs.bound), hs.val, rows, hs.high, hs.low]
    rfl

private theorem reduce_spec {s : State} {c : Cursor} {i n : Nat} {v : Quad32}
    (hs : Live c v i n s) (hn : n ≤ 6) :
    WP isa (.block reduce) s (Live c v i 0) := by
  unfold reduce x
  apply WP.of_runBlock
  simp only [run_vector, run_nil]
  refine ⟨_, rfl, ⟨?_, hs.src, hs.len, hs.ptr, hs.reverse, hs.mask, hs.low, hs.high, ?_, ?_⟩⟩
  · refine Eq.trans ?_ hs.keep
    simp only [frame, VG.X86_64.State.setXmm, XOp.exec]
    congr 2
    funext r
    cases r <;> rfl
  all_goals
    simp only [XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
      show ∀ a b, XBinOp.eval .pxor a b = a ^^^ b from fun _ _ => rfl,
      BitVec.xor_self]
  · simp
  · rw [show 0#128 = (0 : Quad32) from rfl, folded_zero, ← hs.val]
    exact reduce_eq _ _ (spill_clear _ _ hn hs.bound)

private theorem count_down (n : Nat) (hn : n < 6) :
    BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n ∧
    (BitVec.ofNat 64 n == 0) = decide (n = 0) := by
  interval_cases n <;> decide

private theorem row_loop (c : Cursor) (ht : c.Readable) (v : Quad32)
    (i n k : Nat) (hi : i + k ≤ 16) (hn : n + k ≤ 6) (hk : 0 < k)
    (s : State) (hs : Live c v i n s) (hc : s.vg.gpr .rax = BitVec.ofNat 64 k) :
    WP isa (.loop (.block row) (.vg .ne)) s (Live c v (i + k) (n + k)) := by
  induction k generalizing i n s with
  | zero => omega
  | succ k ih =>
    obtain ⟨tr, t, run, hl, ha, hz⟩ := row_spec hs ht (by omega) (by omega)
    obtain ⟨he, hf⟩ := count_down k (by omega)
    rw [hc, he] at ha hz
    rw [hf] at hz
    have cond : isa.eval (.vg .ne) t = some (!(decide (k = 0))) := by
      change t.vg.zf.map (!·) = _
      rw [hz]; rfl
    by_cases hk' : k = 0
    · subst k
      exact ⟨_, _, .loopExit run cond, hl⟩
    · simp only [decide_eq_false hk', Bool.not_false] at cond
      obtain ⟨tr', u, run', hu⟩ := ih (i + 1) (n + 1) (by omega) (by omega) (by omega) t hl ha
      rw [show i + 1 + k = i + (k + 1) by omega, show n + 1 + k = n + (k + 1) by omega] at hu
      exact ⟨_, _, .loopNext run cond run', hu⟩

/-- Each group begins and ends with no deferred reduction. -/
theorem group_spec {c : Cursor} {v : Quad32} {i : Nat} {s : State}
    (ht : c.Readable) (hs : Live c v i 0 s) (k : Nat)
    (hk : 0 < k) (hn : k ≤ 6) (hi : i + k ≤ 16) :
    WP isa (group (BitVec.ofNat 32 k)) s (Live c v (i + k) 0) := by
  unfold group
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
  apply WP.seq
  refine WP.mono (row_loop c ht v i 0 k hi (by omega) hk _ ?_ ?_) ?_
  · refine ⟨Eq.trans ?_ hs.keep, hs.src, hs.len, hs.ptr, hs.reverse, hs.mask, hs.low, hs.high, hs.bound, hs.val⟩
    simp only [frame, VG.X86_64.State.setReg]
    congr 2
    funext r
    cases r <;> rfl
  · change (BitVec.ofNat 32 k).signExtend 64 = _
    interval_cases k <;> decide
  · intro t hl
    exact reduce_spec hl (by omega)

end rind.x86_64.ssse3
