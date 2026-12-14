module
public import Rind.X86_64.ChaCha20Poly1305OpenBranch
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The two smaller-width decisions in open

Each unsigned comparison chooses the larger group only for a strict
excess. The matching lower bound justifies all preceding whole-group
stores and the upper bound limits the last vector loop.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail

variable {q : OpenTail} {s t : S} {b : Buffer} {st : WideFeed.Block} {i n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def test (s : S) (k : Nat) : S :=
  let x := s.vg.gpr .rbx
  let y := BitVec.ofNat 64 k
  {s with vg := arithFlags s.vg (x - y) (x.toNat < y.toNat) (subOverflow x y (x-y))}

theorem compare (s : S) (k : Nat) (bound : k < 2^64) :
    I.eval .a (test s k) = some (decide (k < (s.vg.gpr .rbx).toNat)) := by
  let x := s.vg.gpr .rbx
  let y := BitVec.ofNat 64 k
  change some ((!decide (x.toNat < y.toNat)) && !(x - y == 0)) = _
  have val : y.toNat = k := Nat.mod_eq_of_lt bound
  have eq : (x - y == 0) = decide (x.toNat = k) := by
    rw [← val, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    bv_omega
  rw [eq, val]
  rw [Option.some.injEq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, x]
  omega

private theorem key_test {k : Nat} (h : Key s kp r0 r1) : Key (test s k) kp r0 r1 :=
  ⟨h.rbp, h.rd0, h.rd1, h.m0, h.m1⟩

theorem frame_test {k : Nat} (f : b.Frame s kp r0 r1 key aad rest) :
    b.Frame (test s k) kp r0 r1 key aad rest :=
  let w := f.slots
  ⟨f.aadLen, ⟨key_test w.r, w.lo, w.hi, w.readable, w.clamped, w.pad, w.lengths⟩,
    f.sep, f.writable, f.wr, f.stack, f.bound⟩

theorem start_test {k x : Nat} {d : Width} {ptr : Addr}
    (a : Init.Start d s st i ptr r0 r1 x n) : Init.Start d (test s k) st i ptr r0 r1 x n := by
  have v := a.setup
  refine ⟨a.len, ?_, ⟨a.dest.align, a.dest.wr, a.dest.sigma⟩, ⟨a.apart.mask, a.apart.input⟩,
    ⟨key_test v.key, v.hr0, v.hr1, ?_, v.read⟩, ⟨a.acc.lt, a.acc.mod⟩⟩
  · have src := a.source
    unfold Init.Source at src ⊢
    split at src <;> rename_i p
    · rw [ite_eq_left p]
      exact ⟨src.prev, src.sigma, src.inc, src.key0, src.key1, src.ctr, src.aligned, src.step, src.align⟩
    · rw [ite_eq_right p]
      exact ⟨src.sigma, src.inc, src.key0, src.key1, src.ctr, src.aligned, src.step, src.align⟩
  · have masks' := v.mask
    cases d <;> first | exact ⟨masks'.1, masks'.2, masks'.3, masks'.4⟩ | exact ⟨masks'.1, masks'.2⟩

theorem Entry.tested (h : Entry q s b st i kp r0 r1 key aad rest) (k : Nat) :
    Entry q (test s k) b st i kp r0 r1 key aad rest :=
  ⟨start_test h.start, ⟨h.cursor.src, h.cursor.dst, h.cursor.len, h.cursor.done⟩, h.le, h.base, frame_test h.frame⟩

theorem returned_test {p : Bool} {k : Nat} (h : b.Returned p (test s k) t key aad rest) :
    b.Returned p s t key aad rest :=
  ⟨h.tag, h.bytes, h.mem, ⟨h.saved.r15, h.saved.r14, h.saved.r13, h.saved.r12, h.saved.rbx, h.saved.rbp⟩,
    h.sp, h.wr, h.rd, h.lo, h.mxcsr⟩

def unitBytes (p : Bool) := if p then 128 else 64

def high (p : Bool) := if p then OpenTail.cursor .a384 else .indexed .s192
def middle (p : Bool) := if p then OpenTail.cursor .a256 else .indexed .s128
def low (p : Bool) := if p then OpenTail.indexed .a128 else .indexed .s64

def choose (p : Bool) (n : Nat) :=
  if 2 * unitBytes p < n then high p else if unitBytes p < n then middle p else low p

theorem chosen_range (p : Bool) {m : Nat} (len : m = b.len - 64*i) (le : 64*i ≤ b.len)
    (pick : choose p m = q) (bound : m ≤ 3 * unitBytes p) :
    paired (width q) = p ∧ range m q ∧ fits q b i := by
  subst q
  unfold choose
  split <;> [skip; split] <;> cases p <;>
    simp [unitBytes, high, middle, low, range, Indexed.upper, Cursor.lower, fits, width, Indexed.width,
      Cursor.width, Batch.count, Batch.leading, Batch.stride, paired, OpenXor.width] at * <;> omega

private theorem selected (p : Bool) (h : Entry q s b st i kp r0 r1 key aad rest)
    (ks : b.ks = ksOf st n) (pick : choose p (s.vg.gpr .rbx).toNat = q)
    (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    ∃ t, Runs (.seq (branch q) (OpenXor.suffix p)) s t ∧ b.Returned false s t key aad rest := by
  have ok := chosen_range p h.cursor.len h.le pick bound
  obtain ⟨t, _, e, ret⟩ := correct h ks ok.2.1 ok.2.2
  rw [ok.1] at e
  exact ⟨t, ⟨_, e⟩, ret⟩

/-- Run both generated comparisons, the selected tail and the shared suffix. -/
theorem dispatch (p : Bool)
    (h : Entry (choose p (s.vg.gpr .rbx).toNat) s b st i kp r0 r1 key aad rest)
    (ks : b.ks = ksOf st n) (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    ∃ t w, Exec I (.seq (small (if p then openAvx2 else openSse)) (OpenXor.suffix p)) s w t ∧
      b.Returned false s t key aad rest := by
  rw [small_eq]
  let k := unitBytes p
  have cmp : execBlock I (if p then OpenAvx2.mainLoopDone_2 else OpenSse.tail_2) s = some (test s (2*k), []) := by
    cases p <;> rfl
  have flag := compare s (2*k) (by cases p <;> decide)
  have h' := h.tested (2*k)
  by_cases big : 2*k < (s.vg.gpr .rbx).toNat
  · rw [decide_eq_true big] at flag
    have eq : choose p (s.vg.gpr .rbx).toNat = high p := ite_eq_left big
    rw [eq] at h'
    obtain ⟨t, run, ret⟩ := selected p h' ks eq bound
    obtain ⟨_, ⟨_, e⟩, ⟨_, f⟩⟩ := run.split
    exact ⟨t, _, Exec.seq (Exec.seq (Exec.block cmp) (Exec.iteT flag e)) f, returned_test ret⟩
  rw [decide_eq_false big] at flag
  let u := test s (2*k)
  have cmp' : execBlock I (if p then OpenAvx2.mainLoopDone_3 else OpenSse.tail_3) u = some (test u k, []) := by
    cases p <;> rfl
  have flag' : I.eval .a (test u k) = some (decide (k < (s.vg.gpr .rbx).toNat)) :=
    compare u k (by cases p <;> decide)
  have h'' := h'.tested k
  by_cases med : k < (s.vg.gpr .rbx).toNat
  · rw [decide_eq_true med] at flag'
    have eq : choose p (s.vg.gpr .rbx).toNat = middle p := by rw [choose, ite_eq_right big, ite_eq_left med]
    rw [eq] at h''
    obtain ⟨t, run, ret⟩ := selected p h'' ks eq bound
    obtain ⟨_, ⟨_, e⟩, ⟨_, f⟩⟩ := run.split
    exact ⟨t, _, Exec.seq (Exec.seq (Exec.block cmp)
      (Exec.iteF flag (Exec.seq (Exec.block cmp') (Exec.iteT flag' e)))) f, returned_test (returned_test ret)⟩
  · rw [decide_eq_false med] at flag'
    have eq : choose p (s.vg.gpr .rbx).toNat = low p := by rw [choose, ite_eq_right big, ite_eq_right med]
    rw [eq] at h''
    obtain ⟨t, run, ret⟩ := selected p h'' ks eq bound
    obtain ⟨_, ⟨_, e⟩, ⟨_, f⟩⟩ := run.split
    exact ⟨t, _, Exec.seq (Exec.seq (Exec.block cmp)
      (Exec.iteF flag (Exec.seq (Exec.block cmp') (Exec.iteF flag' e)))) f, returned_test (returned_test ret)⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.dispatch
