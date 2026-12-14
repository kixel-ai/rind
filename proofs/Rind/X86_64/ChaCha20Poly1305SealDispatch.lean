module
public import Rind.X86_64.ChaCha20Poly1305SealPath
public import Rind.X86_64.ChaCha20Poly1305OpenDispatch
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Dispatching the smaller seal tails

SSE4.1 tests the two lower bounds in ascending order, AVX2 in descending
order. Both select exactly the same widths as open. Only the flags
change before reaching the selected tail.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

open OpenTail (test unitBytes choose width returned_test)

variable {s u t : S} {b : Buffer} {st : WideFeed.Block} {i j n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region} {d : Width} {initial : Bool}

theorem Entry.tested (h : Entry d initial s b st i j kp r0 r1 key aad rest) (k : Nat) :
    Entry d initial (test s k) b st i j kp r0 r1 key aad rest :=
  ⟨OpenTail.start_test h.start, h.cnt, h.r8, h.src, h.dst, h.len, h.done, h.gap, h.base,
    OpenTail.frame_test h.frame, fun pos => let m := h.mask pos
    ⟨⟨m.aligned, m.load, m.sep⟩, m.stack⟩⟩

/-- Extract the smaller arm of the comparison against 192 or 384 bytes. -/
def small : Prog I → List (Prog I)
  | .ite .a _ (p@(.seq (.block _) (.ite _ _ _))) => [p]
  | .seq a b | .ite _ a b => small a ++ small b
  | _ => []

def arms (p : Bool) : Prog I :=
  if p then
    seqs [.block SealAvx2.cmpq256Rbx, .ite .a (branch .a384)
      (seqs [.block SealAvx2.cmpq128Rbx, .ite .a (branch .a256) (branch .a128)])]
  else
    seqs [.block SealSse.cmpq64Rbx, .ite .be (branch .s64)
      (seqs [.block SealSse.mainInit_1, .ite .be (branch .s128) (branch .s192)])]

theorem small_eq (p : Bool) : small (if p then sealAvx2 else sealSse) = [arms p] := by
  cases p <;> rfl

private theorem below (s : S) (k : Nat) (bound : k < 2^64) :
    I.eval .be (test s k) = some (decide ((s.vg.gpr .rbx).toNat ≤ k)) := by
  have eq : I.eval .be (test s k) = (I.eval .a (test s k)).map (!·) := by
    let x := s.vg.gpr .rbx
    let y := BitVec.ofNat 64 k
    change some (decide (x.toNat < y.toNat) || (x - y == 0)) =
      (some ((!decide (x.toNat < y.toNat)) && !(x - y == 0))).map (!·)
    simp
  rw [eq, OpenTail.compare s k bound]; simp

private theorem selected (p : Bool) (h : Entry d initial s b st i j kp r0 r1 key aad rest)
    (ks : b.ks = ksOf st n) (pick : width (choose p (s.vg.gpr .rbx).toNat) = d)
    (le : 64*i ≤ b.len) (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    ∃ t, Runs (.seq (branch d) (SealHash.suffix p)) s t ∧ b.Returned true s t key aad rest := by
  subst d
  have ok := OpenTail.chosen_range p h.len le rfl bound
  obtain ⟨t, run, ret⟩ := through_return h ks ok.2.2.1 ok.2.2.2
  rw [ok.1] at run
  exact ⟨t, run, ret⟩

/-- A comparison selects a branch without changing the suffix or return contract. -/
private theorem lift_test {k : Nat} {ops : List Ins} {cond : Rind.X86_64.Cond} {yes no tail : Prog I}
    {take : Bool} (cmp : execBlock I ops s = some (test s k, []))
    (flag : I.eval cond (test s k) = some take)
    (run : Runs (.seq (if take then yes else no) tail) (test s k) t) :
    Runs (.seq (.seq (.block ops) (.ite cond yes no)) tail) s t := by
  obtain ⟨_, ⟨_, e⟩, f⟩ := run.split
  cases take
  · exact Runs.seq ⟨_, Exec.seq (Exec.block cmp) (Exec.iteF flag e)⟩ f
  · exact Runs.seq ⟨_, Exec.seq (Exec.block cmp) (Exec.iteT flag e)⟩ f

theorem dispatch (p : Bool)
    (h : Entry (width (choose p (s.vg.gpr .rbx).toNat)) initial s b st i j kp r0 r1 key aad rest)
    (ks : b.ks = ksOf st n) (le : 64*i ≤ b.len) (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    ∃ t, Runs (.seq (arms p) (SealHash.suffix p)) s t ∧ b.Returned true s t key aad rest := by
  cases p
  · have cmp : execBlock I SealSse.cmpq64Rbx s = some (test s 64, []) := rfl
    have flag := below s 64 (by decide)
    by_cases a : (s.vg.gpr .rbx).toNat ≤ 64
    · rw [decide_eq_true a] at flag
      have eq : width (choose false (s.vg.gpr .rbx).toNat) = .s64 := by
        simp [choose, unitBytes, show ¬128 < (s.vg.gpr .rbx).toNat by omega, Nat.not_lt.mpr a]; rfl
      rw [eq] at h
      obtain ⟨t, run, ret⟩ := selected false (h.tested 64) ks eq le bound
      exact ⟨t, lift_test cmp flag run, returned_test ret⟩
    rw [decide_eq_false a] at flag
    have cmp' : execBlock I SealSse.mainInit_1 (test s 64) = some (test (test s 64) 128, []) := rfl
    have flag' := below (test s 64) 128 (by decide)
    have eq : width (choose false (s.vg.gpr .rbx).toNat) =
        if (s.vg.gpr .rbx).toNat ≤ 128 then .s128 else .s192 := by
      simp [choose, unitBytes, Nat.lt_of_not_ge a]
      split <;> split <;> first | rfl | omega
    rw [eq] at h
    obtain ⟨t, run, ret⟩ := selected false ((h.tested 64).tested 128) ks eq le bound
    rw [show (test s 64).vg.gpr = s.vg.gpr from rfl] at flag'
    refine ⟨t, lift_test cmp flag (lift_test cmp' flag' ?_), returned_test (returned_test ret)⟩
    split at run
    · rename_i htake; rw [decide_eq_true htake]; exact run
    · rename_i hskip; rw [decide_eq_false hskip]; exact run
  · have cmp : execBlock I SealAvx2.cmpq256Rbx s = some (test s 256, []) := rfl
    have flag := OpenTail.compare s 256 (by decide)
    by_cases a : 256 < (s.vg.gpr .rbx).toNat
    · rw [decide_eq_true a] at flag
      have eq : width (choose true (s.vg.gpr .rbx).toNat) = .a384 := by
        simp [choose, unitBytes, a]; rfl
      rw [eq] at h
      obtain ⟨t, run, ret⟩ := selected true (h.tested 256) ks eq le bound
      exact ⟨t, lift_test cmp flag run, returned_test ret⟩
    rw [decide_eq_false a] at flag
    have cmp' : execBlock I SealAvx2.cmpq128Rbx (test s 256) = some (test (test s 256) 128, []) := rfl
    have flag' := OpenTail.compare (test s 256) 128 (by decide)
    have eq : width (choose true (s.vg.gpr .rbx).toNat) =
        if 128 < (s.vg.gpr .rbx).toNat then .a256 else .a128 := by
      simp [choose, unitBytes, a]
      split <;> rfl
    rw [eq] at h
    obtain ⟨t, run, ret⟩ := selected true ((h.tested 256).tested 128) ks eq le bound
    rw [show (test s 256).vg.gpr = s.vg.gpr from rfl] at flag'
    refine ⟨t, lift_test cmp flag (lift_test cmp' flag' ?_), returned_test (returned_test ret)⟩
    split at run
    · rename_i htake; rw [decide_eq_true htake]; exact run
    · rename_i hskip; rw [decide_eq_false hskip]; exact run

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.dispatch' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.dispatch
