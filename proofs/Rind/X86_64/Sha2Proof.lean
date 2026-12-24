module
public import Rind.X86_64.Sha2Call
import Rind.X86_64.Sha2Abi
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # System V correctness and constant time for aws-lc's x86 SHA-2 routines -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

structure Post (p : Path) (s u : S) : Prop where
  state : snapshot (8*p.bytes) u.vg.mem (s.vg.gpr .rdi) =
    ((List.range (count s)).map (inputBlocks p s)).foldl (compress p)
      (snapshot (8*p.bytes) s.vg.mem (s.vg.gpr .rdi))
  mem : ∀ a, ¬ (dst p s).Contains a 1 → ¬ (stack p s).Contains a 1 → u.vg.mem a = s.vg.mem a
  abi : abiPreserved s.vg u.vg
  wr : u.vg.wr = s.vg.wr
  rd : u.vg.rd = s.vg.rd

/-- Only the three arguments, stack pointer and table address are public. -/
def Pub (p : Path) (s s' : S) : Prop :=
  s.vg.gpr .rdi = s'.vg.gpr .rdi ∧ s.vg.gpr .rsi = s'.vg.gpr .rsi ∧
  s.vg.gpr .rdx = s'.vg.gpr .rdx ∧ s.vg.gpr .rsp = s'.vg.gpr .rsp ∧
  s.vg.syms p.name = s'.vg.syms p.name

variable {p : Path} {s s' u v : S} {n : Nat}

theorem finish (h : Pre p s) (hw : s.vg.wr = [⟨s.vg.gpr .rsp, n⟩, dst p s]) (e : Started p s u n)
    (o : LoopOutput p (finalState p s) u v (s.vg.gpr .rdi))
    {t l : List Leak} (a : execBlock I (prologue p) s = some (u, t)) (b : Exec I (outer p) u l v) :
    ∃ w, Exec I (prog p) s (t ++ (l ++ exitLeaks p (s.vg.gpr .rsp) (fp p s))) w ∧ Post p s w := by
  obtain ⟨f, saved⟩ := e.frame h o.mem
  obtain ⟨w, c, r⟩ := exit_run (o.env.trans e.env) h.space saved
  have ex : Exec I (prog p) s (t ++ (l ++ exitLeaks p (s.vg.gpr .rsp) (fp p s))) w :=
    .seq (.block a) (.seq b (.block c))
  have fm := f.trans (r.frame.mono (by simp [stack]))
  refine ⟨w, ex, ⟨?_, ?_, ⟨r.saved, ?_, by rw [control_unchanged ex]⟩, r.wr.trans hw.symm, r.rd⟩⟩
  · exact (snapshot_keep (width p) r.frame (by simpa [dst, stack] using h.state)).trans o.state
  · intro x d k
    exact fm x (by simp [d, k])
  · apply fm.readW (r := ret s) (by simp [ret, Region.Contains]) _ (by decide)
    have sep : (ret s).Disjoint (stack p s) := by
      intro x hx hy
      have := h.space.size
      have top := h.top
      simp only [Region.Contains, ret, stack, scratch, BitVec.toNat_sub] at hx hy
      omega
    simp [sep, h.returnAddr]

theorem paired (h : Pre p s) (h' : Pre p s') (pub : Pub p s s') :
    ∃ t w w', Exec I (prog p) s t w ∧ Exec I (prog p) s' t w' ∧ Post p s w := by
  obtain ⟨di, si, dx, sp, sym⟩ := pub
  have argsEq : taint.Agree [p.name] args s s' := by
    apply taint.Agree.of_agreeV _ rfl
    refine ⟨?_, by simp [args], by simp [args], by simpa using sym⟩
    intro r hr
    cases r <;> first | exact di | exact si | exact dx | exact sp | contradiction
  obtain ⟨n, w⟩ := h.wr
  obtain ⟨n', w'⟩ := h'.wr
  obtain ⟨u, ⟨t, a⟩, e⟩ := entry_run w (List.mem_singleton_self _) h.space h.masks
  obtain ⟨u', ⟨t', a'⟩, e'⟩ := entry_run w' (List.mem_singleton_self _) h'.space h'.masks
  obtain ⟨rfl, agree⟩ := prologue_trace p argsEq a a'
  have ne : blocks p s ≠ [] := by simp [blocks, h.pos]
  have len : (blocks p s).length = (blocks p s').length := by simp [blocks, count, dx]
  have endEq : limit p s = limit p s' := by rw [limit, limit, si, dx]
  have d := Started.loop e' h'
  rw [← di, ← endEq] at d
  obtain ⟨l, v, v', b, b', o, o'⟩ := outer_run (Started.loop e h) d ne len agree
  rw [di] at o'
  obtain ⟨w, ex, post⟩ := finish h w e o a b
  obtain ⟨w', ex', _⟩ := finish h' w' e' o' a' b'
  rw [fp, ← sp] at ex'
  exact ⟨_, w, w', ex, ex', post⟩

/-- Place the used halves of the actual table at the chosen symbol address. -/
def tableMem (p : Path) (b : Addr) : Mem := fun x =>
  (pair p ((x-b).toNat/32)).extractLsb' (8*((x-b).toNat%32)) 8

theorem tableAt_mem (p : Path) (b : Addr) : TableAt p (tableMem p b) b := by
  intro j hj
  have small : groups p ≤ 41 := by cases p <;> decide
  rw [Mem.readW, show 128 / 8 = 16 by decide, BitVec.setWidth_eq]
  apply Mem.read_eq_of_bytes
  intro i hi
  rw [tableMem, pairAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
  rw [show (32*j+i)/32 = j by omega, show (32*j+i)%32 = i by omega]

def witness (p : Path) : S where
  vg := { gpr := fun r => if r = .rsi then 512 else if r = .rdx then 1 else if r = .rsp then 4096 else 0,
          cf := none, zf := none, sf := none, of := none, mem := tableMem p 1024, syms := fun _ => 1024,
          rd := [buffer p 512 1, tableRegion p 1024], wr := [⟨4096, 0⟩, stateRegion 0 (8*p.bytes)] }
  lo := 0

theorem pre_witness (p : Path) : Pre p (witness p) := by
  refine ⟨by cases p <;> decide, by cases p <;> decide, ⟨0, rfl⟩, rfl, by cases p <;> decide,
    by cases p <;> decide, by cases p <;> decide, tableAt_mem _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro x hx hy
    cases p <;>
      simp [Region.Contains, dst, src, tab, ret, stack, fp, scratch, bottom, unaligned, buffer,
        stateRegion, tableRegion, groups, count, Path.bytes, witness] at hx hy <;> bv_omega

theorem correct (p : Path) :
    (∀ s, Pre p s → ∃ t u, Exec I (prog p) s t u ∧ Post p s u) ∧
    ConstantTime I (Pre p) (Pub p) (prog p) ∧ ∃ s, Pre p s := by
  refine ⟨?_, ?_, _, pre_witness p⟩
  · intro s h
    obtain ⟨t, u, _, e, _, post⟩ := paired h h ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨t, u, e, post⟩
  · intro s s' t t' u u' h h' pub e e'
    obtain ⟨_, _, _, f, f', _⟩ := paired h h' pub
    exact (exec_det e f).1.trans (exec_det e' f').1.symm


theorem sha256_block_data_order_nohw_correct :
    (∀ s, Pre .scalar256 s → ∃ t u, Exec I (prog .scalar256) s t u ∧ Post .scalar256 s u) ∧
    ConstantTime I (Pre .scalar256) (Pub .scalar256) (prog .scalar256) ∧ ∃ s, Pre .scalar256 s :=
  correct .scalar256

theorem sha256_block_data_order_ssse3_correct :
    (∀ s, Pre .ssse3 s → ∃ t u, Exec I (prog .ssse3) s t u ∧ Post .ssse3 s u) ∧
    ConstantTime I (Pre .ssse3) (Pub .ssse3) (prog .ssse3) ∧ ∃ s, Pre .ssse3 s :=
  correct .ssse3

theorem sha256_block_data_order_avx_correct :
    (∀ s, Pre .avx s → ∃ t u, Exec I (prog .avx) s t u ∧ Post .avx s u) ∧
    ConstantTime I (Pre .avx) (Pub .avx) (prog .avx) ∧ ∃ s, Pre .avx s :=
  correct .avx

theorem sha512_block_data_order_nohw_correct :
    (∀ s, Pre .scalar512 s → ∃ t u, Exec I (prog .scalar512) s t u ∧ Post .scalar512 s u) ∧
    ConstantTime I (Pre .scalar512) (Pub .scalar512) (prog .scalar512) ∧ ∃ s, Pre .scalar512 s :=
  correct .scalar512

end rind.x86_64.sha2asm

/-- info: 'rind.x86_64.sha2asm.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sha2asm.correct
