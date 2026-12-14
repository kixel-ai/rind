module
public import Rind.X86_64.ChaCha20Poly1305TailEntry
public import Rind.X86_64.ChaCha20Poly1305OpenTail
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.poly1305 (bytesAt_take)
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The zero-length exit and open tail selection

The post-batch test skips the entire tail on an exact multiple. A
nonempty remainder compares against the largest register-only width
before choosing between that dispatch and the full-width tail.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open Small.OpenTail (test compare unitBytes arms)

def wide (p : Bool) : Prog I :=
  if p then seqs [.block OpenAvx2.tail512, .loop AvxTail.openBody (.vg .ne),
    .block OpenAvx2.tail512RoundsAndX1hash_2, AvxTail.rest, .block OpenAvx2.tail512Done]
  else seqs [.block OpenSse.tail256, .loop (.block OpenSse.tail256RoundsAndX1hash) (.vg .b),
    .block OpenSse.tail256RoundsAndX1hash_1, .loop (.block OpenSse.tail256Hash) (.vg .b),
    .block OpenSse.tail256Hash_1]

def check (p : Bool) := if p then OpenAvx2.mainLoopDone else OpenSse.tail
def limit (p : Bool) := if p then OpenAvx2.mainLoopDone_1 else OpenSse.tail_1

def nonempty (p : Bool) : Prog I :=
  seqs [.block (limit p), .ite .a (wide p) (arms p), OpenXor.code p, OpenXor.last p]

def code (p : Bool) : Prog I := seqs [.block (check p), .ite (.vg .e) (.block []) (nonempty p)]

def extract : Prog I → Prog I
  | .seq (.ite .be _ large) _ => extract large
  | p@(.seq (.block _) (.ite (.vg .e) _ _)) => p
  | .seq _ next => extract next
  | p => p

theorem code_eq (p : Bool) : extract (if p then openAvx2 else openSse) = code p := by cases p <;> rfl

variable {s u t : S} {b : Buffer} {p : Bool} {st : WideFeed.Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

structure StateAt (p : Bool) (s : S) (b : Buffer) (st : WideFeed.Block) (i : Nat) (kp r0 r1 : Addr)
    (key aad : List VG.Byte) (rest : List Region) : Prop where
  batch : Boundary p s b st i kp r0 r1 key aad rest
  dst : s.vg.gpr .rdi = b.atByte (64*i)
  acc : Acc s (b.openPrefix (64*i) r0 r1 aad)

theorem StateAt.checked (h : StateAt p s b st i kp r0 r1 key aad rest) :
    ∃ u, execBlock I (check p) s = some (u, []) ∧
      I.eval (.vg .e) u = some (decide (b.len = 64*i)) ∧ Buffer.Control s u ∧
      StateAt p u b st i kp r0 r1 key aad rest := by
  have eq : ((s.vg.gpr .rbx &&& s.vg.gpr .rbx) == 0) = decide (b.len = 64*i) := by
    have := h.batch.le
    rw [BitVec.and_self, beq_toNat, h.batch.len]
    simp; omega
  cases p
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    refine ⟨congrArg some eq, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      h.batch.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl, h.dst, h.acc.lt, h.acc.mod⟩

theorem StateAt.tested (h : StateAt p s b st i kp r0 r1 key aad rest) (k : Nat) :
    StateAt p (test s k) b st i kp r0 r1 key aad rest :=
  ⟨h.batch.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl, h.dst, h.acc.lt, h.acc.mod⟩

private theorem empty (h : StateAt p s b st i kp r0 r1 key aad rest) (eq : b.len = 64*i) :
    ∃ t, Runs (Finish.code false p) s t ∧ b.Returned false s t key aad rest := by
  have full : b.full = 64*i := by unfold Buffer.full; omega
  have c : b.Cursor b.full s := by
    rw [full]
    exact ⟨h.batch.src,h.dst,h.batch.len,h.batch.done⟩
  have acc : Acc s (b.accValue false r0 r1 aad) := by
    simp only [Buffer.accValue, Buffer.ciphertext, Bool.false_eq_true, ↓reduceIte, full,
      bytesAt_take _ _ (by omega : 64*i ≤ b.len)]
    exact h.acc
  obtain ⟨t, _, run, ret⟩ := Buffer.finish false p c (by intro; omega) h.batch.frame (by simp) acc
  exact ⟨t, ⟨_, run⟩, ret⟩

/-- Attach the comparison to either branch, and rejoin the generated vector and return blocks. -/
theorem rejoin {take : Bool}
    (flag : I.eval .a (test s (3 * unitBytes p)) = some take)
    (run : Runs (.seq (if take then wide p else arms p) (OpenXor.suffix p)) (test s (3 * unitBytes p)) t) :
    Runs (.seq (nonempty p) (Finish.code false p)) s t := by
  have cmp : execBlock I (limit p) s = some (test s (3 * unitBytes p), []) := by cases p <;> rfl
  obtain ⟨_, ⟨_, e⟩, suffix⟩ := run.split
  obtain ⟨_, vectors, finish⟩ := Runs.split (a := .seq (OpenXor.code p) (OpenXor.last p)) suffix
  refine Runs.seq (Runs.seq ⟨_, Exec.block cmp⟩ (Runs.seq ?_ vectors)) finish
  cases take
  · exact ⟨_, Exec.iteF flag e⟩
  · exact ⟨_, Exec.iteT flag e⟩

theorem small (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    ∃ t, Runs (.seq (nonempty p) (Finish.code false p)) s t ∧ b.Returned false s t key aad rest := by
  have flag := compare s (3 * unitBytes p) (by cases p <;> decide)
  rw [decide_eq_false (Nat.not_lt.mpr bound)] at flag
  have entry := h.batch.open_entry h.dst h.acc bound
  obtain ⟨t, _, e, ret⟩ := Small.OpenTail.dispatch (s := test s (3 * unitBytes p)) p (entry.tested (3 * unitBytes p)) ks bound
  rw [Small.OpenTail.small_eq] at e
  exact ⟨t, rejoin flag ⟨_, e⟩, Small.OpenTail.returned_test ret⟩

theorem through_return (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    ∃ t, Runs (.seq (code p) (Finish.code false p)) s t ∧ b.Returned false s t key aad rest := by
  obtain ⟨u, e, flag, ctrl, a⟩ := h.checked
  have back {t} (ret : b.Returned false u t key aad rest) :=
    ret.before h.batch.frame.stack h.batch.done a.batch.done ctrl
  by_cases eq : b.len = 64*i
  · rw [decide_eq_true eq] at flag
    obtain ⟨t, finish, ret⟩ := empty a eq
    exact ⟨t, Runs.seq ⟨_, Exec.seq (Exec.block e) (Exec.iteT flag (Exec.block rfl))⟩ finish, back ret⟩
  rw [decide_eq_false eq] at flag
  obtain ⟨t, run, ret⟩ := small a ks (by rw [a.batch.len, ← h.batch.len]; exact bound)
  obtain ⟨_, ⟨_, body⟩, finish⟩ := run.split
  exact ⟨t, Runs.seq ⟨_, Exec.seq (Exec.block e) (Exec.iteF flag body)⟩ finish, back ret⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.through_return' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.through_return
