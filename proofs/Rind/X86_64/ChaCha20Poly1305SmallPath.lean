module
public import Rind.X86_64.ChaCha20Poly1305TailStart
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.spec.chacha20stream (keyBlock)
open Rind.X86_64.ChaCha20Poly1305 (seqs)

/-!
# From the tail dispatch to the first XOR

Seal hashes the previous batch, which is 192 or 256 bytes on SSE4.1
and 448 or 480 on AVX2. Open hashes the whole input blocks. Both
directions leave the next keystream blocks and preserve memory outside
the counter slots, including the input for XOR.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small

open WideFeed (Block)
open Init (Start Unchanged)

variable {d : Width} {s t u : S} {st : Block} {i a : Nat} {r0 r1 : Addr}

/-- The effect of a tail up to the XOR, including the exact hash prefix and output cursor. -/
structure Ready (d : Width) (s u : S) (st : Block) (i : Nat) (src r0 r1 : Addr) (a n : Nat) (dst : Addr) : Prop where
  blocks : Blocks d u.vg st i keyBlock
  acc : Acc u (hashed s src r0 r1 a n)
  dst : u.vg.gpr .rdi = dst
  keep : ∀ r ∉ Reg.rcx :: .r8 :: .rdi :: hashClobbers, u.vg.gpr r = s.vg.gpr r
  data : novec u.vg = novec (mix u {s with vg := s.vg.withMem u.vg.mem}).vg
  lo : u.lo = s.lo
  k : u.k = s.k
  mem : Unchanged d s.vg (groups d) s.vg.mem u.vg.mem

private theorem ready {src dst : Addr} {n : Nat} (blocks : Blocks d u.vg st i keyBlock)
    (acc : Acc u (hashed t src r0 r1 a n)) (ptr : u.vg.gpr .rdi = dst)
    (keep : ∀ r ∉ Reg.rcx :: .r8 :: .rdi :: hashClobbers, u.vg.gpr r = t.vg.gpr r)
    (f : Preserved t u) (gpr : t.vg.gpr = s.vg.gpr) (hash : hashed t src r0 r1 a n = hashed s src r0 r1 a n)
    (eq : novec t.vg = novec (s.vg.withMem t.vg.mem)) (lo : t.lo = s.lo) (k : t.k = s.k)
    (mem : Unchanged d s.vg (groups d) s.vg.mem t.vg.mem) : Ready d s u st i src r0 r1 a n dst := by
  have same : u.vg.mem = t.vg.mem := by have h := congrArg State.mem f.data; exact h
  rw [hash] at acc
  refine ⟨blocks, acc, ptr, ?_, f.data.trans ?_, f.lo.trans lo, f.k.trans k, ?_⟩
  · rw [gpr] at keep; exact keep
  · rw [same]
    have h := congrArg (fun g => novec (mix u {t with vg := g}).vg) eq
    exact h
  · rw [same]; exact mem

namespace Seal

/-- Extra blocks after the ten mandatory rounds, in the initial or subsequent batch. -/
def extraCount (d : Width) (initial : Bool) : Nat :=
  if paired d then (if initial then 8 else 10) else (if initial then 2 else 6)

def pending (d : Width) (initial : Bool) := rate d * 10 + extraCount d initial

example (d : Width) (b : Bool) : 16 * pending d b =
    if paired d then (if b then 448 else 480) else (if b then 192 else 256) := by
  cases d <;> cases b <;> rfl

theorem path (initial : Bool) (h : Start d s st i (s.vg.gpr .rdi) r0 r1 a (pending d initial))
    (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 (extraCount d initial))
    (r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - extraCount d initial)) :
    let n := pending d initial
    ∃ u w, Exec I (seqs [.block (Init.setup d), .loop (schedule d s r0 r1 a).outer .ge,
      .block (feedCode d)]) s w u ∧
      Ready d s u st i (s.vg.gpr .rdi) r0 r1 a n (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * n)) := by
  intro n
  obtain ⟨t, _, e, iv, kt, ac, gpr, hash, eq, lo, k, mem⟩ := Init.start h
  rw [← gpr] at kt cnt r8
  have b : 1 ≤ extraCount d initial ∧ extraCount d initial ≤ 10 := by
    cases d <;> cases initial <;> decide
  obtain ⟨u, _, run, out, frame, keep, ptr, acc⟩ := through_feed iv kt ac b cnt r8
  rw [gpr] at ptr acc
  exact ⟨u, _, Exec.seq (Exec.block e) run, ready out acc ptr keep frame gpr hash eq lo k mem⟩

end Seal

/-- Open's two ways of locating the next ciphertext block. -/
inductive OpenTail
  | indexed (d : Indexed.Tail)
  | cursor (d : Cursor.Tail)

namespace OpenTail

def width : OpenTail → Width
  | .indexed q => Indexed.width q
  | .cursor q => Cursor.width q

def range (n : Nat) : OpenTail → Prop
  | .indexed q => n ≤ Indexed.upper q
  | .cursor q => Cursor.lower q < n ∧ n ≤ Cursor.lower q + 128

def code : OpenTail → Prog I
  | .indexed q => seqs [.block (Indexed.prepare q), Indexed.hashLoop q, .block (feedCode (Indexed.width q))]
  | .cursor q => seqs [.block (Cursor.prepare q ++ Cursor.adjust q),
      seqs [.loop (Cursor.body q) (.vg .ne), .block (Cursor.reset q), Cursor.remaining],
      .block (feedCode (Cursor.width q))]

private theorem loop (q : OpenTail) (iv : Input (width q) t st i)
    (k : Setup (width q) t (t.vg.gpr .rsi) r0 r1 ((t.vg.gpr .rbx).toNat / 16)) (acc : Acc t a)
    (bound : range (t.vg.gpr .rbx).toNat q) :
    ∃ u w, Exec I (code q) t w u ∧ Opened (width q) t u st i r0 r1 a := by
  cases q with
  | indexed q => exact Indexed.through_feed (d := q) iv k acc bound
  | cursor q => exact Cursor.through_feed (d := q) iv k acc bound.1 bound.2

theorem path (q : OpenTail) (h : Start (width q) s st i (s.vg.gpr .rsi) r0 r1 a ((s.vg.gpr .rbx).toNat / 16))
    (bound : range (s.vg.gpr .rbx).toNat q) :
    ∃ u w, Exec I (.seq (.block (Init.setup (width q))) (code q)) s w u ∧
      Ready (width q) s u st i (s.vg.gpr .rsi) r0 r1 a ((s.vg.gpr .rbx).toNat / 16) (s.vg.gpr .rdi) := by
  obtain ⟨t, _, e, iv, kt, ac, gpr, hash, eq, lo, k, mem⟩ := Init.start h
  rw [← gpr] at kt bound
  obtain ⟨u, _, run, out⟩ := loop q iv kt ac bound
  have acc := out.acc
  rw [gpr] at acc
  refine ⟨u, _, Exec.seq (Exec.block e) run, ready out.blocks acc ?_ ?_ out.frame gpr hash eq lo k mem⟩
  · exact (out.keep .rdi (by decide)).trans (congrFun gpr _)
  · intro r hr
    apply out.keep
    simp only [List.mem_cons, not_or] at hr ⊢
    exact ⟨hr.1, hr.2.1, hr.2.2.2⟩

end OpenTail

end rind.x86_64.chacha20poly1305asm.Interleave.Small

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.path' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.path

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.path' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.path
