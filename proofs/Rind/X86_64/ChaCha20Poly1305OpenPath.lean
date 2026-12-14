module
public import Rind.X86_64.ChaCha20Poly1305Scratch
public import Rind.X86_64.ChaCha20Poly1305StreamRows
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open rind.spec.chacha20stream (ksOf keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Open from tail entry to the first XOR

The incoming accumulator covers AAD and all previous batches. The tail
adds the remaining whole ciphertext blocks before the first XOR. Only
the final byte loop authenticates the partial block.
-/

namespace rind.x86_64.chacha20poly1305asm

namespace Buffer

def openPrefix (b : Buffer) (j : Nat) (r0 r1 : Addr) (aad : List VG.Byte) :=
  let r := r0.toNat + 2 ^ 64 * r1.toNat
  padBlocks r (padBlocks r 0 aad) (bytesAt b.mem b.ptr j)

theorem open_hash {b : Buffer} {s : S} {i : Nat} (c : b.Cursor (64 * i) s) (le : 64 * i ≤ b.len)
    (r0 r1 : Addr) (aad : List VG.Byte) :
    Interleave.hashed s (s.vg.gpr .rsi) r0 r1 (b.openPrefix (64 * i) r0 r1 aad) ((s.vg.gpr .rbx).toNat / 16) =
      b.accValue false r0 r1 aad := by
  have eq : 64 * i + 16 * ((b.len - 64 * i) / 16) = b.full := by unfold full; omega
  have bound := b.whole
  simp only [Interleave.hashed, c.src, c.len, openPrefix, accValue, ciphertext, Bool.false_eq_true, ↓reduceIte]
  rw [c.done.read (by omega), ← padBlocks_append _ (4 * i) _ _ _ (by rw [bytesAt_length]; omega),
    atByte, ← bytesAt_add, eq, bytesAt_take _ _ (by omega)]

end Buffer

namespace Interleave.Small.OpenTail

open WideFeed (Block)

variable {s u : S} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

/-- Dispatch supplies the previous counter, key and stack layout, and access to the original input. -/
structure Entry (q : OpenTail) (s : S) (b : Buffer) (st : Block) (i : Nat)
    (kp r0 r1 : Addr) (key aad : List VG.Byte) (rest : List Region) : Prop where
  start : Init.Start (width q) s st i (s.vg.gpr .rsi) r0 r1 (b.openPrefix (64 * i) r0 r1 aad) ((s.vg.gpr .rbx).toNat / 16)
  cursor : b.Cursor (64 * i) s
  le : 64 * i ≤ b.len
  base : (s.vg.gpr .rbp - s.vg.gpr .rsp).toNat ≤ 32
  frame : b.Frame s kp r0 r1 key aad rest

/-- Ready to XOR with the complete whole-block hash, even if this tail saved several counters. -/
theorem fed {q : OpenTail} (h : Entry q s b st i kp r0 r1 key aad rest)
    (bound : range (s.vg.gpr .rbx).toNat q) :
    ∃ u w, Exec I (.seq (.block (Init.setup (width q))) (code q)) s w u ∧
      Blocks (width q) u.vg st i keyBlock ∧ Buffer.Scratch s u ∧
      (b.refresh s u).Cursor (64 * i) u ∧ Acc u ((b.refresh s u).accValue false r0 r1 aad) := by
  obtain ⟨u, _, run, ready⟩ := path q h.start bound
  have scratch := ready.scratch h.base
  have acc := ready.acc
  rw [Buffer.open_hash h.cursor h.le] at acc
  refine ⟨u, _, run, ready.blocks, scratch,
    ⟨(ready.keep _ (by decide)).trans h.cursor.src, ready.dst.trans h.cursor.dst, ?_,
      h.cursor.done.refresh h.frame.stack scratch⟩, ?_⟩
  · rw [ready.keep .rbx (by decide)]; exact h.cursor.len
  · rw [Buffer.accValue, Buffer.refresh_ct h.frame.stack]; exact acc

end Interleave.Small.OpenTail

end rind.x86_64.chacha20poly1305asm

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.fed' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail.fed
