module
public import Rind.X86_64.ChaCha20Poly1305Previous
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# From a completed batch to either smaller tail

Neither the set of live counter slots nor the number of hash reads is
an input to the preceding batch. Both follow from the buffer cursors,
the previous counter and the two regions supplied by the caller.
-/

namespace rind.x86_64.chacha20poly1305asm

open WideFeed (Block)
open Interleave.Small (Width paired OpenTail)
open Interleave.Small.OpenTail (choose unitBytes width)

/-- The facts at a batch boundary that do not depend on the direction. -/
structure Boundary (p : Bool) (s : S) (b : Buffer) (st : Block) (i : Nat)
    (kp r0 r1 : Addr) (key aad : List VG.Byte) (rest : List Region) : Prop where
  layout : Layout s
  table : Table s b
  frame : b.Frame s kp r0 r1 key aad rest
  prev : Previous p s.vg st i
  sigma : row st 0 = Table.lane 0
  size : st.length = 16
  le : 64*i ≤ b.len
  src : s.vg.gpr .rsi = b.atByte (64*i)
  len : (s.vg.gpr .rbx).toNat = b.len - 64*i
  done : b.Done s.vg.mem (64*i)

variable {s t : S} {p initial : Bool} {b : Buffer} {st : Block} {i j n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region} {d : Width}

namespace Boundary

theorem same (h : Boundary p s b st i kp r0 r1 key aad rest) (keep : Buffer.Control s t)
    (src : t.vg.gpr .rsi = s.vg.gpr .rsi) (len : t.vg.gpr .rbx = s.vg.gpr .rbx)
    (mem : t.vg.mem = s.vg.mem) : Boundary p t b st i kp r0 r1 key aad rest := by
  have done : b.Done t.vg.mem (64*i) := by rw [mem]; exact h.done
  exact ⟨h.layout.after keep, h.table.after keep h.done done, h.frame.after h.done done keep,
    h.prev.after h.layout h.frame.stack keep h.done done, h.sigma, h.size, h.le, src.trans h.src,
    by rw [len]; exact h.len, done⟩

theorem start (h : Boundary p s b st i kp r0 r1 key aad rest) (pair : paired d = p)
    {src : Addr} {a : Nat} (ptr : src = b.atByte j) (fit : j + 16*n ≤ b.len) (acc : Acc s a) :
    Interleave.Small.Init.Start d s st i src r0 r1 a n := by
  subst src
  have k := h.frame.slots
  exact ⟨h.size, h.prev.source h.layout h.table h.sigma pair, Interleave.Small.Init.dest h.layout h.frame d,
    Interleave.Small.Init.apart h.layout h.frame d fit, ⟨by rw [k.r.rbp]; exact k.r,
      k.lo, k.hi, h.table.masks d, Interleave.Small.Init.readable h.frame fit⟩, acc⟩

theorem open_entry (h : Boundary p s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte (64*i)) (acc : Acc s (b.openPrefix (64*i) r0 r1 aad))
    (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    OpenTail.Entry (choose p (s.vg.gpr .rbx).toNat) s b st i kp r0 r1 key aad rest := by
  have pair := (OpenTail.chosen_range p h.len h.le rfl bound).1
  have le := h.le
  exact ⟨h.start pair h.src (by rw [h.len]; omega) acc, ⟨h.src, dst, h.len, h.done⟩,
    le, h.layout.base, h.frame⟩

end Boundary

namespace Interleave.Small.Seal

/-- Bytes outstanding when a seal batch hands off to a tail. -/
def gap (p initial : Bool) : Nat :=
  if p then (if initial then 448 else 480) else (if initial then 192 else 256)

/-- Two counters split ten double rounds between one and two hash rates. -/
structure Queued (p initial : Bool) (s : S) (b : Buffer) (i j : Nat) (r0 r1 : Addr) (aad : List VG.Byte) : Prop where
  dst : s.vg.gpr .rdi = b.atByte j
  bytes : j + gap p initial = 64*i
  acc : Acc s (SealHash.value b r0 r1 aad j)
  cnt : s.vg.gpr .rcx = BitVec.ofNat 64 (gap p initial / 16 - (if p then 20 else 10))
  r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - (gap p initial / 16 - (if p then 20 else 10)))

theorem Queued.entry (q : Queued p initial s b i j r0 r1 aad)
    (h : Boundary p s b st i kp r0 r1 key aad rest) (pair : paired d = p) :
    Entry d initial s b st i j kp r0 r1 key aad rest := by
  have num : gap p initial / 16 - (if p then 20 else 10) = extraCount d initial := by
    subst p; cases d <;> cases initial <;> rfl
  have bytes : j + 16 * pending d initial = 64*i := by
    rw [← q.bytes]
    subst p; cases d <;> cases initial <;> rfl
  exact ⟨h.start pair q.dst (bytes.le.trans h.le) q.acc, by rw [← num]; exact q.cnt,
    by rw [← num]; exact q.r8, h.src, q.dst, h.len, h.done, bytes, h.layout.base, h.frame, h.table.mask h.layout⟩

theorem Queued.finish (q : Queued p initial s b i j r0 r1 aad)
    (h : Boundary p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (bound : (s.vg.gpr .rbx).toNat ≤ 3 * unitBytes p) :
    ∃ t, Runs (.seq (arms p) (SealHash.suffix p)) s t ∧ b.Returned true s t key aad rest :=
  dispatch p (q.entry h (OpenTail.chosen_range p h.len h.le rfl bound).1) ks h.le bound

end Interleave.Small.Seal

end rind.x86_64.chacha20poly1305asm
