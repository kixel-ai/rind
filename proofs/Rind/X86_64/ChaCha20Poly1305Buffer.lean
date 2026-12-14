module
public import Rind.X86_64.ChaCha20Poly1305Xor
public import Rind.X86_64.ChaCha20Poly1305Poly
public import Rind.ChaCha20Poly1305Mem
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem

/-!
# In-place vector XOR

At the start of a store, the output prefix is complete and its suffix
still holds the input. Reading the next vector therefore reads exactly
the original bytes, even though the two pointers alias.
-/

namespace rind.x86_64.chacha20poly1305asm

structure Buffer where
  mem : Mem
  ptr : Addr
  len : Nat
  ks : List VG.Byte
  bound : len < 2 ^ 64
  enough : len ≤ ks.length

namespace Buffer

def output (b : Buffer) := List.zipWith (· ^^^ ·) (bytesAt b.mem b.ptr b.len) b.ks

theorem length (b : Buffer) : b.output.length = b.len := by
  rw [output, List.length_zipWith, bytesAt_length, min_eq_left b.enough]

def atByte (b : Buffer) (j : Nat) := b.ptr + BitVec.ofNat 64 j

def Done (b : Buffer) (mem : Mem) (j : Nat) := MemOut mem b.mem b.ptr (b.output.take j)

theorem zero (b : Buffer) : b.Done b.mem 0 := by intro x; simp

variable {b : Buffer} {m : Mem} {j n : Nat}

theorem Done.read (h : b.Done m j) (fit : j + n ≤ b.len) :
    bytesAt m (b.atByte j) n = bytesAt b.mem (b.atByte j) n := by
  apply bytesAt_agree
  apply MemOut.agree h
  intro k hk
  have bound := b.bound
  rw [atByte, BitVec.add_assoc, ← BitVec.ofNat_add, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    List.length_take, length]
  omega

theorem chunk (b : Buffer) (fit : j + n ≤ b.len) :
    (b.output.drop j).take n =
      List.zipWith (· ^^^ ·) (bytesAt b.mem (b.atByte j) n) ((b.ks.drop j).take n) := by
  rw [output, List.drop_zipWith, List.take_zipWith, bytesAt_drop _ _ (by omega), bytesAt_take _ _ (by omega)]
  rfl

/-- A vector store extends the exact output prefix and changes nothing else. -/
theorem Done.write (h : b.Done m j) (fit : j + n ≤ b.len)
    (v : BitVec (8 * n)) (val : v.toLEBytes = (b.output.drop j).take n) :
    b.Done (m.writeW (b.atByte j) v) (j + n) := by
  have bound := b.bound
  have step := memOut_write h j n (by rw [List.length_take, length]; omega) v (by omega)
  rw [val, ← List.take_add] at step
  unfold Done atByte Mem.writeW
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  simpa using step

theorem Done.xor (h : b.Done m j) (fit : j + n ≤ b.len)
    (ks : BitVec (8 * n)) (key : ks.toLEBytes = (b.ks.drop j).take n) :
    b.Done (m.writeW (b.atByte j) (ks ^^^ m.readW (b.atByte j) (8 * n))) (j + n) := by
  apply h.write fit
  have read : m.readW (b.atByte j) (8 * n) = m.read (b.atByte j) n := by
    rw [Mem.readW, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    simp
  rw [BitVec.xor_comm, rind.vale.toLEBytes_xor, b.chunk fit, read, read_bytes, key, h.read fit]
  rfl

/-- An in-place cursor, pointing just past the completed prefix. -/
structure Cursor (b : Buffer) (j : Nat) (s : S) : Prop where
  src : s.vg.gpr .rsi = b.atByte j
  dst : s.vg.gpr .rdi = b.atByte j
  len : (s.vg.gpr .rbx).toNat = b.len - j
  done : b.Done s.vg.mem j

theorem Keeps.acc {s t : S} {a : Nat} (f : Keeps s t) (h : Acc s a) : Acc t a := by
  constructor <;> rw [f.regs .r10 (by decide), f.regs .r11 (by decide), f.regs .r12 (by decide)]
  · exact h.lt
  · exact h.mod

theorem Cursor.next {s t : S} (c : b.Cursor j s) (fit : j + n ≤ b.len)
    (src : t.vg.gpr .rsi = s.vg.gpr .rsi + BitVec.ofNat 64 n)
    (dst : t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 n)
    (len : t.vg.gpr .rbx = s.vg.gpr .rbx - BitVec.ofNat 64 n)
    (ks : BitVec (8 * n)) (key : ks.toLEBytes = (b.ks.drop j).take n)
    (mem : t.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) (ks ^^^ s.vg.mem.readW (s.vg.gpr .rsi) (8 * n))) :
    b.Cursor (j + n) t := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    have bound := b.bound
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [src, c.src, atByte, atByte, BitVec.add_assoc, BitVec.ofNat_add]
  · rw [dst, c.dst, atByte, atByte, BitVec.add_assoc, BitVec.ofNat_add]
  · have le : BitVec.ofNat 64 n ≤ s.vg.gpr .rbx := by
      change (BitVec.ofNat 64 n).toNat ≤ (s.vg.gpr .rbx).toNat
      rw [hn, c.len]; omega
    rw [len, BitVec.toNat_sub_of_le le, hn, c.len]; omega
  · rw [mem, c.dst, c.src]
    exact c.done.xor fit ks key

/-- A whole-buffer write permission covers each store, including across address wrap. -/
theorem access {rs : List Region} (h : InRegions rs b.ptr b.len) (fit : j + n ≤ b.len) :
    InRegions rs (b.atByte j) n := by
  obtain ⟨r, hr, bound⟩ := h
  refine inR hr ?_
  unfold Region.Contains at bound
  have eq : b.atByte j - r.base = (b.ptr - r.base) + BitVec.ofNat 64 j := by
    unfold atByte
    bv_omega
  rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  have small := Nat.mod_le ((b.ptr - r.base).toNat + j % 2 ^ 64) (2 ^ 64)
  have h := b.bound
  omega

end Buffer

end rind.x86_64.chacha20poly1305asm
