module
public import Rind.X86_64.ChaCha20Poly1305OpenXor
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# Buffered vector stores

Before the final loop both backends load four vectors and XOR them
before storing any of them. The pointers stay at the start of the batch.
The immediate displacement, not RSI or RDI, advances between stores.
-/

namespace rind.x86_64.chacha20poly1305asm.Batch

open OpenXor (data width)

/-- RDI stays at byte j and the store displacement advances to o.
RSI and the remaining length may already have advanced in seal. -/
structure At (b : Buffer) (j o : Nat) (s : S) (input : Nat := j) : Prop where
  src : s.vg.gpr .rsi = b.atByte input
  dst : s.vg.gpr .rdi = b.atByte j
  len : (s.vg.gpr .rbx).toNat = b.len - input
  wr : InRegions s.vg.wr b.ptr b.len
  done : b.Done s.vg.mem (j + o)

variable {b : Buffer} {j o n input : Nat} {s t : S} {avx : Bool}

theorem start (c : b.Cursor j s) (wr : InRegions s.vg.wr b.ptr b.len) : At b j 0 s :=
  ⟨c.src, c.dst, c.len, wr, c.done⟩

theorem ea {r : Reg} (ptr : s.vg.gpr r = b.atByte j) (o : Nat) :
    s.vg.ea (m r o) = b.atByte (j + o) := by
  change s.vg.gpr r + BitVec.ofInt 64 ↑o = _
  rw [ptr, BitVec.ofInt_natCast, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, BitVec.add_assoc]

theorem At.read (h : At b j o s input) {k : Nat} (le : j + o ≤ input + k) (fit : input + k + n ≤ b.len)
    (ks : BitVec (8 * n)) (row : ks.toLEBytes = (b.ks.drop (input + k)).take n) :
    (ks ^^^ s.vg.mem.readW (s.vg.ea (m .rsi k)) (8 * n)).toLEBytes = (b.output.drop (input + k)).take n := by
  have read : s.vg.mem.readW (b.atByte (input + k)) (8 * n) = s.vg.mem.read (b.atByte (input + k)) n := by
    rw [Mem.readW, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    simp
  rw [ea h.src, read, BitVec.xor_comm, rind.vale.toLEBytes_xor, read_bytes, row, b.chunk fit]
  have agree : Agree s.vg.mem b.mem (b.atByte (input + k)) n := by
    apply MemOut.agree h.done
    intro i hi
    have bound := b.bound
    rw [Buffer.atByte, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega), List.length_take]
    omega
  rw [bytesAt_agree agree]
  rfl

def store (avx : Bool) (o : Nat) (r : XReg) : Ins :=
  if avx then .vg (.vmovdquStore .l256 (m .rdi o) r) else .vg (.movdquStore (m .rdi o) r)

def stores (avx : Bool) : Nat → List XReg → List Ins
  | _, [] => []
  | o, r :: rs => store avx o r :: stores avx (o + width avx) rs

def Chunks (avx : Bool) (out : List VG.Byte) (j : Nat) (f : XReg → BitVec (8 * width avx)) : Nat → List XReg → Prop
  | _, [] => True
  | o, r :: rs => (f r).toLEBytes = (out.drop (j + o)).take (width avx) ∧
    Chunks avx out j f (o + width avx) rs

private theorem put (avx : Bool) (h : At b j o s input) (r : XReg) (fit : j + o + width avx ≤ b.len) :
    let v := data avx s.vg r
    let mem := s.vg.mem.writeW (b.atByte (j + o)) v
    execBlock I [store avx o r] s = some ({s with vg := s.vg.withMem mem}, [.addr (b.atByte (j + o))]) := by
  have wr := Buffer.access h.wr fit
  cases avx
  · change InRegions _ _ 16 at wr
    simp [execBlock, store, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, State.store128,
      ea h.dst, wr, Rind.X86_64.addrs, VG.X86_64.addrs, data, State.withMem]
    rfl
  · change InRegions _ _ 32 at wr
    simp [execBlock, store, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, State.store256,
      ea h.dst, wr, Rind.X86_64.addrs, VG.X86_64.addrs, data, State.withMem]
    rfl

/-- Consume the prepared rows in order, without re-reading memory between stores. -/
theorem write (h : At b j o s input) (rs : List XReg) (fit : j + o + width avx * rs.length ≤ b.len)
    (rows : Chunks avx b.output j (data avx s.vg) o rs) :
    ∃ t w, execBlock I (stores avx o rs) s = some (t, w) ∧ At b j (o + width avx * rs.length) t input ∧
      Buffer.Keeps s t ∧ t.vg.xmm = s.vg.xmm ∧ t.vg.ymmHi = s.vg.ymmHi := by
  induction rs generalizing s o with
  | nil => exact ⟨s, [], rfl, by simpa using h, .refl _, rfl, rfl⟩
  | cons r rs ih =>
    rw [List.length_cons, Nat.mul_succ] at fit
    rw [Chunks] at rows
    let v := data avx s.vg r
    let mem := s.vg.mem.writeW (b.atByte (j + o)) v
    let u : S := {s with vg := s.vg.withMem mem}
    have next : At b j (o + width avx) u input := by
      refine ⟨h.src, h.dst, h.len, h.wr, ?_⟩
      rw [← Nat.add_assoc]
      exact h.done.write (by omega) v rows.1
    have same : data avx u.vg = data avx s.vg := by cases avx <;> rfl
    obtain ⟨t, _, run, out, keep, lo, hi⟩ := ih next (by omega) (by rw [same]; exact rows.2)
    rw [List.length_cons, Nat.mul_succ, show o + (width avx * rs.length + width avx) =
      o + width avx + width avx * rs.length by omega]
    exact ⟨t, _, execBlock_append_of (put avx h r (by omega)) run, out,
      Buffer.Keeps.trans (s := s) (t := u) ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ keep, lo, hi⟩

end rind.x86_64.chacha20poly1305asm.Batch
