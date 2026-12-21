module
public import Rind.X86_64.ChaCha20Poly1305SealStore
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# One seal iteration through its final multiply

A 32-byte store authenticates two consecutive blocks. No input from
the overwritten prefix is needed again. The hash leaves the keystream
for all following iterations intact.
-/

namespace rind.x86_64.chacha20poly1305asm.SealHash

def Mode.hash (d : Mode) (product : List Ins := Rind.X86_64.PolyHashAd.mul) :=
  if d.wide then block false 0 product ++ block false 16 product else block d.later 0 product

def Mode.body (d : Mode) := d.store ++ d.hash

variable {d : Mode} {b : Buffer} {s u t : S} {j : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

private theorem twice (f : Step false s u) (g : Step false u t) : Step false s t :=
  ⟨f.toControl.trans g.toControl, g.src.trans f.src, g.dst.trans f.dst, g.len.trans f.len, g.cnt.trans f.cnt,
    g.mem.trans f.mem, g.xmm.trans f.xmm, g.hi.trans f.hi⟩

theorem hashes {product : List Ins} {trace : Addr → List Leak} (M : Multiplies product trace)
    {n : Nat} (d : Mode) (dst : s.vg.gpr .rdi = b.atByte j)
    (done : b.Done s.vg.mem n) (endAt : j+d.size ≤ n) (le : n ≤ b.len) (aligned : j % 16 = 0)
    (frame : b.Frame s kp r0 r1 key aad rest) (acc : Acc s (value b r0 r1 aad j)) :
    ∃ t w, execBlock I (d.hash product) s = some (t,w) ∧ Step d.later s t ∧ Acc t (value b r0 r1 aad (j+d.size)) := by
  have ea : s.vg.ea (m .rdi 0) = b.atByte j := (BitVec.add_zero _).trans dst
  have fit : j + 16 ≤ j + d.size := by cases d <;> simp [Mode.size, Mode.wide, OpenXor.width]
  obtain ⟨u, _, e, f, out⟩ := run M d.later 0 ea done (fit.trans endAt) le aligned frame acc
  cases d
  · exact ⟨u, _, e, f, out⟩
  · have done' : b.Done u.vg.mem n := by rw [f.mem]; exact done
    have ea' : u.vg.ea (m .rdi 16) = b.atByte (j+16) := by
      change u.vg.gpr .rdi + 16 = _
      rw [f.dst]
      change s.vg.gpr .rdi + 16 = _
      rw [dst, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    obtain ⟨t, _, e', g, last⟩ := run M false 16 ea' done' endAt le (by omega)
      (frame.after done done' f.toControl) out
    exact ⟨t, _, execBlock_append_of e e', twice f g, last⟩
  · exact ⟨u, _, e, f, out⟩

/-- After hashing, only the AVX2 output cursor still needs its increment. -/
structure Hashed (d : Mode) (b : Buffer) (j : Nat) (s t : S) : Prop extends Buffer.Control s t where
  src : t.vg.gpr .rsi = b.atByte (j+d.size)
  dst : t.vg.gpr .rdi = if d.later then b.atByte (j+d.size) else b.atByte j
  len : (t.vg.gpr .rbx).toNat = b.len - (j+d.size)
  done : b.Done t.vg.mem (j+d.size)
  left : Left d s t

theorem step (d : Mode) (c : b.Cursor j s) (fit : j+d.size ≤ b.len) (aligned : j % 16 = 0)
    (frame : b.Frame s kp r0 r1 key aad rest) (acc : Acc s (value b r0 r1 aad j))
    (row : (d.row s.vg).toLEBytes = (b.ks.drop j).take d.size) :
    ∃ t w, execBlock I d.body s = some (t,w) ∧ Hashed d b j s t ∧ Acc t (value b r0 r1 aad (j+d.size)) := by
  obtain ⟨u, _, e, f, done, len⟩ := store c frame.writable fit row
  have keep := f.toKeeps.control
  obtain ⟨t, _, run, g, out⟩ := hashes mul_multiplies d (f.dst.trans c.dst) done le_rfl fit aligned
    (frame.after c.done done keep) (f.toKeeps.acc acc)
  refine ⟨t, _, execBlock_append_of e run, ⟨keep.trans g.toControl, ?_, ?_, by rw [g.len]; exact len,
    by rw [g.mem]; exact done, ?_⟩, out⟩
  · rw [g.src, f.src, c.src, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, ← BitVec.add_assoc]
    cases d <;> rfl
  · rw [g.dst, f.dst, c.dst, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, ← BitVec.add_assoc]
    cases d <;> rfl
  · intro r ne other
    rw [g.xmm, g.hi]
    exact f.left r ne other

end rind.x86_64.chacha20poly1305asm.SealHash

/-- info: 'rind.x86_64.chacha20poly1305asm.SealHash.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.SealHash.step
