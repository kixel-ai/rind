module
public import Rind.X86_64.ChaCha20Poly1305OpenStores
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# AVX2 open's last two ciphertext blocks

The add reads beyond the written prefix. A group of vector stores
intervenes before the multiply, preserving all three accumulator limbs.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)

variable {s t : S} {b : Buffer} {st : Block} {i j n o k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

private theorem input (h : Batch.At b j o s) (le : o ≤ k) (fit : j+k+16 ≤ b.len) :
    bytesAt s.vg.mem (b.atByte (j+k)) 16 = bytesAt b.mem (b.atByte (j+k)) 16 := by
  apply bytesAt_agree
  apply MemOut.agree h.done
  intro x hx
  have bound := b.bound
  rw [Buffer.atByte, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega),
    List.length_take]
  omega

private theorem update (h : Batch.At b j o s) (le : o ≤ k) (fit : j+k+16 ≤ b.len)
    (aligned : (j+k) % 16 = 0)
    (acc : Acc t ((b.openPrefix (j+k) r0 r1 aad + leNum (bytesAt s.vg.mem (b.atByte (j+k)) 16) +
      2^128) * (r0.toNat + 2^64 * r1.toNat))) : Acc t (b.openPrefix (j+k+16) r0 r1 aad) := by
  rw [input h le fit] at acc
  have z := padBlocks_take_succ (r0.toNat + 2^64 * r1.toNat)
    (padBlocks (r0.toNat + 2^64 * r1.toNat) 0 aad) ((j+k) / 16)
    (bytesAt b.mem b.ptr (j+k+16)) (by rw [bytesAt_length]; omega)
  rw [Nat.mul_succ, show 16 * ((j+k) / 16) = j+k by omega, bytesAt_take _ _ (by omega),
    bytesAt_take _ _ (by omega), bytesAt_drop _ _ (by omega), Nat.add_sub_cancel_left,
    bytesAt_take _ _ (by omega)] at z
  refine ⟨acc.lt, ?_⟩
  rw [Buffer.openPrefix, z, Nat.mod_mod]
  exact acc.mod

structure Scalar (s t : S) : Prop extends Buffer.Control s t where
  src : t.vg.gpr .rsi = s.vg.gpr .rsi
  dst : t.vg.gpr .rdi = s.vg.gpr .rdi
  len : t.vg.gpr .rbx = s.vg.gpr .rbx
  mem : t.vg.mem = s.vg.mem
  loVec : t.vg.xmm = s.vg.xmm
  hiVec : t.vg.ymmHi = s.vg.ymmHi

private theorem scalar (f : Frame s t hashClobbers) (mem : t.vg.mem = s.vg.mem) : Scalar s t :=
  ⟨⟨f.gpr _ (by decide),f.gpr _ (by decide),f.rd,f.wr,congrArg (fun v => v.2.2.2.2.2.2.2) f.others,
    f.lo,congrArg (fun v => v.2.2.2.2.1) f.others⟩,f.gpr _ (by decide),f.gpr _ (by decide),
    f.gpr _ (by decide),mem,f.xmm,congrArg Prod.fst f.others⟩

theorem Scalar.atByte (f : Scalar s t) (h : Batch.At b j o s) : Batch.At b j o t :=
  ⟨f.src.trans h.src,f.dst.trans h.dst,by rw [f.len,h.len],by rw [f.wr]; exact h.wr,
    by rw [f.mem]; exact h.done⟩

theorem Scalar.available (f : Scalar s t) {rs : List Group} (h : Batch.Available true s.vg st i rs) :
    Batch.Available true t.vg st i rs := by
  induction rs generalizing i with
  | nil =>
    intro hi ok
    rw [Small.get, f.loVec, f.hiVec]
    exact h hi ok
  | cons r rs ih =>
    rw [Batch.Available] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hi ok
    rw [Small.get, f.loVec, f.hiVec]
    exact h.1 hi ok

def across (k : Nat) (ops : List Ins) := addAt (m .rsi k) ++ ops ++ mul

theorem hash_across {ops : List Ins} {rs : List Group} (h : Batch.At b j o s) (le : o ≤ k)
    (fit : j+k+16 ≤ b.len) (aligned : (j+k) % 16 = 0)
    (frame : b.Frame s kp r0 r1 key aad rest) (acc : Acc s (b.openPrefix (j+k) r0 r1 aad))
    (stores : ∀ u, Scalar s u → Batch.At b j o u →
      ∃ v w, execBlock I ops u = some (v,w) ∧ Batch.At b j (o+128) v ∧ Buffer.Keeps u v ∧
        Batch.Available true v.vg st i rs) :
    ∃ t w, execBlock I (across k ops) s = some (t,w) ∧ Batch.At b j (o+128) t ∧ Buffer.Control s t ∧
      Batch.Available true t.vg st i rs ∧ Acc t (b.openPrefix (j+k+16) r0 r1 aad) := by
  have ea := Batch.ea h.src k
  have rd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rsi k)) 16 := by
    rw [ea]; exact inRegions_rw (Buffer.access h.wr fit)
  obtain ⟨u, e, a, c, d, mem, f⟩ := addAt_ok s (m .rsi k) (by simp [m]) (by simp [m])
    (by simpa using InRegions.sub rd 0 8 (by decide)) (InRegions.sub rd 8 8 (by decide))
  have fu := scalar (f.mono (by decide)) mem
  obtain ⟨v, _, run, hv, g, rows⟩ := stores u fu (fu.atByte h)
  have ctrl := fu.toControl.trans g.control
  have key := (frame.after h.done hv.done ctrl).slots.r
  obtain ⟨t, last, out, mt, ft⟩ := addMul_ok mul_multiplies s v _ _ _ acc
    ((g.regs _ (by decide)).trans a) ((g.regs _ (by decide)).trans c) ((g.regs _ (by decide)).trans d)
    kp r0 r1 key frame.slots.lo frame.slots.hi
  rw [block16_val, ea] at out
  have post := scalar ft mt
  exact ⟨t, _, execBlock_append_of (execBlock_append_of e run) last, post.atByte hv,
    ctrl.trans post.toControl,post.available rows,update h le fit aligned out⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit
