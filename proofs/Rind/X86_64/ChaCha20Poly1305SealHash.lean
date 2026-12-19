module
public import Rind.X86_64.ChaCha20Poly1305BufferFinish
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)
open rind.chacha20poly1305mem

/-!
# Authenticating the output of seal

The SSE4.1 loop moves both pointers after adding the ciphertext and
before multiplying. The AVX2 loop leaves them in place during both
hashes. Both read the just-written output in the same order.
-/

namespace rind.x86_64.chacha20poly1305asm.SealHash

def value (b : Buffer) (r0 r1 : Addr) (aad : List VG.Byte) (j : Nat) :=
  let r := r0.toNat + 2^64 * r1.toNat
  padBlocks r (padBlocks r 0 aad) (b.output.take j)

def move (advance : Bool) : List Ins :=
  if advance then [.lea .rsi (m .rsi 16), .lea .rdi (m .rdi 16)] else []

def block (advance : Bool) (o : Nat) (product : List Ins := mul) := addAt (m .rdi o) ++ move advance ++ product

def next (advance : Bool) (x : Addr) := if advance then x + 16 else x

/-- The ciphertext block is consumed without changing any vector register. -/
structure Step (advance : Bool) (s t : S) : Prop extends Buffer.Control s t where
  src : t.vg.gpr .rsi = next advance (s.vg.gpr .rsi)
  dst : t.vg.gpr .rdi = next advance (s.vg.gpr .rdi)
  len : t.vg.gpr .rbx = s.vg.gpr .rbx
  cnt : t.vg.gpr .rcx = s.vg.gpr .rcx
  mem : t.vg.mem = s.vg.mem
  xmm : t.vg.xmm = s.vg.xmm
  hi : t.vg.ymmHi = s.vg.ymmHi

variable {b : Buffer} {s t : S} {j n : Nat} {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

theorem bytes (done : b.Done s.vg.mem n) (fit : j + 16 ≤ n) (le : n ≤ b.len) :
    bytesAt s.vg.mem (b.atByte j) 16 = (b.output.drop j).take 16 := by
  have bound := b.bound
  have eq := MemOut.bytes done j 16 (by rw [List.length_take, Buffer.length]; omega)
    (by rw [List.length_take, Buffer.length]; omega)
  rw [List.drop_take, List.take_take, min_eq_left (by omega)] at eq
  exact eq

private theorem update (done : b.Done s.vg.mem n) (fit : j + 16 ≤ n) (le : n ≤ b.len) (aligned : j % 16 = 0)
    (acc : Acc t ((value b r0 r1 aad j + leNum (bytesAt s.vg.mem (b.atByte j) 16) + 2^128) *
      (r0.toNat + 2^64 * r1.toNat))) : Acc t (value b r0 r1 aad (j + 16)) := by
  have z := padBlocks_take_succ (r0.toNat + 2^64 * r1.toNat)
    (padBlocks (r0.toNat + 2^64 * r1.toNat) 0 aad) (j / 16) b.output (by rw [Buffer.length]; omega)
  rw [Nat.mul_succ, show 16 * (j / 16) = j by omega, ← bytes done fit le] at z
  refine ⟨acc.lt, ?_⟩
  rw [value, z, Nat.mod_mod]
  exact acc.mod

private def moved (s : S) (advance : Bool) : S :=
  if advance then {s with vg := (s.vg.setReg .rsi (s.vg.gpr .rsi + 16)).setReg .rdi (s.vg.gpr .rdi + 16)}
  else s

private theorem move_eq (s : S) (a : Bool) :
    execBlock I (move a) s = some (moved s a, []) ∧
      Frame s (moved s a) [.rsi, .rdi] ∧ (moved s a).vg.mem = s.vg.mem ∧
      (moved s a).vg.gpr .rsi = next a (s.vg.gpr .rsi) ∧ (moved s a).vg.gpr .rdi = next a (s.vg.gpr .rdi) := by
  cases a
  · exact ⟨rfl, .refl _ _, rfl, rfl, rfl⟩
  · refine ⟨rfl, ⟨?_, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    intro r hr
    simp only [List.mem_cons, not_or] at hr
    simp [moved, hr.1, hr.2.1]

/-- One generated add and multiply, with the optional intervening LEAs. -/
theorem run {product : List Ins} {trace : Addr → List Leak} (M : Multiplies product trace)
    (advance : Bool) (o : Nat) (ea : s.vg.ea (m .rdi o) = b.atByte j)
    (done : b.Done s.vg.mem n) (fit : j + 16 ≤ n) (le : n ≤ b.len) (aligned : j % 16 = 0)
    (frame : b.Frame s kp r0 r1 key aad rest) (acc : Acc s (value b r0 r1 aad j)) :
    ∃ t w, execBlock I (block advance o product) s = some (t, w) ∧ Step advance s t ∧
      Acc t (value b r0 r1 aad (j+16)) := by
  have rd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi o)) 16 := by
    rw [ea]; exact inRegions_rw (Buffer.access frame.writable (by omega))
  obtain ⟨u, e, a, c, d, mem, f⟩ := addAt_ok s (m .rdi o) (by simp [m]) (by simp [m])
    (by simpa using InRegions.sub rd 0 8 (by decide)) (InRegions.sub rd 8 8 (by decide))
  obtain ⟨step, g, mem', src, dst⟩ := move_eq u advance
  have k := (frame.slots.r.frame f (by decide) mem).frame g (by decide) mem'
  obtain ⟨t, run, out, mt, h⟩ := addMul_ok M s (moved u advance) _ _ _ acc
    ((g.gpr _ (by decide)).trans a) ((g.gpr _ (by decide)).trans c) ((g.gpr _ (by decide)).trans d)
    kp r0 r1 k frame.slots.lo frame.slots.hi
  rw [block16_val, ea] at out
  have all : Frame s t (.rsi :: .rdi :: hashClobbers) :=
    ((f.mono (by decide)).trans (g.mono (by decide))).trans (h.mono (by decide))
  refine ⟨t, _, execBlock_append_of (execBlock_append_of e step) run,
    ⟨⟨all.gpr _ (by decide), all.gpr _ (by decide), all.rd, all.wr,
      congrArg (fun v => v.2.2.2.2.2.2.2) all.others, all.lo, congrArg (fun v => v.2.2.2.2.1) all.others⟩,
      ?_, ?_, all.gpr _ (by decide), all.gpr _ (by decide), mt.trans (mem'.trans mem),
      all.xmm, congrArg Prod.fst all.others⟩, update done fit le aligned out⟩
  · rw [h.gpr _ (by decide), src, f.gpr _ (by decide)]
  · rw [h.gpr _ (by decide), dst, f.gpr _ (by decide)]

end rind.x86_64.chacha20poly1305asm.SealHash

/-- info: 'rind.x86_64.chacha20poly1305asm.SealHash.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.SealHash.run
