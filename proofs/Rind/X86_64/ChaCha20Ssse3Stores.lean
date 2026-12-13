module
public import Rind.X86_64.ChaCha20Ssse3Core

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

/-! The four exits use the same four scratch registers. First load a block,
then XOR its rows, then either store it or exchange it for the next input.
The two interleaved schedules move different pointers between pairs. -/

def Steps (is : List Ins) (s u : S) : Prop := ∃ t, execBlock I is s = some (u,t)

theorem Steps.append {a b : List Ins} {s v u : S} (ha : Steps a s v) (hb : Steps b v u) :
    Steps (a ++ b) s u := by
  obtain ⟨t,ha⟩ := ha
  obtain ⟨w,hb⟩ := hb
  exact ⟨t ++ w, by rw [execBlock_append, ha]; simp only [Option.bind_some, hb, Option.map_some]⟩

structure Quad where
  a : V
  b : V
  c : V
  d : V

def Quad.read (mem : Mem) (p : Addr) : Quad :=
  ⟨mem.readW p 128, mem.readW (p+16) 128, mem.readW (p+32) 128, mem.readW (p+48) 128⟩

def Quad.write (q : Quad) (mem : Mem) (p : Addr) : Mem := save4 mem p q.a q.b q.c q.d

def Quad.xor (q k : Quad) : Quad := ⟨q.a ^^^ k.a, q.b ^^^ k.b, q.c ^^^ k.c, q.d ^^^ k.d⟩

def scratch (s : S) : Quad := ⟨s.vg.xmm .xmm6, s.vg.xmm .xmm11, s.vg.xmm .xmm2, s.vg.xmm .xmm7⟩

def put (s : S) (q : Quad) : S :=
  {s with vg := (((s.vg.setXmm .xmm6 q.a).setXmm .xmm11 q.b).setXmm .xmm2 q.c).setXmm .xmm7 q.d}

theorem scratch_put (s : S) (q : Quad) : scratch (put s q) = q := rfl

theorem in_sub {rs : List Region} {p : Addr} {n : Nat} (h : InRegions rs p n) (d : Addr)
    {k : Nat} (hk : d.toNat + k ≤ n) : InRegions rs (p+d) k := by
  obtain ⟨r,hr,hw⟩ := h
  refine ⟨r,hr,?_⟩
  unfold Region.Contains at *
  rw [show p+d-r.base = (p-r.base)+d by bv_omega, BitVec.toNat_add]
  have := Nat.mod_le ((p-r.base).toNat + d.toNat) (2^64)
  omega

theorem readable {g : State} {p : Addr} {n : Nat} (h : InRegions g.wr p n) :
    InRegions (g.rd ++ g.wr) p n := by
  obtain ⟨r,hr,hw⟩ := h
  exact ⟨r,List.mem_append_right _ hr,hw⟩

def loads := [load .xmm6 0, load .xmm11 16, load .xmm2 32, load .xmm7 48]

theorem loads_run (s : S) (p : Addr) (hi : s.vg.gpr .rsi = p) (hw : InRegions s.vg.wr p 64) :
    Steps loads s (put s (Quad.read s.vg.mem p)) := by
  have rd := @readable s.vg _ _ hw
  have r0 := in_sub rd 0 (k := 16) (by decide)
  rw [add_zero] at r0
  unfold Steps
  simp only [execBlock_acc]
  frame_run [loads, load, hi, r0, in_sub rd]
  exact ⟨_, rfl⟩

def sources (g : State) (off : Int) (b c d : XReg) : Quad :=
  ⟨g.mem.readW (g.gpr .rsp + BitVec.ofInt 64 off) 128, g.xmm b, g.xmm c, g.xmm d⟩

theorem xor_run (s : S) (off : Int) (b c d : XReg)
    (hb : b ≠ .xmm6) (hc : c ≠ .xmm6 ∧ c ≠ .xmm11) (hd : d ≠ .xmm6 ∧ d ≠ .xmm11 ∧ d ≠ .xmm2)
    (al : (s.vg.gpr .rsp + BitVec.ofInt 64 off).toNat % 16 = 0)
    (rd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsp + BitVec.ofInt 64 off) 16) :
    Steps (xorBlock off b c d) s (put s ((scratch s).xor (sources s.vg off b c d))) := by
  unfold Steps
  simp only [execBlock_acc]
  simp only [xorBlock, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec,
    Rind.X86_64.Mem.ea, State.ea, m, x, bin, XOp.exec, State.load128, al, rd, ↓reduceIte,
    Option.map_some, xmm_setXmm, hb, hc.1, hc.2, hd.1, hd.2.1, hd.2.2, reduceCtorEq]
  exact ⟨_, rfl⟩

def written (s : S) (p : Addr) : S :=
  {s with vg := s.vg.withMem ((scratch s).write s.vg.mem p)}

theorem stores_run (s : S) (p : Addr) (off : Int) (ho : off = 0 ∨ off = 64)
    (dst : s.vg.gpr .rdi + BitVec.ofInt 64 off = p) (hw : InRegions s.vg.wr p 64) :
    Steps (writeBlock off) s (written s p) := by
  have wr0 := in_sub hw 0 (k := 16) (by decide)
  rw [add_zero] at wr0
  have wr (i : Addr) (hi : i.toNat + 16 ≤ 64) := in_sub hw i hi
  have wr1 := wr 16 (by decide)
  have wr2 := wr 32 (by decide)
  have wr3 := wr 48 (by decide)
  rw [← dst] at wr0 wr1 wr2 wr3 ⊢
  rcases ho with rfl | rfl <;>
    simp only [ofInt_lit, Int.reduceMod, Int.reducePow, Int.reduceToNat, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero, add_zero, BitVec.add_assoc, BitVec.reduceAdd] at wr0 wr1 wr2 wr3 ⊢ <;>
    unfold Steps <;> simp only [execBlock_acc] <;> frame_run [writeBlock, store, wr0, wr1, wr2, wr3] <;>
    simp only [written, Quad.write, scratch, save4, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] <;> exact ⟨_, rfl⟩

/-- In the second exchange RSI has already advanced to the next pair.
RDI catches up just before the final load. -/
def exchange (odd : Bool) : List Ins :=
  if odd then
    [store .xmm6 64, load .xmm6 0, store .xmm11 80, load .xmm11 16,
     store .xmm2 96, load .xmm2 32, store .xmm7 112, advance .rdi 128, load .xmm7 48]
  else nextBlock false

def moved (s : S) (r : Reg) (n : Addr) : S := {s with vg := s.vg.setReg r (s.vg.gpr r + n)}

def exchanged (s : S) (p : Addr) (odd : Bool) : S :=
  let u := put (written s p) (Quad.read s.vg.mem (p+64))
  if odd then moved u .rdi 128 else u

set_option maxHeartbeats 800000 in
theorem exchange_run (s : S) (odd : Bool) (p : Addr)
    (dst : p = s.vg.gpr .rdi + (if odd then 64 else 0))
    (src : s.vg.gpr .rsi = s.vg.gpr .rdi + (if odd then 128 else 0))
    (hw : InRegions s.vg.wr p 128) : Steps (exchange odd) s (exchanged s p odd) := by
  have rd := @readable s.vg _ _ hw
  have w0 := in_sub hw 0 (k := 16) (by decide)
  have w1 := in_sub hw 16 (k := 16) (by decide)
  have w2 := in_sub hw 32 (k := 16) (by decide)
  have w3 := in_sub hw 48 (k := 16) (by decide)
  have r0 := in_sub rd 64 (k := 16) (by decide)
  have r1 := in_sub rd 80 (k := 16) (by decide)
  have r2 := in_sub rd 96 (k := 16) (by decide)
  have r3 := in_sub rd 112 (k := 16) (by decide)
  subst p
  cases odd <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, add_zero, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at src w0 w1 w2 w3 r0 r1 r2 r3 ⊢ <;>
    unfold Steps <;> simp only [execBlock_acc] <;>
    frame_run [exchange, nextBlock, Bool.false_eq_true, store, load, advance, src,
      w0,w1,w2,w3,r0,r1,r2,r3, gpr_setReg, mem_setReg, rd_setReg, wr_setReg] <;>
    simp only [exchanged, moved, put, written, Quad.write, Quad.read, scratch, save4,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, rfl⟩

theorem advance_run (s : S) (r : Reg) (hr : r ≠ .rsp) :
    Steps [advance r 128] s (moved s r 128) := by
  unfold Steps
  simp only [execBlock_acc]
  frame_run [advance, hr]
  exact ⟨_, rfl⟩

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.exchange_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.exchange_run
