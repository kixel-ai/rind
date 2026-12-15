module
public import Rind.X86_64.VpaesBlock
@[expose] public section

/-!
# In-place vpaes modes

The Rust wrappers pass equal input and output pointers. After their
subtraction RSI is zero. Every store replaces the next input block,
leaving earlier outputs and all later inputs intact.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

structure Mode extends Cipher where
  n : Nat
  input : Nat → Quad32
  iv : Quad32

def Mode.buf (m : Mode) (i : Nat) := m.start.vg.gpr .rdi + shiftIndex i
def Mode.ivPtr (m : Mode) := m.start.vg.gpr .r8

structure Mode.Valid (m : Mode) (dec : Bool) : Prop extends m.toCipher.Valid dec where
  inplace : m.start.vg.gpr .rsi = m.start.vg.gpr .rdi
  keyPtr : m.start.vg.gpr .rcx = m.ptr
  bound : 16 * m.n < 2 ^ 63
  read : ∀ i < m.n, m.start.vg.mem.readW (m.buf i) 128 = m.input i
  write : ∀ i < m.n, InRegions m.stack.wr (m.buf i) 16
  sep : ∀ i < m.n, Region.Disjoint ⟨m.buf i, 16⟩ m.stack.slot
  ivRead : m.start.vg.load128 m.ivPtr = some m.iv

structure Mode.Output (m : Mode) (out : Nat → Quad32) (s : State) : Prop where
  keep : saved s = saved m.start
  stack : m.stack.At s
  frame : Frame m.changes m.start.vg.mem s.vg.mem
  result : ∀ i < m.n, s.vg.mem.readW (m.buf i) 128 = out i

def Blocks (b : Mode) (out : Nat → Quad32) (i : Nat) (mem : VG.Mem) :=
  ∀ j < b.n, mem.readW (b.buf j) 128 = if j < i then out j else b.input j

structure Walk (b : Mode) (dec : Bool) (out : Nat → Quad32) (i : Nat) (s : State) : Prop where
  valid : b.Valid dec
  live : Live b.toCipher dec s
  blocks : Blocks b out i s.vg.mem
  src : s.vg.gpr .rdi = b.buf i
  dst : s.vg.gpr .rsi = 0
  iv : s.vg.gpr .r8 = b.ivPtr

variable {b : Mode} {dec : Bool} {out : Nat → Quad32} {i j : Nat} {s t : State}
  {mem mem' : VG.Mem}

theorem Mode.Valid.initial (h : b.Valid dec) (out : Nat → Quad32) :
    Blocks b out 0 b.start.vg.mem := by
  intro j hj
  simpa using h.read j hj

theorem Blocks.scratch (h : Blocks b out i mem) (v : b.Valid dec)
    (hf : Frame [b.stack.slot] mem mem') : Blocks b out i mem' := by
  intro j hj
  rw [hf.readW (Region.contains_self _ 16) (by simpa using v.sep j hj) (by decide), h j hj]

theorem Blocks.put (h : Blocks b out i mem) (v : b.Valid dec) (hi : i < b.n) :
    Blocks b out (i+1) (mem.writeW (b.buf i) (out i)) := by
  intro j hj
  by_cases he : j = i
  · subst j
    rw [ite_eq_left (by omega)]
    exact VG.Mem.readW_writeW_self _ _ 16 _ (by decide)
  have := v.bound
  rw [VG.Mem.readW_writeW_sep (row_separate _ (by omega) (by omega) he) (by decide), h j hj]
  split_ifs <;> first | rfl | omega

theorem Walk.after (h : Walk b dec out i s) (r : Returned b.toCipher dec s t) : Walk b dec out i t :=
  ⟨h.valid, r.toLive, h.blocks.scratch h.valid r.scratch, r.src.trans h.src, r.dst.trans h.dst, r.iv.trans h.iv⟩

theorem Walk.write (h : Walk b dec out i s) (hj : j < b.n) : InRegions s.vg.wr (b.buf j) 16 := by
  obtain ⟨r, hr, hc⟩ := h.valid.write _ hj
  rw [h.live.stack.wr]
  exact ⟨r, List.mem_cons_of_mem _ hr, hc⟩

theorem Walk.load (h : Walk b dec out i s) (hj : j < b.n) (hle : i ≤ j) :
    s.vg.load128 (b.buf j) = some (b.input j) := by
  obtain ⟨r, hr, hc⟩ := h.write hj
  rw [VG.X86_64.State.load128, ite_eq_left ⟨r, List.mem_append_right _ hr, hc⟩,
    h.blocks j hj, ite_eq_right (by omega)]

theorem Walk.put (h : Walk b dec out i s) (hj : j < b.n)
    (hf : Frame b.changes b.start.vg.mem mem) :
    Frame b.changes b.start.vg.mem (mem.writeW (b.buf j) (out j)) := by
  obtain ⟨r, hr, hc⟩ := h.valid.write _ hj
  exact hf.writeW (List.mem_cons_of_mem _ hr) _ hc

theorem Walk.finish (h : Walk b dec out b.n s) : b.Output out s :=
  ⟨h.live.keep, h.live.stack, h.live.frame, fun j hj => (h.blocks j hj).trans (ite_eq_left hj)⟩

theorem Mode.buf_zero (b : Mode) : b.buf 0 = b.start.vg.gpr .rdi := by simp [Mode.buf, shiftIndex]

theorem Mode.next (b : Mode) (i : Nat) : b.buf i + 16 = b.buf (i+1) := by
  rw [Mode.buf, Mode.buf, shiftIndex, shiftIndex, BitVec.add_assoc, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  rfl

theorem Walk.dest (h : Walk b dec out i s) : s.vg.ea (indexed .rsi .rdi 0) = b.buf i := by
  change s.vg.gpr .rsi + s.vg.gpr .rdi * 1#64 + 0#64 = _
  simp [h.src, h.dst]

theorem Walk.source (h : Walk b dec out i s) (hi : i < b.n) :
    s.vg.load128 (s.vg.ea (m .rdi 0)) = some (b.input i) := by
  change s.vg.load128 (s.vg.gpr .rdi + 0#64) = _
  rw [h.src, BitVec.add_zero]
  exact h.load hi le_rfl

theorem sub_nat {k d : Nat} (h : d ≤ k) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 d = BitVec.ofNat 64 (k-d) := by
  conv_lhs => lhs; rw [show k = (k-d)+d by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end Rind.X86_64.Vpaes
