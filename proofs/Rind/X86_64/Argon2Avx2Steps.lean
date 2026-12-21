module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Asm
public import Rind.Argon2Avx2.Block
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Avx2 rind.x86_64.asm
open Rind.Argon2.Avx2
namespace rind.x86_64.argon2avx2asm

/-- Trace independence is checked separately for the whole program. -/
def Steps (p : Prog I) (s t : S) := ∃ tr, Exec I p s tr t

theorem Steps.seq {p q : Prog I} {s t u : S} (h : Steps p s t) (k : Steps q t u) :
    Steps (.seq p q) s u := by
  obtain ⟨_, hp⟩ := h
  obtain ⟨_, hq⟩ := k
  exact ⟨_, .seq hp hq⟩

def Block (is : List Ins) (s t : S) := ∃ tr, execBlock I is s = some (t, tr)

theorem Block.steps {is : List Ins} {s t : S} (h : Block is s t) :
    Steps (.block is) s t := by
  obtain ⟨tr, ht⟩ := h
  exact ⟨tr, .block ht⟩

theorem Block.append {is js : List Ins} {s t u : S} (h : Block is s t) (k : Block js t u) :
    Block (is ++ js) s u := by
  obtain ⟨tr, ht⟩ := h
  obtain ⟨tr', ht'⟩ := k
  exact ⟨tr ++ tr', by rw [execBlock_append, ht, Option.bind_some, ht', Option.map_some]⟩

theorem single {i : Ins} {s t : S} (h : Rind.X86_64.exec i s = some t) :
    Block [i] s t := by
  exact ⟨_, by rw [execBlock_acc, execAcc_cons, h, execAcc_nil]⟩

def put (s : S) (r : XReg) (x : Vector) : S :=
  {s with vg := s.vg.setV .l256 r (x.extractLsb' 0 128) (x.extractLsb' 128 128)}

theorem join (x : Vector) : x.extractLsb' 128 128 ++ x.extractLsb' 0 128 = x := by
  bv_decide

theorem read_put (s : S) (r q : XReg) (x : Vector) :
    (put s r x).vg.ymm q = if q = r then x else s.vg.ymm q := by
  by_cases h : q = r <;> simp [put, VG.X86_64.State.setV, VG.X86_64.State.ymm, h, join]

def write (s : S) (a : Addr) (x : Vector) : S := {s with vg := setMem s.vg (s.vg.mem.writeW a x)}

def Readable (s : S) (a : Addr) := InRegions (s.vg.rd ++ s.vg.wr) a 32
def Writable (s : S) (a : Addr) := InRegions s.vg.wr a 32

theorem Writable.read {s : S} {a : Addr} (h : Writable s a) : Readable s a := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem load_step (s : S) (r : XReg) (b : Reg) (d : Int) (a : Addr)
    (ea : s.vg.ea (mi b d) = a) (aligned : a.toNat % 32 = 0) (perm : Readable s a) :
    Block [vm r b d] s (put s r (s.vg.mem.readW a 256)) := by
  apply single
  unfold Readable at perm
  simp only [vm, smi, Rind.X86_64.exec, Rind.X86_64.Mem.ea, ea, aligned, ↓reduceIte,
    VG.X86_64.State.load256, perm, Option.map_some, put]

theorem store_step (s : S) (r : XReg) (b : Reg) (d : Int) (a : Addr)
    (ea : s.vg.ea (mi b d) = a) (aligned : a.toNat % 32 = 0) (perm : Writable s a) :
    Block [vs b d r] s (write s a (s.vg.ymm r)) := by
  apply single
  unfold Writable at perm
  simp only [vs, Rind.X86_64.exec, ea, aligned, ↓reduceIte, VG.X86_64.State.store256,
    perm, Option.map_some, write, setMem]

theorem xor_step (s : S) (dst src : XReg) (b : Reg) (j : Nat) (a : Addr)
    (ea : s.vg.ea (mi b (32 * (j : Int))) = a) (perm : Readable s a) :
    Block [xorMem dst src b j] s
      (put s dst (s.vg.ymm src ^^^ s.vg.mem.readW a 256)) := by
  apply single
  unfold Readable at perm
  simp [xorMem, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.State.load256, ea, perm, put,
    VBinOp.sse, XBinOp.eval, VG.X86_64.State.ymm, VG.X86_64.State.lane,
    BitVec.extractLsb'_xor]
  congr 1 <;> bv_decide

def zero (s : S) : S := {s with vg := (arithFlags s.vg (0#32) false false).setReg32 .rax 0}

theorem reset (s : S) : Steps (.block resetIndex) s (zero s) := by
  apply Block.steps
  apply single
  simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu32, readSrc32, Option.bind_some,
    BitVec.xor_self, Option.map_some, zero]
  rfl

def testMode (s : S) : S := {s with vg := arithFlags s.vg (s.vg.gpr .rcx) false false}

theorem test_step (s : S) :
    Block [.vg (.alu .test .rcx (.reg .rcx))] s (testMode s) := by
  apply single
  simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, Option.bind_some,
    BitVec.and_self, Option.map_some, testMode]

theorem aligned_ptr (a : Addr) (i : Nat) (ha : a.toNat % 32 = 0) :
    (ptr a i).toNat % 32 = 0 := by
  rw [ptr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ea_ptr (s : S) (b : Reg) (a : Addr) (i j : Nat)
    (hb : s.vg.gpr b = a) (hi : s.vg.gpr .rax = BitVec.ofNat 64 (32 * i)) :
    s.vg.ea (mi b (32 * (j : Int))) = ptr a (i + j) := by
  simp [VG.X86_64.State.ea, mi, hb, hi, ptr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
    BitVec.ofInt_mul, BitVec.ofInt_natCast]

theorem read_write (s : S) (a : Addr) (i j : Nat) (hi : i < 64) (hj : j < 64) (x : Vector) :
    (write s (ptr a i) x).vg.mem.readW (ptr a j) 256 =
      if j = i then x else s.vg.mem.readW (ptr a j) 256 := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    exact Mem.readW_writeW_self _ _ 32 x (by decide)
  · rw [ite_eq_right h]
    exact readW_writeW_apart _ a (32*i) (32*j) x 256 (by omega) (by decide)
      (by decide) (by omega) (by omega)

/-- The only changing scalar register in all four loops is the byte index.
The two masks survive both register schedules. -/
structure Fixed (s t : S) : Prop where
  regs : ∀ r, r ≠ .rax → t.vg.gpr r = s.vg.gpr r
  wr : t.vg.wr = s.vg.wr
  rd : t.vg.rd = s.vg.rd
  lo : t.lo = s.lo
  mxcsr : t.vg.mxcsr = s.vg.mxcsr
  m24 : t.vg.ymm .xmm10 = s.vg.ymm .xmm10
  m16 : t.vg.ymm .xmm11 = s.vg.ymm .xmm11

theorem Fixed.refl (s : S) : Fixed s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fixed.trans {s t u : S} (h : Fixed s t) (k : Fixed t u) : Fixed s u :=
  ⟨fun r ne => (k.regs r ne).trans (h.regs r ne), k.wr.trans h.wr, k.rd.trans h.rd,
    k.lo.trans h.lo, k.mxcsr.trans h.mxcsr, k.m24.trans h.m24, k.m16.trans h.m16⟩

theorem zero_fixed (s : S) : Fixed s (zero s) :=
  ⟨fun _ h => ite_eq_right h, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Scalar increment and the loop-closing comparison, with their real flags. -/
def advance (s : S) (d n : BitVec 64) : S :=
  let a := s.vg.gpr .rax
  let i := a + d
  let g := (arithFlags s.vg i (2^64 ≤ a.toNat + d.toNat) (addOverflow a d i)).setReg .rax i
  {s with vg := arithFlags g (i - n) (i.toNat < n.toNat) (subOverflow i n (i - n))}

theorem advance_fixed (s : S) (d n : BitVec 64) : Fixed s (advance s d n) :=
  ⟨fun _ h => ite_eq_right h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem advance_step (s : S) (d n : Int) :
    Block [add .rax d, cmp .rax n] s
      (advance s ((BitVec.ofInt 32 d).signExtend 64) ((BitVec.ofInt 32 n).signExtend 64)) := by
  refine ⟨[], ?_⟩
  rfl

theorem index_next (s : S) (d n i : Nat) (hi : s.vg.gpr .rax = BitVec.ofNat 64 (d*i)) :
    (advance s (BitVec.ofNat 64 d) (BitVec.ofNat 64 (d*n))).vg.gpr .rax =
      BitVec.ofNat 64 (d*(i+1)) := by
  change s.vg.gpr .rax + BitVec.ofNat 64 d = _
  rw [hi, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]

theorem again (s : S) (d n i : Nat) (hd : 0 < d) (hi : i < n) (hn : d*n < 2^64)
    (idx : s.vg.gpr .rax = BitVec.ofNat 64 (d*i)) :
    I.eval (.vg .ne) (advance s (BitVec.ofNat 64 d) (BitVec.ofNat 64 (d*n))) =
      some (decide (i + 1 < n)) := by
  have h := index_next s d n i idx
  change s.vg.gpr .rax + BitVec.ofNat 64 d = _ at h
  change some (!(s.vg.gpr .rax + BitVec.ofNat 64 d - BitVec.ofNat 64 (d*n) == 0)) = _
  rw [h]
  have hle := Nat.mul_le_mul_left d hi
  have he : BitVec.ofNat 64 (d*(i+1)) = BitVec.ofNat 64 (d*n) ↔ i+1 = n := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (lt_of_le_of_lt hle hn), Nat.mul_right_inj (Nat.ne_of_gt hd)]
  have sub (a b : Addr) : (a - b == 0) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor <;> intro h <;> bv_omega
  rw [sub]
  rw [Option.some.injEq, Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, he,
    decide_eq_true_eq]
  omega

end rind.x86_64.argon2avx2asm
