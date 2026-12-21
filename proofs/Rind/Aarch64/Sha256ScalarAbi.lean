module
public import Rind.Aarch64.Sha256ScalarBlock
@[expose] public section

/-! The scalar routine saves x19–x30, plus the digest address and
one-past-end pointer, in a 128-byte frame above the four spill slots. -/

open VG VG.AArch64 Rind.AArch64.Sha256Scalar rind.aarch64.asm
open rind.aarch64.sha256hw (words8)

namespace rind.aarch64.sha256Scalar

set_option maxRecDepth 10000

def fp (s : S) := s.vg.sp - 128
def base (s : S) := s.vg.syms Rind.AArch64.Sha256Hw.kName
def data (s : S) (i : Nat) := s.vg.gpr .x1 + BitVec.ofNat 64 (64 * i)
def blocks (s : S) := (s.vg.gpr .x2).toNat

/-- Frame contents which must survive every block. -/
structure Saved (s : S) (m : Mem) : Prop where
  savedFp : m.read (sha256Scalar.fp s + 0) 8 = s.x29
  lr : m.read (sha256Scalar.fp s + 8) 8 = s.vg.gpr .x30
  x19 : m.read (sha256Scalar.fp s + 16) 8 = s.vg.gpr .x19
  x20 : m.read (sha256Scalar.fp s + 24) 8 = s.vg.gpr .x20
  x21 : m.read (sha256Scalar.fp s + 32) 8 = s.vg.gpr .x21
  x22 : m.read (sha256Scalar.fp s + 40) 8 = s.vg.gpr .x22
  x23 : m.read (sha256Scalar.fp s + 48) 8 = s.vg.gpr .x23
  x24 : m.read (sha256Scalar.fp s + 56) 8 = s.vg.gpr .x24
  x25 : m.read (sha256Scalar.fp s + 64) 8 = s.vg.gpr .x25
  x26 : m.read (sha256Scalar.fp s + 72) 8 = s.vg.gpr .x26
  x27 : m.read (sha256Scalar.fp s + 80) 8 = s.vg.gpr .x27
  x28 : m.read (sha256Scalar.fp s + 88) 8 = s.vg.gpr .x28
  p : m.read (sha256Scalar.fp s + 96) 8 = s.vg.gpr .x0
  last : m.read (sha256Scalar.fp s + 104) 8 = data s (blocks s)

theorem Saved.keep {s : S} {m m' : Mem} (a : Saved s m)
    (h : ∀ i : Addr, i.toNat ≤ 104 → m'.read (fp s + i) 8 = m.read (fp s + i) 8) : Saved s m' := by
  constructor <;> rw [h _ (by decide)]
  exacts [a.savedFp, a.lr, a.x19, a.x20, a.x21, a.x22, a.x23, a.x24, a.x25, a.x26, a.x27, a.x28, a.p, a.last]

private def changeSp (g : VG.AArch64.State) (a : Addr) := {g with sp := a}
private theorem fold_sp (g : VG.AArch64.State) (a : Addr) :
    {g with sp := a} = changeSp g a := rfl

private theorem sp_sp (g : VG.AArch64.State) (a : Addr) : (changeSp g a).sp = a := rfl
private theorem rd_sp (g : VG.AArch64.State) (a : Addr) : (changeSp g a).rd = g.rd := rfl
private theorem wr_sp (g : VG.AArch64.State) (a : Addr) : (changeSp g a).wr = g.wr := rfl
private theorem mem_sp (g : VG.AArch64.State) (a : Addr) : (changeSp g a).mem = g.mem := rfl
private theorem gpr_sp (g : VG.AArch64.State) (a : Addr) : (changeSp g a).gpr = g.gpr := rfl
private theorem syms_sp (g : VG.AArch64.State) (a : Addr) : (changeSp g a).syms = g.syms := rfl

private def spills (s : S) : Mem :=
  let m := s.vg.mem.write (fp s + 0) 8 (s.x29)
  let m := m.write (fp s + 8) 8 (s.vg.gpr .x30)
  let m := m.write (fp s + 16) 8 (s.vg.gpr .x19)
  let m := m.write (fp s + 24) 8 (s.vg.gpr .x20)
  let m := m.write (fp s + 32) 8 (s.vg.gpr .x21)
  let m := m.write (fp s + 40) 8 (s.vg.gpr .x22)
  let m := m.write (fp s + 48) 8 (s.vg.gpr .x23)
  let m := m.write (fp s + 56) 8 (s.vg.gpr .x24)
  let m := m.write (fp s + 64) 8 (s.vg.gpr .x25)
  let m := m.write (fp s + 72) 8 (s.vg.gpr .x26)
  let m := m.write (fp s + 80) 8 (s.vg.gpr .x27)
  let m := m.write (fp s + 88) 8 (s.vg.gpr .x28)
  m

private def save (s : S) : Mem :=
  let m := (spills s).write (fp s + 96) 8 (s.vg.gpr .x0)
  let m := m.write (fp s + 104) 8 (data s (blocks s))
  m

private theorem saved (s : S) : Saved s (save s) := by
  constructor <;> simp (disch := decide) only [save, spills, other_read, rind.asm.read_write8]

private theorem save_other (s : S) (x : Addr) (hx : ¬(x - fp s).toNat < 128) : save s x = s.vg.mem x := by
  have diff (i : Addr) (hi : i.toNat ≤ 104) : ¬(x - (fp s + i)).toNat < 8 := by bv_omega
  unfold save spills
  repeat rw [Mem.write_apply (diff _ (by decide))]

private theorem spills_other (s : S) (x : Addr) (hx : ¬(x - fp s).toNat < 128) :
    spills s x = s.vg.mem x := by
  have diff (i : Addr) (hi : i.toNat ≤ 104) : ¬(x - (fp s + i)).toNat < 8 := by bv_omega
  unfold spills
  repeat rw [Mem.write_apply (diff _ (by decide))]

private theorem v_sp (g : VG.AArch64.State) (a : Addr) : (changeSp g a).v = g.v := rfl

/-- The saved end address is computed modulo 2^64. -/
private theorem end_addr (s : S) :
    s.vg.gpr .x1 + (s.vg.gpr .x2 <<< 6) = data s (blocks s) := by
  unfold data blocks
  rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

def prologueTrace (f p : Addr) : List Leak :=
  ((List.range 12).map fun j => Leak.addr (f + BitVec.ofNat 64 (8*j))) ++
  ((List.range 8).map fun j => Leak.addr (ptr p j)) ++ [.addr (f+96), .addr (f+104)]

structure Entered (s u : S) : Prop where
  saved : Saved s u.vg.mem
  mem : ∀ x, ¬(x - fp s).toNat < 128 → u.vg.mem x = s.vg.mem x
  hash : digest u (alloc 0) = words8 s.vg.mem (s.vg.gpr .x0)
  next : u.vg.gpr .x1 = s.vg.gpr .x1
  const : u.vg.gpr .x30 = base s
  frame : u.x29 = fp s
  stack : u.vg.sp = fp s - 16
  v : u.vg.v = s.vg.v
  rest : others u.vg = others s.vg

theorem aligned (s : S) (h : s.vg.sp.toNat % 16 = 0) : (fp s).toNat % 16 = 0 := by
  unfold fp
  simp only [BitVec.toNat_sub, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 1200000 in
theorem prologue_ok (s : S) (ha : s.vg.sp.toNat % 16 = 0)
    (hf : InRegions s.vg.wr (fp s) 128) (hw : InRegions s.vg.wr (s.vg.gpr .x0) 32)
    (sep : Mem.Sep (s.vg.gpr .x0) 32 (fp s) 128) :
    ∃ u, execBlock I prologue s = some (u, prologueTrace (fp s) (s.vg.gpr .x0)) ∧ Entered s u := by
  have hfp : s.vg.sp - 128 = fp s := rfl
  simp only [BitVec.ofNat_eq_ofNat] at hfp
  have halign := aligned s ha
  have w0 : InRegions s.vg.wr (fp s) 8 := by simpa using InRegions.sub hf 0 8 (by decide)
  have w1 := InRegions.sub hf 8 8 (by decide)
  have w2 := InRegions.sub hf 16 8 (by decide)
  have w3 := InRegions.sub hf 24 8 (by decide)
  have w4 := InRegions.sub hf 32 8 (by decide)
  have w5 := InRegions.sub hf 40 8 (by decide)
  have w6 := InRegions.sub hf 48 8 (by decide)
  have w7 := InRegions.sub hf 56 8 (by decide)
  have w8 := InRegions.sub hf 64 8 (by decide)
  have w9 := InRegions.sub hf 72 8 (by decide)
  have w10 := InRegions.sub hf 80 8 (by decide)
  have w11 := InRegions.sub hf 88 8 (by decide)
  have w12 := InRegions.sub hf 96 8 (by decide)
  have w13 := InRegions.sub hf 104 8 (by decide)
  have r0 := readable (InRegions.sub hw 0 4 (by decide)) s.vg.rd
  have r1 := readable (InRegions.sub hw 4 4 (by decide)) s.vg.rd
  have r2 := readable (InRegions.sub hw 8 4 (by decide)) s.vg.rd
  have r3 := readable (InRegions.sub hw 12 4 (by decide)) s.vg.rd
  have r4 := readable (InRegions.sub hw 16 4 (by decide)) s.vg.rd
  have r5 := readable (InRegions.sub hw 20 4 (by decide)) s.vg.rd
  have r6 := readable (InRegions.sub hw 24 4 (by decide)) s.vg.rd
  have r7 := readable (InRegions.sub hw 28 4 (by decide)) s.vg.rd
  have rd (j : Nat) (hj : j ≤ 28) :
      (spills s).read (s.vg.gpr .x0 + BitVec.ofNat 64 j) 4 = s.vg.mem.read (s.vg.gpr .x0 + BitVec.ofNat 64 j) 4 := by
    apply Mem.read_congr
    intro i hi
    apply spills_other
    apply sep
    rw [add_ofNat, Mem.sub_ofNat_toNat _ (by omega)]; omega
  have fold : spills s = spills s := rfl
  conv_lhs at fold => unfold spills; simp only [BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  apply ex_of_eq
  · rw [execBlock_acc, prologue]
    have store (g : VG.AArch64.State) (a : Addr) (v : BitVec 64) :
        g.store a 8 v = (if InRegions g.wr a 8 then some (setMem g (g.mem.write a 8 v)) else none) := rfl
    a64_run [fold, store, State.load, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
      r0, r1, r2, r3, r4, r5, r6, r7, Rind.AArch64.loadPairW, guard, pure, bind, Option.bind, VG.AArch64.State.read,
      Bool.true_eq, Bool.not_true, Bool.false_eq_true, not_false_eq_true, or_true, true_or, narrow,
      not_true_eq_false, false_or, Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.aligned,
      show (Rind.AArch64.FrameBase.sp == .fp) = false by decide,
      show (Rind.AArch64.FrameBase.fp == .fp) = true by decide, Bool.true_or, Bool.false_or,
      beq_self_eq_true, Size.bytes, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
      BitVec.reduceAdd, ha, hfp, halign, fold_sp, sp_sp, rd_sp, wr_sp, mem_sp, gpr_sp, syms_sp,
      show (0 : Fin 64).val = 0 by rfl,
      show (2 : Fin 64).val = 2 by rfl,
      show (4 : Fin 64).val = 4 by rfl,
      show (6 : Fin 64).val = 6 by rfl,
      show (8 : Fin 64).val = 8 by rfl,
      show (10 : Fin 64).val = 10 by rfl,
      show (12 : Fin 64).val = 12 by rfl,
      show ∀ g m, (setMem g m).syms = g.syms from fun _ _ => rfl]
    rfl
  · simp only [prologueTrace, show List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] from rfl,
      show List.range 8 = [0,1,2,3,4,5,6,7] from rfl, ptr, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.reduceMul,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · have hs := saved s
    have ho := save_other s
    simp only [save, ← end_addr, BitVec.ofNat_eq_ofNat] at hs ho
    constructor
    · simp only [mem_setMem]
      exact hs
    · simp only [mem_setMem]
      exact ho
    · simp (disch := decide) only [digest_zero, word, gpr_setMem, gpr_write, gpr_write_w,
        reduceCtorEq, ↓reduceIte, narrow, rd]
      rfl
    · simp only [gpr_setMem, gpr_write, gpr_write_w, reduceCtorEq, ↓reduceIte]
    · simp only [gpr_setMem, gpr_write, ↓reduceIte, base]
    · rfl
    · simp only [sp_write, sp_setMem]; rfl
    · simp only [v_setMem, v_sp, v_write]
    · simp only [others_setMem, others_write]
      simp only [others, setMem, changeSp]

def epilogueTrace (f : Addr) : List Leak :=
  ((List.range 10).map fun i => Leak.addr (f + BitVec.ofNat 64 (8*(i+2)))) ++ [.addr f, .addr (f+8)]

theorem epilogue_ok (s u : S) (ha : s.vg.sp.toNat % 16 = 0)
    (hf : InRegions u.vg.wr (fp s) 128) (hs : Saved s u.vg.mem)
    (hfp : u.x29 = fp s) (hsp : u.vg.sp = fp s - 16) (hv : u.vg.v = s.vg.v) :
    ∃ v, execBlock I epilogue u = some (v, epilogueTrace (fp s)) ∧
      v.vg.mem = u.vg.mem ∧ abiPreserved s.vg v.vg ∧ v.x29 = s.x29 := by
  have halign := aligned s ha
  have addsp : u.vg.sp + 16 = fp s := by rw [hsp, BitVec.sub_add_cancel]
  have restore : fp s + 128 = s.vg.sp := by rw [fp, BitVec.sub_add_cancel]
  have r0 : InRegions (u.vg.rd ++ u.vg.wr) (fp s) 8 :=
    readable (by simpa using InRegions.sub hf 0 8 (by decide)) _
  have r1 := readable (InRegions.sub hf 8 8 (by decide)) u.vg.rd
  have r2 := readable (InRegions.sub hf 16 8 (by decide)) u.vg.rd
  have r3 := readable (InRegions.sub hf 24 8 (by decide)) u.vg.rd
  have r4 := readable (InRegions.sub hf 32 8 (by decide)) u.vg.rd
  have r5 := readable (InRegions.sub hf 40 8 (by decide)) u.vg.rd
  have r6 := readable (InRegions.sub hf 48 8 (by decide)) u.vg.rd
  have r7 := readable (InRegions.sub hf 56 8 (by decide)) u.vg.rd
  have r8 := readable (InRegions.sub hf 64 8 (by decide)) u.vg.rd
  have r9 := readable (InRegions.sub hf 72 8 (by decide)) u.vg.rd
  have r10 := readable (InRegions.sub hf 80 8 (by decide)) u.vg.rd
  have r11 := readable (InRegions.sub hf 88 8 (by decide)) u.vg.rd
  obtain ⟨f, lr, a, b, c, d, e, g, i, j, k, l, _, _⟩ := hs
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at f
  simp only [BitVec.ofNat_eq_ofNat] at lr a b c d e g i j k l addsp restore
  apply ex_of_eq
  · rw [execBlock_acc, epilogue]
    a64_run [State.load, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.aligned,
      show (Rind.AArch64.FrameBase.fp == .fp) = true by decide, Bool.true_or,
      BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, hfp, halign, addsp, restore,
      fold_sp, sp_sp, rd_sp, wr_sp, mem_sp, gpr_sp, f, lr, a, b, c, d, e, g, i, j, k, l,
      show (2 : Fin 64).val = 2 by rfl, show (4 : Fin 64).val = 4 by rfl,
      show (6 : Fin 64).val = 6 by rfl, show (8 : Fin 64).val = 8 by rfl, show (10 : Fin 64).val = 10 by rfl]
    rfl
  · rfl
  · refine ⟨rfl, ⟨?_, rfl, ?_⟩, rfl⟩
    · intro r hr
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro r _
      exact congrArg (fun v => (v r).extractLsb' 0 64) hv

end rind.aarch64.sha256Scalar
