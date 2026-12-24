module
public import Rind.X86_64.ChaCha20Ssse3Rounds
public import Rind.ChaCha20Stream
@[expose] public section

/-! The four sets of unpack instructions transpose the lanes back into
RFC 8439 rows. The first row of each block replaces one spill slot. -/

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
set_option pp.deepTerms false

theorem unpackLo (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpcklqdq (ofDwords a b c d) (ofDwords e f g h) = ofDwords a b e f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [XBinOp.eval, qword, ofDwords, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem unpackHi (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpckhqdq (ofDwords a b c d) (ofDwords e f g h) = ofDwords c d g h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [XBinOp.eval, qword, ofDwords, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem unpackDLo (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpckldq (ofDwords a b c d) (ofDwords e f g h) = ofDwords a e b f := by
  simp only [XBinOp.eval, dword_W0, dword_W1]

theorem unpackDHi (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpckhdq (ofDwords a b c d) (ofDwords e f g h) = ofDwords c g d h := by
  simp only [XBinOp.eval, dword_W2, dword_W3]

/-- Accessible aligned 16-byte cells of the scratch area. -/
structure Slots (g : State) : Prop where
  base : g.gpr .rcx = g.gpr .rsp + 256
  aligned : ∀ d : Addr, d.toNat % 16 = 0 → (g.gpr .rsp + d).toNat % 16 = 0
  read : ∀ d : Addr, d.toNat ≤ 304 → InRegions (g.rd ++ g.wr) (g.gpr .rsp + d) 16
  write : ∀ d : Addr, d.toNat ≤ 304 → InRegions g.wr (g.gpr .rsp + d) 16

/-- Cells 4 to 19 hold the original sixteen columns. -/
def Saved (g : State) (p : Nat → V) : Prop :=
  ∀ d : Addr, 64 ≤ d.toNat ∧ d.toNat ≤ 304 ∧ d.toNat % 16 = 0 →
    g.mem.readW (g.gpr .rsp + d) 128 = p (d.toNat / 16 - 4)

theorem skip_base (sp j : Addr) (h : Sep 16 0 j) (mm : Mem) (v : V) :
    (mm.writeW sp v).readW (sp+j) 128 = mm.readW (sp+j) 128 := by
  simpa only [add_zero] using skip_slot sp 0 j h mm v

/-- Run a sequence of loads and stores with constant frame displacements. -/
syntax "frame_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| frame_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 4000000 }) (disch := first | assumption | decide | unfold chacha20poly1305asm.Sep; decide)
      only [$xs,*, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs,
      VG.X86_64.exec, XOp.exec, Option.map_some, Rind.X86_64.Mem.ea, State.ea, m, x,
      bin, ofInt_lit, Int.reduceNeg, Int.reduceAdd, Int.reduceMod, Int.reduceToNat, Int.reducePow,
      BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, add_zero,
      xmm_setXmm, mem_setXmm, rd_setXmm, wr_setXmm, gpr_setXmm, syms_setXmm, withMem_setXmm,
      withMem_withMem, gpr_withMem, mem_withMem, rd_withMem, wr_withMem, syms_withMem, xmm_withMem,
      store128_ok, store128_setXmm, store128_withMem, State.load128, skip_slot, skip_base,
      readW_writeW_128, movdqa_eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
      eq_self_iff_true, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil,
      List.nil_append, List.cons_append])

/-- Row k of block i, after feed-forward. -/
def streamRow (f : Four) (i k : Nat) : V := chacha20poly1305asm.row (chacha20stream.keyBlock (f i)) k

def outputMem (g : State) (f : Four) : Mem :=
  save4 g.mem (g.gpr .rsp) (streamRow f 0 0) (streamRow f 1 0) (streamRow f 2 0) (streamRow f 3 0)

def outputReg (f : Four) : XReg → Option V
  | .xmm12 => some (streamRow f 0 1) | .xmm4 => some (streamRow f 0 2) | .xmm0 => some (streamRow f 0 3)
  | .xmm13 => some (streamRow f 1 1) | .xmm5 => some (streamRow f 1 2) | .xmm1 => some (streamRow f 1 3)
  | .xmm10 => some (streamRow f 2 1) | .xmm14 => some (streamRow f 2 2) | .xmm8 => some (streamRow f 2 3)
  | .xmm15 => some (streamRow f 3 1) | .xmm9 => some (streamRow f 3 2) | .xmm3 => some (streamRow f 3 3)
  | _ => none

def compareLen (g : State) (n : Addr) : State :=
  let a := g.gpr .rdx
  arithFlags g (a - n) (a.toNat < n.toNat) (subOverflow a n (a - n))

theorem finish_run (s : S) (f : Four) (hf : ∀ i, (f i).length = 16) (hs : Slots s.vg)
    (saved : Saved s.vg (packed f))
    (hw : Working s.vg (packed fun i => chacha20.innerBlock^[10] (f i))) :
    ∃ regs tr, execBlock I finish s = some
      ({s with vg := compareLen {s.vg with xmm := regs, mem := outputMem s.vg f} 256}, tr) ∧
      ∀ r v, outputReg f r = some v → regs r = v := by
  obtain ⟨tmp, hx⟩ := hw.regs
  unfold Saved at saved
  have al := hs.aligned 0 (by decide)
  have wr := hs.write 0 (by decide)
  simp only [add_zero] at al wr
  have done (g : State) (t : List Leak)
      (hv : ∀ r v, outputReg f r = some v → g.xmm r = v)
      (hy : g.ymmHi = s.vg.ymmHi) (hz : g.zmmHi = s.vg.zmmHi)
      (hn : novec g = novec (s.vg.withMem (outputMem s.vg f))) :
      ∃ regs tr, (some (({s with vg := g} : S), t)).bind
        (fun q => (execBlock I [cmpLen 256] q.1).map fun z => (z.1, q.2 ++ z.2)) =
        some ({s with vg := compareLen {s.vg with xmm := regs, mem := outputMem s.vg f} 256}, tr) ∧
        ∀ r v, outputReg f r = some v → regs r = v := by
    have eq : g = {s.vg with xmm := g.xmm, mem := outputMem s.vg f} := eq_of_vec rfl hy hz hn
    refine ⟨g.xmm, t ++ [], ?_, hv⟩
    conv => lhs; rw [eq]
    rfl
  unfold finish
  simp only [execBlock_append (M := I) (b := [cmpLen 256])]
  conv => enter [1, regs, 1, tr, 1, 1, 1]; rw [execBlock_acc]
  frame_run [addRow, transpose, hs.base, hs.aligned, hs.read, hs.write, al, wr, saved, hx, hw.hi, hw.last, work]
  apply done
  · intro r v h
    cases r <;> simp only [outputReg, Option.some.injEq, reduceCtorEq] at h
    all_goals subst v
    all_goals
      simp (disch := decide) only [xmm_setXmm, xmm_withMem, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_eq_ofNat, hw.hi, hw.last, packed,
        paddd_W, unpackLo, unpackHi, unpackDLo, unpackDHi, streamRow, chacha20poly1305asm.row,
        Nat.reduceMul, Nat.reduceAdd, chacha20stream.keyBlock_get _ (hf _)]
  · simp only [ymmHi_setXmm, ymmHi_withMem]
  · simp only [zmmHi_setXmm, zmmHi_withMem]
  · simp (disch := decide) only [novec_setXmm, ← BitVec.ofNat_eq_ofNat, outputMem, save4, packed, paddd_W, unpackLo, unpackHi,
      unpackDLo, unpackDHi, streamRow, chacha20poly1305asm.row, Nat.reduceMul, Nat.reduceAdd,
      chacha20stream.keyBlock_get _ (hf _)]

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.finish_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.finish_run
