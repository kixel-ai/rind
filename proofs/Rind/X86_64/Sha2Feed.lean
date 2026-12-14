module
public import Rind.X86_64.Sha2ScalarLoop
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # SHA-2's feed-forward and outer loop comparison -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def snapshot (n : Nat) (mem : Mem) (a : Addr) :=
  (List.range 8).map fun i => mem.readW (atWord a n i) n

def writeBack (n : Nat) (mem : Mem) (a : Addr) (H : List (BitVec n)) : Nat → Mem
  | 0 => mem
  | i+1 => (writeBack n mem a H i).writeW (atWord a n i) H[i]!

def stateRegion (a : Addr) (n : Nat) : Region := ⟨a, 8*(n/8)⟩

theorem writeBack_ok {n : Nat} (hn : n = 32 ∨ n = 64) (mem : Mem) (a : Addr) (H : List (BitVec n))
    (j : Nat) (hj : j ≤ 8) :
    VG.Frame [stateRegion a n] mem (writeBack n mem a H j) ∧
    ∀ i < j, (writeBack n mem a H j).readW (atWord a n i) n = H[i]! := by
  induction j with
  | zero => exact ⟨VG.Frame.refl _ _, by simp⟩
  | succ j ih =>
    obtain ⟨frame, stored⟩ := ih (by omega)
    rw [writeBack]
    constructor
    · apply frame.writeW (List.mem_singleton_self _)
      rcases hn with rfl | rfl <;>
        simp only [stateRegion, Region.Contains, atWord, Offset.add_sub_cancel_left, BitVec.toNat_ofNat,
          Nat.reduceDiv] <;> omega
    intro i hi
    by_cases e : i = j
    · subst i
      rcases hn with rfl | rfl
      · exact Mem.readW_writeW_self32 ..
      · exact Mem.readW_writeW_self64 ..
    rw [readW_writeW_disj, stored i (by omega)]
    rcases hn with rfl | rfl <;>
      simp only [atWord, Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reduceDiv] <;>
      omega

def metadata (p : Path) (sp : Addr) (i : Nat) := sp + BitVec.ofNat 64 (16*p.bytes+i)

def advance (p : Path) (a : Addr) := a + BitVec.ofNat 64 (16*p.bytes)

def result (p : Path) (s : S) : List (BitVec (8*p.bytes)) :=
  match p with
  | .scalar256 => entering 32 s 0
  | .scalar512 => entering 64 s 0
  | .ssse3 | .avx => vectorWorking s 0

def accumulated (p : Path) (s : S) (a : Addr) :=
  List.zipWith (· + ·) (result p s) (snapshot (8*p.bytes) s.vg.mem a)

structure FeedData (p : Path) (s : S) (a stop : Addr) : Prop where
  state : ∀ i < 8, InRegions s.vg.wr (atWord a (8*p.bytes) i) p.bytes
  addr : InRegions (s.vg.rd ++ s.vg.wr) (metadata p (s.vg.gpr .rsp) 0) 8
  limit : InRegions (s.vg.rd ++ s.vg.wr) (metadata p (s.vg.gpr .rsp) 16) 8
  ptr : s.vg.mem.readW (metadata p (s.vg.gpr .rsp) 0) 64 = a
  last : s.vg.mem.readW (metadata p (s.vg.gpr .rsp) 16) 64 = stop

structure Fed (p : Path) (s u : S) (a stop : Addr) : Prop where
  sum : working (8*p.bytes) u 0 = accumulated p s a
  mem : u.vg.mem = writeBack (8*p.bytes) s.vg.mem a (working (8*p.bytes) u 0) 8
  next : u.vg.gpr .rsi = advance p (s.vg.gpr .rsi)
  test : I.eval (.vg .b) u = some (decide ((advance p (s.vg.gpr .rsi)).toNat < stop.toNat))
  stack : u.vg.gpr .rsp = s.vg.gpr .rsp
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  sym : u.vg.syms = s.vg.syms
  lo : u.lo = s.lo
  mask : u.vg.xmm = s.vg.xmm

def feedLeaks (p : Path) (sp a : Addr) :=
  let state := (List.range 8).map fun i => Leak.addr (atWord a (8*p.bytes) i)
  [Leak.addr (metadata p sp 0)] ++ state ++ [Leak.addr (metadata p sp 16)] ++ state

private theorem w256 : 8*Path.scalar256.bytes = 32 := rfl
private theorem w512 : 8*Path.scalar512.bytes = 64 := rfl
private theorem wavx : 8*Path.avx.bytes = 32 := rfl
private theorem wssse3 : 8*Path.ssse3.bytes = 32 := rfl
private theorem eight : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
private theorem seven : List.range 7 = [0,1,2,3,4,5,6] := rfl

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem feed_run (p : Path) (s : S) (a stop : Addr) (d : FeedData p s a stop) :
    ∃ u, execBlock I (feedForward p) s = some (u, feedLeaks p (s.vg.gpr .rsp) a) ∧ Fed p s u a stop := by
  have write := d.state
  have read (i : Nat) (hi : i < 8) : InRegions (s.vg.rd ++ s.vg.wr) (atWord a (8*p.bytes) i) p.bytes := by
    obtain ⟨r, hr, hc⟩ := write i hi
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  have ptr := d.ptr
  have last := d.last
  have ha := d.addr
  have hl := d.limit
  cases p <;> (
    simp only [metadata, atWord, Path.bytes, reduceCtorEq, ↓reduceIte, Nat.reduceMul, Nat.reduceDiv, Nat.add_zero]
      at write read ptr last ha hl
    apply ex_of_eq
    · rw [execBlock_acc]
      simp only [feedForward, eight, seven, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Path.bytes, mov, alu, store, reduceCtorEq, or_self, or_true, true_or, ↓reduceIte]
      simp (disch := no_recover first
        | assumption | decide
        | (simp only [rd_setReg, rd_arithFlags, rd_setMem, wr_setReg, wr_arithFlags, wr_setMem]
           first | assumption | (apply read; decide) | (apply write; decide))
        | (apply read; decide) | (apply write; decide)) only
        [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
         VG.X86_64.addrs, execAlu, execAlu32, readSrc, readSrc32, srcAddrs, m, State.ea,
         State.setReg32, load32_of, load64_of, store32_of, store64_of, Option.map_some, Option.bind_some,
         low_extend, written, different, gpr_arithFlags, gpr_setMem, mem_setReg, mem_arithFlags, mem_setMem,
         List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append,
         BitVec.ofInt_natCast, ptr, last, reduceCtorEq, ↓reduceIte]
      rfl
    · rfl
    · constructor
      · simp (disch := decide) only [working, word, accumulated, result, entering, vectorWorking, snapshot,
          eight, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, atWord,
          w256, w512, wavx, wssse3, show r 0 0 = .rax from rfl, written, different, gpr_arithFlags, gpr_setMem,
          BitVec.setWidth_eq, low_extend, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
        rfl
      · simp (disch := decide) only [working, word, written, different, gpr_arithFlags, gpr_setMem,
          mem_setMem, mem_setReg, mem_arithFlags, w256, w512, wavx, wssse3, show r 0 0 = .rax from rfl, Nat.reduceMul,
          low_extend, BitVec.setWidth_eq]
        rfl
      all_goals rfl)

end rind.x86_64.sha2asm
