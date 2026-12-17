module
public import Rind.MemoryBytes
public import Rind.X86_64.ChaCha20Poly1305Prologue
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf clampW)
open rind.spec.poly1305 (padBlocks leNum)
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

namespace rind.x86_64.chacha20poly1305asm.Entry

open WideFeed (Block)

variable {s t u : S} {b : Buffer} {st : Block} {n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

/-!
# Entry from the SysV wrapper

The two pointers name the same slice. Data contains 32 key bytes,
a zero counter and 12 nonce bytes. The static supplies all 56 words.
-/

open rind.spec.poly1305 (bytesAt_take bytesAt_drop bytesAt_add bytesAt_length)
open rind.spec.chacha20stream (stateOf stateOf_length row_toLEBytes toLEBytes_inj)

def input (s : S) := memoryBytes s.vg.mem (s.vg.gpr .rdi) (s.vg.gpr .rdx).toNat
def associated (s : S) := memoryBytes s.vg.mem (s.vg.gpr .rcx) (s.vg.gpr .r8).toNat
def keyIn (s : S) := memoryBytes s.vg.mem (s.vg.gpr .r9) 32
def nonceIn (s : S) := memoryBytes s.vg.mem (s.vg.gpr .r9+36#64) 12
def initial (s : S) := stateOf (keyIn s) 0 (nonceIn s)
def buf (s : S) : Region := ⟨s.vg.gpr .rdi,(s.vg.gpr .rdx).toNat⟩
def adRegion (s : S) : Region := ⟨s.vg.gpr .rcx,(s.vg.gpr .r8).toNat⟩
def dataRegion (s : S) : Region := ⟨s.vg.gpr .r9,48⟩
def static (s : S) : Region := ⟨s.vg.syms constsName,8 * consts.length⟩

structure Pre (s : S) : Prop where
  inplace : s.vg.gpr .rsi = s.vg.gpr .rdi
  size : (s.vg.gpr .rdx).toNat < 2^63
  space : s.lo.toNat + 368 ≤ (s.vg.gpr .rsp).toNat
  wr : s.vg.wr = [⟨s.vg.gpr .rsp,8⟩,buf s]
  rd : s.vg.rd = [adRegion s,dataRegion s,static s]
  counter : s.vg.mem.read (s.vg.gpr .r9+32#64) 4 = 0
  aligned : (s.vg.syms constsName).toNat % 32 = 0
  word : ∀ i < consts.length,
    s.vg.mem.readW (s.vg.syms constsName + BitVec.ofNat 64 (8*i)) 64 = consts[i]!
  frame : ∀ a ∈ [buf s,adRegion s,dataRegion s,static s], Mem.Sep (stackBase s) 376 a.base a.len
  sep : Mem.Sep (s.vg.syms constsName) (8 * consts.length) (buf s).base (buf s).len

theorem initial_length (s : S) : (initial s).length = 16 :=
  stateOf_length _ _ _ (bytesAt_length _ _ _) (bytesAt_length _ _ _)

theorem read_row (h : Pre s) (i : Nat) (hi : i < 3) :
    s.vg.mem.readW (s.vg.gpr .r9+BitVec.ofNat 64 (16*i)) 128 = row (initial s) (i+1) := by
  have bytes : (initial s).flatMap BitVec.toLEBytes =
      chacha20stream.sigma.flatMap BitVec.toLEBytes ++ bytesAt s.vg.mem (s.vg.gpr .r9) 48 := by
    have zero := read_bytes s.vg.mem (s.vg.gpr .r9+32#64) 4
    rw [h.counter] at zero
    rw [initial,stateOf,List.flatMap_append,List.flatMap_append,List.flatMap_append,
      vg.flatMap_words _ 8 (by simp [keyIn,memoryBytes]),vg.flatMap_words _ 3 (by simp [nonceIn,memoryBytes]),
      List.flatMap_singleton,zero,List.append_assoc,List.append_assoc]
    rw [show (48 : Nat) = 36+12 from rfl,bytesAt_add,show (36 : Nat) = 32+4 from rfl,bytesAt_add]
    rfl
  have size : (chacha20stream.sigma.flatMap BitVec.toLEBytes).length = 16 :=
    vg.length_flatMap_toLEBytes _
  change s.vg.mem.readW _ _ = chacha20stream.row _ _
  apply toLEBytes_inj
  rw [row_toLEBytes _ (initial_length s) _ (by omega),bytes,show 16*(i+1) = 16+16*i by omega,
    ← List.drop_drop,List.drop_left' size,bytesAt_drop _ _ (by omega),bytesAt_take _ _ (by omega)]
  exact read_bytes _ _ 16

def buffer (s t : S) : Buffer where
  mem := t.vg.mem
  ptr := s.vg.gpr .rdi
  len := (s.vg.gpr .rdx).toNat
  ks := ksOf (initial s) (((s.vg.gpr .rdx).toNat+63)/64)
  bound := (s.vg.gpr .rdx).isLt
  enough := by rw [chacha20stream.length_ksOf _ (initial_length s)]; omega


theorem Ready.agree (f : Ready s t rest) {a : Addr} {n : Nat}
    (sep : Mem.Sep (stackBase s) 376 a n) (bound : n < 2^64) (i : Nat) (hi : i < n) :
    t.vg.mem (a+BitVec.ofNat 64 i) = s.vg.mem (a+BitVec.ofNat 64 i) := by
  apply f.mem
  by_contra! lt
  apply sep _ (lt.trans (by decide : 368 < 376))
  rw [Mem.sub_ofNat_toNat _ (hi.trans bound)]
  exact hi

theorem data (h : Pre s) (f : Ready s t [buf s]) : Data t.vg (initial s) := by
  have load (i : Nat) (hi : i < 3) :
      t.vg.load128 (s.vg.gpr .r9+BitVec.ofNat 64 (16*i)) = some (row (initial s) (i+1)) := by
    have read : InRegions (t.vg.rd ++ t.vg.wr) (s.vg.gpr .r9+BitVec.ofNat 64 (16*i)) 16 := by
      apply inR (r := dataRegion s) (by rw [f.rd,h.rd]; simp)
      simp only [dataRegion,add_sub_left,BitVec.toNat_ofNat]
      omega
    rw [State.load128,ite_eq_left read,← read_row h i hi]
    apply congrArg some
    apply Mem.readW_congr
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact f.agree (n := 48) (h.frame (dataRegion s) (by simp)) (by decide) _ (by omega)
  refine ⟨initial_length s,sigma_eq _ _,?_,?_,?_⟩ <;> rw [f.args .r9 (by simp)]
  · simpa using load 0 (by decide)
  · exact load 1 (by decide)
  · exact load 2 (by decide)

theorem start (h : Pre s) (f : Ready s t [buf s]) : Start t (buffer s t) (associated s) [buf s] := by
  have aLen : (associated s).length = (s.vg.gpr .r8).toNat := bytesAt_length _ _ _
  have addr := f.args .rcx (by simp)
  have table : Mem.Sep (stackBase s) 376 (s.vg.syms constsName) (8*consts.length) :=
    h.frame (static s) (by simp)
  have sep : Mem.Sep (stackBase s) 376 (s.vg.gpr .rcx) (s.vg.gpr .r8).toNat :=
    h.frame (adRegion s) (by simp)
  refine ⟨⟨by rw [f.bp,f.sp]; exact (align _ f.room).1,by rw [f.bp]; exact (align _ f.room).2,
    by rw [f.sp,f.syms]; exact table⟩,
    ⟨by rw [f.syms]; exact h.aligned,?_,?_,by rw [f.syms]; exact h.sep⟩,
    ⟨?_,?_,?_,(buffer s t).zero⟩,⟨by rw [f.args .r8 (by simp),aLen],?_,?_⟩,
    by rw [aLen]; exact f.lengths,?_,f.wr,?_,?_,by rw [f.sp]; exact f.room⟩
  · rw [f.syms]
    apply inR (r := static s) (by rw [f.rd,h.rd]; simp)
    simp [static]
  · intro i hi
    rw [f.syms,← h.word i hi]
    apply Mem.readW_congr
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact f.agree table (by decide) _ (by omega)
  · rw [f.args .rsi (by simp),h.inplace]
    simp [Buffer.atByte,buffer]
  · rw [f.args .rdi (by simp)]
    simp [Buffer.atByte,buffer]
  · rw [f.len,Nat.sub_zero]; rfl
  · intro _
    rw [addr,aLen]
    apply inR (r := adRegion s) (by rw [f.rd,h.rd]; simp)
    simp [adRegion]
  · rw [addr,aLen]
    exact bytesAt_agree (f.agree sep (s.vg.gpr .r8).isLt)
  · apply inR (r := buf s) (by rw [f.wr]; simp)
    simp [buffer,buf]
  · rw [f.sp]; exact h.frame (buf s) (by simp)
  · rw [f.sp,addr,aLen]; exact sep

end rind.x86_64.chacha20poly1305asm.Entry
