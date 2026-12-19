module
public import Rind.X86_64.ChaCha20Poly1305Previous
public import Rind.X86_64.ChaCha20Poly1305OpenHash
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
# From counter zero to the initial accumulator

The SSE stores and the packed AVX2 store leave the same two rows.
The first is clamped before it is stored. The second is the tag pad.
The two lengths occupy the following 16 bytes.
-/

def otk (st : Block) := ((keyBlock st).flatMap BitVec.toLEBytes).take 32

def r (st : Block) := row (keyBlock st) 0 &&& clampW

def pad (st : Block) := row (keyBlock st) 1

structure Stored (mem : Mem) (kp : Addr) (st : Block) : Prop where
  low : mem.readW kp 128 = r st
  high : mem.readW (kp+16#64) 128 = pad st

theorem sse_stored (m : Mem) (kp : Addr) (st : Block) :
    Stored ((m.writeW kp (r st)).writeW (kp+16#64) (pad st)) kp st := by
  refine ⟨?_,readW_writeW_128 ..⟩
  rw [readW_writeW_disj _ _ _ _ 128 (by bv_omega),readW_writeW_128]

theorem avx_stored (m : Mem) (kp : Addr) (st : Block) :
    Stored (m.writeW kp (pad st ++ r st)) kp st := by
  have eq := readW_writeW_256 m kp (pad st ++ r st)
  rw [Table.halves _ _ 16] at eq
  constructor
  · have lo := congrArg (fun x : BitVec 256 => x.extractLsb' 0 128) eq
    exact (append_lo ..).symm.trans (lo.trans (append_lo ..))
  · have hi := congrArg (fun x : BitVec 256 => x.extractLsb' 128 128) eq
    exact (append_hi ..).symm.trans (hi.trans (append_hi ..))

def Lengths (mem : Mem) (kp : Addr) (ad msg : Nat) :=
  (mem.readW (kp+32#64) 64).toNat = ad ∧ (mem.readW (kp+40#64) 64).toNat = msg

theorem slots (stored : Stored s.vg.mem kp st) (len : st.length = 16)
    (bp : s.vg.gpr .rbp = kp) (read : InRegions (s.vg.rd ++ s.vg.wr) kp 48)
    (lengths : Lengths s.vg.mem kp aad.length b.len) :
    Finish.Slots s kp ((r st).extractLsb' 0 64) ((r st).extractLsb' 64 64) (otk st) aad.length b.len := by
  have eq := stored.low
  rw [Table.halves _ _ 8] at eq
  have low (x y : BitVec 64) : (x ++ y).extractLsb' 0 64 = y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,hi,decide_true,Bool.true_and,Nat.zero_add,ite_true]
  have high (x y : BitVec 64) : (x ++ y).extractLsb' 64 64 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,hi,decide_true,Bool.true_and,
      show ¬64+i < 64 by omega,ite_false,Nat.add_sub_cancel_left]
  have lo : s.vg.mem.readW kp 64 = (r st).extractLsb' 0 64 := by
    rw [← eq]; exact (low _ _).symm
  have hi : s.vg.mem.readW (kp+8#64) 64 = (r st).extractLsb' 64 64 := by
    rw [← eq]; exact (high _ _).symm
  have h := chacha20stream.keyBlock_length st len
  refine ⟨⟨bp,by simpa using InRegions.sub read 0 8 (by decide),InRegions.sub read 8 8 (by decide),lo,hi⟩,
    chacha20stream.lo_lt _,chacha20stream.hi_lt _,read,chacha20stream.otk_r _ h,?_,?_⟩
  · have value : (s.vg.mem.readW (kp+16#64) 128).toNat = leNum (bytesAt s.vg.mem (kp+16#64) 16) := by
      exact poly1305.read_toNat _ _ _
    rw [← value,stored.high]
    exact chacha20stream.otk_s _ h
  · rw [← block16_val,show kp+32#64+8#64 = kp+40#64 by bv_omega,lengths.1,lengths.2]

structure Ad (s : S) (aad : List VG.Byte) : Prop where
  size : (s.vg.gpr .r8).toNat = aad.length
  read : aad.length ≠ 0 → InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx) aad.length
  bytes : bytesAt s.vg.mem (s.vg.gpr .rcx) aad.length = aad

theorem hash_ad (c : b.Cursor 0 s) (frame : b.Frame s kp r0 r1 key aad rest) (ad : Ad s aad) :
    ∃ t, Runs Rind.X86_64.PolyHashAd.prog s t ∧ Interleave.OpenExit.Scalar s t ∧
      b.Cursor 0 t ∧ b.Frame t kp r0 r1 key aad rest ∧ Acc t (b.openPrefix 0 r0 r1 aad) ∧
      Acc t (SealHash.value b r0 r1 aad 0) := by
  have k := frame.slots
  have pre : polyhashad.Pre s := by
    refine ⟨by rw [polyhashad.len,ad.size]; exact ad.read,?_,?_,?_⟩
    · rw [k.r.rbp]; simpa using InRegions.sub k.readable 0 16 (by decide)
    · rw [k.r.rbp,k.r.m0]; exact k.lo
    · rw [k.r.rbp,k.r.m1]; exact k.hi
  obtain ⟨t,e,h⟩ := polyhashad.correct s pre
  have f := h.frame
  have g : Interleave.OpenExit.Scalar s t :=
    ⟨⟨f.gpr _ (by decide),f.gpr _ (by decide),f.rd,f.wr,congrArg (fun v => v.2.2.2.2.2.2.2) f.others,
      f.lo,congrArg (fun v => v.2.2.2.2.1) f.others⟩,f.gpr _ (by decide),f.gpr _ (by decide),
      f.gpr _ (by decide),h.mem,f.xmm,congrArg Prod.fst f.others⟩
  have out : b.Cursor 0 t := ⟨g.src.trans c.src,g.dst.trans c.dst,by rw [g.len,c.len],
    by rw [g.mem]; exact c.done⟩
  have acc := h.acc
  simp only [Ctx.r,show rind.memoryBytes = bytesAt from rfl,ctxOf,polyhashad.len,k.r.rbp,k.r.m0,k.r.m1,ad.size,ad.bytes] at acc
  refine ⟨t,⟨_,e⟩,g,out,frame.after c.done out.done g.toControl,?_,?_⟩
  all_goals
    refine ⟨h.lt,?_⟩
    simp only [Buffer.openPrefix,SealHash.value,bytesAt,List.range_zero,List.map_nil,List.take_zero,
      poly1305.padBlocks_nil,← acc,Nat.mod_mod]

end rind.x86_64.chacha20poly1305asm.Entry
