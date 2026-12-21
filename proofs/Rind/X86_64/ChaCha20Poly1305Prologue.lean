module
public import Rind.X86_64.ChaCha20Poly1305Claim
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
# Common prologue

Rounding RSP + 32 down leaves at most 32 unused bytes. The two
length words therefore fit before the six saved registers.
-/

def aligned (sp : Addr) := (sp+32#64) &&& (-32 : BitVec 32).signExtend 64

theorem align (sp : Addr) (room : sp.toNat + 368 < 2^64) :
    (aligned sp-sp).toNat ≤ 32 ∧ (aligned sp).toNat % 32 = 0 := by
  have mask (x : Addr) : x &&& (-32 : BitVec 32).signExtend 64 = (x >>> 5) <<< 5 := by
    rw [show (-32 : BitVec 32).signExtend 64 = ~~~(31 : Addr) by decide]
    ext i hi
    simp only [BitVec.getElem_and,BitVec.getElem_not,BitVec.getElem_shiftLeft,BitVec.getElem_ushiftRight]
    by_cases small : i < 5
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp
    · have off : (31 : Addr)[i] = false := by
        rw [← BitVec.getLsbD_eq_getElem,show (31 : Addr) = BitVec.ofNat 64 31 from rfl,BitVec.getLsbD_ofNat]
        simp only [hi,decide_true,Bool.true_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 31 < 2^5)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [off,show 5+(i-5) = i by omega,BitVec.getLsbD_eq_getElem hi]
      simp [small]
  have address : (aligned sp).toNat = (sp.toNat+32)/32*32 := by
    rw [aligned,mask,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq,BitVec.toNat_add,show (32#64).toNat = 32 from rfl]
    omega
  rw [BitVec.toNat_sub,address]
  omega

structure Ready (s t : S) (rest : List Region) : Prop where
  sp : t.vg.gpr .rsp = stackBase s
  bp : t.vg.gpr .rbp = aligned (stackBase s)
  room : (stackBase s).toNat + 368 < 2^64
  wr : t.vg.wr = ⟨t.vg.gpr .rsp,376⟩ :: rest
  rd : t.vg.rd = s.vg.rd
  syms : t.vg.syms = s.vg.syms
  lo : t.lo = s.lo
  mxcsr : t.vg.mxcsr = s.vg.mxcsr
  args : ∀ r ∈ [Reg.rdi,.rsi,.rcx,.r8,.r9], t.vg.gpr r = s.vg.gpr r
  len : t.vg.gpr .rbx = s.vg.gpr .rdx
  lengths : Lengths t.vg.mem (t.vg.gpr .rbp) (s.vg.gpr .r8).toNat (s.vg.gpr .rdx).toNat
  saved : Epilogue.Restored t s
  mem : ∀ x, 368 ≤ (x-stackBase s).toNat → t.vg.mem x = s.vg.mem x

def stores : List Ins := [.vg (.store (m .rbp 32) .r8),.vg (.store (m .rbp 40) .rbx)]

theorem write_lengths (s : S) (wr : s.vg.wr = ⟨s.vg.gpr .rsp,376⟩ :: rest)
    (base : (s.vg.gpr .rbp-s.vg.gpr .rsp).toNat ≤ 32) :
    ∃ t w, execBlock I stores s = some (t,w) ∧ Buffer.Control s t ∧ t.vg.gpr = s.vg.gpr ∧
      Lengths t.vg.mem (s.vg.gpr .rbp) (s.vg.gpr .r8).toNat (s.vg.gpr .rbx).toNat ∧
      ∀ x, 320 ≤ (x-s.vg.gpr .rsp).toNat → t.vg.mem x = s.vg.mem x := by
  let a := s.vg.gpr .rbp+32#64
  let b := s.vg.gpr .rbp+40#64
  let u := {s with vg := setMem s.vg (s.vg.mem.writeW a (s.vg.gpr .r8))}
  let t := {u with vg := setMem u.vg (u.vg.mem.writeW b (s.vg.gpr .rbx))}
  have wa : InRegions s.vg.wr a 8 := by
    rw [wr]
    apply inR (List.mem_cons_self ..)
    unfold a; bv_omega
  have wb : InRegions u.vg.wr b 8 := by
    change InRegions s.vg.wr b 8
    rw [wr]
    apply inR (List.mem_cons_self ..)
    unfold b; bv_omega
  refine ⟨t,[.addr a,.addr b],?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,?_⟩
  · rw [execBlock_acc,stores,execAcc_cons]
    change execAcc ((s.vg.store64 a (s.vg.gpr .r8)).map fun g => {s with vg := g}) [.addr a] _ = _
    rw [store64_of _ wa,Option.map_some,execAcc_cons]
    change execAcc ((u.vg.store64 b (s.vg.gpr .rbx)).map fun g => {u with vg := g}) [.addr a,.addr b] [] = _
    rw [store64_of _ wb,Option.map_some,execAcc_nil]
  · change Lengths ((s.vg.mem.writeW a _).writeW b _) _ _ _
    unfold Lengths a b
    rw [readW_writeW_disj _ _ _ _ 64 (by bv_omega),readW_writeW_self,readW_writeW_self]
    trivial
  · intro x hx
    change (u.vg.mem.writeW b _ ) x = _
    unfold b
    refine Eq.trans (Mem.write_apply (by bv_omega)) ?_
    change (s.vg.mem.writeW a _) x = _
    unfold a
    exact Mem.write_apply (by bv_omega)


theorem prologue (s : S) (space : s.lo.toNat + 368 ≤ (s.vg.gpr .rsp).toNat)
    (wr : s.vg.wr = ⟨s.vg.gpr .rsp,8⟩ :: rest) :
    ∃ t, Runs (.block SealSse.prologue) s t ∧ Ready s t rest := by
  obtain ⟨u,_,run,h,saved⟩ := claim s space wr
  have room : (stackBase s).toNat + 368 < 2^64 := by unfold stackBase; bv_omega
  have regs : ∃ v, execBlock I ((SealSse.prologue.drop 7).take 3) u = some (v,[]) ∧
      v.vg.gpr .rbp = aligned (u.vg.gpr .rsp) ∧ v.vg.gpr .rbx = u.vg.gpr .rdx ∧
      (∀ r ≠ Reg.rbp, r ≠ Reg.rbx → v.vg.gpr r = u.vg.gpr r) ∧
      v.vg.mem = u.vg.mem ∧ v.vg.wr = u.vg.wr ∧ v.vg.rd = u.vg.rd ∧ v.vg.syms = u.vg.syms ∧
      v.lo = u.lo ∧ v.vg.mxcsr = u.vg.mxcsr := by
    refine ⟨?_,?_,?_⟩
    pick_goal 2
    · rfl
    refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    intro r bp bx
    change (if r = .rbx then _ else if r = .rbp then _ else if r = .rbp then _ else u.vg.gpr r) = _
    rw [ite_eq_right bx,ite_eq_right bp,ite_eq_right bp]
  obtain ⟨v,init,bp,bx,keep,mem,wr',rd,syms,lo,mx⟩ := regs
  have sp := keep .rsp (by decide) (by decide)
  have full : v.vg.wr = ⟨v.vg.gpr .rsp,376⟩ :: rest := by rw [wr',sp]; exact h.wr
  have base : (v.vg.gpr .rbp-v.vg.gpr .rsp).toNat ≤ 32 := by
    rw [bp,sp,h.base]; exact (align _ room).1
  obtain ⟨t,_,write,f,g,len,out⟩ := write_lengths v full base
  have args (r : Reg) (hr : r ∈ [Reg.rdi,.rsi,.rcx,.r8,.r9]) : v.vg.gpr r = s.vg.gpr r := by
    have valid : ∀ r ∈ [Reg.rdi,.rsi,.rcx,.r8,.r9], r ≠ .rbp ∧ r ≠ .rbx ∧ r ≠ .rsp := by decide
    obtain ⟨a,b,c⟩ := valid _ hr
    exact (keep r a b).trans (h.gpr r c)
  have size := bx.trans (h.gpr .rdx (by decide))
  have endSp := sp.trans h.base
  refine ⟨t,⟨_,Exec.block (execBlock_append_of (execBlock_append_of run init) write)⟩,f.sp.trans endSp,
    by rw [f.bp,bp,h.base],room,by rw [f.wr,f.sp,full],f.rd.trans (rd.trans h.rd),
    f.syms.trans (syms.trans h.syms),f.lo.trans (lo.trans h.lo),f.mxcsr.trans (mx.trans h.mxcsr),
    fun r hr => (congrFun g r).trans (args r hr),(congrFun g _).trans size,?_,?_,?_⟩
  · rw [args .r8 (by decide),size] at len
    rw [f.bp]; exact len
  · apply saved.before (f.sp.trans sp).symm
    intro k lower upper
    apply Mem.readW_congr
    intro i hi
    rw [out _ (by rw [f.sp]; bv_omega),mem]
  · intro x hx
    rw [out _ (by rw [endSp]; omega),mem,h.mem x hx]

end rind.x86_64.chacha20poly1305asm.Entry
