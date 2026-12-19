module
public import Rind.X86_64.ChaCha20Poly1305Layout
public import Rind.X86_64.ChaCha20Poly1305Entry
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
# Claiming the one-pass frame

Offsets count down from the return address at 368. Each push extends
the writable region by eight bytes and leaves earlier saves intact.
-/

structure Claim (s : S) (rest : List Region) (i : Nat) (t : S) : Prop where
  space : s.lo.toNat + 368 ≤ (s.vg.gpr .rsp).toNat
  sp : t.vg.gpr .rsp = stackBase s + BitVec.ofNat 64 i
  wr : t.vg.wr = ⟨t.vg.gpr .rsp,376-i⟩ :: rest
  rd : t.vg.rd = s.vg.rd
  syms : t.vg.syms = s.vg.syms
  lo : t.lo = s.lo
  mxcsr : t.vg.mxcsr = s.vg.mxcsr
  gpr : ∀ r ≠ Reg.rsp, t.vg.gpr r = s.vg.gpr r
  mem : ∀ x, 368 ≤ (x-stackBase s).toNat → t.vg.mem x = s.vg.mem x

variable {i : Nat}

private theorem grow (h : Claim s rest i t) (hi : i ≤ 368) (d : Nat) (hd : d ≤ i) :
    ∃ u, Rind.X86_64.moveSp t (t.vg.gpr .rsp - BitVec.ofNat 64 d) = some u ∧
      Claim s rest (i-d) u ∧ u.vg.mem = t.vg.mem := by
  let v := t.vg.gpr .rsp - BitVec.ofNat 64 d
  have space := h.space
  have size : v.toNat + d = (t.vg.gpr .rsp).toNat ∧ s.lo.toNat ≤ v.toNat := by
    unfold v
    rw [h.sp]
    unfold stackBase
    bv_omega
  have eq : v = stackBase s + BitVec.ofNat 64 (i-d) := by
    unfold v
    rw [h.sp]
    bv_omega
  have hc : Rind.X86_64.claimed t.vg = some (376-i) := by simp [Rind.X86_64.claimed,h.wr]
  change ∃ u, Rind.X86_64.moveSp t v = some u ∧ _
  simp only [Rind.X86_64.moveSp,hc,Option.bind_some,h.wr,List.tail_cons,h.lo]
  rw [ite_eq_left (by omega)]
  refine ⟨_,rfl,⟨space,by simpa only [gpr_setReg,↓reduceIte] using eq,?_,h.rd,h.syms,rfl,h.mxcsr,
    ?_,h.mem⟩,rfl⟩
  · simp only [gpr_setReg,↓reduceIte,show 376-i+((t.vg.gpr .rsp).toNat-v.toNat) = 376-(i-d) by omega]
  · intro r ne
    simp only [gpr_setReg,ne,↓reduceIte,h.gpr r ne]

def SavedWords (s t : S) (i : Nat) (rs : List Reg) : Prop :=
  ∀ j r, rs[j]? = some r →
    t.vg.mem.readW (stackBase s + BitVec.ofNat 64 (i+8*j)) 64 = s.vg.gpr r

private theorem push (h : Claim s rest i t) (hi : i ≤ 368) (low : 8 ≤ i)
    {rs : List Reg} (saved : SavedWords s t i rs) (size : i + 8*rs.length = 368)
    (r : Reg) (hr : r ≠ .rsp) :
    ∃ u w, execBlock I [.push r] t = some (u,w) ∧ Claim s rest (i-8) u ∧ SavedWords s u (i-8) (r::rs) := by
  obtain ⟨v,move,g,mem⟩ := grow h hi 8 low
  have wr : InRegions v.vg.wr (v.vg.gpr .rsp) 8 := by
    refine ⟨_,by rw [g.wr]; exact List.mem_cons_self,?_⟩
    simp [Region.Contains]; omega
  let u := {v with vg := setMem v.vg (v.vg.mem.writeW (v.vg.gpr .rsp) (t.vg.gpr r))}
  have run : execBlock I [.push r] t = some (u,[.addr (t.vg.gpr .rsp-8)]) := by
    change Rind.X86_64.moveSp t (t.vg.gpr .rsp-8) = some v at move
    rw [execBlock_acc]
    simp only [execAcc_cons,Rind.X86_64.exec,Rind.X86_64.addrs,hr,↓reduceIte,move,Option.bind_some,
      store64_of _ wr,Option.map_some,execAcc_nil]
    rfl
  refine ⟨u,_,run,⟨g.space,g.sp,g.wr,g.rd,g.syms,g.lo,g.mxcsr,g.gpr,?_⟩,?_⟩
  · intro x hx
    refine Eq.trans ?_ (g.mem x hx)
    apply Mem.write_apply
    rw [g.sp]
    bv_omega
  · intro j q jq
    change (v.vg.mem.writeW _ _).readW _ 64 = _
    rw [g.sp,h.gpr r hr]
    cases j with
    | zero =>
      simp at jq
      subst q
      exact readW_writeW_self _ _ _
    | succ j =>
      simp only [List.getElem?_cons_succ] at jq
      have bound : j < rs.length := by
        by_contra! ge
        rw [List.getElem?_eq_none ge] at jq
        contradiction
      rw [show i-8+8*(j+1) = i+8*j by omega,readW_writeW_disj _ _ _ _ 64 (by bv_omega),mem]
      exact saved j q jq

private theorem reserve (h : Claim s rest 320 t) :
    ∃ u, execBlock I [.aluRsp .sub 320] t = some (u,[]) ∧ Claim s rest 0 u ∧ u.vg.mem = t.vg.mem := by
  let sp := t.vg.gpr .rsp
  let new := sp - 320#64
  let v := {t with vg := arithFlags t.vg new (sp < 320#64) (subOverflow sp 320#64 new)}
  have init : Claim s rest 320 v := ⟨h.space,h.sp,h.wr,h.rd,h.syms,h.lo,h.mxcsr,h.gpr,h.mem⟩
  obtain ⟨u,move,f,m⟩ := grow init (by decide) 320 (by decide)
  refine ⟨u,?_,f,m⟩
  rw [execBlock_acc,execAcc_cons]
  change execAcc (Rind.X86_64.moveSp v (v.vg.gpr .rsp - BitVec.ofNat 64 320)) [] [] = _
  rw [move,execAcc_nil]

theorem Claim.base (h : Claim s rest 0 t) : t.vg.gpr .rsp = stackBase s := by
  rw [h.sp]; bv_omega

theorem claim (s : S) (space : s.lo.toNat + 368 ≤ (s.vg.gpr .rsp).toNat)
    (wr : s.vg.wr = ⟨s.vg.gpr .rsp,8⟩ :: rest) :
    ∃ t w, execBlock I (SealSse.prologue.take 7) s = some (t,w) ∧ Claim s rest 0 t ∧ Epilogue.Restored t s := by
  have h : Claim s rest 368 s :=
    ⟨space,by unfold stackBase; bv_omega,wr,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have empty : SavedWords s s 368 [] := by simp [SavedWords]
  obtain ⟨_,_,e0,h0,l0⟩ := push h (by decide) (by decide) empty (by decide) .rbp (by decide)
  obtain ⟨_,_,e1,h1,l1⟩ := push h0 (by decide) (by decide) l0 (by decide) .rbx (by decide)
  obtain ⟨_,_,e2,h2,l2⟩ := push h1 (by decide) (by decide) l1 (by decide) .r12 (by decide)
  obtain ⟨_,_,e3,h3,l3⟩ := push h2 (by decide) (by decide) l2 (by decide) .r13 (by decide)
  obtain ⟨_,_,e4,h4,l4⟩ := push h3 (by decide) (by decide) l3 (by decide) .r14 (by decide)
  obtain ⟨_,_,e5,h5,l5⟩ := push h4 (by decide) (by decide) l4 (by decide) .r15 (by decide)
  obtain ⟨t,e,f,m⟩ := reserve h5
  have run := execBlock_append_of e0 (execBlock_append_of e1 (execBlock_append_of e2
    (execBlock_append_of e3 (execBlock_append_of e4 (execBlock_append_of e5 e)))))
  refine ⟨t,_,run,f,?_⟩
  constructor <;> rw [m,f.base]
  · exact (l5 0 _ rfl).symm
  · exact (l5 1 _ rfl).symm
  · exact (l5 2 _ rfl).symm
  · exact (l5 3 _ rfl).symm
  · exact (l5 4 _ rfl).symm
  · exact (l5 5 _ rfl).symm

end rind.x86_64.chacha20poly1305asm.Entry
