module
public import Rind.X86_64.ChaCha20Poly1305SealNext
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.ChaCha20Poly1305.SealAvx2

/-!
# Entering the AVX2 seal loop

The first and subsequent batches enter the shared header partway
through a column. Split the execution there while keeping the
arithmetic invariant at the start and end of ten complete rounds.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

open WideFeed (Block)
open SealHash (value)

variable {s t u : S} {b b' : Buffer} {st : Block} {i j n : Nat} {initial : Bool}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def count (initial : Bool) : Nat := if initial then 26 else 30

def lead (initial : Bool) : Prog I :=
  if initial then .block initRounds_6 else seqs [.block mainLoop, .block mainLoopRounds, .block cmpq512Rbx]

def start (initial : Bool) : Prog I :=
  if initial then .block (initRounds_6.drop 21) else seqs [.block mainLoopRounds, .block cmpq512Rbx]

def pre (initial : Bool) : List Ins := if initial then [] else [.vg (.mov .rcx (.imm 10))]

private theorem prepare (h : WideInit.Ready true s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte j) (acc : Acc s (value b r0 r1 aad j)) (initial : Bool) :
    ∃ v, execBlock I (pre initial) s = some (v,[]) ∧ WideInit.Ready true v b st i kp r0 r1 key aad rest ∧
      v.vg.gpr .rdi = b.atByte j ∧ Acc v (value b r0 r1 aad j) ∧ Buffer.Control s v ∧
      (initial = false → v.vg.gpr .rcx = 10) := by
  cases initial
  · refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    have ctrl : Buffer.Control s {s with vg := s.vg.setReg .rcx 10} := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨h.layout.after ctrl,h.frame.after h.done h.done ctrl,h.table.after ctrl h.done h.done,h.len,h.rows,
      WideInit.Changes.slots ⟨ctrl,.inl rfl⟩ h.layout h.slots,h.src,h.left,h.done,h.le⟩,dst,
      ⟨acc.lt,acc.mod⟩,ctrl,fun _ => rfl⟩
  · exact ⟨s,rfl,h,dst,acc,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp⟩

private theorem rounds (h : WideInit.Ready true s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte j) (acc : Acc s (value b r0 r1 aad j))
    (bytes : j + 16*count initial + 32 = 64*i) (cnt : initial = false → s.vg.gpr .rcx = 10)
    (fit : 64*i+512 < b.len) (limit : b.len < 2^63) :
    ∃ v u, Runs (start initial) s v ∧ (initial = false → I.eval .g v = some true) ∧
      Runs sealLoop v u ∧ SealResult s r0 r1 (value b r0 r1 aad j) (16*count initial) u := by
  have k := h.frame.slots
  have rd : ∀ x < count initial, Interleave.Input s.vg (s.vg.gpr .rdi + BitVec.ofNat 64 (16*x)) := by
    rw [dst]
    exact h.avx_input (by omega)
  have spill := WideStore.spillY h.layout h.frame h.table
  have masks := h.table.masks .a384
  cases initial
  · obtain ⟨v,u,_,_,lead,_,flag,loop,result⟩ := sealAvx2_main_loop s kp r0 r1 k.r k.lo k.hi _ acc
      masks spill (cnt rfl) rd
    have gt : 512 < (s.vg.gpr .rbx).toInt := by
      rw [BitVec.toInt_eq_toNat_cond, h.left]
      split <;> omega
    rw [decide_eq_true gt] at flag
    exact ⟨v,u,⟨_,lead⟩,fun _ => flag,⟨_,loop⟩,result⟩
  · obtain ⟨u,_,e,result⟩ := sealAvx2_init_loop s kp r0 r1 k.r k.lo k.hi _ acc masks spill rd
    cases e with
    | seq first loop => exact ⟨_,u,⟨_,first⟩,by simp,⟨_,loop⟩,result⟩

private theorem complete (h : WideInit.Ready true s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte j) (bytes : j+16*n+32 = 64*i)
    (result : SealResult s r0 r1 (value b r0 r1 aad j) (16*n) u)
    (sigma : row st 0 = Table.lane 0) (fit : 64*i+512 < b.len) (limit : b.len < 2^63)
    {m : Nat} (ks : b.ks = ksOf st m) :
    ∃ t b', Runs (.block mainLoopRoundsEntry_1) u t ∧ Next s b t b' st i kp r0 r1 key aad rest := by
  have f := WideInit.avx_changes (s := s) (t := u) ⟨result.vec,result.keep _ (by decide)⟩
    (result.keep _ (by decide))
  have scratch := f.scratch h.layout
  have lag : Lag (b.refresh s u) u i (j+16*n) r0 r1 aad := by
    refine ⟨(result.keep _ (by decide)).trans h.src,?_,by rw [result.keep _ (by decide)]; exact h.left,
      h.done.refresh h.frame.stack scratch,?_⟩
    · rw [result.ptr,dst]
      change b.atByte j + _ = b.atByte _
      rw [Buffer.atByte,Buffer.atByte,BitVec.ofNat_add,BitVec.add_assoc]
    · have a : Acc u (hashed s (s.vg.gpr .rdi) r0 r1 (value b r0 r1 aad j) n) := result.acc
      rw [dst,SealHash.hash_prefix (j := j) (n := n) h.done h.le (by omega) rfl (by omega)] at a
      rw [value,Buffer.refresh_output h.frame.stack]
      exact a
  obtain ⟨t,b',run,next⟩ := finish lag bytes (h.layout.after f.toControl) (h.frame.refresh scratch)
    (h.table.refresh h.layout scratch) sigma h.len fit.le limit (n := m) ks (f.slots h.layout h.slots)
    (WideFeed.avx_rows h.len h.rows result.vec)
  exact ⟨t,b',run,next.batch,next.dst,next.acc,next.ks,next.len,
    fun z ret => (next.back z ret).refresh h.frame.stack scratch,next.stop,next.more⟩

private theorem join (run : Runs (.block (WideInit.code true ++ pre initial)) s u)
    (head : Runs (start initial) u t) : Runs (lead initial) s t := by
  cases initial
  · exact run.seq head
  · have eq : initRounds_6 = (WideInit.code true ++ pre true) ++ initRounds_6.drop 21 := by
      exact (List.take_append_drop 21 initRounds_6).symm
    change Runs (.block initRounds_6) s t
    rw [eq]
    exact run.append head

theorem iteration (h : Boundary true s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte j) (acc : Acc s (value b r0 r1 aad j))
    (bytes : j+16*count initial+32 = 64*i) (fit : 64*i+512 < b.len) (limit : b.len < 2^63)
    (ks : b.ks = ksOf st n) :
    ∃ v t b', Runs (lead initial) s v ∧ (initial = false → I.eval .g v = some true) ∧
      Runs (.seq sealLoop (.block mainLoopRoundsEntry_1)) v t ∧ Next s b t b' st i kp r0 r1 key aad rest := by
  obtain ⟨u, _, e, scratch, regs, hu⟩ := WideInit.setup h
  have a : Acc u (value (b.refresh s u) r0 r1 aad j) := by
    rw [value,Buffer.refresh_output h.frame.stack]
    constructor <;> rw [regs]
    · exact acc.lt
    · exact acc.mod
  obtain ⟨x, set, hx, ptr, ax, ctrl, cnt⟩ := prepare hu (j := j) (by rw [regs]; exact dst) a initial
  obtain ⟨v,w,head,flag,loop,result⟩ := rounds hx ptr ax bytes cnt fit limit
  obtain ⟨t,b',last,next⟩ := complete hx ptr bytes result h.sigma fit limit (m := n) ks
  refine ⟨v,t,b',join ⟨_,Exec.block (execBlock_append_of e set)⟩ head,flag,loop.seq last,next.batch,
    next.dst,next.acc,next.ks,next.len,?_,next.stop,next.more⟩
  intro z ret
  exact ((next.back z ret).before hu.frame.stack hu.done hx.done ctrl).refresh h.frame.stack scratch

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline
