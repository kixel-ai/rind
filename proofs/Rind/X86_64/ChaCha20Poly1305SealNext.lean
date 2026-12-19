module
public import Rind.X86_64.ChaCha20Poly1305SealPacked
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# AVX2 seal at the outer length test

The last store leaves 512 bytes pending. A signed comparison either
starts the next batch or selects the two hashes before tail dispatch.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

open WideFeed (Block)
open WideStore
open SealHash (value)

variable {s t u : S} {b b' : Buffer} {st : Block} {i j n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

structure Next (s : S) (b : Buffer) (t : S) (b' : Buffer) (st : Block) (i : Nat)
    (kp r0 r1 : Addr) (key aad : List VG.Byte) (rest : List Region) : Prop where
  batch : Boundary true t b' st (i+8) kp r0 r1 key aad rest
  dst : t.vg.gpr .rdi = b'.atByte (64*i)
  acc : Acc t (value b' r0 r1 aad (64*i))
  ks : b'.ks = b.ks
  len : b'.len = b.len
  back : Back true b s b' t key aad rest
  stop : I.eval .le t = some (decide ((t.vg.gpr .rbx).toNat ≤ 512))
  more : I.eval .g t = some (decide (512 < (t.vg.gpr .rbx).toNat))

private theorem advance (h : Batch.At b (64*i) 512 u) (f : Buffer.Control s u)
    (done : b.Done s.vg.mem (64*i)) (l : Layout s) (table : Table s b)
    (frame : b.Frame s kp r0 r1 key aad rest) (prev : Previous true s.vg st (i+8))
    (sigma : row st 0 = Table.lane 0) (len : st.length = 16) (acc : Acc u (value b r0 r1 aad (64*i)))
    (fit : 64*i+512 ≤ b.len) (limit : b.len < 2^63) :
    ∃ t, execBlock I (move ++ SealAvx2.cmpq512Rbx) u = some (t,[]) ∧ Next s b t b st i kp r0 r1 key aad rest := by
  have moved : ∃ v, execBlock I move u = some (v,[]) ∧ Buffer.Control u v ∧
      v.vg.gpr .rsi = u.vg.gpr .rsi + 512 ∧ v.vg.gpr .rdi = u.vg.gpr .rdi ∧
      v.vg.gpr .rbx = u.vg.gpr .rbx - 512 ∧ v.vg.mem = u.vg.mem ∧ Acc v (value b r0 r1 aad (64*i)) := by
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,acc.lt,acc.mod⟩
  obtain ⟨v,e,g,src,dst,rem,mem,a⟩ := moved
  let t := OpenTail.test v 512
  have cmp : execBlock I SealAvx2.cmpq512Rbx v = some (t,[]) := rfl
  have ctrl : Buffer.Control s t := (f.trans g).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have out : b.Done t.vg.mem (64*(i+8)) := by
    change b.Done v.vg.mem _
    rw [mem,Nat.mul_add]; exact h.done
  have left : (v.vg.gpr .rbx).toNat = b.len - 64*(i+8) := by
    rw [rem,BitVec.toNat_sub_of_le (by change 512 ≤ (u.vg.gpr .rbx).toNat; rw [h.len]; omega),
      h.len,show (512 : Addr).toNat = 512 from rfl]
    omega
  obtain ⟨more,stop⟩ := Cursor.signed (v.vg.gpr .rbx) 512 (by omega) (by decide)
  refine ⟨t,execBlock_append_of e cmp,⟨⟨l.after ctrl,table.after ctrl done out,frame.after done out ctrl,
    prev.after l frame.stack ctrl done out,sigma,len,by omega,?_,left,out⟩,dst.trans h.dst,
    ⟨a.lt,a.mod⟩,rfl,rfl,fun _ ret => ret.before frame.stack done out ctrl,congrArg some stop,congrArg some more⟩⟩
  change v.vg.gpr .rsi = _
  rw [src,h.src,Buffer.atByte,Buffer.atByte,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem finish (h : Lag b s i j r0 r1 aad) (bytes : j+32 = 64*i) (l : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (table : Table s b) (sigma : row st 0 = Table.lane 0)
    (len : st.length = 16) (fit : 64*i+512 ≤ b.len) (limit : b.len < 2^63)
    (ks : b.ks = ksOf st n) (slots : WideFeed.AvxSlots s.vg st i)
    (rows : WideFeed.eight s.vg st i (chacha20.innerBlock^[10])) :
    ∃ t b', Runs (.block SealAvx2.mainLoopRoundsEntry_1) s t ∧ Next s b t b' st i kp r0 r1 key aad rest := by
  obtain ⟨v, _, add, fed, f, regs, mem⟩ := WideStore.add (p := true) len slots rows
  have done : b.Done v.vg.mem (64*i) := by rw [mem]; exact h.done
  have lv := l.after f.control
  have fv := frame.after h.done done f.control
  let u := spilled true v .xmm0
  have save := save_eq lv fv true .xmm0
  have scratch := WideStore.scratch lv true .xmm0
  have lu := lv.after scratch.toControl
  have fr := fv.refresh scratch
  have eq : WideInit.Changes true s u := ⟨f.control.trans scratch.toControl,
    .inr ⟨v.vg.ymm .xmm0, by rw [← mem,spillAt,← regs]; rfl⟩⟩
  have prev := Previous.avx (s := u) (eq.slots l slots)
  have tu := (table.after f.control h.done done).refresh lv scratch
  have hu : Lag (b.refresh v u) u i j r0 r1 aad := by
    have reg : u.vg.gpr = s.vg.gpr := regs
    refine ⟨by rw [reg]; exact h.src, by rw [reg]; exact h.dst, by rw [reg]; exact h.left,
      done.refresh fv.stack scratch, ?_⟩
    rw [value, Buffer.refresh_output fv.stack]
    exact ⟨(f.acc h.acc).lt,(f.acc h.acc).mod⟩
  obtain ⟨w, _, xor, hw, g, a⟩ := store hu bytes lu fr (WideStore.saved true v .xmm0) fit len (n := n) ks fed
  obtain ⟨t, move, next⟩ := advance hw g hu.done lu tu fr prev sigma len a fit limit
  rw [post_eq,List.append_assoc _ sync pairs,List.append_assoc _ Pipeline.move SealAvx2.cmpq512Rbx]
  exact ⟨t,_,⟨_,Exec.block (execBlock_append_of (execBlock_append_of (execBlock_append_of add save) xor) move)⟩,
    next.batch,next.dst,next.acc,rfl,rfl,fun z ret => ((next.back z ret).refresh fv.stack scratch).before
      frame.stack h.done done f.control,next.stop,next.more⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline
