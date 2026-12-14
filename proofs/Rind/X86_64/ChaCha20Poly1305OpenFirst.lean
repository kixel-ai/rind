module
public import Rind.X86_64.ChaCha20Poly1305OpenOuter
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.ChaCha20Poly1305.OpenAvx2

/-!
# AVX2 open's first data block

Counter zero supplies the one-time key. Counter one shares its
register group. The initial loop authenticates all four ciphertext
blocks before overwriting any of the first 64 bytes.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)

variable {s t u : S} {b : Buffer} {st : Block} {j a n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

private structure Init (s : S) (r0 r1 : Addr) (a j : Nat) (t : S) : Prop where
  state : t = mix t s
  keep : ∀ r ∉ Reg.rcx :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  cnt : t.vg.gpr .rcx = BitVec.ofNat 64 (16*j)
  acc : Acc t (hashed s (s.vg.gpr .rsi) r0 r1 a j)

private theorem hash_step (setup : Small.Setup .a128 s (s.vg.gpr .rsi) r0 r1 4)
    (h : Init s r0 r1 a j t) (lt : j < 4) :
    ∃ u tr, Exec I (.block initHash) t tr u ∧ I.eval (.vg .ne) u = some (decide (j+1 < 4)) ∧
      Init s r0 r1 a (j+1) u := by
  obtain ⟨v,_,e,acc,f,hv⟩ := Small.hash (v := s) rfl setup h.state (h.keep _ (by decide)) h.acc lt
    mul_multiplies (mi .rsi .rcx 0) (by decide) (by decide)
    (by simp [State.ea,mi,h.keep .rsi (by decide),h.cnt]) ⟨rfl,rfl,rfl⟩
  let x := v.vg.gpr .rcx + 16
  let g := v.vg.setReg .rcx x
  let u := {v with vg := arithFlags g (x-64) (x.toNat < 64) (subOverflow x 64 (x-64))}
  have more : execBlock I [.vg (.alu .add .rcx (.imm 16)),.vg (.alu .cmp .rcx (.imm 64))] v =
      some (u,[]) := rfl
  have count : x = BitVec.ofNat 64 (16*(j+1)) := by
    rw [show x = v.vg.gpr .rcx + 16 from rfl,f.gpr _ (by decide),h.cnt,Nat.mul_succ,BitVec.ofNat_add]
    rfl
  refine ⟨u,_,Exec.block (execBlock_append_of e more),?_,?_,?_,count,acc.lt,acc.mod⟩
  · rw [eval_ne]
    change (some (x - 64#64 == 0)).map (!·) = _
    rw [count]
    interval_cases j <;> rfl
  · change mix u v = _
    rw [hv]; rfl
  · intro r hr
    have ne : r ≠ .rcx := fun eq => hr (by simp [eq])
    have outside := (mt List.mem_cons.mpr hr)
    simp only [u,g,gpr_arithFlags,gpr_setReg,ne,↓reduceIte,f.gpr r (not_or.mp outside).2,h.keep r hr]

def firstRegs : List XReg := [.xmm0,.xmm4]

private theorem hash_first (c : b.Cursor 0 s) (table : Table s b)
    (frame : b.Frame s kp r0 r1 key aad rest) (fit : 64 ≤ b.len)
    (acc : Acc s (b.openPrefix 0 r0 r1 aad)) (rows : Batch.Chunks true b.ks 0 (OpenXor.data true s.vg) 0 firstRegs) :
    ∃ u t, Runs (.block initRoundsAfterAd_1) s u ∧ Runs (.loop (.block initHash) (.vg .ne)) u t ∧
      Buffer.Control s t ∧ Batch.At b 0 0 t ∧ Acc t (b.openPrefix 64 r0 r1 aad) ∧
      Batch.Chunks true b.ks 0 (OpenXor.data true t.vg) 0 firstRegs := by
  have k := frame.slots
  have setup : Small.Setup .a128 s (s.vg.gpr .rsi) r0 r1 4 :=
    ⟨by rw [k.r.rbp]; exact k.r,k.lo,k.hi,table.masks .a128,by rw [c.src]; exact Small.Init.readable frame fit⟩
  have zero : ∃ u, execBlock I initRoundsAfterAd_1 s = some (u,[]) ∧ Init s r0 r1 (b.openPrefix 0 r0 r1 aad) 0 u := by
    refine ⟨?_,?_,?_⟩
    pick_goal 2
    · rfl
    refine ⟨rfl,?_,BitVec.xor_self,?_⟩
    · intro r hr
      have ne : r ≠ .rcx := fun eq => hr (by simp [eq])
      simp [ne]
    · simp only [hashed,Nat.mul_zero,VG.Spec.Poly1305.bytesAt,List.range_zero,List.map_nil,poly1305.padBlocks_nil]
      exact ⟨acc.lt,acc.mod⟩
  obtain ⟨u,e,hu⟩ := zero
  obtain ⟨t,_,run,h⟩ := loop_exists (Init s r0 r1 (b.openPrefix 0 r0 r1 aad)) 4
    (fun _ _ inv lt => hash_step setup inv lt) 3 0 u rfl hu
  have ctrl : Buffer.Control s t := by
    refine ⟨h.keep _ (by decide),h.keep _ (by decide),?_ ,?_,?_,?_,?_⟩
    all_goals rw [h.state]; rfl
  have a := h.acc
  have eq : hashed s (s.vg.gpr .rsi) r0 r1 (b.openPrefix 0 r0 r1 aad) 4 =
      b.openPrefix 64 r0 r1 aad := by
    rw [hashed,c.src,c.done.read fit]
    simp [Buffer.openPrefix,Buffer.atByte,VG.Spec.Poly1305.bytesAt]
  rw [eq] at a
  refine ⟨u,t,⟨_,Exec.block e⟩,⟨_,run⟩,ctrl,⟨(h.keep _ (by decide)).trans c.src,
    (h.keep _ (by decide)).trans c.dst,by rw [h.keep _ (by decide)]; exact c.len,
    by rw [ctrl.wr]; exact frame.writable,by rw [h.state]; exact c.done⟩,a,?_⟩
  rw [h.state]; exact rows

private theorem first_store (h : Batch.At b 0 0 s) (fit : 64 ≤ b.len)
    (rows : Batch.Chunks true b.ks 0 (OpenXor.data true s.vg) 0 firstRegs)
    (acc : Acc s (b.openPrefix 64 r0 r1 aad)) :
    ∃ t, Runs (.block initHash_1) s t ∧ Buffer.Control s t ∧ b.Cursor 64 t ∧
      Acc t (b.openPrefix 64 r0 r1 aad) := by
  obtain ⟨v,_,e,hv,f,_⟩ := Batch.packed_store h firstRegs (by decide) fit rows
  have run : ∃ t, execBlock I (Small.OpenTail.adjust true 1) v = some (t,[]) ∧ Buffer.Control v t ∧
      t.vg.gpr .rsi = v.vg.gpr .rsi + 64 ∧ t.vg.gpr .rdi = v.vg.gpr .rdi + 64 ∧
      t.vg.gpr .rbx = v.vg.gpr .rbx - 64 ∧ t.vg.mem = v.vg.mem ∧ Acc t (b.openPrefix 64 r0 r1 aad) := by
    refine ⟨?_,?_,?_⟩
    pick_goal 2
    · rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,(f.acc acc).lt,(f.acc acc).mod⟩
  obtain ⟨t,move,g,src,dst,rem,mem,a⟩ := run
  refine ⟨t,⟨_,Exec.block (execBlock_append_of e move)⟩, f.control.trans g,
    ⟨?_,?_,?_,by rw [mem]; exact hv.done⟩,a⟩
  · rw [src,hv.src,Buffer.atByte,BitVec.add_zero]; rfl
  · rw [dst,hv.dst,Buffer.atByte,BitVec.add_zero]; rfl
  · rw [rem,BitVec.toNat_sub_of_le (by change 64 ≤ (v.vg.gpr .rbx).toNat; rw [hv.len]; exact fit),hv.len]
    rfl

theorem avx_after_ad (c : b.Cursor 0 s) (l : Layout s) (table : Table s b)
    (frame : b.Frame s kp r0 r1 key aad rest) (prev : Previous true s.vg st 1)
    (sigma : row st 0 = Table.lane 0) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (fit : 64 ≤ b.len) (acc : Acc s (b.openPrefix 0 r0 r1 aad))
    (rows : Batch.Chunks true b.ks 0 (OpenXor.data true s.vg) 0 firstRegs) :
    ∃ u z, Runs (.block initRoundsAfterAd_1) s u ∧
      Runs (.seq (seqs [.loop (.block initHash) (.vg .ne),.block initHash_1,afterInit true])
        (Finish.code false true)) u z ∧ b.Returned false s z key aad rest := by
  obtain ⟨u,v,zero,loop,ctrl,h,a,live⟩ := hash_first c table frame fit acc rows
  obtain ⟨t,e,f,out,atT⟩ := first_store h fit live a
  have g := ctrl.trans f
  have state : StateAt true t b st 1 kp r0 r1 key aad rest :=
    ⟨⟨l.after g,table.after g c.done out.done,frame.after c.done out.done g,
      prev.after l frame.stack g c.done out.done,sigma,len,fit,out.src,out.len,out.done⟩,out.dst,atT⟩
  obtain ⟨z,run,ret⟩ := through_batches state ks
  obtain ⟨_,more,last⟩ := run.split
  exact ⟨u,z,zero,(loop.seq (e.seq more)).seq last,ret.before frame.stack c.done out.done g⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.avx_after_ad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.avx_after_ad
