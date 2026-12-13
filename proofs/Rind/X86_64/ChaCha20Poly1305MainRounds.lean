module
public import Rind.X86_64.ChaCha20Poly1305Schedule
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

namespace rind.x86_64.chacha20poly1305asm.Interleave

/-- A full Poly1305 block. The accumulator is represented modulo p by `Acc`. -/
def step (s : S) (p : Addr) (r0 r1 : BitVec 64) (a : Nat) : Nat :=
  (a + leNum (bytesAt s.vg.mem p 16) + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat)

/-- The main loops can advance the read pointer between adding a block
and multiplying by the key. The multiply does not use that pointer. -/
theorem hash_advance {mulB : List Ins} {tr : Addr → List Leak} (M : Multiplies mulB tr)
    (s : S) (o : MemOp) (hb : o.base ≠ .r10) (hi : o.index ≠ some .r10)
    (d : Reg) (hd : d ∉ .rsp :: .rbp :: hashClobbers) (n : Int)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o) 8)
    (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o + 8#64) 8)
    (kp r0 r1 : BitVec 64) (k : Key s kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (a : Nat) (acc : Acc s a) :
    ∃ s', execBlock I (addAt o ++ [.lea d (m d n)] ++ mulB) s =
        some (s', [.addr (s.vg.ea o), .addr (s.vg.ea o + 8#64)] ++ tr kp) ∧
      Acc s' (step s (s.vg.ea o) r0 r1 a) ∧ s'.vg.gpr d = s.vg.gpr d + BitVec.ofInt 64 n ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' (d :: hashClobbers) := by
  obtain ⟨u, eu, h10, h11, h12, mu, fu⟩ := addAt_ok s o hb hi h0 h1
  have dsp : d ≠ .rsp := fun e => hd (by simp [e])
  have dbp : d ≠ .rbp := fun e => hd (by simp [e])
  have dh : d ∉ hashClobbers := fun h => hd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have subset : ∀ r ∈ [Reg.r10, .r11, .r12], r ∈ hashClobbers := by decide
  have da : d ∉ [.r10, .r11, .r12] := fun h => dh (subset d h)
  let v : S := { u with vg := u.vg.setReg d (u.vg.gpr d + BitVec.ofInt 64 n) }
  have ev : execBlock I [.lea d (m d n)] u = some (v, []) := by
    rw [execBlock_acc]
    simp only [execAcc_cons, Rind.X86_64.exec, dsp, ↓reduceIte, execAcc_nil]
    rfl
  have fv : Frame u v [d] :=
    ⟨fun r hr => by simp [v, show r ≠ d by simpa using hr], rfl, rfl, rfl, rfl⟩
  have kv : Key v kp r0 r1 := (k.frame fu (by decide) mu).frame fv (by simp [Ne.symm dbp]) rfl
  obtain ⟨out, eout, ac, mout, fout⟩ := addMul_ok M s v _ _ a acc
    ((fv.gpr .r10 (by simp at da; simp [Ne.symm da.1])).trans h10)
    ((fv.gpr .r11 (by simp at da; simp [Ne.symm da.2.1])).trans h11)
    ((fv.gpr .r12 (by simp at da; simp [Ne.symm da.2.2])).trans h12) kp r0 r1 kv hr0 hr1
  rw [block16_val] at ac
  refine ⟨out, by simpa only [List.append_nil] using execBlock_append_of (execBlock_append_of eu ev) eout,
    ac, ?_, mout.trans mu,
    ((fu.mono ?_).trans (fv.mono ?_)).trans (fout.mono ?_)⟩
  · rw [fout.gpr _ dh]
    simp [v, fu.gpr d da]
  · intro r hr; exact List.mem_cons_of_mem _ (subset r hr)
  · simp
  · exact fun _ hr => List.mem_cons_of_mem _ hr

/-- Seal reads ciphertext through the output pointer. Open keeps a separate input cursor. -/
def cursor (isSeal : Bool) : Reg := if isSeal then .rdi else .r8

/-- Seal counts down in `r8`, open in `rcx`. -/
def counter (isSeal : Bool) : Reg := if isSeal then .r8 else .rcx

private def sseHash (isSeal : Bool) : List Ins :=
  if isSeal then addAt (m .rdi 0) ++ mul ++ [.lea .rdi (m .rdi 16)]
  else addAt (m .r8 0) ++ [.lea .r8 (m .r8 16)] ++ mul

private theorem sse_hash (isSeal : Bool) (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (rd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr (cursor isSeal)) 16) :
    let p := s.vg.gpr (cursor isSeal)
    ∃ u, execBlock I (sseHash isSeal) s = some (u, [.addr p, .addr (p + 8#64)] ++ mulTrace kp) ∧
      Acc u (step s p r0 r1 a) ∧ u.vg.gpr (cursor isSeal) = p + 16#64 ∧
      Frame s u (cursor isSeal :: hashClobbers) := by
  have h0 := InRegions.sub rd 0 8 (by decide)
  have h1 := InRegions.sub rd 8 8 (by decide)
  simp only [BitVec.add_zero] at h0
  cases isSeal
  · obtain ⟨u, eu, ac, ptr, _, f⟩ := hash_advance mul_multiplies s (m .r8 0) (by decide) (by decide)
      .r8 (by decide) 16 (by simpa [State.ea, m, cursor] using h0) (by simpa [State.ea, m, cursor] using h1)
      kp r0 r1 k hr0 hr1 a acc
    simp only [State.ea, m, show BitVec.ofInt 64 0 = 0 from rfl, add_zero'] at eu ac
    exact ⟨u, eu, ac, ptr, f⟩
  · obtain ⟨u, eu, ac, _, f⟩ := hash_ok mul_multiplies s (m .rdi 0) (by decide) (by decide)
      (by simpa [State.ea, m, cursor] using h0) (by simpa [State.ea, m, cursor] using h1) kp r0 r1 k hr0 hr1 a acc
    simp only [State.ea, m, show BitVec.ofInt 64 0 = 0 from rfl, add_zero'] at eu ac
    let v : S := { u with vg := u.vg.setReg .rdi (u.vg.gpr .rdi + 16#64) }
    have ev : execBlock I [.lea .rdi (m .rdi 16)] u = some (v, []) := rfl
    refine ⟨v, ?_, ⟨ac.lt, ac.mod⟩, ?_, ?_⟩
    · have e := execBlock_append_of eu ev
      rw [List.append_nil] at e
      exact e
    · exact congrArg (· + 16#64) (f.gpr .rdi (by decide))
    · refine ⟨fun r hr => ?_, f.others, f.wr, f.xmm, f.lo⟩
      rw [List.mem_cons, not_or] at hr
      simpa only [v, gpr_setReg, show r ≠ .rdi from hr.1, ↓reduceIte] using f.gpr r hr.2

/-- The two key loads are below the spill slot, even on the modular address space. -/
private theorem clear_sse (g : State) (p : Addr) (hp : Safe .sse g p) (hp' : Safe .sse g (p + 8#64)) :
    Clear .sse g ([.addr p, .addr (p + 8#64)] ++ mulTrace (g.gpr .rbp)) := by
  intro x hx
  simp only [mulTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Leak.addr.injEq] at hx
  rcases hx with (rfl | rfl) | rfl | rfl | rfl | rfl
  · exact hp
  · exact hp'
  all_goals simp only [Safe, spillAt, show BitVec.ofInt 64 80 = 80#64 from rfl]; bv_omega

/-- A fused double round on the four SSE blocks, with the hash cursor and
count updated, the next Poly1305 accumulator and no other scalar clobbers. -/
theorem sse_main_round (isSeal : Bool) (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : Masks s.vg) (hs : Spill s.vg)
    (rd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr (cursor isSeal)) 16)
    (lo : Safe .sse s.vg (s.vg.gpr (cursor isSeal))) (hi : Safe .sse s.vg (s.vg.gpr (cursor isSeal) + 8#64)) :
    ∃ u t, execBlock I (if isSeal then SealSse.mainRounds else OpenSse.mainLoopRounds) s =
        some (mix { u with vg := decR u.vg (counter isSeal) }
          { s with vg := half4Out diagV (half4Out colV s.vg) }, t) ∧
      Acc u (step s (s.vg.gpr (cursor isSeal)) r0 r1 a) ∧
      u.vg.gpr (cursor isSeal) = s.vg.gpr (cursor isSeal) + 16#64 ∧ Frame s u (cursor isSeal :: hashClobbers) := by
  obtain ⟨u, eu, ac, ptr, f⟩ := sse_hash isSeal s kp r0 r1 k hr0 hr1 a acc rd
  have d : Split .sse (if isSeal then SealSse.mainRounds else OpenSse.mainLoopRounds)
      (sseHash isSeal ++ [.dec (counter isSeal)]) (col4Sse ++ diag4Sse) := by
    cases isSeal
    · exact openSse_main
    · exact sealSse_main
  have e := execBlock_append_of eu (dec_eq u (counter isSeal))
  rw [List.append_nil] at e
  have clear := clear_sse _ _ lo hi
  rw [k.rbp] at clear
  obtain ⟨t, et⟩ := d.sse e hm hs clear
  exact ⟨u, t, et, ac, ptr, f⟩

end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.sse_main_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.sse_main_round
