module
public import Rind.X86_64.ChaCha20Poly1305AvxShort
public import Rind.X86_64.ChaCha20Poly1305Witness
public import Rind.X86_64.ChaCha20Poly1305Asm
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
# RFC 8439 and the SysV return contract

Both backends use the same one-time key, counter-one stream and
stack frame. Seal authenticates the output and open the input.
The trace ends at the return instruction, before its stack read.
-/

def output (s t : S) := bytesAt t.vg.mem (s.vg.gpr .rdi) (s.vg.gpr .rdx).toNat
def tag (t : S) := (t.vg.gpr .rdx ++ t.vg.gpr .rax).toLEBytes

/-- Shared by the machine-code postcondition and the Rust wrapper. -/
def Aead (isSeal : Bool) (key nonce aad msg out mac : List VG.Byte) : Prop :=
  if isSeal then (out,mac) = chacha20poly1305.seal key nonce aad msg
  else out = chacha20.encrypt key 1 nonce msg ∧
    mac = poly1305.mac (chacha20poly1305.otk key nonce) (chacha20poly1305.macData aad msg)

structure Post (isSeal : Bool) (s t : S) : Prop where
  result : Aead isSeal (keyIn s) (nonceIn s) (associated s) (input s) (output s t) (tag t)
  mem : ∀ x, 368 ≤ (x-stackBase s).toNat → (buf s).len ≤ (x-(buf s).base).toNat → t.vg.mem x = s.vg.mem x
  saved : ∀ r ∈ [Reg.rbp,.rbx,.r12,.r13,.r14,.r15,.rsp], t.vg.gpr r = s.vg.gpr r
  wr : t.vg.wr = s.vg.wr
  rd : t.vg.rd = s.vg.rd
  lo : t.lo = s.lo
  mxcsr : t.vg.mxcsr = s.vg.mxcsr

theorem post {isSeal : Bool} (h : Pre s) (f : Ready s t [buf s])
    (ret : (buffer s t).Returned isSeal t u (otk (initial s)) (associated s) [buf s]) :
    Post isSeal s u := by
  have inEq : bytesAt t.vg.mem (s.vg.gpr .rdi) (s.vg.gpr .rdx).toNat = input s :=
    bytesAt_agree (f.agree (h.frame (buf s) (by simp)) (s.vg.gpr .rdx).isLt)
  have enc : (buffer s t).output = chacha20.encrypt (keyIn s) 1 (nonceIn s) (input s) := by
    simp only [Buffer.output,buffer,inEq]
    exact chacha20stream.ksOf_encrypt _ _ _ 0 (poly1305.bytesAt_length _ _ _) (poly1305.bytesAt_length _ _ _)
      _ (by rw [input,poly1305.bytesAt_length]; omega)
  have key : otk (initial s) = chacha20poly1305.otk (keyIn s) (nonceIn s) := by
    rw [otk,initial,chacha20stream.block_stateOf]; rfl
  have out : output s u = chacha20.encrypt (keyIn s) 1 (nonceIn s) (input s) := ret.bytes.trans enc
  have mac := ret.tag
  rw [key,Buffer.ciphertext,enc] at mac
  have sp : u.vg.gpr .rsp = s.vg.gpr .rsp := by rw [ret.sp,f.sp]; unfold stackBase; bv_omega
  refine ⟨?_,?_,?_,by rw [ret.wr,sp,h.wr],ret.rd.trans f.rd,ret.lo.trans f.lo,ret.mxcsr.trans f.mxcsr⟩
  · cases isSeal
    · change tag u = poly1305.mac _ (chacha20poly1305.macData _ (bytesAt t.vg.mem (s.vg.gpr .rdi) (s.vg.gpr .rdx).toNat)) at mac
      rw [inEq] at mac
      exact ⟨out,mac⟩
    · exact Prod.ext out mac
  · intro x hx ho
    exact (ret.mem x (by rw [f.sp]; exact hx) ho).trans (f.mem x hx)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ret.saved.rbp.trans f.saved.rbp.symm
    · exact ret.saved.rbx.trans f.saved.rbx.symm
    · exact ret.saved.r12.trans f.saved.r12.symm
    · exact ret.saved.r13.trans f.saved.r13.symm
    · exact ret.saved.r14.trans f.saved.r14.symm
    · exact ret.saved.r15.trans f.saved.r15.symm
    · exact sp

def program (isSeal avx2 : Bool) : Prog I :=
  if avx2 then (if isSeal then sealAvx2 else openAvx2) else (if isSeal then sealSse else openSse)

theorem ok (isSeal avx2 : Bool) (s : S) (h : Pre s) :
    ∃ w t, Exec I (program isSeal avx2) s w t ∧ Post isSeal s t := by
  obtain ⟨v,setup,f⟩ := prologue s h.space h.wr
  have pre := start h f
  have d := data h f
  have ks : (buffer s v).ks = ksOf (initial s) (((s.vg.gpr .rdx).toNat+63)/64) := rfl
  cases avx2
  · obtain ⟨t,run,ret⟩ := sse isSeal pre d ks h.size
    obtain ⟨_,e⟩ := setup.seq run
    rw [program,ite_eq_right (by decide),sse_eq]
    exact ⟨_,t,e,post h f ret⟩
  · obtain ⟨t,run,ret⟩ := avx isSeal pre d ks h.size
    obtain ⟨_,e⟩ := setup.seq run
    rw [program,ite_eq_left rfl,avx_eq]
    exact ⟨_,t,e,post h f ret⟩


def Correct (isSeal : Bool) (prog : Prog I) :=
  (∀ s, Pre s → ∃ w t, Exec I prog s w t ∧ Post isSeal s t) ∧
  ConstantTime I Pre Pub prog ∧ ∃ s, Pre s

theorem correct (isSeal avx2 : Bool) (ct : ConstantTime I (fun _ => True) Pub (program isSeal avx2)) :
    Correct isSeal (program isSeal avx2) :=
  ⟨ok isSeal avx2,fun a b w v c d _ _ => ct a b w v c d trivial trivial,_,pre_witness⟩

end rind.x86_64.chacha20poly1305asm.Entry

namespace rind.x86_64.chacha20poly1305asm

/-- The SSE4.1 seal computes RFC 8439 in place and has a public trace. -/
theorem seal_sse_correct : Entry.Correct true sealSse :=
  Entry.correct true false seal_sse_constant_time

/-- The SSE4.1 open computes RFC 8439 in place and has a public trace. -/
theorem open_sse_correct : Entry.Correct false openSse :=
  Entry.correct false false open_sse_constant_time

/-- The AVX2 seal computes RFC 8439 in place and has a public trace. -/
theorem seal_avx2_correct : Entry.Correct true sealAvx2 :=
  Entry.correct true true seal_avx2_constant_time

/-- The AVX2 open computes RFC 8439 in place and has a public trace. -/
theorem open_avx2_correct : Entry.Correct false openAvx2 :=
  Entry.correct false true open_avx2_constant_time

end rind.x86_64.chacha20poly1305asm

/-- info: 'rind.x86_64.chacha20poly1305asm.Entry.correct' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Entry.correct
