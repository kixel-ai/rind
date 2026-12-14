module
public import Rind.X86_64.ChaCha20Poly1305ShortStore
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

namespace rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen

open OpenExit (Scalar scalar update)
open OpenXor (data width)
open SealHash (Mode Stream)

variable {s t u : S} {b : Buffer} {p : Bool} {d : Mode} {j k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {regions : List Region}

open rind.chacha20poly1305mem

/-!
# Short open's authentication order

SSE4.1 places its XOR between add and multiply. AVX2 finishes hashing
both halves, or just the low half for the last 16 bytes, before the XOR.
-/

def hash (k : Nat) := addAt (m .rsi k) ++ mul

def stepCode : Mode → List Ins
  | .sse => sub .sse ++ addAt (m .rsi 0) ++ store .sse ++ mul
  | .pair => sub .pair ++ hash 0 ++ hash 16 ++ store .pair
  | .half => sub .half ++ hash 0 ++ store .half

private theorem before (h : Ready d s t) (c : b.Cursor j s) (frame : b.Frame s kp r0 r1 key aad regions)
    (fit : j+k+16 ≤ b.len) (aligned : (j+k)%16 = 0) (acc : Acc t (b.openPrefix (j+k) r0 r1 aad)) :
    ∃ u w, execBlock I (hash k) t = some (u,w) ∧ Ready d s u ∧ Acc u (b.openPrefix (j+k+16) r0 r1 aad) := by
  have ea := Batch.ea (h.src.trans c.src) k
  have rd : InRegions (t.vg.rd ++ t.vg.wr) (t.vg.ea (m .rsi k)) 16 := by
    rw [h.wr,ea]; exact inRegions_rw (Buffer.access frame.writable fit)
  have done : b.Done t.vg.mem (j+0) := by rw [h.mem]; exact c.done
  have slots := (frame.after c.done done h.toControl).slots
  obtain ⟨u,e,a,mem,f⟩ := hash_ok mul_multiplies t (m .rsi k) (by simp [m]) (by simp [m])
    (by simpa using InRegions.sub rd 0 8 (by decide)) (InRegions.sub rd 8 8 (by decide))
    kp r0 r1 slots.r slots.lo slots.hi _ acc
  rw [ea] at a
  exact ⟨u,_,e,h.after (OpenExit.scalar f mem),update done (Nat.zero_le _) fit aligned a⟩

structure Step (d : Mode) (b : Buffer) (s t : S) (j : Nat) (r0 r1 : Addr) (aad : List VG.Byte) : Prop where
  keep : Buffer.Control s t
  left : Left d s t
  cursor : b.Cursor (j+d.size) t
  acc : Acc t (b.openPrefix (j+d.size) r0 r1 aad)

theorem step (d : Mode) (c : b.Cursor j s) (frame : b.Frame s kp r0 r1 key aad regions)
    (fit : j+d.size ≤ b.len) (aligned : j%16 = 0) (acc : Acc s (b.openPrefix j r0 r1 aad))
    (row : (data d.wide s.vg (source d)).toLEBytes = (b.ks.drop j).take d.size) :
    ∃ t w, execBlock I (stepCode d) s = some (t,w) ∧ Step d b s t j r0 r1 aad := by
  obtain ⟨t,e,h,a⟩ := prepare d acc
  have le : j+0+16 ≤ b.len := by cases d <;> simp [Mode.size,Mode.wide,width] at fit <;> omega
  cases d
  · have ea : t.vg.ea (m .rsi 0) = b.atByte (j+0) := Batch.ea (h.src.trans c.src) 0
    have rd : InRegions (t.vg.rd ++ t.vg.wr) (t.vg.ea (m .rsi 0)) 16 := by
      rw [h.wr,ea]; exact inRegions_rw (Buffer.access frame.writable le)
    obtain ⟨u,add,l,middle,high,mem,f⟩ := addAt_ok t (m .rsi 0) (by decide) (by decide)
      (by simpa using InRegions.sub rd 0 8 (by decide)) (InRegions.sub rd 8 8 (by decide))
    have hu := h.after (OpenExit.scalar (f.mono (by decide)) mem)
    obtain ⟨v,_,run,g,left,out⟩ := write hu c frame.writable fit row
    have ctrl := hu.toControl.trans g.control
    have slots := (frame.after c.done out.done ctrl).slots
    obtain ⟨z,last,val,mz,fz⟩ := addMul_ok mul_multiplies t v _ _ _ a
      ((g.regs _ (by decide)).trans l) ((g.regs _ (by decide)).trans middle)
      ((g.regs _ (by decide)).trans high) kp r0 r1 slots.r slots.lo slots.hi
    rw [block16_val,ea,h.mem] at val
    have post := OpenExit.scalar fz mz
    refine ⟨z,_,execBlock_append_of (execBlock_append_of (execBlock_append_of e add) run) last,
      ctrl.trans post.toControl,?_,⟨post.src.trans out.src,post.dst.trans out.dst,by rw [post.len,out.len],
        by rw [mz]; exact out.done⟩,update (j := j) (o := 0) c.done (k := 0) le_rfl le aligned val⟩
    intro r ne other
    rw [post.loVec,post.hiVec]; exact left r ne other
  · obtain ⟨u,_,first,hu,au⟩ := before (k := 0) h c frame le aligned a
    obtain ⟨v,_,second,hv,av⟩ := before (k := 16) hu c frame fit (by omega) au
    obtain ⟨z,_,run,g,left,out⟩ := write hv c frame.writable fit row
    exact ⟨z,_,execBlock_append_of (execBlock_append_of (execBlock_append_of e first) second) run,
      hv.toControl.trans g.control,left,out,g.acc av⟩
  · obtain ⟨u,_,first,hu,au⟩ := before (k := 0) h c frame le aligned a
    obtain ⟨z,_,run,g,left,out⟩ := write hu c frame.writable fit row
    exact ⟨z,_,execBlock_append_of (execBlock_append_of e first) run,hu.toControl.trans g.control,
      left,out,g.acc au⟩

end rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen
