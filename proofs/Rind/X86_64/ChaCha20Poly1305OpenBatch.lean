module
public import Rind.X86_64.ChaCha20Poly1305OpenPacked
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# From the ten double rounds to the next open batch

Both backends add the initial rows, spill one register, store four
groups and advance. The AVX2 stores finish the hash of the batch.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)
open WideStore

variable {s u t : S} {p : Bool} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

def hashes (p : Bool) : Nat := if p then 30 else 16
def tempReg (p : Bool) := if p then XReg.xmm0 else XReg.xmm12
def writes (p : Bool) := if p then avxStores else sseStores
def post (p : Bool) := if p then OpenAvx2.mainLoopRounds_1 else OpenSse.mainLoopRounds_2

theorem post_eq (p : Bool) : post p = feed p ++ [save p (tempReg p)] ++ writes p ++
    Small.OpenTail.adjust true (blocks p) := by cases p <;> rfl

theorem hash_fit (fit : 64*(i+blocks p) ≤ b.len) : 64*i+16*hashes p ≤ b.len := by
  cases p <;> simp only [blocks,hashes,Bool.false_eq_true,↓reduceIte] at * <;> omega

private theorem write_groups (h : Batch.At b (64*i) 0 s) (l : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (slot : Saved p s (tempReg p) s)
    (fit : 64*(i+blocks p) ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideStore.Rows p s.vg st i chacha20stream.keyBlock)
    (acc : Acc s (b.openPrefix (64*i+16*hashes p) r0 r1 aad)) :
    ∃ t w, execBlock I (writes p) s = some (t,w) ∧ Batch.At b (64*i) (64*blocks p) t ∧
      Buffer.Control s t ∧ Acc t (b.openPrefix (64*(i+blocks p)) r0 r1 aad) := by
  rw [Nat.mul_add] at fit ⊢
  cases p
  · obtain ⟨t, _, e, ht, f⟩ := sse_stores h l frame slot fit len ks rows
    exact ⟨t, _, e, ht, f.control, f.acc acc⟩
  · rw [← Nat.mul_add]
    exact avx_stores h l frame slot fit len ks rows acc

theorem store_batch (c : b.Cursor (64*i) s) (l : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (table : Table s b) (sigma : row st 0 = Table.lane 0) (len : st.length = 16)
    (fit : 64*(i+blocks p) ≤ b.len) (ks : b.ks = ksOf st n) (slots : Slots p s.vg st i)
    (rows : WideStore.Rows p s.vg st i (chacha20.innerBlock^[10]))
    (acc : Acc s (b.openPrefix (64*i+16*hashes p) r0 r1 aad)) :
    ∃ t b' w, execBlock I (post p) s = some (t,w) ∧ Next p s b t b' st i kp r0 r1 key aad rest := by
  obtain ⟨v, _, add, fed, f, regs, mem⟩ := WideStore.add len slots rows
  have cv : b.Cursor (64*i) v := ⟨by rw [regs,c.src], by rw [regs,c.dst],
    by rw [regs]; exact c.len, by rw [mem]; exact c.done⟩
  have lv := l.after f.control
  have fv := frame.after c.done cv.done f.control
  let u := spilled p v (tempReg p)
  have save := save_eq lv fv p (tempReg p)
  obtain ⟨scratch, h, fr⟩ := borrow p (tempReg p) cv lv fv
  have lu := lv.after scratch.toControl
  have eq : WideInit.Changes p s u := ⟨f.control.trans scratch.toControl,
    .inr ⟨OpenXor.data p v.vg (tempReg p), by rw [← mem,spillAt,← regs]; rfl⟩⟩
  have prev : Previous p u.vg st (i+blocks p) := by
    have savedSlots := eq.slots l slots
    cases p
    · exact Previous.sse savedSlots
    · exact Previous.avx savedSlots
  have tu := (table.after f.control c.done cv.done).refresh lv scratch
  have au : Acc u ((b.refresh v u).openPrefix (64*i+16*hashes p) r0 r1 aad) := by
    rw [refresh_prefix fv.stack u (hash_fit fit)]
    exact ⟨(f.acc acc).lt,(f.acc acc).mod⟩
  obtain ⟨w, _, xor, hw, g, a⟩ := write_groups h lu fr (saved p v (tempReg p)) fit len (n := n) ks fed au
  obtain ⟨t, move, next⟩ := step lu fr tu h.done sigma len prev g hw fit a
  rw [post_eq]
  exact ⟨t, _, _, execBlock_append_of (execBlock_append_of (execBlock_append_of add save) xor) move,
    next.state, rfl, rfl, fun z ret => ((next.back z ret).refresh fv.stack scratch).before frame.stack
      c.done cv.done f.control⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit
