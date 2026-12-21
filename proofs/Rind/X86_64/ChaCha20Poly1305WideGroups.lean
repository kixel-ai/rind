module
public import Rind.X86_64.ChaCha20Poly1305Serial
public import Rind.X86_64.ChaCha20Poly1305Packed
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (bump keyBlock ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The middle groups of a full-width XOR

SSE4.1 seal restores XMM14 before the middle stores. Open borrows
XMM12 from the last group and needs it only after the middle stores.
The AVX2 permutation borrows YMM0 and restores it immediately.
-/

namespace rind.x86_64.chacha20poly1305asm.WideStore

open WideFeed (Block)
open Batch (At)
open Interleave.Small (get words)

def middle (p : Bool) := Batch.code p [.third,.second] (64 * Batch.stride p)

variable {s t u : S} {p : Bool} {r : XReg} {b : Buffer} {st : Block} {i j n o : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

theorem borrow (p : Bool) (r : XReg) (h : b.Cursor j s) (layout : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) :
    let u := spilled p s r
    Buffer.Scratch s u ∧ At (b.refresh s u) j 0 u ∧ (b.refresh s u).Frame u kp r0 r1 key aad rest := by
  have f := scratch layout p r
  exact ⟨f, ⟨h.src, h.dst, h.len, frame.writable, h.done.refresh frame.stack f⟩, frame.refresh f⟩

theorem unspill (h : Saved p s r u) (layout : Layout u) (frame : b.Frame u kp r0 r1 key aad rest)
    (c : At b j 0 u) (f : Buffer.Keeps u t) (out : At b j o t) :
    ∃ v w, execBlock I [reload p r] t = some (v,w) ∧ At b j o v ∧ Buffer.Keeps u v ∧
      v.vg.xmm r = s.vg.xmm r ∧ (p → v.vg.ymmHi r = s.vg.ymmHi r) ∧
      ∀ x ≠ r, v.vg.xmm x = t.vg.xmm x ∧ v.vg.ymmHi x = t.vg.ymmHi x := by
  have slot := h.after layout frame.stack f.control c.done out.done
  obtain ⟨v, _, run, g, regs, mem, keep⟩ := restore slot (layout.after f.control)
    (frame.after c.done out.done f.control)
  exact ⟨v, _, run, ⟨by rw [regs, out.src], by rw [regs, out.dst], by rw [regs, out.len],
    by rw [g.wr]; exact out.wr, by rw [mem]; exact out.done⟩, f.trans g, keep⟩

theorem middle_sse (h : At b (64*i) 64 s) (fit : 64*i+192 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (a : get false .third s.vg = words (keyBlock (bump st (i+2))))
    (c : get false .second s.vg = words (keyBlock (bump st (i+3)))) :
    ∃ t w, execBlock I (middle false) s = some (t,w) ∧ At b (64*i) 192 t ∧ Buffer.Keeps s t ∧
      get false .first t.vg = get false .first s.vg := by
  obtain ⟨u, _, e, hu, f, other⟩ := Batch.sse_eq (i := i+1) (r := .third) h (by omega) len ks (by omega) a
  obtain ⟨t, _, run, ht, g, rest⟩ := Batch.sse_eq (i := i+2) (r := .second) hu (by omega) len ks (by omega)
    ((other _ (by simp) false).trans c)
  exact ⟨t, _, execBlock_append_of e run, ht, f.trans g,
    (rest _ (by simp) _).trans (other _ (by simp) _)⟩

private theorem avx_rows {g : State} (h : WideFeed.eight g st i keyBlock) :
    Batch.Available true g st (i+2) [.third,.second] := by
  refine ⟨?_, ?_, OpenXor.wide_avx h⟩
  · intro hi _
    obtain ⟨⟨a,b,c,d⟩,e,f,k,l⟩ := h.2.1
    cases hi
    · exact Prod.ext a (Prod.ext b (Prod.ext c d))
    · exact Prod.ext e (Prod.ext f (Prod.ext k l))
  · intro hi _
    obtain ⟨⟨a,b,c,d⟩,e,f,k,l⟩ := h.2.2.1
    cases hi
    · exact Prod.ext a (Prod.ext b (Prod.ext c d))
    · exact Prod.ext e (Prod.ext f (Prod.ext k l))

theorem avx_pair (h : At b (64*i) 0 s) (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (slot : Saved true s .xmm0 s) (fit : 64*i+128 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideFeed.eight s.vg st i keyBlock) :
    ∃ t w, execBlock I (packed ++ [reload true .xmm0]) s = some (t,w) ∧ At b (64*i) 128 t ∧
      Buffer.Keeps s t ∧ Batch.Available true t.vg st (i+2) [.third,.second] := by
  obtain ⟨u, _, e, hu, f, same⟩ := first_avx h fit len ks rows.1
  obtain ⟨t, _, load, ht, keep, lo, hi, other⟩ := unspill slot layout frame h f hu
  have later (r : Interleave.Group) (high : Bool) : get high r t.vg = get high r s.vg := by
    have eq (x : XReg) (hx : x ∉ regs) : t.vg.xmm x = s.vg.xmm x ∧ t.vg.ymmHi x = s.vg.ymmHi x := by
      have pair := other x (by rintro rfl; simp [regs] at hx)
      exact ⟨pair.1.trans (same _ hx).1, pair.2.trans (same _ hx).2⟩
    have e0 : t.vg.ymmHi .xmm0 = s.vg.ymmHi .xmm0 := hi rfl
    cases r <;> cases high <;>
      simp [Interleave.Small.get, Interleave.Small.lane, Interleave.Group.apply, lo, e0,
        (fun x hx => (eq x hx).1), (fun x hx => (eq x hx).2), regs]
  obtain ⟨a,c,d⟩ := avx_rows rows
  exact ⟨t, _, execBlock_append_of e load, ht, keep,
    fun hi ok => (later _ _).trans (a hi ok), fun hi ok => (later _ _).trans (c hi ok),
    fun hi ok => (later _ _).trans (d hi ok)⟩

end rind.x86_64.chacha20poly1305asm.WideStore
