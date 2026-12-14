module
public import Rind.X86_64.ChaCha20Poly1305OpenHash
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (keyBlock ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Writing an AVX2 open batch

Blocks 30 and 31 of the ciphertext are read before storing pairs
one and three. The final pair overwrites those blocks only after
both multiplications have finished.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)
open WideStore

variable {s u t : S} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

def firstPair := packed ++ [reload true .xmm0]

def avxStores := across 480 firstPair ++ Batch.avx .third 128 ++
  across 496 (Batch.avx .second 256) ++ Batch.avx .first 384

theorem avx_stores (h : Batch.At b (64*i) 0 s) (l : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (slot : Saved true s .xmm0 s)
    (fit : 64*i+512 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideFeed.eight s.vg st i keyBlock) (acc : Acc s (b.openPrefix (64*i+480) r0 r1 aad)) :
    ∃ t w, execBlock I avxStores s = some (t,w) ∧ Batch.At b (64*i) 512 t ∧ Buffer.Control s t ∧
      Acc t (b.openPrefix (64*(i+8)) r0 r1 aad) := by
  obtain ⟨u, _, e, hu, f, next, a⟩ := hash_across (ops := firstPair) (i := i+2) (rs := [.third,.second])
    (st := st) h (by decide) (by omega) (by omega) frame acc (by
      intro v fv hv
      have saved : Saved true v .xmm0 v := by
        simp only [Saved, spillAt, fv.bp, fv.mem, OpenXor.data, State.ymm, fv.loVec, fv.hiVec]
        exact slot
      have live : WideFeed.eight v.vg st i keyBlock := by
        simp only [WideFeed.eight,Rows8,Rows2,Rows,fv.loVec,fv.hiVec]
        exact rows
      exact avx_pair hv (l.after fv.toControl) (frame.after h.done hv.done fv.toControl)
        saved (by omega) len ks live)
  rw [Batch.Available] at next
  obtain ⟨v, _, run, hv, g, other⟩ := Batch.avx_eq (i := i+2) (r := .third) hu (by omega)
    len ks (by omega) (fun hi => next.1 hi (by simp))
  have restRows : Batch.Available true v.vg st (i+4) [.second] := by
    have rem := next.2
    rw [Batch.Available] at rem
    exact ⟨fun hi ok => (other .second (by simp) hi).trans (rem.1 hi ok),
      fun hi ok => (other .first (by simp) hi).trans (rem.2 hi ok)⟩
  have ctrl := f.trans g.control
  have fr := frame.after h.done hv.done ctrl
  obtain ⟨w, _, run', hw, k, last, a'⟩ := hash_across (k := 496) (ops := Batch.avx .second 256)
    (st := st) (i := i+6) (rs := []) hv (by decide) (by omega) (by omega) fr (g.acc a) (by
      intro x fx hx
      have live := fx.available restRows
      rw [Batch.Available] at live
      obtain ⟨y, _, store, hy, keep, same⟩ := Batch.avx_eq (i := i+4) (r := .second) hx (by omega) len ks
        (by omega) (fun hi => live.1 hi (by simp))
      exact ⟨y, _, store, hy, keep, fun hi ok => (same .first (by simp) hi).trans (live.2 hi ok)⟩)
  obtain ⟨t, _, store, ht, keep, _⟩ := Batch.avx_eq (i := i+6) (r := .first) hw fit len ks
    (by omega) (fun hi => last hi (by simp))
  rw [show 64*i+496+16 = 64*(i+8) by omega] at a'
  exact ⟨t, _, execBlock_append_of (execBlock_append_of (execBlock_append_of e run) run') store,
    ht,(ctrl.trans k).trans keep.control,keep.acc a'⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit
