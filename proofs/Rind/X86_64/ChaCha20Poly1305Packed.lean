module
public import Rind.X86_64.ChaCha20Poly1305Spill
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (bump keyBlock ksOf length_ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The first two full AVX2 blocks

The first permutation takes its temporary from the last pair. Its
four output vectors contain the first two blocks in stream order.
-/

namespace rind.x86_64.chacha20poly1305asm.WideStore

open Batch (At Chunks Same)
open WideFeed (Block)

def perm : List Ins :=
  [v (.vperm2i128 .xmm0 .xmm7 .xmm3 2), v (.vperm2i128 .xmm7 .xmm7 .xmm3 19),
    v (.vperm2i128 .xmm3 .xmm15 .xmm11 2), v (.vperm2i128 .xmm11 .xmm15 .xmm11 19)]

def regs : List XReg := [.xmm0,.xmm3,.xmm7,.xmm11]

def packed := perm ++ (Batch.loads 0 regs ++ Batch.stores true 0 regs)

private def arrange (g : State) : State :=
  let a := g.setV .l256 .xmm0 (g.xmm .xmm3) (g.xmm .xmm7)
  let b := a.setV .l256 .xmm7 (g.ymmHi .xmm3) (g.ymmHi .xmm7)
  let c := b.setV .l256 .xmm3 (g.xmm .xmm11) (g.xmm .xmm15)
  c.setV .l256 .xmm11 (g.ymmHi .xmm11) (g.ymmHi .xmm15)

variable {s t : S} {b : Buffer} {i n : Nat} {st : Block}

private theorem ordered (fit : 64*i + 128 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : Rows2 s.vg .xmm3 .xmm7 .xmm11 .xmm15 (keyBlock (bump st (i+1))) (keyBlock (bump st (i+2)))) :
    Chunks true b.ks (64*i) (OpenXor.data true (arrange s.vg)) 0 regs := by
  have bound := b.enough
  rw [ks, length_ksOf _ len] at bound
  obtain ⟨⟨a,c,d,e⟩,f,g,h,k⟩ := rows
  simp only [regs, Chunks, OpenXor.width, OpenXor.data, ↓reduceIte, State.ymm, arrange, xmm_setV,
    ymmHi_setV256, reduceCtorEq, a, c, d, e, f, g, h, k, ks, Nat.reduceAdd]
  rw [show 64*i + 64 = 64*(i+1) + 32*0 by omega, show 64*i + 96 = 64*(i+1) + 32*1 by omega]
  exact ⟨OpenXor.chunk32 len (by omega : i < n) 0 (by decide),
    OpenXor.chunk32 len (by omega : i < n) 1 (by decide),
    OpenXor.chunk32 len (by omega : i+1 < n) 0 (by decide),
    OpenXor.chunk32 len (by omega : i+1 < n) 1 (by decide), trivial⟩

theorem first_avx (h : At b (64*i) 0 s) (fit : 64*i + 128 ≤ b.len) (len : st.length = 16)
    (ks : b.ks = ksOf st n)
    (rows : Rows2 s.vg .xmm3 .xmm7 .xmm11 .xmm15 (keyBlock (bump st (i+1))) (keyBlock (bump st (i+2)))) :
    ∃ t w, execBlock I packed s = some (t,w) ∧ At b (64*i) 128 t ∧ Buffer.Keeps s t ∧ Same s t regs := by
  let u := {s with vg := arrange s.vg}
  have e : execBlock I perm s = some (u, []) := rfl
  have hu : At b (64*i) 0 u := ⟨h.src,h.dst,h.len,h.wr,h.done⟩
  have f : Buffer.Keeps s u := ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t, _, run, ht, g, same⟩ := Batch.packed_store hu regs (by decide) fit (ordered fit len ks rows)
  refine ⟨t, _, execBlock_append_of e run, ht, f.trans g, ?_⟩
  intro x hx
  obtain ⟨lo, hi⟩ := same x hx
  rw [lo,hi]
  simp [regs] at hx
  simp [u, arrange, xmm_setV, ymmHi_setV256, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

end rind.x86_64.chacha20poly1305asm.WideStore
