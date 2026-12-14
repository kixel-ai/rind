module
public import Rind.X86_64.ChaCha20Poly1305SseNext
public import Rind.X86_64.ChaCha20Poly1305SealRounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (keyBlock ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# AVX2 seal's delayed ciphertext stores

The previous batch still has two Poly1305 blocks to authenticate.
After those reads the output cursor catches up and all eight
ChaCha20 blocks can be written in place.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

open WideFeed (Block)
open WideStore
open SealHash (value)

variable {s t u : S} {b : Buffer} {st : Block} {i j n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def sync := SealHash.Mode.pair.hash polyMulx ++ [.lea .rdi (m .rdi 32)]
def pairs := (packed ++ [reload true .xmm0]) ++ middle true ++ Batch.avx .first 384
def move : List Ins := [.lea .rsi (m .rsi 512), .vg (.alu .sub .rbx (.imm 512))]

theorem post_eq : SealAvx2.mainLoopRoundsEntry_1 =
    WideStore.feed true ++ [save true .xmm0] ++ sync ++ pairs ++ move ++ SealAvx2.cmpq512Rbx := by
  simp only [SealAvx2.mainLoopRoundsEntry_1, sync, SealHash.Mode.hash, SealHash.Mode.wide,
    SealHash.block, SealHash.move, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
  rfl

private theorem write (h : Batch.At b (64*i) 0 s) (l : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (slot : WideStore.Saved true s .xmm0 s)
    (fit : 64*i+512 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideFeed.eight s.vg st i keyBlock) :
    ∃ t w, execBlock I pairs s = some (t,w) ∧ Batch.At b (64*i) 512 t ∧ Buffer.Keeps s t := by
  obtain ⟨v, _, run, hv, g, next⟩ := avx_pair h l frame slot (by omega) len ks rows
  obtain ⟨u, _, more, hu, f, live⟩ := Batch.run (p := true) (i := i+2) hv [.third,.second] (by simp)
    (by change 64*i+128+256 ≤ b.len; omega) len ks (by omega) next
  obtain ⟨t, _, last, ht, k, _⟩ := Batch.avx_eq (i := i+6) (r := .first) hu fit len ks
    (by change 64*i+384 = 64*(i+6); omega) (fun hi => live hi (by simp))
  exact ⟨t, _, execBlock_append_of (execBlock_append_of run more) last, ht, (g.trans f).trans k⟩

/-- The destination is the Poly1305 cursor. The source always points
to the next byte of plaintext. -/
structure Lag (b : Buffer) (s : S) (i j : Nat) (r0 r1 : Addr) (aad : List VG.Byte) : Prop where
  src : s.vg.gpr .rsi = b.atByte (64*i)
  dst : s.vg.gpr .rdi = b.atByte j
  left : (s.vg.gpr .rbx).toNat = b.len - 64*i
  done : b.Done s.vg.mem (64*i)
  acc : Acc s (value b r0 r1 aad j)

private theorem catch_up (h : Lag b s i j r0 r1 aad) (bytes : j+32 = 64*i)
    (frame : b.Frame s kp r0 r1 key aad rest) (fit : 64*i ≤ b.len) :
    ∃ u w, execBlock I sync s = some (u,w) ∧ b.Cursor (64*i) u ∧ Acc u (value b r0 r1 aad (64*i)) ∧
      Buffer.Control s u ∧ u.vg.mem = s.vg.mem ∧ u.vg.xmm = s.vg.xmm ∧ u.vg.ymmHi = s.vg.ymmHi := by
  obtain ⟨v, _, e, f, acc⟩ := SealHash.hashes polyMulx_multiplies .pair h.dst h.done
    bytes.le fit (by omega) frame h.acc
  let u := { v with vg := v.vg.setReg .rdi (v.vg.gpr .rdi + 32) }
  have lea : execBlock I [.lea .rdi (m .rdi 32)] v = some (u,[]) := rfl
  have dst : u.vg.gpr .rdi = b.atByte (64*i) := by
    change v.vg.gpr .rdi + 32 = _
    rw [f.dst]
    change s.vg.gpr .rdi + 32 = _
    rw [h.dst,← bytes,Buffer.atByte,Buffer.atByte,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  change Acc v (value b r0 r1 aad (j+32)) at acc
  rw [bytes] at acc
  exact ⟨u, _, execBlock_append_of e lea, ⟨f.src.trans h.src,dst,
    by change (v.vg.gpr .rbx).toNat = _; rw [f.len,h.left],by change b.Done v.vg.mem _; rw [f.mem]; exact h.done⟩,
    ⟨acc.lt,acc.mod⟩,f.toControl.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,f.mem,f.xmm,f.hi⟩

theorem store (h : Lag b s i j r0 r1 aad) (bytes : j+32 = 64*i) (l : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (slot : WideStore.Saved true s .xmm0 s)
    (fit : 64*i+512 ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : WideFeed.eight s.vg st i keyBlock) :
    ∃ t w, execBlock I (sync ++ pairs) s = some (t,w) ∧ Batch.At b (64*i) 512 t ∧
      Buffer.Control s t ∧ Acc t (value b r0 r1 aad (64*i)) := by
  obtain ⟨u, _, e, c, a, f, mem, lo, hi⟩ := catch_up h bytes frame (by omega)
  have saved : WideStore.Saved true u .xmm0 u := by
    simp only [WideStore.Saved,spillAt,f.bp,mem,OpenXor.data,State.ymm,lo,hi]
    exact slot
  have live : WideFeed.eight u.vg st i keyBlock := by
    simp only [WideFeed.eight,Rows8,Rows2,Rows,lo,hi]
    exact rows
  obtain ⟨t, _, run, ht, g⟩ := write (Batch.start c (by rw [f.wr]; exact frame.writable))
    (l.after f) (frame.after h.done c.done f) saved fit len ks live
  exact ⟨t, _, execBlock_append_of e run, ht, f.trans g.control, g.acc a⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline
