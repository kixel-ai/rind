module
public import Rind.X86_64.ChaCha20Poly1305OpenHash
public import Rind.X86_64.ChaCha20Poly1305Slide
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

namespace rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen

open OpenExit (Scalar scalar update)
open OpenXor (data width)
open SealHash (Mode Stream)

variable {s t u : S} {b : Buffer} {p : Bool} {d : Mode} {j k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {regions : List Region}

/-!
# Short open's in-place stores

RBX is decremented before authentication. RSI and RDI advance together
after the store. SSE4.1 consumes XMM1, AVX2 consumes all or half of YMM0.
-/

def head (p : Bool) : XReg := if p then .xmm0 else .xmm1

def source (d : Mode) : XReg := head (!d.later)

def put : Mode → List Ins
  | .sse => [.vg (.movdquLoad .xmm3 (m .rsi 0)), x (.bin .pxor .xmm1 .xmm3),
      .vg (.movdquStore (m .rdi 0) .xmm1)]
  | .pair => [.vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
      .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0)]
  | .half => [.vg (.vbinLoad .vpxor .l128 .xmm3 .xmm0 (m .rsi 0)),
      .vg (.vmovdquStore .l128 (m .rdi 0) .xmm3)]

def store (d : Mode) := put d ++ [.lea .rsi (m .rsi d.size), .lea .rdi (m .rdi d.size)]

def sub (d : Mode) : List Ins := [.vg (.alu .sub .rbx (.imm d.size))]

structure Ready (d : Mode) (s t : S) : Prop extends Buffer.Control s t where
  src : t.vg.gpr .rsi = s.vg.gpr .rsi
  dst : t.vg.gpr .rdi = s.vg.gpr .rdi
  len : t.vg.gpr .rbx = s.vg.gpr .rbx - BitVec.ofNat 64 d.size
  mem : t.vg.mem = s.vg.mem
  loVec : t.vg.xmm = s.vg.xmm
  hiVec : t.vg.ymmHi = s.vg.ymmHi

theorem Ready.after (h : Ready d s t) (f : Scalar t u) : Ready d s u :=
  ⟨h.toControl.trans f.toControl,f.src.trans h.src,f.dst.trans h.dst,f.len.trans h.len,
    f.mem.trans h.mem,f.loVec.trans h.loVec,f.hiVec.trans h.hiVec⟩

theorem prepare {a : Nat} (d : Mode) (acc : Acc s a) :
    ∃ t, execBlock I (sub d) s = some (t,[]) ∧ Ready d s t ∧ Acc t a := by
  let x := s.vg.gpr .rbx
  let y := BitVec.ofNat 64 d.size
  let t : S := {s with vg := (arithFlags s.vg (x-y) (x.toNat < y.toNat)
    (subOverflow x y (x-y))).setReg .rbx (x-y)}
  exact ⟨t,by cases d <;> rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,acc.lt,acc.mod⟩

def Left (d : Mode) (s t : S) : Prop :=
  ∀ r : XReg, r ≠ .xmm3 → (r ≠ source d ∨ d = .half) →
    t.vg.xmm r = s.vg.xmm r ∧ t.vg.ymmHi r = s.vg.ymmHi r

private theorem write_eq (d : Mode) (t : S)
    (hr : InRegions (t.vg.rd ++ t.vg.wr) (t.vg.gpr .rsi) d.size)
    (hw : InRegions t.vg.wr (t.vg.gpr .rdi) d.size) :
    ∃ u w, execBlock I (store d) t = some (u,w) ∧ Buffer.Keeps t u ∧ Left d t u ∧
      u.vg.gpr .rsi = t.vg.gpr .rsi + BitVec.ofNat 64 d.size ∧
      u.vg.gpr .rdi = t.vg.gpr .rdi + BitVec.ofNat 64 d.size ∧ u.vg.gpr .rbx = t.vg.gpr .rbx ∧
      u.vg.mem = t.vg.mem.writeW (t.vg.gpr .rdi)
        (data d.wide t.vg (source d) ^^^ t.vg.mem.readW (t.vg.gpr .rsi) (8*width d.wide)) := by
  have hs : t.vg.ea (m .rsi 0) = t.vg.gpr .rsi := BitVec.add_zero _
  have hd : t.vg.ea (m .rdi 0) = t.vg.gpr .rdi := BitVec.add_zero _
  cases d
  · have hx := xorSse_store t .xmm1 .xmm3 (by decide) (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
    dsimp only at hx
    rw [hs, hd] at hx
    refine ⟨?_, ?_, ?run, ?_⟩
    case run => rw [store, put, execBlock_append, hx.1]; rfl
    refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
    · intro r h
      simp only [List.mem_cons, not_or] at h
      change (if r = .rdi then _ else if r = .rsi then _ else t.vg.gpr r) = _
      simp [h.1, h.2.1]
    · intro r ne h
      have nr : r ≠ .xmm1 := h.resolve_right (by simp)
      change (if r = .xmm1 then _ else if r = .xmm3 then _ else t.vg.xmm r) = _ ∧ _
      rw [ite_eq_right nr, ite_eq_right ne]
      exact ⟨rfl,rfl⟩
  · have hx := xorAvx256_store t .xmm0 .xmm0 (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
    dsimp only at hx
    rw [hs, hd] at hx
    refine ⟨?_, ?_, ?run, ?_⟩
    case run => rw [store, put, execBlock_append, hx.1]; rfl
    refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
    · intro r h
      simp only [List.mem_cons, not_or] at h
      change (if r = .rdi then _ else if r = .rsi then _ else t.vg.gpr r) = _
      simp [h.1, h.2.1]
    · intro r _ h
      have nr : r ≠ .xmm0 := h.resolve_right (by simp)
      change (if r = .xmm0 then _ else t.vg.xmm r) = _ ∧ (if r = .xmm0 then _ else t.vg.ymmHi r) = _
      rw [ite_eq_right nr, ite_eq_right nr]
      exact ⟨rfl,rfl⟩
  · have hx := xorAvx128_store t .xmm3 .xmm0 (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
    dsimp only at hx
    rw [hs, hd] at hx
    refine ⟨?_, ?_, ?run, ?_⟩
    case run => rw [store, put, execBlock_append, hx.1]; rfl
    refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
    · intro r h
      simp only [List.mem_cons, not_or] at h
      change (if r = .rdi then _ else if r = .rsi then _ else t.vg.gpr r) = _
      simp [h.1, h.2.1]
    · intro r ne _
      change (if r = .xmm3 then _ else t.vg.xmm r) = _ ∧ (if r = .xmm3 then _ else t.vg.ymmHi r) = _
      rw [ite_eq_right ne, ite_eq_right ne]
      exact ⟨rfl,rfl⟩

theorem write (h : Ready d s t) (c : b.Cursor j s) (wr : InRegions s.vg.wr b.ptr b.len)
    (fit : j+d.size ≤ b.len) (row : (data d.wide s.vg (source d)).toLEBytes = (b.ks.drop j).take d.size) :
    ∃ u w, execBlock I (store d) t = some (u,w) ∧ Buffer.Keeps t u ∧ Left d s u ∧ b.Cursor (j+d.size) u := by
  have access := Buffer.access wr fit
  obtain ⟨u,_,e,f,left,src,dst,len,mem⟩ := write_eq d t
    (by rw [h.wr,h.src,c.src]; exact inRegions_rw access) (by rw [h.wr,h.dst,c.dst]; exact access)
  have same : data d.wide t.vg = data d.wide s.vg := by
    cases d <;> funext r <;> simp [data,Mode.wide,State.ymm,h.loVec,h.hiVec] <;> rfl
  rw [h.src] at src
  rw [h.dst] at dst
  rw [h.mem,h.src,h.dst,same] at mem
  refine ⟨u,_,e,f,?_,c.next fit src dst (len.trans h.len) _ row mem⟩
  intro r ne other
  rw [← h.loVec,← h.hiVec]
  exact left r ne other

end rind.x86_64.chacha20poly1305asm.Interleave.ShortOpen
