module
public import Rind.X86_64.ChaCha20Poly1305SealHash
public import Rind.X86_64.ChaCha20Poly1305OpenXor
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# Seal's store before the hash

The AVX2 loop advances RSI immediately, the SSE loop between the add
and multiply. RDI always points at the ciphertext to be hashed.
-/

namespace rind.x86_64.chacha20poly1305asm.SealHash

inductive Mode | sse | pair | half

namespace Mode

def wide : Mode → Bool
  | .pair => true
  | _ => false

def later : Mode → Bool
  | .sse => true
  | _ => false

def size (d : Mode) := OpenXor.width d.wide

def store : Mode → List Ins
  | .sse => SealSse.upTo128TailXor_1.take 4
  | .pair => SealAvx2.shortLoop_1.take 4
  | .half => SealAvx2.shortTail_1.take 4

def row (d : Mode) (g : State) : BitVec (8 * d.size) := OpenXor.data d.wide g .xmm0

def src (d : Mode) (x : Addr) := if d.later then x else x + BitVec.ofNat 64 d.size

end Mode

def Left (d : Mode) (s t : S) : Prop :=
  ∀ r : XReg, r ≠ .xmm3 → (r ≠ .xmm0 ∨ d = .half) →
    t.vg.xmm r = s.vg.xmm r ∧ t.vg.ymmHi r = s.vg.ymmHi r

structure Stored (d : Mode) (s t : S) : Prop extends Buffer.Keeps s t where
  src : t.vg.gpr .rsi = d.src (s.vg.gpr .rsi)
  dst : t.vg.gpr .rdi = s.vg.gpr .rdi
  len : t.vg.gpr .rbx = s.vg.gpr .rbx - BitVec.ofNat 64 d.size
  mem : t.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi)
    (d.row s.vg ^^^ s.vg.mem.readW (s.vg.gpr .rsi) (8 * d.size))
  left : Left d s t

variable {d : Mode} {b : Buffer} {s t : S} {j : Nat}

private theorem store_eq (d : Mode) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) d.size)
    (hw : InRegions s.vg.wr (s.vg.gpr .rdi) d.size) :
    ∃ t w, execBlock I d.store s = some (t, w) ∧ Stored d s t := by
  let x := s.vg.gpr .rbx
  let y := BitVec.ofNat 64 d.size
  let a : S := {s with vg := (arithFlags s.vg (x - y) (x.toNat < y.toNat)
    (subOverflow x y (x - y))).setReg .rbx (x - y)}
  have sub : execBlock I [(.vg (.alu .sub .rbx (.imm d.size)))] s = some (a, []) := by cases d <;> rfl
  have hs : a.vg.ea (m .rsi 0) = s.vg.gpr .rsi := BitVec.add_zero _
  have hd : a.vg.ea (m .rdi 0) = s.vg.gpr .rdi := BitVec.add_zero _
  cases d
  · have hx := xorSse_store a .xmm0 .xmm3 (by decide) (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
    dsimp only at hx
    rw [hs, hd] at hx
    refine ⟨_, _, execBlock_append_of sub hx.1, ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
    · intro r h
      simp only [List.mem_cons, not_or] at h
      change (if r = .rbx then _ else s.vg.gpr r) = _
      rw [ite_eq_right h.2.2.1]
    · intro r ne h
      have nr := h.resolve_right (by simp)
      change (if r = .xmm0 then _ else if r = .xmm3 then _ else s.vg.xmm r) = _ ∧ _
      rw [ite_eq_right nr, ite_eq_right ne]
      exact ⟨rfl,rfl⟩
  · have hx := xorAvx256_store a .xmm0 .xmm0 (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
    dsimp only at hx
    rw [hs, hd] at hx
    have split : Mode.pair.store =
        [.vg (.alu .sub .rbx (.imm Mode.pair.size))] ++
        [.vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)), .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0)] ++
        [.lea .rsi (m .rsi 32)] := rfl
    refine ⟨?_, ?_, ?run, ?_⟩
    case run => rw [split, execBlock_append, execBlock_append_of sub hx.1]; rfl
    refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
    · intro r h
      simp only [List.mem_cons, not_or] at h
      change (if r = .rsi then _ else if r = .rbx then _ else s.vg.gpr r) = _
      rw [ite_eq_right h.1, ite_eq_right h.2.2.1]
    · intro r _ h
      have nr := h.resolve_right (by simp)
      change (if r = .xmm0 then _ else s.vg.xmm r) = _ ∧ (if r = .xmm0 then _ else s.vg.ymmHi r) = _
      rw [ite_eq_right nr, ite_eq_right nr]
      exact ⟨rfl, rfl⟩
  · have hx := xorAvx128_store a .xmm3 .xmm0 (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
    dsimp only at hx
    rw [hs, hd] at hx
    have split : Mode.half.store =
        [.vg (.alu .sub .rbx (.imm Mode.half.size))] ++
        [.vg (.vbinLoad .vpxor .l128 .xmm3 .xmm0 (m .rsi 0)), .vg (.vmovdquStore .l128 (m .rdi 0) .xmm3)] ++
        [.lea .rsi (m .rsi 16)] := rfl
    refine ⟨?_, ?_, ?run, ?_⟩
    case run => rw [split, execBlock_append, execBlock_append_of sub hx.1]; rfl
    refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
    · intro r h
      simp only [List.mem_cons, not_or] at h
      change (if r = .rsi then _ else if r = .rbx then _ else s.vg.gpr r) = _
      rw [ite_eq_right h.1, ite_eq_right h.2.2.1]
    · intro r ne _
      change (if r = .xmm3 then _ else s.vg.xmm r) = _ ∧ (if r = .xmm3 then _ else s.vg.ymmHi r) = _
      rw [ite_eq_right ne, ite_eq_right ne]
      exact ⟨rfl, rfl⟩

theorem store (c : b.Cursor j s) (wr : InRegions s.vg.wr b.ptr b.len) (fit : j + d.size ≤ b.len)
    (row : (d.row s.vg).toLEBytes = (b.ks.drop j).take d.size) :
    ∃ t w, execBlock I d.store s = some (t, w) ∧ Stored d s t ∧ b.Done t.vg.mem (j+d.size) ∧
      (t.vg.gpr .rbx).toNat = b.len - (j+d.size) := by
  have access := Buffer.access wr fit
  obtain ⟨t, _, e, out⟩ := store_eq d s (by rw [c.src]; exact inRegions_rw access) (by rw [c.dst]; exact access)
  refine ⟨t, _, e, out, ?_, ?_⟩
  · rw [out.mem, c.src, c.dst]
    exact c.done.xor fit _ row
  · have num : (BitVec.ofNat 64 d.size).toNat = d.size := by cases d <;> rfl
    rw [out.len, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 _).toNat ≤ _; rw [num, c.len]; omega), num, c.len]
    omega

end rind.x86_64.chacha20poly1305asm.SealHash

/-- info: 'rind.x86_64.chacha20poly1305asm.SealHash.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.SealHash.store
