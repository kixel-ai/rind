module
public import Rind.X86_64.ChaCha20Poly1305TailLayout
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# Loading the shared ChaCha20-Poly1305 static

The wrapper supplies the 64-bit words of the generated object at its
symbol. The two vector widths read the same words in little-endian
order, including the variable mask for the partial ciphertext block.
-/

namespace rind.x86_64.chacha20poly1305asm

structure Table (s : S) (b : Buffer) : Prop where
  aligned : (s.vg.syms constsName).toNat % 32 = 0
  read : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName) (8 * consts.length)
  word : ∀ i < consts.length,
    s.vg.mem.readW (s.vg.syms constsName + BitVec.ofNat 64 (8*i)) 64 = consts[i]!
  sep : Mem.Sep (s.vg.syms constsName) (8 * consts.length) b.ptr b.len

namespace Table

variable {s t : S} {b : Buffer} {i j : Nat}

theorem after (h : Table s b) (ctrl : Buffer.Control s t) (before : b.Done s.vg.mem i)
    (done : b.Done t.vg.mem j) : Table t b := by
  refine ⟨by rw [ctrl.syms]; exact h.aligned, by rw [ctrl.rd, ctrl.wr, ctrl.syms]; exact h.read,
    ?_, by rw [ctrl.syms]; exact h.sep⟩
  intro k hk
  rw [ctrl.syms, ← h.word k hk]
  apply Mem.readW_congr
  intro n hn
  exact (Buffer.outside done h.sep (8*k) 8 (by omega) n hn).trans
    (Buffer.outside before h.sep (8*k) 8 (by omega) n hn).symm

theorem refresh (h : Table s b) (layout : Layout s) (f : Buffer.Scratch s t) :
    Table t (b.refresh s t) := by
  refine ⟨by rw [f.syms]; exact h.aligned, by rw [f.rd, f.wr, f.syms]; exact h.read,
    ?_, by rw [f.syms]; exact h.sep⟩
  intro k hk
  rw [f.syms, ← h.word k hk]
  apply Mem.readW_congr
  intro n hn
  apply f.mem
  right
  by_contra! lt
  apply layout.table _ (lt.trans (by decide : 320 < 376))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by change k < 56 at hk; omega)]
  omega

private theorem number (m : Mem) (a : Addr) (n : Nat) :
    (m.readW a (8*n)).toNat = leNum (VG.Spec.Poly1305.bytesAt m a n) := by
  rw [Mem.readW, BitVec.toNat_setWidth, Nat.mul_div_cancel_left _ (by decide : 0 < 8), Nat.mod_eq_of_lt,
    read_toNat]
  exact BitVec.isLt _

theorem halves (m : Mem) (a : Addr) (n : Nat) :
    m.readW a (8*n + 8*n) = m.readW (a + BitVec.ofNat 64 n) (8*n) ++ m.readW a (8*n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (m.readW a (8*n)).isLt, Nat.shiftLeft_eq,
    ← Nat.mul_add, number, bytesAt_add, leNum_append, bytesAt_length, number, number, pow_mul]
  rw [show (2:Nat)^8 = 256 from rfl, Nat.mul_comm, Nat.add_comm]

def lane (i : Nat) := consts[2*i+1]! ++ consts[2*i]!

theorem load (h : Table s b) (i : Nat) (hi : i < 28) :
    s.vg.load128 (s.vg.syms constsName + BitVec.ofNat 64 (16*i)) = some (lane i) := by
  rw [State.load128, ite_eq_left (InRegions.sub h.read (16*i) 16 (by change _ ≤ 448; omega)),
    halves _ _ 8, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16*i+8 = 8*(2*i+1) by omega, show 16*i = 8*(2*i) by omega,
    h.word _ (by change _ < 56; omega), h.word _ (by change _ < 56; omega)]
  rfl

theorem pair (h : Table s b) (i : Nat) (hi : i+1 < 28) :
    s.vg.load256 (s.vg.syms constsName + BitVec.ofNat 64 (16*i)) = some (lane (i+1) ++ lane i) := by
  have word (k : Nat) (hk : k < 28) :
      s.vg.mem.readW (s.vg.syms constsName + BitVec.ofNat 64 (16*k)) 128 = lane k := by
    have e := h.load k hk
    unfold State.load128 at e
    rw [ite_eq_left (InRegions.sub h.read (16*k) 16 (by change _ ≤ 448; omega))] at e
    exact Option.some.inj e
  rw [State.load256, ite_eq_left (InRegions.sub h.read (16*i) 32 (by change _ ≤ 448; omega)),
    halves _ _ 16, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_succ, word _ hi, word _ (by omega)]

theorem align (h : Table s b) (o : Int) (n : Nat) (size : n = 16 ∨ n = 32)
    (off : (BitVec.ofInt 64 o).toNat % n = 0) : (kAt s.vg.syms o).toNat % n = 0 := by
  have := h.aligned
  rw [kAt, BitVec.toNat_add]
  rcases size with rfl | rfl <;> omega

theorem masks (h : Table s b) (d : Interleave.Small.Width) : Interleave.Small.masks d s.vg := by
  have x : Masks s.vg := ⟨h.align _ _ (.inl rfl) (by decide), h.align _ _ (.inl rfl) (by decide),
    h.load 2 (by decide), h.load 4 (by decide)⟩
  have y : MasksY s.vg := ⟨h.pair 2 (by decide), h.pair 4 (by decide)⟩
  cases d <;> first | exact x | exact y

theorem mask (h : Table s b) (layout : Layout s) (rem : 0 < b.len % 16) : SealHash.SavedMask b s := by
  let i := b.len % 16 - 1
  have hi : i < 15 := by unfold i; omega
  let ptr := Partial.maskAddr s.vg.syms (b.len % 16)
  have eq : ptr = s.vg.syms constsName + BitVec.ofNat 64 (16*(12+i)) := by
    change s.vg.syms constsName + BitVec.ofNat 64 192 + BitVec.ofNat 64 (16*i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have inside (x : Addr) (hx : (x - ptr).toNat < 16) : (x - s.vg.syms constsName).toNat < 8 * consts.length := by
    have a := Layout.within x (s.vg.syms constsName) ptr
    have p : (ptr - s.vg.syms constsName).toNat = 16*(12+i) := by
      rw [eq, Mem.sub_ofNat_toNat _ (by omega)]
    change _ < 448
    omega
  refine ⟨⟨?_, ?_, fun x hx => h.sep x (inside x hx)⟩, fun x hx ht =>
    layout.table x (by omega) (inside x ht)⟩
  · change ptr.toNat % 16 = 0
    have := h.aligned
    rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16*(12+i) < 2^64)]
    omega
  · change s.vg.load128 ptr = some (consts[25 + 2*i]! ++ consts[24 + 2*i]!)
    rw [eq, h.load _ (by omega), lane, Nat.mul_add, show 2*12+2*i+1 = 25+2*i by omega]

end Table

end rind.x86_64.chacha20poly1305asm

/-- info: 'rind.x86_64.chacha20poly1305asm.Table.mask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Table.mask
