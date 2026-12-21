module
public import Rind.X86_64.ChaCha20Poly1305Table
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump stateOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The previous batch's saved rows

The last counter or counter pair of every batch is saved at the lowest
counter slot. Only that slot and the two key rows have to survive until
the next setup. The static supplies the remaining rows and increments.
-/

namespace rind.x86_64.chacha20poly1305asm

open WideFeed (Block)
open Interleave.Small (Width paired)
open Interleave.Small.Init (Source)

def Previous (p : Bool) (g : State) (st : Block) (i : Nat) : Prop :=
  if p then
    0 < i ∧ g.load256 (spillAt g 64) = some (row st 1 ++ row st 1) ∧
    g.load256 (spillAt g 96) = some (row st 2 ++ row st 2) ∧
    g.load256 (spillAt g 160) = some (row (bump st i) 3 ++ row (bump st (i-1)) 3)
  else
    g.load128 (spillAt g 48) = some (row st 1) ∧ g.load128 (spillAt g 64) = some (row st 2) ∧
    g.load128 (spillAt g 96) = some (row (bump st i) 3)

variable {s t : S} {b : Buffer} {p : Bool} {st : Block} {i j k : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

theorem Previous.sse (h : WideFeed.SseSlots s.vg st i) : Previous false s.vg st (i+4) :=
  ⟨h.key0, h.key1, h.ctr4⟩

theorem Previous.avx (h : WideFeed.AvxSlots s.vg st i) : Previous true s.vg st (i+8) :=
  ⟨by omega, h.key0, h.key1, h.ctr4⟩

theorem Layout.align (layout : Layout s) (o : Int) (n : Nat) (size : n = 16 ∨ n = 32)
    (off : (BitVec.ofInt 64 o).toNat % n = 0) : (spillAt s.vg o).toNat % n = 0 := by
  have := layout.aligned
  rw [spillAt, BitVec.toNat_add]
  rcases size with rfl | rfl <;> omega

theorem sigma_eq (key nonce : List VG.Byte) : row (stateOf key 0 nonce) 0 = Table.lane 0 := by
  have first (xs : List chacha20.Word) : row (chacha20stream.sigma ++ xs) 0 = Table.lane 0 := by
    simp only [row, chacha20stream.sigma, List.cons_append, List.nil_append, Nat.reduceMul, Nat.reduceAdd,
      List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rfl
  rw [stateOf, List.append_assoc, List.append_assoc, first]

theorem Previous.source (h : Previous p s.vg st i) (layout : Layout s) (table : Table s b)
    (sigma : row st 0 = Table.lane 0) {d : Width} (pair : paired d = p) : Source d s.vg st i := by
  unfold Source
  rw [pair]
  cases p
  · obtain ⟨k0,k1,c⟩ := h
    refine ⟨by rw [sigma]; exact table.load 0 (by decide), table.load 7 (by decide), k0, k1, c,
      table.align _ _ (.inl rfl) (by decide), table.align _ _ (.inl rfl) (by decide), ?_⟩
    intro o ho
    apply layout.align _ _ (.inl rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨pos,k0,k1,c⟩ := h
    refine ⟨pos, by rw [sigma]; exact table.pair 0 (by decide), table.pair 8 (by decide), k0, k1, c,
      table.align _ _ (.inr rfl) (by decide), table.align _ _ (.inr rfl) (by decide), ?_⟩
    intro o ho
    apply layout.align _ _ (.inr rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> decide +kernel

theorem Layout.after (h : Layout s) (ctrl : Buffer.Control s t) : Layout t :=
  ⟨by rw [ctrl.bp, ctrl.sp]; exact h.base, by rw [ctrl.bp]; exact h.aligned,
    by rw [ctrl.sp, ctrl.syms]; exact h.table⟩

theorem Layout.preserved (h : Layout s) (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len)
    (before : b.Done s.vg.mem j) (after : b.Done t.vg.mem k) (o : Int) (w : Nat)
    (bound : (BitVec.ofInt 64 o).toNat + w / 8 ≤ 288) :
    t.vg.mem.readW (spillAt s.vg o) w = s.vg.mem.readW (spillAt s.vg o) w := by
  apply Mem.readW_congr
  intro ix hix
  have slot := h.stack bound
  have small : ix < 2^64 := by omega
  let x := spillAt s.vg o + BitVec.ofNat 64 ix
  have addr : (x - s.vg.gpr .rsp).toNat < 376 := by
    have e := Layout.within x (s.vg.gpr .rsp) (spillAt s.vg o)
    unfold x at e ⊢
    rw [Mem.sub_ofNat_toNat _ small] at e
    unfold spillAt at e ⊢
    omega
  have out := stack x addr
  unfold x at out
  rw [after, before, List.getElem?_eq_none (by rw [List.length_take, Buffer.length]; omega),
    List.getElem?_eq_none (by rw [List.length_take, Buffer.length]; omega)]

theorem Previous.after (h : Previous p s.vg st i) (layout : Layout s)
    (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (ctrl : Buffer.Control s t)
    (before : b.Done s.vg.mem j) (after : b.Done t.vg.mem k) : Previous p t.vg st i := by
  have same := layout.preserved stack before after
  have eq (o : Int) : spillAt t.vg o = spillAt s.vg o := by rw [spillAt, ctrl.bp]; rfl
  cases p
  · simp only [Previous, Bool.false_eq_true, ↓reduceIte, State.load128, ctrl.rd, ctrl.wr, eq,
      same 48 128 (by decide), same 64 128 (by decide), same 96 128 (by decide)]
    exact h
  · simp only [Previous, ↓reduceIte, State.load256, ctrl.rd, ctrl.wr, eq,
      same 64 256 (by decide), same 96 256 (by decide), same 160 256 (by decide)]
    exact h

end rind.x86_64.chacha20poly1305asm
