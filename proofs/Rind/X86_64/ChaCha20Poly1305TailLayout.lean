module
public import Rind.X86_64.ChaCha20Poly1305SealDispatch
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# Deriving the tail accesses from the caller's regions

RBP is aligned inside the first 32 bytes above RSP. All live counters
end before the saved registers and miss both the static and the entire
in-place buffer, even when the hash cursor trails the input pointer.
-/

namespace rind.x86_64.chacha20poly1305asm

structure Layout (s : S) : Prop where
  base : (s.vg.gpr .rbp - s.vg.gpr .rsp).toNat ≤ 32
  aligned : (s.vg.gpr .rbp).toNat % 32 = 0
  table : Mem.Sep (s.vg.gpr .rsp) 376 (s.vg.syms constsName) (8 * consts.length)

example : 8 * consts.length = 448 := rfl

namespace Layout

variable {s : S} {a c x y : Addr} {n m i j : Nat}

theorem within (x a c : Addr) : (x - a).toNat ≤ (c - a).toNat + (x - c).toNat := by
  rw [show x - a = (c - a) + (x - c) by bv_omega, BitVec.toNat_add]
  exact Nat.mod_le _ _

theorem apart (sep : Mem.Sep a n c m) (left : (x - a).toNat + i ≤ n) (right : (y - c).toNat + j ≤ m)
    (pos : 0 < i) (pos' : 0 < j) : i ≤ (y - x).toNat ∧ j ≤ (x - y).toNat := by
  have l := within y a x
  have r := within x c y
  have ly := mt (sep y) (not_not.mpr (show (y-c).toNat < m by omega))
  have rx := sep x (by omega)
  omega

theorem stack (h : Layout s) {o : Addr} (endAt : o.toNat + n ≤ 288) :
    (s.vg.gpr .rbp + o - s.vg.gpr .rsp).toNat + n ≤ 320 := by
  have := h.base
  bv_omega

theorem constant (h : Layout s) {o : Int} (lim : (BitVec.ofInt 64 o).toNat + n ≤ 448)
    (slot : (x - s.vg.gpr .rsp).toNat + n ≤ 320) (pos : 0 < n) : Sep n x (kAt s.vg.syms o) := by
  apply apart h.table (by omega : (x - s.vg.gpr .rsp).toNat + n ≤ 376) _ pos pos
  rw [kAt, show ∀ a b : Addr, a + b - a = b by intros; bv_omega]
  exact lim

end Layout

namespace Interleave.Small.Init

variable {s : S} {b : Buffer} {d : Width} {p : Bool} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region} {n j i : Nat} {st : WideFeed.Block}

theorem counter_bound (h : Layout s) (p : Bool) (r : Group) :
    (addr p s.vg r - s.vg.gpr .rsp).toNat + bytes p ≤ 320 := by
  apply h.stack
  cases p <;> cases r <;> decide +kernel

theorem counter_align (h : Layout s) (p : Bool) (r : Group) :
    (addr p s.vg r).toNat % bytes p = 0 := by
  have align := h.aligned
  unfold addr spillAt
  have step : (BitVec.ofInt 64 (offset p r)).toNat % bytes p = 0 := by
    cases p <;> cases r <;> decide +kernel
  rw [BitVec.toNat_add]
  cases p <;> simp [bytes] at step ⊢ <;> omega

theorem dest (h : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (d : Width) : Dest d s.vg := by
  refine ⟨fun r _ => counter_align h _ r, ?_, ?_⟩
  · intro r _
    rw [frame.wr]
    refine inR (List.mem_cons_self ..) ?_
    exact le_trans (counter_bound h _ r) (by decide : 320 ≤ 376)
  · intro r _
    apply h.constant _ (counter_bound h _ r)
    all_goals cases paired d <;> decide +kernel

theorem readable (frame : b.Frame s kp r0 r1 key aad rest) (fit : j + 16*n ≤ b.len) :
    ∀ i < n, InRegions (s.vg.rd ++ s.vg.wr) (b.atByte j + BitVec.ofNat 64 (16*i)) 16 := by
  intro i hi
  rw [Buffer.atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRegions_rw (Buffer.access frame.writable (j := j + 16*i) (by omega))

theorem apart (h : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (d : Width)
    (fit : j + 16*n ≤ b.len) : Apart d s.vg (b.atByte j) n := by
  constructor
  · intro o ho r _
    apply h.constant _ (counter_bound h _ r)
    · cases paired d <;> decide +kernel
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> cases paired d <;> decide +kernel
  · intro i hi r _
    have bound := b.bound
    have slot := counter_bound h (paired d) r
    apply Layout.apart frame.stack (by omega :
      (addr (paired d) s.vg r - s.vg.gpr .rsp).toNat + bytes (paired d) ≤ 376) _ _ (by decide : 0 < 1)
    · rw [Buffer.atByte, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
      omega
    · cases paired d <;> decide

end Interleave.Small.Init

end rind.x86_64.chacha20poly1305asm
