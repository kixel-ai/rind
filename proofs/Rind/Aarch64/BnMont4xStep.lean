module
public import Rind.Aarch64.BnMont4xMemory
@[expose] public section

/-! One word of y over four limbs. The first row and the later rows use
separate copies of both loops, which `fst` selects. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r : Nat}

def redClob : List Reg :=
  [.x0, .x10, .x11, .x12, .x13, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28]

/-- The accumulator in X19 to X22, with its top in X0 and the pending carry. -/
def win (g : VG.AArch64.State) : Nat :=
  quad (g.gpr .x19) (g.gpr .x20) (g.gpr .x21) (g.gpr .x22) + 2^256 * ((g.gpr .x0).toNat + g.c.toNat)

def quadA (g : VG.AArch64.State) := quad (g.gpr .x6) (g.gpr .x7) (g.gpr .x8) (g.gpr .x9)
def quadN (g : VG.AArch64.State) := quad (g.gpr .x14) (g.gpr .x15) (g.gpr .x16) (g.gpr .x17)

theorem win_top (g : VG.AArch64.State) (h : (g.gpr .x0).toNat ≤ 2) :
    win g = quad (g.gpr .x19) (g.gpr .x20) (g.gpr .x21) (g.gpr .x22) + 2^256 * (g.gpr .x0 + bit g.c).toNat := by
  rw [win, add_bit _ _ h]

theorem bit_le (c : Bool) : (bit c).toNat ≤ 1 := by rw [bit_nat]; exact Bool.toNat_le c

def redLabel : Bool → Label
  | true => .mulFirst
  | false => .mulRed

def tailLabel : Bool → Label
  | true => .mulFirstTail
  | false => .mulTail

structure RedOut (p : Args) (u : S) (i r : Nat) (u' : S) (q : W) : Prop where
  mem : u'.vg.mem = u.vg.mem.write (ptr p.low i) 8 q
  eq : 2^64 * win u'.vg = win u.vg + quadA u.vg * (u.vg.gpr .x24).toNat + quadN u.vg * q.toNat
  small : (u'.vg.gpr .x0).toNat ≤ 1
  b : u'.vg.gpr .x24 = u.vg.mem.read (ptr p.y (r+(i+1)%4)) 8
  out : u'.vg.gpr .x26 = ptr p.low (i+1)
  nib : u'.vg.gpr .x28 = bytes ((i+1)%4)
  frame : Frame u u' [] redClob

theorem red_core (fst : Bool) (acc : Access p u.vg) (hr : r+4 ≤ p.k) (hi : i < 4)
    (y : u.vg.gpr .x2 = ptr p.y r) (out : u.vg.gpr .x26 = ptr p.low i) (nib : u.vg.gpr .x28 = bytes i)
    (small : (u.vg.gpr .x0).toNat ≤ 2)
    (inv : ((u.vg.gpr .x14).toNat * (u.vg.gpr .x4).toNat + 1) % 2^64 = 0) :
    ∃ u', execBlock I (piece (redLabel fst)).1 u =
        some (u', [.addr (ptr p.y (r+(i+1)%4)), .addr (ptr p.low i)]) ∧
      (∃ q, RedOut p u i r u' q) ∧ (fst = true → u'.vg.gpr .x10 = u.vg.gpr .x27 - u.vg.gpr .x1) := by
  have rot := nib_next hi
  have hm : (i+1)%4 < 4 := Nat.mod_lt _ (by decide)
  have red := red_nat (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22)
    (u.vg.gpr .x6) (u.vg.gpr .x7) (u.vg.gpr .x8) (u.vg.gpr .x9)
    (u.vg.gpr .x14) (u.vg.gpr .x15) (u.vg.gpr .x16) (u.vg.gpr .x17)
    (u.vg.gpr .x24) (u.vg.gpr .x4) (u.vg.gpr .x0 + bit u.vg.c) inv
  cases fst <;> apply ex_of_eq
  case false.h => four_run [redLabel, piece, mulRed, y, out, nib, rot]
  case true.h => four_run [redLabel, piece, mulFirst, y, out, nib, rot]
  case false.ht | true.ht => rfl
  all_goals
    refine ⟨⟨adcV (u.vg.gpr .x19) (u.vg.gpr .x6 * u.vg.gpr .x24) false * u.vg.gpr .x4,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, by four_frame [redClob]⟩⟩, ?_⟩
    · four_out [out]
    · rw [win_top u.vg small, win]
      four_out [quadA, quadN]
      exact red
    · four_out [out]; exact bit_le _
    · four_out [y, nib, rot]
    · four_out [out]
    · four_out [nib, rot]
    · first | (intro h; contradiction) | (intro _; four_out [out])

structure TailOut (p : Args) (u : S) (i r m : Nat) (u' : S) (o : W) : Prop where
  mem : u'.vg.mem = u.vg.mem.write (ptr p.low m) 8 o
  eq : o.toNat + 2^64 * win u'.vg =
    win u.vg + quadA u.vg * (u.vg.gpr .x24).toNat + quadN u.vg * (u.vg.gpr .x25).toNat
  small : (u'.vg.gpr .x0).toNat ≤ 1
  b : u'.vg.gpr .x24 = u.vg.mem.read (ptr p.y (r+(i+1)%4)) 8
  q : u'.vg.gpr .x25 = u.vg.mem.read (ptr p.low ((i+1)%4)) 8
  out : u'.vg.gpr .x26 = ptr p.low (m+1)
  nib : u'.vg.gpr .x28 = bytes ((i+1)%4)
  rest : u'.vg.gpr .x10 = u.vg.gpr .x27 - u.vg.gpr .x1
  frame : Frame u u' [] redClob

theorem tail_core (fst : Bool) {m : Nat} (acc : Access p u.vg) (hr : r+4 ≤ p.k) (hi : i < 4) (hm : m < p.k+4)
    (al : (ptr p.low 0).toNat % 16 = 0) (sp : u.vg.sp = ptr p.low 0)
    (y : u.vg.gpr .x2 = ptr p.y r) (out : u.vg.gpr .x26 = ptr p.low m) (nib : u.vg.gpr .x28 = bytes i)
    (small : (u.vg.gpr .x0).toNat ≤ 2) :
    ∃ u', execBlock I (piece (tailLabel fst)).1 u =
        some (u', [.addr (ptr p.y (r+(i+1)%4)), .addr (ptr p.low ((i+1)%4)), .addr (ptr p.low m)]) ∧
      ∃ o, TailOut p u i r m u' o := by
  have rot := nib_next hi
  have hm' : (i+1)%4 < 4 := Nat.mod_lt _ (by decide)
  have tail := tail_nat (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22)
    (u.vg.gpr .x6) (u.vg.gpr .x7) (u.vg.gpr .x8) (u.vg.gpr .x9)
    (u.vg.gpr .x14) (u.vg.gpr .x15) (u.vg.gpr .x16) (u.vg.gpr .x17)
    (u.vg.gpr .x24) (u.vg.gpr .x25) (u.vg.gpr .x0 + bit u.vg.c)
  cases fst <;> apply ex_of_eq
  case false.h => four_run [tailLabel, piece, mulTail, y, out, nib, rot, sp, al]
  case true.h => four_run [tailLabel, piece, mulFirstTail, y, out, nib, rot, sp, al]
  case false.ht | true.ht => rfl
  all_goals
    refine ⟨_, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by four_frame [redClob]⟩⟩
    · rw [win_top u.vg small, win]
      four_out [quadA, quadN]
      exact tail
    · four_out [out]; exact bit_le _
    · four_out [y, nib, rot]
    · four_out [nib, rot]
    · four_out [out]
    · four_out [nib, rot]
    · four_out [out]

end rind.aarch64.bn
