module
public import Rind.Aarch64.BnMul4xMont
@[expose] public section

/-! The square path reserves `16*k + 128` bytes below the incoming stack
pointer. The first `2*k` words are its scratch area and the final sixteen words
hold the frame and saved registers. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm
namespace rind.aarch64.bn.sqr

variable {p : Args}

def low (p : Args) : Addr := p.sp - BitVec.ofNat 64 (16*p.k+128)
def stack (p : Args) : Region := ⟨low p, 16*p.k+128⟩
def fp (p : Args) : Addr := ptr (low p) (2*p.k)

theorem stack_eq (p : Args) : stack p = arr (low p) (2*p.k+16) := by
  rw [stack, arr, show 8*(2*p.k+16) = 16*p.k+128 by omega]

theorem fp_eq (p : Args) : p.sp - 128#64 = fp p := by
  rw [fp, ptr, low, bytes, show 16*p.k+128 = 8*(2*p.k)+128 by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8*(2*p.k)) = a
  bv_omega

theorem frame_size (p : Args) : (stack p).len = 16*p.k+128 := rfl

theorem frame_aligned (p : Args) (h : p.sp.toNat % 16 = 0) : (fp p).toNat % 16 = 0 := by
  rw [← fp_eq p]
  exact aligned_sub (by decide) (Nat.dvd_of_mod_eq_zero h) (by decide)

/-- The public width and alignment conditions used to run the square. -/
structure Width (p : Args) : Prop where
  small : 8 ≤ p.k
  big : p.k < 2^58
  eight : p.k % 8 = 0
  align : p.sp.toNat % 16 = 0

theorem Width.al (v : Width p) : (ptr (low p) 0).toNat % 16 = 0 := by
  rw [ptr_zero]
  apply aligned_sub (by decide) (Nat.dvd_of_mod_eq_zero v.align)
  rw [BitVec.toNat_ofNat]; omega

/-- Read and write permissions suffice for the trace, even with aliased buffers. -/
structure Access (p : Args) (rd wr : List Region) : Prop where
  wt : ∀ i, i < 2*p.k+16 → InRegions wr (ptr (low p) i) 8
  wz : ∀ i, i < p.k → InRegions wr (ptr p.z i) 8
  rt : ∀ i, i < 2*p.k+16 → InRegions (rd ++ wr) (ptr (low p) i) 8
  rz : ∀ i, i < p.k → InRegions (rd ++ wr) (ptr p.z i) 8
  rx : ∀ i, i < p.k → InRegions (rd ++ wr) (ptr p.x i) 8
  rm : ∀ i, i < p.k → InRegions (rd ++ wr) (ptr p.m i) 8
  ri : InRegions (rd ++ wr) p.inv 8

/-- Only the two pointers reloaded as addresses are public in the save area. -/
structure Saved (p : Args) (m : Mem) : Prop where
  z : m.read (ptr (low p) (2*p.k+12)) 8 = p.z
  n : m.read (ptr (low p) (2*p.k+13)) 8 = p.m

theorem Saved.put {m : Mem} {i : Nat} {x : W} (v : Width p)
    (hi : i < 2*p.k ∨ i = 2*p.k+14) (h : Saved p m) :
    Saved p (m.write (ptr (low p) i) 8 x) := by
  have := v.big
  exact ⟨(other_slot _ _ _ (by omega) (by omega) (by omega)).trans h.z,
    (other_slot _ _ _ (by omega) (by omega) (by omega)).trans h.n⟩

theorem save (v : Width p) (m : Mem) :
    Saved p ((m.write (ptr (low p) (2*p.k+12)) 8 p.z).write (ptr (low p) (2*p.k+13)) 8 p.m) := by
  have := v.big
  refine ⟨?_, rind.asm.read_write8 _ _ _⟩
  exact (other_slot _ _ _ (by omega) (by omega) (by omega)).trans (rind.asm.read_write8 _ _ _)

structure Base (p : Args) (u : S) : Prop where
  access : Access p u.vg.rd u.vg.wr
  fp : u.x29 = ptr (low p) (2*p.k)
  sp : u.vg.sp = ptr (low p) 0
  width : u.vg.gpr .x5 = bytes p.k

/-- A path between two sets of states with a single trace for all starting states. -/
def Flow (l r : Label) (P Q : S → Prop) : Prop :=
  ∃ t, ∀ s, P s → ∃ u, Walk l s r u t ∧ Q u

namespace Flow
variable {l r d : Label} {P Q R : S → Prop}

theorem trans (h : Flow l r P Q) (g : Flow r d Q R) : Flow l d P R := by
  obtain ⟨t, h⟩ := h
  obtain ⟨t', g⟩ := g
  refine ⟨t ++ t', fun s hs => ?_⟩
  obtain ⟨u, hu, q⟩ := h s hs
  obtain ⟨w, hw, z⟩ := g u q
  exact ⟨w, hu.trans hw, z⟩

theorem block {t b : List Leak} (h : ∀ s, P s → ∃ u, execBlock I (piece l).1 s = some (u, t) ∧
    (piece l).2.next u = some (b, some r) ∧ Q u) : Flow l r P Q := by
  refine ⟨t ++ b, fun s hs => ?_⟩
  obtain ⟨u, hx, he, q⟩ := h s hs
  exact ⟨u, Walk.one hx he, q⟩

theorem loop (L : Nat → Label) (Inv : Nat → S → Prop) (start stop : Nat) (le : start ≤ stop)
    (step : ∀ i, start ≤ i → i < stop → Flow (L i) (L (i+1)) (Inv i) (Inv (i+1))) :
    Flow (L start) (L stop) (Inv start) (Inv stop) := by
  induction stop, le using Nat.le_induction with
  | base => exact ⟨[], fun s h => ⟨s, fun h => h, h⟩⟩
  | succ i hi ih => exact (ih fun j hj h => step j hj (by omega)).trans (step i hi (by omega))

end Flow

theorem Width.af (v : Width p) : (ptr (low p) (2*p.k)).toNat % 16 = 0 := frame_aligned p v.align

theorem ptr40 (a : Addr) (i : Nat) : ptr a i + 40#64 = ptr a (i+5) := ptr_bytes a i 5
theorem ptr56 (a : Addr) (i : Nat) : ptr a i + 56#64 = ptr a (i+7) := ptr_bytes a i 7
theorem ptr72 (a : Addr) (i : Nat) : ptr a i + 72#64 = ptr a (i+9) := ptr_bytes a i 9
theorem ptr104 (a : Addr) (i : Nat) : ptr a i + 104#64 = ptr a (i+13) := ptr_bytes a i 13
theorem ptr112 (a : Addr) (i : Nat) : ptr a i + 112#64 = ptr a (i+14) := ptr_bytes a i 14
theorem ptr128 (a : Addr) (i : Nat) : ptr a i + 128#64 = ptr a (i+16) := ptr_bytes a i 16

set_option hygiene false in
scoped macro "sqr_run " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  four_run [piece, $xs,*, ptr40, ptr56, ptr72, ptr104, ptr112, ptr128, false_or,
    show (1 : Fin 64).val = 1 from rfl, show (13 : Fin 64).val = 13 from rfl,
    show (14 : Fin 64).val = 14 from rfl, show (14 : Fin 4096).val = 14 from rfl,
    show (64 : Fin 4096).val = 64 from rfl, show (128 : Fin 4096).val = 128 from rfl,
    show (64 : Fin 257).val = 64 from rfl, show (16 : Fin 256).val = 16 from rfl])

set_option hygiene false in
/-- Project the control registers, and discharge separation for each scratch store. -/
scoped macro "sqr_out " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (repeat' apply And.intro
   all_goals try refine Base.mk acc ?_ ?_ ?_
   all_goals four_out [$xs,*, h.fp, h.sp, h.width, ptr40, ptr56, ptr72, ptr104, ptr112, ptr128]
   all_goals first
     | rfl
     | (repeat' (refine Saved.put v (by omega) ?_)); exact sv
     | (congr 1 <;> omega)))
theorem dec_bytes {i j : Nat} (h : j ≤ i) : bytes i - bytes j = bytes (i-j) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [bytes, Nat.mul_add, BitVec.ofNat_add, Nat.add_sub_cancel_left]
  bv_omega

theorem test_zero {n : Reg} {l r : Label} {i k : Nat} {u : S}
    (hk : k < 2^58) (hi : i ≤ k) (h : u.vg.gpr n = bytes (k-i)) :
    (Exit.branch (.vg (.zero .x n)) l r).next u =
      some ([.branch (decide (i = k))], some (if i = k then l else r)) := by
  have ex := zero_exit (l := r) (r := l) (by omega : k-i < 2^58) h
  simpa only [atLoop, show k-i = 0 ↔ i = k by omega, show 0 < k-i ↔ ¬i = k by omega, ite_not] using ex

theorem Flow.stride {l : Label} (Inv : Nat → S → Prop) {a b : Nat} (ha : a ≤ b) (hm : (b-a)%8 = 0)
    (step : ∀ i, a ≤ i → i+8 ≤ b → (i-a)%8 = 0 → Flow l l (Inv i) (Inv (i+8))) :
    Flow l l (Inv a) (Inv b) := by
  have h := Flow.loop (fun _ => l) (fun i => Inv (a+8*i)) 0 ((b-a)/8) (Nat.zero_le _) (by
    intro i _ hi
    rw [show a+8*(i+1) = a+8*i+8 by omega]
    exact step _ (by omega) (by omega) (by omega))
  rw [show a+8*((b-a)/8) = b by omega, Nat.mul_zero, Nat.add_zero] at h
  exact h

end rind.aarch64.bn.sqr
