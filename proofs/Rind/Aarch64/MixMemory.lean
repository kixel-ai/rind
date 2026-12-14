module
public import Rind.Aarch64.Asm
public import RindIsa.AArch64.MixAdd
@[expose] public section

/-! The scratch area and the register saves occupy disjoint parts of one
stack frame. The two inputs can alias each other, and even the output:
the checker forgets input cells on the first output store. -/

open VG VG.AArch64 Rind.AArch64.MixAdd rind.aarch64.asm
namespace rind.aarch64.mix

abbrev Pair := Addr × Addr

def get (m : Mem) (a : Addr) : Pair := (m.read a 8, m.read (a + 8) 8)
def put (m : Mem) (a : Addr) (v : Pair) : Mem := (m.write a 8 v.1).write (a + 8) 8 v.2

def cell (a : Addr) : Region := ⟨a, 16⟩

theorem put_other (m : Mem) (a : Addr) (v : Pair) (b : Addr) (h : ¬ (cell a).Contains b 1) :
    put m a v b = m b := by
  simp only [cell, Region.Contains] at h
  unfold put
  rw [write_other _ _ _ _ _ (by bv_omega), write_other _ _ _ _ _ (by omega)]

theorem get_put (m : Mem) (a : Addr) (v : Pair) : get (put m a v) a = v := by
  unfold get put
  rw [rind.asm.read_write8 _ (a + 8)]
  refine Prod.ext ?_ rfl
  change ((m.write a 8 v.1).write (a + 8) 8 v.2).read a 8 = v.1
  exact (read_congr (m.write a 8 v.1) _ a 8 fun k hk =>
    write_other _ _ _ _ _ (by bv_omega)).trans (rind.asm.read_write8 ..)

theorem get_eq {m m' : Mem} {a : Addr} (h : ∀ b, (cell a).Contains b 1 → m' b = m b) :
    get m' a = get m a := by
  unfold get
  exact Prod.ext (rind.asm.read_in (r := cell a) (by simp [cell, Region.Contains]) h)
    (rind.asm.read_in (r := cell a) (by simp [cell, Region.Contains]) h)

def shift (a : Addr) (i : Nat) := a + BitVec.ofNat 64 (16 * i)

theorem in_cell {a b : Addr} {i : Nat} (hi : i < 32) (h : (cell (shift a i)).Contains b 1) :
    16 * i ≤ (b - a).toNat ∧ (b - a).toNat < 16 * i + 16 := by
  simp only [cell, Region.Contains, shift] at h
  rw [show b - (a + BitVec.ofNat 64 (16 * i)) = b - a - BitVec.ofNat 64 (16 * i) by bv_omega,
    BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  omega

theorem get_other (m : Mem) (a b : Addr) (v : Pair) (h : (cell b).Disjoint (cell a)) :
    get (put m a v) b = get m b :=
  get_eq fun x hx => put_other _ _ _ _ (h x hx)

def size (c : Curve) : Nat := match c with | .p256 => 192 | .p384 => 352

structure Args where
  dst : Addr
  jac : Addr
  aff : Addr
  stack : Addr

def args (c : Curve) (s : S) : Args :=
  ⟨s.vg.gpr .x0, s.vg.gpr .x1, s.vg.gpr .x2, s.vg.sp - BitVec.ofNat 64 (size c)⟩

def Args.base (a : Args) : Space → Addr
  | .jac => a.jac
  | .aff => a.aff
  | .tmp => a.stack
  | .out => a.dst

def count (c : Curve) : Space → Nat
  | .jac | .out => 3 * c.width
  | .aff => 2 * c.width
  | .tmp => 6 * c.width

def region (c : Curve) (a : Args) (k : Space) : Region :=
  ⟨a.base k, if k = .tmp then size c else 16 * count c k⟩

def address (a : Args) (l : Loc) := shift (a.base l.space) l.index

def fits (c : Curve) (l : Loc) := l.index < count c l.space

instance (c : Curve) (l : Loc) : Decidable (fits c l) := inferInstanceAs (Decidable (_ < _))

theorem small {c : Curve} {l : Loc} (h : fits c l) : l.index < 32 :=
  lt_of_lt_of_le h (by cases c <;> cases l.space <;> decide)

theorem within {c : Curve} {l : Loc} (h : fits c l) (a : Args) :
    (region c a l.space).Contains (address a l) 8 ∧
    (region c a l.space).Contains (address a l + 8) 8 := by
  have bound : 16 * (l.index + 1) ≤ (region c a l.space).len := by
    apply Nat.le_trans (Nat.mul_le_mul_left 16 h)
    cases c <;> cases l.space <;> simp [region, size, count, Curve.width]
  have eight : (8 : Addr).toNat = 8 := rfl
  simp only [Region.Contains, address, shift, region, BitVec.add_assoc, add_sub_left,
    BitVec.toNat_add, BitVec.toNat_ofNat, eight] at bound ⊢
  omega

theorem inside {c : Curve} {a : Args} {l : Loc} {b : Addr} (hl : fits c l)
    (h : (cell (address a l)).Contains b 1) : (region c a l.space).Contains b 1 := by
  have hi := (in_cell (small hl) h).2
  have bound : 16 * count c l.space ≤ (region c a l.space).len := by
    cases c <;> cases l.space <;> simp [region, size, count, Curve.width]
  change (b - a.base l.space).toNat + 1 ≤ (region c a l.space).len
  unfold fits at hl
  omega

structure Bounds (c : Curve) (a : Args) (s : S) : Prop where
  rd : s.vg.rd = [region c a .jac, region c a .aff]
  wr : s.vg.wr = [region c a .out, region c a .tmp]
  sep : ∀ k, k ≠ .tmp → (region c a k).Disjoint (region c a .tmp)

structure Pre (c : Curve) (s : S) extends Bounds c (args c s) s where
  aligned : s.vg.sp.toNat % 16 = 0

/-- Core writes include only temporary cells, never the saved registers. -/
def scratch (c : Curve) (a : Args) : Region := ⟨a.stack, 16 * count c .tmp⟩

def Changed (c : Curve) (a : Args) (m m' : Mem) : Prop :=
  ∀ x, ¬ (region c a .out).Contains x 1 → ¬ (scratch c a).Contains x 1 → m' x = m x

def writable (l : Loc) := l.space = .tmp ∨ l.space = .out

instance (l : Loc) : Decidable (writable l) := by unfold writable; infer_instance

theorem changed_put {c : Curve} {a : Args} {l : Loc} (hl : fits c l) (hw : writable l)
    (m : Mem) (v : Pair) : Changed c a m (put m (address a l) v) := by
  intro x ho hs
  apply put_other
  intro hx
  rcases hw with ht | ht
  · have hi := (in_cell (small hl) hx).2
    rw [ht] at hi
    unfold fits at hl
    rw [ht] at hl
    apply hs
    change (x - a.base .tmp).toNat + 1 ≤ 16 * count c .tmp
    omega
  · exact ho (ht ▸ inside hl hx : (region c a .out).Contains x 1)

/-- Keep previous facts about other slots. Output can alias either input. -/
def keep (l q : Loc) : Bool :=
  q != l && (l.space == .tmp || q.space == .tmp || q.space == .out)

theorem distinct {c : Curve} {a : Args} {s : S} (h : Bounds c a s) {l q : Loc}
    (hl : fits c l) (hw : writable l) (hq : fits c q) (hk : keep l q) :
    (cell (address a q)).Disjoint (cell (address a l)) := by
  simp only [keep, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hk
  intro b hb hb'
  by_cases he : q.space = l.space
  · have hq' := in_cell (small hq) hb
    have hl' := in_cell (small hl) hb'
    rw [he] at hq'
    have ne : q.index ≠ l.index := fun hi => hk.1 (by cases q; cases l; simp_all)
    omega
  · have h₁ := inside hq hb
    have h₂ := inside hl hb'
    rcases hw with ht | ht
    · rw [ht] at h₂
      exact h.sep _ (by exact fun e => he (e.trans ht.symm)) _ h₁ h₂
    · have hq' : q.space = .tmp := by rcases hk.2 with (e | e) | e <;> simp_all
      rw [hq'] at h₁
      exact h.sep _ (by simp [ht]) _ h₂ h₁

end rind.aarch64.mix
