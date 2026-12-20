module
public import Rind.Aarch64.BnSqr8xFrame
@[expose] public section

/-! The seven shrinking multiply-add chains inside sqrOuter. In each chain
MUL and UMULH feed separate carry chains one word apart. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

private def num : List W → Nat
  | [] => 0
  | x :: xs => x.toNat + 2^64 * num xs

private theorem num_lt (xs : List W) : num xs < 2^(64*xs.length) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [num, List.length_cons, pow_word]
    have := x.isLt
    omega

/-- Remaining columns after the first low product. The two carries enter
at the same weight as the previous high product. -/
def sweep (x : W) : List W → List W → W → Bool → Bool → List W × Bool
  | y :: ys, a :: ts, prev, c, d =>
    let b := adcV a (y*x) c
    let r := sweep x ys ts (mulHi y x) (carry a (y*x) c) (carry b prev d)
    (adcV b prev d :: r.1, r.2)
  | _, _, prev, c, d => ([adcV (bit c) prev d], carry (bit c) prev d)

private theorem sweep_eq (x : W) (ys ts : List W) (h : ts.length = ys.length)
    (prev : W) (c d : Bool) :
    let r := sweep x ys ts prev c d
    r.1.length = ys.length + 1 ∧
    num r.1 + 2^(64*(ys.length+1)) * r.2.toNat =
      num ts + num ys * x.toNat + prev.toNat + c.toNat + d.toNat := by
  induction ys generalizing ts prev c d with
  | nil =>
    cases ts <;> simp only [List.length_cons, List.length_nil] at h
    · have e := adc_carry (bit c) prev d
      rw [bit_nat] at e
      refine ⟨rfl, ?_⟩
      simp only [sweep, List.length_nil, num]
      omega
    · omega
  | cons y ys ih =>
    cases ts with
    | nil => simp at h
    | cons a ts =>
      let b := adcV a (y*x) c
      obtain ⟨len, eq⟩ := ih ts (by simpa using h) (mulHi y x) (carry a (y*x) c) (carry b prev d)
      have lo := adc_carry a (y*x) c
      have hi := adc_carry b prev d
      have mul := mul_toNat y x
      simp only [sweep, List.length_cons, num]
      refine ⟨congrArg Nat.succ len, ?_⟩
      rw [pow_word (ys.length+1) 1, Nat.add_mul, Nat.mul_assoc (2^64), Nat.mul_right_comm _ (2^(64*1))]
      dsimp only [b] at *
      omega

def column (x : W) : List W → List W → W × List W
  | y :: ys, a :: ts =>
    (adcV a (y*x) false, (sweep x ys ts (mulHi y x) (carry a (y*x) false) false).1)
  | _, _ => (0, [])

/-- The terminal ADC loses no bit, even with a full incoming window. -/
private theorem column_eq (x : W) (ys ts : List W) (h : ts.length = ys.length) :
    let r := column x ys ts
    r.2.length = ys.length ∧
    r.1.toNat + 2^64 * num r.2 = num ts + num ys * x.toNat := by
  cases ys <;> cases ts <;> simp only [List.length_nil,List.length_cons] at h
  · exact ⟨rfl, by simp [column,num]⟩
  · omega
  · omega
  case cons.cons y ys a ts =>
    obtain ⟨len, eq⟩ := sweep_eq x ys ts (by omega) (mulHi y x) (carry a (y*x) false) false
    have lo := adc_carry a (y*x) false
    have mul := mul_toNat y x
    have lt := num_lt (a::ts)
    have bound := Nat.mul_le_mul (Nat.le_pred_of_lt (num_lt (y::ys))) (Nat.le_pred_of_lt x.isLt)
    rw [List.length_cons,h] at lt
    rw [List.length_cons, Nat.pred_eq_sub_one, Nat.pred_eq_sub_one] at bound
    simp only [column, List.length_cons]
    refine ⟨len, ?_⟩
    simp only [num, Nat.add_mul, Nat.mul_assoc, Bool.toNat_false] at lt bound eq lo ⊢
    generalize 2^(64*(ys.length+1)) = e at *
    cases hc : (sweep x ys ts (mulHi y x) (carry a (y*x) false) false).2 <;>
      rw [hc] at eq <;> simp only [Bool.toNat_false,Bool.toNat_true] at eq <;> omega

/-- Every row commits two words and passes a shorter window to the next. -/
def triangular : List W → List W → List W
  | x :: xs, t :: ts =>
    let r := column x xs ts
    t :: r.1 :: triangular xs r.2
  | _, _ => []

private def diag : List W → Nat
  | [] => 0
  | x :: xs => x.toNat^2 + 2^128 * diag xs

private theorem triangular_eq (xs ts : List W) (h : ts.length = xs.length) :
    2 * num (triangular xs ts) + diag xs = 2 * num ts + (num xs)^2 := by
  induction xs generalizing ts with
  | nil => simp at h; simp [h,triangular,num,diag]
  | cons x xs ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      obtain ⟨len, eq⟩ := column_eq x xs ts (by simpa using h)
      simp only [triangular,num,diag]
      linear_combination 2^128 * ih _ len + 2^65 * eq

private theorem num_oct (a b c d e f g h : W) :
    num [a,b,c,d,e,f,g,h] = oct a b c d e f g h := by
  simp only [num,oct,quad]
  omega

/-- Sum of the squares of the first n words, each in its own pair of slots. -/
def squares (a : Digits) : Nat → Nat
  | 0 => 0
  | n+1 => squares a n + 2^(64*(2*n)) * (a n).toNat^2

theorem squares_four (a : Digits) (i : Nat) :
    squares a (i+4) = squares a i + 2^(64*(2*i)) *
      ((a i).toNat^2 + 2^128*(a (i+1)).toNat^2 + 2^256*(a (i+2)).toNat^2 + 2^384*(a (i+3)).toNat^2) := by
  simp only [squares, Nat.mul_add, Nat.pow_add]
  ring


def inputs (g : VG.AArch64.State) : List W :=
  [g.gpr .x6,g.gpr .x7,g.gpr .x8,g.gpr .x9,g.gpr .x10,g.gpr .x11,g.gpr .x12,g.gpr .x13]

def eight (x : Digits) (r : Nat) : List W :=
  [x r,x (r+1),x (r+2),x (r+3),x (r+4),x (r+5),x (r+6),x (r+7)]

def incoming (g : VG.AArch64.State) : List W :=
  [g.gpr .x19,g.gpr .x20,g.gpr .x21,g.gpr .x22,g.gpr .x23,g.gpr .x24,g.gpr .x25,g.gpr .x26]

/-- X26 is stale after the triangle. Only seven high words carry into the products. -/
def diagonalHigh (g : VG.AArch64.State) : Nat :=
  oct (g.gpr .x19) (g.gpr .x20) (g.gpr .x21) (g.gpr .x22)
    (g.gpr .x23) (g.gpr .x24) (g.gpr .x25) 0

private theorem num_split (a b c d e f g h : W) (xs : List W) :
    num (a::b::c::d::e::f::g::h::xs) = oct a b c d e f g h + 2^512 * num xs := by
  simp only [num,oct,quad]
  omega

theorem triangle_value (x : Digits) (r : Nat) (g w : VG.AArch64.State)
    (a b c d e f h j : W) (src : inputs g = eight x r)
    (hout : triangular (inputs g) (incoming g) =
      [a,b,c,d,e,f,h,j,w.gpr .x19,w.gpr .x20,w.gpr .x21,w.gpr .x22,
        w.gpr .x23,w.gpr .x24,w.gpr .x25,0]) :
    2^(64*(2*r)) * (2 * (oct a b c d e f h j + 2^512 * diagonalHigh w)) + squares x (r+8) =
      2^(64*(2*r)) * (2 * acc8 g + (val (high x r) 8)^2) + squares x r := by
  have eq := triangular_eq (inputs g) (incoming g) rfl
  rw [hout, src, incoming, num_oct, eight, num_oct (x r)] at eq
  have o : val (high x r) 8 = oct (x r) (x (r+1)) (x (r+2)) (x (r+3))
      (x (r+4)) (x (r+5)) (x (r+6)) (x (r+7)) := by
    rw [val_add _ 4 4,val_four,val_four]; rfl
  rw [num_split, num_oct (w.gpr .x19)] at eq
  unfold diagonalHigh
  rw [o, acc8, ← eq]
  simp only [diag,squares, Nat.mul_add, Nat.pow_add]
  ring

end rind.aarch64.bn.sqr
