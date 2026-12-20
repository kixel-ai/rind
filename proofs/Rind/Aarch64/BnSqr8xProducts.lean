module
public import Rind.Aarch64.BnSqr8xStep
@[expose] public section

/-! A row of eight-word products, shared by the triangular square and the
modulus tail. The comparison at the chunk boundary may overwrite the carry
flag because the high half of the product fits in the eight registers. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option exponentiation.threshold 512

variable {p : Args} {a b : Addr} {s u w : S} {r i c j z : Nat} {l d : Label}

/-- A uniform trace with a postcondition relating the entry and exit states. -/
def Effect (l d : Label) (P Q : S → Prop) (R : S → S → Prop) : Prop :=
  ∃ t, ∀ s, P s → ∃ u, Walk l s d u t ∧ Q u ∧ R s u

theorem Effect.block {P Q : S → Prop} {R : S → S → Prop} {t b : List Leak}
    (h : ∀ s, P s → ∃ u, execBlock I (piece l).1 s = some (u, t) ∧
      (piece l).2.next u = some (b, some d) ∧ Q u ∧ R s u) : Effect l d P Q R := by
  refine ⟨t ++ b, fun s hs => ?_⟩
  obtain ⟨u, hx, he, q⟩ := h s hs
  exact ⟨u, Walk.one hx he, q⟩

theorem Effect.flow {P Q : S → Prop} {R : S → S → Prop} (h : Effect l d P Q R) : Flow l d P Q := by
  obtain ⟨t, run⟩ := h
  refine ⟨t, fun s hs => ?_⟩
  obtain ⟨u, hu, q, _⟩ := run s hs
  exact ⟨u, hu, q⟩

def limbsAt (s : S) (a : Addr) (i n : Nat) := val (high (words s.vg.mem a) i) n

theorem limbsAt_add (s : S) (a : Addr) (i m n : Nat) :
    limbsAt s a i (m+n) = limbsAt s a i m + 2^(64*m) * limbsAt s a (i+m) n := by
  unfold limbsAt
  rw [val_add]
  exact congrArg (fun x => _ + 2^(64*m) * x) (val_congr fun k _ => by simp [high, Nat.add_assoc])

theorem limbsAt_oct (s : S) (a : Addr) (i : Nat) :
    limbsAt s a i 8 = oct (words s.vg.mem a i) (words s.vg.mem a (i+1))
      (words s.vg.mem a (i+2)) (words s.vg.mem a (i+3)) (words s.vg.mem a (i+4))
      (words s.vg.mem a (i+5)) (words s.vg.mem a (i+6)) (words s.vg.mem a (i+7)) := by
  rw [limbsAt, val_add _ 4 4, val_four, val_four]
  rfl

private theorem Writes.snoc {m n : Mem} (v : Width p) (h : Writes p i j m n) (ij : i ≤ j)
    (hj : j < 2*p.k) (x : W) : Writes p i (j+1) m (n.write (ptr (low p) j) 8 x) :=
  h.trans (Writes.put v hj x) ij (by omega)

/-- The four successive register-pair stores keep every other scratch slot intact. -/
theorem store_oct (v : Width p) (hi : i+8 ≤ 2*p.k) (m : Mem) (a b c d e f g h : W) :
    let n := (((((((m.write (ptr (low p) i) 8 a).write (ptr (low p) (i+1)) 8 b).write
      (ptr (low p) (i+2)) 8 c).write (ptr (low p) (i+3)) 8 d).write (ptr (low p) (i+4)) 8 e).write
      (ptr (low p) (i+5)) 8 f).write (ptr (low p) (i+6)) 8 g).write (ptr (low p) (i+7)) 8 h
    Writes p i (i+8) m n ∧ val (high (words n (low p)) i) 8 = oct a b c d e f g h := by
  dsimp only
  constructor
  · repeat' refine Writes.snoc v ?_ (by omega) (by omega) _
    exact Writes.refl ..
  · have := v.big
    rw [val_add _ 4 4, val_four, val_four]
    have same (n : Mem) (j : Nat) (x : W) : words (n.write (ptr (low p) j) 8 x) (low p) j = x :=
      rind.asm.read_write8 _ _ _
    simp (disch := omega) only [high, Nat.add_zero, Nat.reduceAdd, same, other_slot]
    rfl

/-- The load adds the old scratch chunk to the incoming high half. -/
structure Loaded (p : Args) (a b : Addr) (r c z : Nat) (s u : S) : Prop where
  regs : Keeps s u
  mem : u.vg.mem = s.vg.mem
  first : u.vg.gpr .x4 = words s.vg.mem a r
  mul : factor u.vg = limbsAt s b c 8
  sum : window u.vg = z + limbsAt s (low p) (r+c) 8

/-- The row covers columns [i,j). The multiplicand at r is either the input
chunk or the eight quotient words just written below column i. -/
structure Row (p : Args) (a b : Addr) (r i j z : Nat) (s w : S) : Prop where
  regs : Keeps s w
  writes : Writes p (r+i) (r+j) s.vg.mem w.vg.mem
  eq : Separate p a i → (arr (low p) (2*p.k)).Disjoint (arr b p.k) →
    limbsAt w (low p) (r+i) (j-i) + 2^(64*(j-i)) * acc8 w.vg =
      z + limbsAt s (low p) (r+i) (j-i) + limbsAt s b i (j-i) * limbsAt s a r 8

private theorem no_overflow {x y t o : Nat} {g : VG.AArch64.State}
    (hx : x < 2^512) (hy : y < 2^512) (ht : t < 2^512) (hz : z < 2^512)
    (eq : o + 2^512 * window g = z + t + x * y) :
    o + 2^512 * acc8 g = z + t + x * y := by
  have bound : x*y ≤ (2^512-1)*(2^512-1) := Nat.mul_le_mul (by omega) (by omega)
  unfold window at eq
  omega

structure Checked (s w : S) : Prop where
  regs : Keeps s w
  mem : w.vg.mem = s.vg.mem
  high : acc8 w.vg = acc8 s.vg

theorem Loaded.chunk {t : S} (h : Loaded p a b r c z s u) (hz : z < 2^512)
    (prod : Product p a b r c u 8 t) (check : Checked t w) :
    Row p a b r c (c+8) z s w := by
  refine ⟨(h.regs.trans prod.regs).trans check.regs, ?_, fun sep _ => ?_⟩
  · rw [check.mem, ← h.mem, ← Nat.add_assoc]
    exact prod.writes
  · have eq := prod.eq sep (by rw [h.mem]; exact h.first)
    rw [h.sum, h.mul, h.mem] at eq
    rw [Nat.add_sub_cancel_left, check.high]
    unfold limbsAt
    rw [check.mem]
    exact no_overflow (val_lt _ 8) (val_lt _ 8) (val_lt _ 8) hz eq

theorem Row.append (hr : r+8 ≤ p.k) (hi : i ≤ c) (hc : c+8 ≤ p.k)
    (h : Row p a b r i c z s u) (g : Row p a b r c (c+8) (acc8 u.vg) u w) :
    Row p a b r i (c+8) z s w := by
  refine ⟨h.regs.trans g.regs, h.writes.trans g.writes (by omega) (by omega), fun sep dis => ?_⟩
  have old : limbsAt w (low p) (r+i) (c-i) = limbsAt u (low p) (r+i) (c-i) :=
    val_congr fun _ _ => g.writes.slot _ (by omega) (by omega)
  have fresh : limbsAt u (low p) (r+c) 8 = limbsAt s (low p) (r+c) 8 :=
    val_congr fun _ _ => h.writes.slot _ (by omega) (by omega)
  have mul : limbsAt u b c 8 = limbsAt s b c 8 :=
    val_congr fun _ _ => h.writes.read dis (by omega)
  have src : limbsAt u a r 8 = limbsAt s a r 8 := by
    apply val_congr
    intro k hk
    rcases sep with ⟨rfl, _⟩ | dis'
    · exact h.writes.slot _ (by omega) (by omega)
    · exact h.writes.read dis' (by omega)
  have step := g.eq (by unfold Separate at *; grind) dis
  rw [Nat.add_sub_cancel_left, fresh, mul, src] at step
  rw [show c+8-i = c-i+8 by omega, limbsAt_add, limbsAt_add s (low p), limbsAt_add s b,
    show r+i+(c-i) = r+c by omega, show i+(c-i) = c by omega, old, pow_word,
    Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, step]
  have prev := h.eq sep dis
  rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc, prev]
  ring

/-- Iterate the same product block with either path's load and branch blocks.
The trace is independent of the arithmetic premises, including separation. -/
theorem products {test next exit : Label} {Q : Nat → S → Prop}
    (v : Width p) (hi : i+8 ≤ p.k) (hm : i%8 = 0) (hr : r+8 ≤ p.k)
    (code : piece l = (sqrMul, .branch (.vg (.nonzero .x .x27)) l test))
    (src : (a = p.x ∧ r+8 < p.k) ∨ a = low p)
    (branch : ∀ c, i ≤ c → c+8 ≤ p.k →
      Effect test (if c+8 = p.k then exit else next) (Stream p a b r c 8) (Q c) Checked)
    (load : ∀ c, i ≤ c → c+16 ≤ p.k →
      Effect next l (Q c) (Stream p a b r (c+8) 0)
        (fun u => Loaded p a b r (c+8) (acc8 u.vg) u)) :
    Effect l exit (Stream p a b r i 0) (Q (p.k-8))
      (fun u w => ∀ s z, Loaded p a b r i z s u → z < 2^512 → Row p a b r i p.k z s w) := by
  have loop (c : Nat) (lo : i ≤ c) (hc : c+8 ≤ p.k) (mod : c%8 = 0) :
      Effect l (if c+8 = p.k then exit else next) (Stream p a b r i 0) (Q c)
        (fun u w => ∀ s z, Loaded p a b r i z s u → z < 2^512 → Row p a b r i (c+8) z s w) := by
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      obtain ⟨t, check⟩ := branch c lo hc
      have chunk : Effect l (if c+8 = p.k then exit else next) (Stream p a b r c 0) (Q c)
          (fun u w => ∀ s z, Loaded p a b r c z s u → z < 2^512 → Row p a b r c (c+8) z s w) := by
        refine ⟨traces (streamTrace p a r c) 0 8 ++ t, fun u hu => ?_⟩
        obtain ⟨x, hx, prod⟩ := product_chunk v code src hr hc hu
        obtain ⟨w, hw, q, kept⟩ := check x prod.ctrl
        exact ⟨w, hx.trans hw, q, fun _ _ h hz => h.chunk hz prod kept⟩
      by_cases eq : c = i
      · subst c; exact chunk
      have prev := ih (c-8) (by omega) (by omega) (by omega) (by omega)
      have more := load (c-8) (by omega) (by omega)
      rw [show c-8+8 = c by omega, ite_eq_right (by omega)] at prev
      rw [show c-8+8 = c by omega] at more
      obtain ⟨t₁, run⟩ := prev
      obtain ⟨t₂, get⟩ := more
      obtain ⟨t₃, finish⟩ := chunk
      refine ⟨t₁ ++ t₂ ++ t₃, fun u hu => ?_⟩
      obtain ⟨x, hx, qx, first⟩ := run u hu
      obtain ⟨y, hy, qy, loaded⟩ := get x qx
      obtain ⟨w, hw, q, last⟩ := finish y qy
      exact ⟨w, Walk.trans (hx.trans hy) hw, q, fun s z h hz =>
        Row.append hr lo hc (first s z h hz) (last x _ loaded (oct_lt ..))⟩
  have := v.eight
  have last := loop (p.k-8) (by omega) (by omega) (by omega)
  rw [show p.k-8+8 = p.k by omega, ite_eq_left rfl] at last
  exact last

end rind.aarch64.bn.sqr
