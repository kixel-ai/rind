module
public import Rind.Aarch64.BnSqr8xMemory
public import Rind.Aarch64.BnSqr8xMath
@[expose] public section

/-! A word of the off-diagonal product or a word of the quotient times eight limbs. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {p : Args} {u : S} {i j r c : Nat}

def acc8 (g : VG.AArch64.State) : Nat :=
  oct (g.gpr .x19) (g.gpr .x20) (g.gpr .x21) (g.gpr .x22)
    (g.gpr .x23) (g.gpr .x24) (g.gpr .x25) (g.gpr .x26)

def factor (g : VG.AArch64.State) : Nat :=
  oct (g.gpr .x6) (g.gpr .x7) (g.gpr .x8) (g.gpr .x9)
    (g.gpr .x10) (g.gpr .x11) (g.gpr .x12) (g.gpr .x13)

def window (g : VG.AArch64.State) := acc8 g + 2^512 * g.c.toNat

theorem next_word (a : Addr) (r i : Nat) :
    ptr a (r+8) + (bytes i - 64#64 + 8#64) = ptr a (r+(i+1)) := by
  rw [← ptr64, ← Nat.add_assoc, ← ptr8, ← ptr_bytes]
  bv_omega

/-- The stored low word and the shifted register window account for the whole product. -/
theorem mac_step {a : Addr} (acc : Access p u.vg.rd u.vg.wr) (hj : j < 2*p.k)
    (src : u.vg.gpr .x0 = ptr a (r+8)) (out : u.vg.gpr .x2 = ptr (low p) j)
    (count : u.vg.gpr .x27 = bytes i - 64#64)
    (rd : InRegions (u.vg.rd ++ u.vg.wr) (ptr a (r+(i+1))) 8) :
    ∃ w, execBlock I sqrMul u = some (w, [.addr (ptr (low p) j), .addr (ptr a (r+(i+1)))]) ∧
      w.vg.gpr .x0 = u.vg.gpr .x0 ∧ w.vg.gpr .x1 = u.vg.gpr .x1 ∧
      w.vg.gpr .x2 = ptr (low p) (j+1) ∧ w.vg.gpr .x3 = u.vg.gpr .x3 ∧
      w.vg.gpr .x27 = bytes (i+1) - 64#64 ∧
      w.vg.gpr .x4 = words w.vg.mem a (r+(i+1)) ∧ factor w.vg = factor u.vg ∧
      (Base p u → Base p w) ∧ ∃ o, w.vg.mem = u.vg.mem.write (ptr (low p) j) 8 o ∧
        o.toNat + 2^64 * window w.vg = window u.vg + factor u.vg * (u.vg.gpr .x4).toNat := by
  have eq := mac8 (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22)
    (u.vg.gpr .x23) (u.vg.gpr .x24) (u.vg.gpr .x25) (u.vg.gpr .x26)
    (u.vg.gpr .x6) (u.vg.gpr .x7) (u.vg.gpr .x8) (u.vg.gpr .x9)
    (u.vg.gpr .x10) (u.vg.gpr .x11) (u.vg.gpr .x12) (u.vg.gpr .x13)
    (u.vg.gpr .x4) u.vg.c
  apply ex_of_eq
  · sqr_run [sqrMul, src, out, count, next_word]
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ⟨acc, h.fp, h.sp, ?_⟩, _, rfl, ?_⟩
    all_goals four_out [words, window, acc8, factor, src, out, count]
    · rw [bytes, bytes, Nat.mul_succ, BitVec.ofNat_add]; bv_omega
    · exact h.width
    · exact eq

/-- The source stream is either the operand or the quotient just stored on the stack. -/
def Stream (p : Args) (a b : Addr) (r c i : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x0 = ptr a (r+8) ∧
    u.vg.gpr .x1 = ptr b (c+8) ∧ u.vg.gpr .x2 = ptr (low p) (r+c+i) ∧
    u.vg.gpr .x3 = ptr b p.k ∧ u.vg.gpr .x27 = bytes i - 64#64

/-- Append a scratch digit without disturbing the earlier words, including at a wrapping address. -/
theorem store_prefix {w : S} {o : W} (v : Width p) (hj : j+i < 2*p.k)
    (mem : w.vg.mem = u.vg.mem.write (ptr (low p) (j+i)) 8 o) :
    val (high (words w.vg.mem (low p)) j) (i+1) =
      val (high (words u.vg.mem (low p)) j) i + 2^(64*i) * o.toNat := by
  have := v.big
  have old : val (high (words w.vg.mem (low p)) j) i = val (high (words u.vg.mem (low p)) j) i := by
    rw [mem]
    exact val_congr fun k hk => other_slot _ _ _ (by omega) (by omega) (by omega)
  have limb : high (words w.vg.mem (low p)) j i = o := by
    rw [mem]
    exact rind.asm.read_write8 _ _ _
  rw [val_succ, old, limb]

/-- A modulus tail reads the quotient below its output. A product reads a separate array. -/
def Separate (p : Args) (a : Addr) (c : Nat) :=
  (a = low p ∧ 8 ≤ c) ∨ (arr (low p) (2*p.k)).Disjoint (arr a p.k)

structure Product (p : Args) (a b : Addr) (r c : Nat) (s : S) (i : Nat) (u : S) : Prop where
  ctrl : Stream p a b r c i u
  fixed : factor u.vg = factor s.vg
  src : Separate p a c → ∀ j < 8, words u.vg.mem a (r+j) = words s.vg.mem a (r+j)
  next : u.vg.gpr .x4 = if i = 0 then s.vg.gpr .x4 else words u.vg.mem a (r+i)
  eq : Separate p a c → s.vg.gpr .x4 = words s.vg.mem a r →
    val (high (words u.vg.mem (low p)) (r+c)) i + 2^(64*i) * window u.vg =
      window s.vg + factor s.vg * val (high (words s.vg.mem a) r) i

def streamTrace (p : Args) (a : Addr) (r c i : Nat) : List Leak :=
  [.addr (ptr (low p) (r+c+i)), .addr (ptr a (r+(i+1))), .branch (decide (i+1 < 8))]

theorem stream_step (v : Width p) {a b : Addr} {l d : Label} {s : S}
    (code : piece l = (sqrMul, .branch (.vg (.nonzero .x .x27)) l d))
    (src : (a = p.x ∧ r+8 < p.k) ∨ a = low p) (hr : r+8 ≤ p.k) (hc : c+8 ≤ p.k) (hi : i < 8)
    (hprod : Product p a b r c s i u) :
    ∃ w, Walk l u (atLoop l d (i+1) 8) w (streamTrace p a r c i) ∧ Product p a b r c s (i+1) w := by
  obtain ⟨h, sv, addr, x, t, e, n⟩ := hprod.ctrl
  have rd : InRegions (u.vg.rd ++ u.vg.wr) (ptr a (r+(i+1))) 8 := by
    rcases src with ⟨rfl, _⟩ | rfl
    · exact h.access.rx _ (by omega)
    · exact h.access.rt _ (by omega)
  have hj : r+c+i < 2*p.k := by omega
  obtain ⟨w, hw, w0, w1, w2, w3, w27, w4, fixed, base, o, mem, eq⟩ := mac_step h.access hj addr t n rd
  refine ⟨w, Walk.one (l := l) (u := w) (t := [.addr (ptr (low p) (r+c+i)), .addr (ptr a (r+(i+1)))])
      (b := [.branch (decide (i+1 < 8))]) (by rw [code]; exact hw) ?_,
    ⟨⟨base h, mem ▸ Saved.put v (by omega) sv, w0.trans addr, w1.trans x, ?_, w3.trans e, w27⟩,
      fixed.trans hprod.fixed, ?_, by simpa only [Nat.succ_ne_zero, ↓reduceIte] using w4, ?_⟩⟩
  · simp only [code, Exit.next, VG.AArch64.eval, read_x, w27, Option.map_some]
    interval_cases i <;> rfl
  · rw [w2, Nat.add_assoc (r+c)]
  · intro sep j hj'
    rw [mem]
    apply Eq.trans _ (hprod.src sep j hj')
    rcases sep with ⟨rfl, h8⟩ | sep
    · have := v.big
      exact other_slot _ _ _ (by omega) (by omega) (by omega)
    · exact other_array sep (by omega) hj _
  · intro sep first
    have digit : u.vg.gpr .x4 = high (words s.vg.mem a) r i := by
      rw [hprod.next, hprod.src sep _ hi]
      split
      · subst i; exact first
      · rfl
    rw [digit, hprod.fixed] at eq
    rw [store_prefix v hj mem, val_succ, pow_word, show 64*1 = 64 from rfl, Nat.add_assoc,
      Nat.mul_assoc, ← Nat.mul_add, eq, Nat.mul_add, ← Nat.add_assoc, hprod.eq sep first]
    ring

theorem product_chunk (v : Width p) {a b : Addr} {l d : Label}
    (code : piece l = (sqrMul, .branch (.vg (.nonzero .x .x27)) l d))
    (src : (a = p.x ∧ r+8 < p.k) ∨ a = low p) (hr : r+8 ≤ p.k) (hc : c+8 ≤ p.k)
    (h : Stream p a b r c 0 u) :
    ∃ w, Walk l u d w (traces (streamTrace p a r c) 0 8) ∧ Product p a b r c u 8 w :=
  walk_loop l d (Product p a b r c u) (streamTrace p a r c) 8
    (fun _ _ hi => stream_step v code src hr hc hi) 0 (by decide)
    ⟨h, rfl, fun _ _ _ => rfl, by simp, fun _ _ => by simp [val, gsum]⟩

theorem stream (v : Width p) {a b : Addr} {l d : Label}
    (code : piece l = (sqrMul, .branch (.vg (.nonzero .x .x27)) l d))
    (src : (a = p.x ∧ r+8 < p.k) ∨ a = low p) (hr : r+8 ≤ p.k) (hc : c+8 ≤ p.k) :
    Flow l d (Stream p a b r c 0) (Stream p a b r c 8) := by
  refine ⟨traces (streamTrace p a r c) 0 8, fun u hu => ?_⟩
  obtain ⟨w, hw, endState⟩ := product_chunk v code src hr hc hu
  exact ⟨w, hw, endState.ctrl⟩

end rind.aarch64.bn.sqr
