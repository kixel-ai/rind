module
public import Rind.X86_64.MontNohwHead
@[expose] public section

/-! The two scalar multiplication loops split a word across their back edge.
At the test, the modulus product is still in rdx:rax. The aligned head or
the exit block adds the two pending low words and stores the result. -/

open VG VG.X86_64 Rind.X86_64.MontNohw rind.x86_64.asm rind.x86_64.mul4x

set_option linter.unusedSimpArgs false
namespace rind.x86_64.montNohw

/-- The registers a word of either pass can change. -/
abbrev work : List Reg := [.rax, .rdx, .r10, .r11, .r13, .r15]

/-- The low and high words of the multiplicand contribution. -/
def product (initial : Bool) (a b ca t : Addr) : C :=
  if initial then mac a b ca else acc (mac a b ca) t

/-- The pass adds the accumulator in the opposite operand order to `acc`. -/
theorem acc_rev (p : C) (t : Addr) :
    acc p t = (t + p.1, p.2 + (BitVec.ofBool (carry t p.1)).setWidth 64) := by
  unfold acc carry
  rw [BitVec.add_comm p.1, Nat.add_comm p.1.toNat]

/-- The register roles alternate between the two passes. -/
def pending (s : S) (initial : Bool) (A : C) (n q cn : Addr) : Prop :=
  s.vg.gpr .rax = mulLo n q ∧ s.vg.gpr .rdx = mulHi n q ∧ s.vg.gpr .r13 = cn ∧
  s.vg.gpr (if initial then .r11 else .r10) = A.1 ∧
  s.vg.gpr (if initial then .r10 else .r11) = A.2

set_option maxHeartbeats 2000000 in
theorem enter_ok (initial : Bool) (s : S) (j k : Nat) (ap bp np n0p tp a n t b q ca cn : Addr)
    (hj : j + 2 ≤ k) (ar : Arrays s k ap bp np n0p tp)
    (hrcx : s.vg.gpr .rcx = np) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 k)
    (hr15 : s.vg.gpr .r15 = BitVec.ofNat 64 (j + 1))
    (hrbx : s.vg.gpr .rbx = b) (hrbp : s.vg.gpr .rbp = q)
    (hr11 : s.vg.gpr .r11 = ca) (hr13 : s.vg.gpr .r13 = cn)
    (hrax : s.vg.gpr .rax = a) (hr10 : initial = false → s.vg.gpr .r10 = t)
    (hN : s.vg.mem.readW (wa np (j + 1)) 64 = n) :
    ∃ s', execBlock I (if initial then firstEnter else innerEnter) s =
      some (s', [.addr (wa np (j + 1))]) ∧
      s'.vg.gpr .r15 = BitVec.ofNat 64 (j + 2) ∧
      s'.vg.zf = some (BitVec.ofNat 64 (j + 2) - BitVec.ofNat 64 k == 0) ∧
      s'.vg.mem = s.vg.mem ∧ pending s' initial (product initial a b ca t) n q cn ∧ Frame s s' work := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  unfold pending product work
  cases initial
  · specialize hr10 rfl
    simp only [Bool.false_eq_true, ↓reduceIte, acc_rev]
    mul4x_block [innerEnter, hrcx, hr9, hr15, hrbx, hrbp, hr11, hr13, hrax, hr10, hN]
  · simp only [↓reduceIte]
    mul4x_block [firstEnter, hrcx, hr9, hr15, hrbx, hrbp, hr11, hr13, hrax, hN]

/-- The store at the aligned head consumes the pending product. -/
def storeTrace (initial : Bool) (ap tp : Addr) (j : Nat) : List Leak :=
  [.addr (wa ap (j + 2))] ++ (if initial then [] else [.addr (wa tp (j + 2))]) ++ [.addr (wa tp j)]

set_option maxHeartbeats 2000000 in
theorem store_ok (initial : Bool) (s : S) (j k : Nat) (ap bp np n0p tp a n t q cn : Addr) (A : C)
    (hj : j + 2 < k) (ar : Arrays s k ap bp np n0p tp)
    (hrsi : s.vg.gpr .rsi = ap) (hrsp : s.vg.gpr .rsp = tp)
    (hr15 : s.vg.gpr .r15 = BitVec.ofNat 64 (j + 2))
    (hp : pending s initial A n q cn)
    (hA : s.vg.mem.readW (wa ap (j + 2)) 64 = a)
    (hT : initial = false → s.vg.mem.readW (wa tp (j + 2)) 64 = t) :
    let N := acc (mac n q cn) A.1
    ∃ s', execBlock I (if initial then firstHead else innerHead) s = some (s', storeTrace initial ap tp j) ∧
      s'.vg.gpr .rax = a ∧ s'.vg.gpr .r11 = A.2 ∧ s'.vg.gpr .r13 = N.2 ∧
      s'.vg.gpr .r15 = BitVec.ofNat 64 (j + 2) ∧
      s'.vg.mem = s.vg.mem.writeW (wa tp j) N.1 ∧ Frame s s' work ∧
      (initial = false → s'.vg.gpr .r10 = t) := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  intro N
  unfold work
  obtain ⟨ax, dx, cn', lo, hi⟩ := hp
  cases initial
  · specialize hT rfl
    simp only [Bool.false_eq_true, ↓reduceIte, true_implies] at lo hi ⊢
    mul4x_block [innerHead, hrsi, hrsp, hr15, ax, dx, cn', lo, hi, hA, hT]
  · simp only [↓reduceIte, Bool.true_eq_false, false_implies, and_true] at lo hi ⊢
    mul4x_block [firstHead, hrsi, hrsp, hr15, ax, dx, cn', lo, hi, hA]

/-- Addresses touched by the last three stores, including the outer pass's
load of the previous high word. -/
def endTrace (initial : Bool) (ap tp : Addr) (j : Nat) : List Leak :=
  [.addr ap] ++ (if initial then [] else [.addr (wa tp (j + 2))]) ++
    [.addr (wa tp j), .addr (wa tp (j + 1)), .addr (wa tp (j + 2))]

set_option maxHeartbeats 2000000 in
theorem end_ok (initial : Bool) (s : S) (j i : Nat) (ap bp np n0p tp a n t q cn : Addr) (A : C)
    (hi : i < j + 2) (ar : Arrays s (j + 2) ap bp np n0p tp)
    (hrsi : s.vg.gpr .rsi = ap) (hrsp : s.vg.gpr .rsp = tp)
    (hr15 : s.vg.gpr .r15 = BitVec.ofNat 64 (j + 2))
    (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 i) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (j + 2))
    (hp : pending s initial A n q cn)
    (hA : s.vg.mem.readW ap 64 = a)
    (hT : initial = false → s.vg.mem.readW (wa tp (j + 2)) 64 = t) :
    let N := acc (mac n q cn) A.1
    let c := (A.2, N.2)
    let high := if initial then top0 c else top c t
    ∃ s', execBlock I (if initial then firstEnd else outerEnd) s = some (s', endTrace initial ap tp j) ∧
      s'.vg.gpr .rax = a ∧ s'.vg.gpr .r14 = BitVec.ofNat 64 (i + 1) ∧
      s'.vg.mem = ((s.vg.mem.writeW (wa tp j) N.1).writeW (wa tp (j + 1)) high.1).writeW
        (wa tp (j + 2)) high.2 ∧ Frame s s' (.r14 :: work) ∧
      (initial = false → s'.vg.cf = some (decide (i + 1 < j + 2))) := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  intro N c high
  unfold work
  obtain ⟨ax, dx, cn', lo, hi'⟩ := hp
  cases initial
  · specialize hT rfl
    simp only [Bool.false_eq_true, ↓reduceIte, true_implies, high] at lo hi' ⊢
    mul4x_block [outerEnd, hrsi, hrsp, hr15, hr14, hr9, ax, dx, cn', lo, hi', hA, hT]
  · simp only [↓reduceIte, Bool.true_eq_false, false_implies, and_true, high] at lo hi' ⊢
    mul4x_block [firstEnd, hrsi, hrsp, hr15, hr14, hr9, ax, dx, cn', lo, hi', hA]

theorem spill_ok (s : S) (k : Nat) (ap bp np n0p tp sp0 : Addr)
    (ar : Arrays s k ap bp np n0p tp) (hrsp : s.vg.gpr .rsp = tp)
    (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 k) (hrax : s.vg.gpr .rax = sp0) :
    ∃ s', execBlock I spill s = some (s', [.addr (wa tp (k + 1))]) ∧
      s'.vg.mem = s.vg.mem.writeW (wa tp (k + 1)) sp0 ∧ Frame s s' [] := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  mul4x_block [spill, hrsp, hr9, hrax]

set_option maxHeartbeats 2000000 in
theorem start_ok (s : S) (k : Nat) (ap bp np n0p tp b n0' : Addr) (a n : Nat → Addr)
    (h2 : 2 ≤ k) (ar : Arrays s k ap bp np n0p tp)
    (hrsi : s.vg.gpr .rsi = ap) (hrdx : s.vg.gpr .rdx = bp)
    (hrcx : s.vg.gpr .rcx = np) (hr8 : s.vg.gpr .r8 = n0p)
    (hA : s.vg.mem.readW ap 64 = a 0) (hA1 : s.vg.mem.readW (wa ap 1) 64 = a 1)
    (hN : s.vg.mem.readW np 64 = n 0) (hB : s.vg.mem.readW bp 64 = b)
    (hn0 : s.vg.mem.readW n0p 64 = n0') :
    let q := n0' * mulLo (a 0) b
    ∃ s', execBlock I start s = some (s', [.addr n0p, .addr bp, .addr ap, .addr np, .addr (wa ap 1)]) ∧
      s'.vg.gpr .rax = a 1 ∧ s'.vg.gpr .r11 = mulHi (a 0) b ∧
      s'.vg.gpr .r13 = (mac (n 0) q (mulLo (a 0) b)).2 ∧
      s'.vg.gpr .r15 = BitVec.ofNat 64 1 ∧ s'.vg.gpr .r14 = 0 ∧ s'.vg.gpr .rbx = b ∧
      s'.vg.gpr .rbp = q ∧ s'.vg.gpr .r12 = bp ∧ s'.vg.gpr .r8 = n0' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rax, .rdx, .rbx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  intro q
  mul4x_block [start, hrsi, hrdx, hrcx, hr8, hA, hA1, hN, hB, hn0]

set_option maxHeartbeats 2000000 in
theorem outerStart_ok (s : S) (k i : Nat) (ap bp np n0p tp b n0' : Addr) (a n t : Nat → Addr)
    (h2 : 2 ≤ k) (hi : i < k) (ar : Arrays s k ap bp np n0p tp)
    (hrsi : s.vg.gpr .rsi = ap) (hr12 : s.vg.gpr .r12 = bp)
    (hrcx : s.vg.gpr .rcx = np) (hr8 : s.vg.gpr .r8 = n0') (hrsp : s.vg.gpr .rsp = tp)
    (hrax : s.vg.gpr .rax = a 0) (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 i)
    (hA1 : s.vg.mem.readW (wa ap 1) 64 = a 1)
    (hN : s.vg.mem.readW np 64 = n 0) (hB : s.vg.mem.readW (wa bp i) 64 = b)
    (hT : s.vg.mem.readW tp 64 = t 0) (hT1 : s.vg.mem.readW (wa tp 1) 64 = t 1) :
    let A := mac (a 0) b (t 0)
    let q := n0' * A.1
    ∃ s', execBlock I outerStart s = some (s', [.addr (wa bp i), .addr tp, .addr np, .addr (wa ap 1), .addr (wa tp 1)]) ∧
      s'.vg.gpr .rax = a 1 ∧ s'.vg.gpr .r11 = A.2 ∧ s'.vg.gpr .r13 = (mac (n 0) q A.1).2 ∧
      s'.vg.gpr .r15 = BitVec.ofNat 64 1 ∧ s'.vg.gpr .rbx = b ∧ s'.vg.gpr .rbp = q ∧
      s'.vg.gpr .r10 = t 1 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rax, .rdx, .rbx, .rbp, .r10, .r11, .r13, .r15] := by
  obtain ⟨hk, hap, hbp, hnp, hn0p, htp, sepA, sepB, sepN, sepN0, rA, rB, rN, rN0, LT, hLT, rT⟩ := ar
  intro A q
  mul4x_block [outerStart, hrsi, hr12, hrcx, hr8, hrsp, hrax, hr14, hA1, hN, hB, hT, hT1]

end rind.x86_64.montNohw
