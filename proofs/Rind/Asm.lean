module
public import VerifiedGarbage.TCB.Code
public import Std.Tactic.BVDecide
@[expose] public section

/-! Execution and byte-addressed memory shared by the assembly proofs. -/

open VG
namespace rind.asm

theorem execBlock_append {M : ISA} (a b : List M.Instr) (s : M.State) :
    execBlock M (a ++ b) s = (execBlock M a s).bind fun p =>
      (execBlock M b p.1).map fun q => (q.1, p.2 ++ q.2) := by
  induction a generalizing s with
  | nil => simp [execBlock]
  | cons i a ih =>
    simp only [List.cons_append, execBlock]
    cases M.exec i s with
    | none => rfl
    | some s₁ =>
      simp only [ih]
      cases execBlock M a s₁ <;> simp [Function.comp_def]

/-- Exec is deterministic. -/
theorem exec_det {M : ISA} {c : Prog M} {s t₁ s₁ t₂ s₂} (h₁ : Exec M c s t₁ s₁) (h₂ : Exec M c s t₂ s₂) :
    t₁ = t₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing t₂ s₂ with
  | block h => cases h₂ with | block h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq a b => obtain ⟨rfl, rfl⟩ := ih₁ a; obtain ⟨rfl, rfl⟩ := ih₂ b; exact ⟨rfl, rfl⟩
  | iteT hc _ ih =>
    cases h₂ with
    | iteT _ b => obtain ⟨rfl, rfl⟩ := ih b; exact ⟨rfl, rfl⟩
    | iteF hc' _ => rw [hc] at hc'; cases hc'
  | iteF hc _ ih =>
    cases h₂ with
    | iteT hc' _ => rw [hc] at hc'; cases hc'
    | iteF _ b => obtain ⟨rfl, rfl⟩ := ih b; exact ⟨rfl, rfl⟩
  | loopExit _ hc ih =>
    cases h₂ with
    | loopExit b _ => obtain ⟨rfl, rfl⟩ := ih b; exact ⟨rfl, rfl⟩
    | loopNext b hc' _ => obtain ⟨rfl, rfl⟩ := ih b; rw [hc] at hc'; cases hc'
  | loopNext _ hc _ ih ih' =>
    cases h₂ with
    | loopExit b hc' => obtain ⟨rfl, rfl⟩ := ih b; rw [hc] at hc'; cases hc'
    | loopNext b _ c => obtain ⟨rfl, rfl⟩ := ih b; obtain ⟨rfl, rfl⟩ := ih' c; exact ⟨rfl, rfl⟩
  | call hc _ hr ih =>
    cases h₂ with
    | call hc' b hr' =>
      rw [hc] at hc'; cases hc'; obtain ⟨rfl, rfl⟩ := ih b; rw [hr] at hr'; cases hr'; exact ⟨rfl, rfl⟩
  | frame hp _ hq ih =>
    cases h₂ with
    | frame hp' b hq' =>
      rw [hp] at hp'; cases hp'; obtain ⟨rfl, rfl⟩ := ih b; rw [hq] at hq'; cases hq'; exact ⟨rfl, rfl⟩
  | icall hi hc _ hr ih =>
    cases h₂ with
    | icall _ hc' b hr' =>
      rw [hc] at hc'; cases hc'; obtain ⟨rfl, rfl⟩ := ih b; rw [hr] at hr'; cases hr'; exact ⟨rfl, rfl⟩
    | icallNext hi' hne _ => rw [hi] at hi'; cases hi'; exact absurd rfl hne
  | icallNext hi hne _ ih =>
    cases h₂ with
    | icall hi' _ _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hne
    | icallNext _ _ b => exact ih b

/-! Memory -/

theorem read_congr (m m' : Mem) (a : Addr) (n : Nat)
    (h : ∀ k < n, m' (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k)) : m'.read a n = m.read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.read]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    rw [h0, ih (a + 1) fun k hk => by
      have e : a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]; exact h (k + 1) (by omega)]

theorem write_other (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8 * n)) (x : Addr)
    (h : n ≤ (x - a).toNat) : m.write a n v x = m x := by
  simp only [Mem.write]; rw [ite_eq_right_iff.mpr (by omega)]

@[simp] theorem add_sub_left (a c : BitVec 64) : a + c - a = c := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem add_sub_add (a c d : BitVec 64) : a + c - (a + d) = c - d := by bv_omega
theorem sub_add_self (a d : BitVec 64) : a - (a + d) = 0 - d := by bv_omega

theorem read_write8 (m : Mem) (a : Addr) (v : BitVec 64) : (m.write a 8 v).read a 8 = v := by
  simp only [Mem.read, Mem.write, BitVec.add_assoc, BitVec.reduceAdd, add_sub_left,
    BitVec.sub_self, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat, Nat.reduceMul, BitVec.ofNat_eq_ofNat]
  bv_decide

theorem contains_byte {r : Region} {a : Addr} {n k : Nat} (h : r.Contains a n) (hk : k < n) :
    r.Contains (a + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains] at *
  have : (a + BitVec.ofNat 64 k - r.base).toNat ≤ (a - r.base).toNat + k := by
    rw [show a + BitVec.ofNat 64 k - r.base = a - r.base + BitVec.ofNat 64 k by bv_omega, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := Nat.mod_le ((a - r.base).toNat + k % 2 ^ 64) (2 ^ 64)
    have := Nat.mod_le k (2 ^ 64)
    omega
  omega

theorem contains_of {base a : Addr} {len n off : Nat} (h : (a - base).toNat ≤ off) (h' : off + n ≤ len) :
    Region.Contains ⟨base, len⟩ a n := by
  simp only [Region.Contains]; omega

/-- A read of `n` bytes in `r`, which `m'` and `m` agree on. -/
theorem read_in {m m' : Mem} {r : Region} {a : Addr} {n : Nat} (hr : r.Contains a n)
    (h : ∀ x, r.Contains x 1 → m' x = m x) : m'.read a n = m.read a n :=
  read_congr m m' a n fun _ hk => h _ (contains_byte hr hk)

theorem outside {base a : Addr} {len : Nat} (h : ¬ Region.Contains ⟨base, len⟩ a 1) :
    len ≤ (a - base).toNat := by
  simp only [Region.Contains] at h; omega

end rind.asm
