module
public import RindIsa.Rust
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.Mem
public import Std.Tactic.BVDecide
@[expose] public section

namespace Rind.Rust
open VG

abbrev vec := BitVec 128
abbrev off (i : Nat) := BitVec.ofNat 64 i
abbrev row (d : Addr) (i : Nat) := d + off (16*i)

/-- One ByteDecode₁ byte, with the rounded Decompress₁ result in each lane. -/
def packed (b : Byte) : vec :=
  VG.AArch64.ofVHalves fun i => if b.getLsbD i then 1665 else 0

theorem runBlock {M : ISA} {is : List M.Instr} {s u : M.State} {t : List Leak} {P : M.State → Prop}
    (e : execBlock M is s = some (u, t)) (post : P u) :
    ∃ u, Exec M (.block is) s t u ∧ P u := ⟨_, .block e, post⟩

theorem readBack (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8*n)) (hn : n < 2^64) :
    (m.write a n v).read a n = v := by
  apply Mem.read_eq_of_bytes
  intro i hi
  simp only [Mem.write, Mem.sub_ofNat_toNat a (by omega : i < 2^64), hi, ↓reduceIte]

theorem overwrite (m : Mem) (a : Addr) (n : Nat) (v w : BitVec (8*n)) :
    (m.write a n v).write a n w = m.write a n w := by
  funext x
  simp only [Mem.write]
  split <;> rfl

theorem contains {a : Addr} {i n k : Nat} (h : i+k ≤ n) :
    Region.Contains ⟨a,n⟩ (a + off i) k := by
  simp only [Region.Contains, off, VG.Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) h

theorem access {rs : List Region} {a : Addr} {n i k : Nat}
    (mem : (⟨a,n⟩ : Region) ∈ rs) (h : i+k ≤ n) : InRegions rs (a + off i) k :=
  ⟨_, mem, contains h⟩

theorem atBase {rs : List Region} {a : Addr} {n k : Nat}
    (mem : (⟨a,n⟩ : Region) ∈ rs) (h : k ≤ n) : InRegions rs a k :=
  ⟨_, mem, by simpa [Region.Contains]⟩

/-- A byte below the current cursor cannot be overwritten by this row. -/
theorem earlier (d : Addr) {i j : Nat} (hj : j < i) (hi : i < 32) :
    Mem.Sep (row d j) 16 (row d i) 16 := by
  intro x h g
  have e : x - d = x - row d j + off (16*j) := by
    unfold row; bv_omega
  have f : x - d = x - row d i + off (16*i) := by
    unfold row; bv_omega
  have a := congrArg BitVec.toNat (e.symm.trans f)
  simp only [BitVec.toNat_add, off, BitVec.toNat_ofNat] at a
  omega

structure Buffers (src dst : Addr) (n : Nat) (stack : Region) : Prop where
  sd : Region.Disjoint ⟨src,32⟩ ⟨dst,n⟩
  ss : Region.Disjoint ⟨src,32⟩ stack
  ds : Region.Disjoint ⟨dst,n⟩ stack

def Correct (src dst : Addr) (m u : Mem) (i : Nat) :=
  ∀ j < i, u.read (row dst j) 16 = packed (m (src + off j))

def Same (r : Region) (m u : Mem) := ∀ x, r.Contains x 1 → u x = m x

theorem Same.read {r : Region} {m u : Mem} (h : Same r m u) {a : Addr} {n : Nat}
    (ha : r.Contains a n) (hn : n < 2^64) : u.read a n = m.read a n :=
  Mem.read_congr fun i hi => h _ (ha.byte (by rw [Mem.sub_ofNat_toNat a (by omega)]; exact hi))

theorem Same.write {r s : Region} {m u : Mem} (h : Same r m u) (hd : r.Disjoint s)
    {a : Addr} {n : Nat} (ha : s.Contains a n) (v : BitVec (8*n)) :
    Same r m (u.write a n v) := by
  intro x hx
  rw [Mem.write_apply (fun hw => hd x hx (ha.byte hw)), h x hx]

theorem Correct.next {src dst slot : Addr} {m u : Mem} {i : Nat} (h : Correct src dst m u i)
    (hi : i < 32) (hd : Region.Disjoint ⟨dst,512⟩ ⟨slot,4⟩) (v : BitVec 32)
    (x : vec) (hx : x = packed (m (src + off i))) :
    Correct src dst m ((u.write slot 4 v).write (row dst i) 16 x) (i+1) := by
  rw [hx]
  intro j hj
  by_cases e : j = i
  · subst j; exact readBack _ _ _ _ (by decide)
  · rw [Mem.read_write_sep (earlier dst (by omega : j < i) hi) (by decide),
        Mem.read_write_sep (hd.sep (contains (by omega : 16*j+16 ≤ 512))
          (Region.contains_self slot 4)) (by decide), h j (by omega)]

def rowTrace (src dst slot : Addr) (i : Nat) : List Leak :=
  [.addr (src + off i)] ++ List.replicate 16 (.addr slot) ++ [.addr (row dst i)]

def iterations (trace : Nat → List Leak) (i : Nat) : Nat → List Leak
  | 0 => trace i ++ [.branch false]
  | k+1 => trace i ++ .branch true :: iterations trace (i+1) k

theorem loop_run {M : ISA} {body : Prog M} {c : M.Cond} (trace : Nat → List Leak)
    (Inv : Nat → M.State → Prop)
    (step : ∀ i < 32, ∀ s, Inv i s → ∃ u, Exec M body s (trace i) u ∧
      Inv (i+1) u ∧ M.eval c u = some (decide (i+1 ≠ 32)))
    {s : M.State} (h : Inv 0 s) :
    ∃ u, Exec M (.loop body c) s (iterations trace 0 31) u ∧ Inv 32 u := by
  suffices ∀ n i, i+n = 31 → ∀ v, Inv i v →
      ∃ u, Exec M (.loop body c) v (iterations trace i n) u ∧ Inv 32 u from this 31 0 rfl s h
  intro n
  induction n with
  | zero =>
    intro i hi v hv
    obtain ⟨u, e, inv, b⟩ := step i (by omega) v hv
    rw [show i+1 = 32 by omega] at inv b
    exact ⟨_, .loopExit e b, inv⟩
  | succ n ih =>
    intro i hi v hv
    obtain ⟨u, e, inv, b⟩ := step i (by omega) v hv
    obtain ⟨w, ew, iw⟩ := ih (i+1) (by omega) u inv
    exact ⟨_, .loopNext e (by simpa [show i+1 ≠ 32 by omega] using b) ew, iw⟩

def Copy (c src dst : Addr) (m u : Mem) :=
  (c = 0 ∨ c = 1) → ∀ i < 32, u (dst + off i) = m ((if c = 0 then src else dst) + off i)

theorem copy_out {c src dst : Addr} {m u : Mem} {x y : vec}
    (lo : ∀ a, a = (if c = 0 then src else dst) → (c = 0 ∨ c = 1) → x = m.read a 16)
    (hi : ∀ a, a = (if c = 0 then src else dst) → (c = 0 ∨ c = 1) → y = m.read (a+16) 16) :
    Copy c src dst m ((u.write dst 16 x).write (dst+16) 16 y) := by
  intro hc i h
  rw [lo _ rfl hc, hi _ rfl hc]
  by_cases e : i < 16
  · have g : ¬ (dst + off i - (dst + 16)).toNat < 16 := by
      rw [Offset.add_sub_add_left, BitVec.toNat_sub, show (16 : Addr).toNat = 16 by rfl]
      simp only [off, BitVec.toNat_ofNat]; omega
    rw [Mem.write_apply g, Mem.write, Mem.sub_ofNat_toNat dst (by omega : i < 2^64),
      ite_eq_left e, Mem.extractLsb'_read _ _ e]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 16 ≤ i by omega)
    have add (a : Addr) : a + off (16+j) = a + 16 + off j := by
      rw [off, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    rw [add, add, Mem.write, Mem.sub_ofNat_toNat _ (by omega : j < 2^64),
      ite_eq_left (by omega : j < 16), Mem.extractLsb'_read _ _ (by omega : j < 16)]

end Rind.Rust
