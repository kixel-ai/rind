module
public import Rind.Aarch64.MlDsaAccBlocks
public import Rind.Aarch64.MlDsaCt
@[expose] public section

open VG VG.AArch64 Rind.AArch64.MlDsa
open rind.aarch64.asm rind.spec.s2n.mldsa

namespace rind.aarch64.acc

def coeff (m : Mem) (a : Addr) (i : Nat) := (m.read (a + BitVec.ofNat 64 (4*i)) 4).toInt
def input (s : S) (r : Reg) := coeff s.vg.mem (s.vg.gpr r)
def src (s : S) (n : Nat) (r : Reg) : Region := ⟨s.vg.gpr r, 1024*n⟩
def out (s : S) : Region := ⟨s.vg.gpr .x0, 1024⟩

def Bounded (n : Nat) (bound : Int) (x : Nat → Int) := ∀ k < 256*n, |x k| ≤ bound

structure Pre (n : Nat) (s : S) : Prop where
  rd : s.vg.rd = [src s n .x1, src s n .x2]
  wr : s.vg.wr = [out s]
  sepA : (src s n .x1).Disjoint (out s)
  sepB : (src s n .x2).Disjoint (out s)
  a : Bounded n 8380416 (input s .x1)
  b : Bounded n 75423752 (input s .x2)

def ResultAt (n : Nat) (a b c : Nat → Int) (i : Nat) : Prop :=
  c i ≡ accSum a b i n * montInv [ZMOD 8380417] ∧ |c i| ≤ 8380416

structure Post (n : Nat) (s u : S) : Prop where
  frame : asm.Frame s u vs gs
  mem : ∀ x, ¬ (out s).Contains x 1 → u.vg.mem x = s.vg.mem x
  result : ∀ i < 256, ResultAt n (input s .x1) (input s .x2) (coeff u.vg.mem (s.vg.gpr .x0)) i

/-- The three pointers advance together. Only the completed prefix of c
has a value constraint. Every byte outside c still has its entry value. -/
structure Inv (s : S) (n i : Nat) (u : S) : Prop where
  frame : asm.Frame s u vs gs
  mem : ∀ x, ¬ (out s).Contains x 1 → u.vg.mem x = s.vg.mem x
  c : u.vg.gpr .x0 = s.vg.gpr .x0 + BitVec.ofNat 64 (64*i)
  a : u.vg.gpr .x1 = s.vg.gpr .x1 + BitVec.ofNat 64 (64*i)
  b : u.vg.gpr .x2 = s.vg.gpr .x2 + BitVec.ofNat 64 (64*i)
  counter : u.vg.gpr .x3 = BitVec.ofNat 64 (64 - 4*i)
  q : u.vg.v .v0 = splat 8380417
  inv : u.vg.v .v1 = splat 58728449
  result : ∀ l < 16*i, ResultAt n (input s .x1) (input s .x2) (coeff u.vg.mem (s.vg.gpr .x0)) l

theorem read_lane (m : Mem) (a : Addr) (j : Nat) (hj : j < 4) :
    vword (m.read a 16) j = m.read (a + BitVec.ofNat 64 (4*j)) 4 := by
  symm
  apply Mem.read_eq_of_bytes
  intro k hk
  rw [add_ofNat, ← Mem.extractLsb'_read m a (n := 16) (by omega)]
  exact (subword _ _ _ _ _ (by omega) (by omega)).symm

theorem read_row {s u : S} {n i : Nat} (h : Pre n s) (hi : i < 16) (f : asm.Frame s u vs gs)
    (hm : ∀ x, ¬ (out s).Contains x 1 → u.vg.mem x = s.vg.mem x)
    (r : Reg) (hr : r = .x1 ∨ r = .x2) (l off : Nat) (hl : l < n)
    (p : u.vg.gpr r + BitVec.ofNat 64 off = s.vg.gpr r + BitVec.ofNat 64 (64*i + 1024*l)) :
    Readable u r off ∧ ∀ k < 4, ∀ j < 4, (vword (vec u r off k) j).toInt =
      input s r (16*i + 4*k + j + 256*l) := by
  have addr (k : Nat) : u.vg.gpr r + BitVec.ofNat 64 (off + 16*k) =
      s.vg.gpr r + BitVec.ofNat 64 (64*i + 1024*l + 16*k) := by
    rw [← add_ofNat, p, add_ofNat]
  have access (k : Nat) (hk : k < 4) :
      (src s n r).Contains (u.vg.gpr r + BitVec.ofNat 64 (off + 16*k)) 16 := by
    rw [addr]
    exact rind.asm.contains_of (off := 64*i + 1024*l + 16*k)
      (by rw [add_sub_left, BitVec.toNat_ofNat]; exact Nat.mod_le _ _) (by omega)
  constructor
  · intro k hk
    refine ⟨src s n r, ?_, access k hk⟩
    rw [f.rd, h.rd]
    rcases hr with rfl | rfl <;> simp
  · intro k hk j hj
    have sep : (src s n r).Disjoint (out s) := hr.elim (fun e => e.symm ▸ h.sepA) (fun e => e.symm ▸ h.sepB)
    unfold vec input coeff
    rw [rind.asm.read_in (access k hk) (fun x hx => hm x (sep x hx)), read_lane _ _ j hj, addr, add_ofNat,
      show 64*i + 1024*l + 16*k + 4*j = 4*(16*i + 4*k + j + 256*l) by omega]

/-- The first row initializes the doublewords and advances x1 and x2.
The extra rows use the already advanced pointers, with a 64-byte bias. -/
theorem rows_run {s u : S} {n i : Nat} (h : Pre n s) (hn : n ≤ 7) (hi : i < 16)
    (inv : Inv s n i u) (l : Nat) (hl : l < n) :
    ∃ v, Runs (accumulate l) u v ∧ Keeps u v ∧ v.vg.gpr .x1 = u.vg.gpr .x1 + 64 ∧
      v.vg.gpr .x2 = u.vg.gpr .x2 + 64 ∧ ∀ k < 4, ∀ j < 4,
        lane v k j = BitVec.ofInt 64 (accSum (input s .x1) (input s .x2) (16*i + 4*k + j) (l+1)) := by
  induction l with
  | zero =>
    obtain ⟨a, x⟩ := read_row h hi inv.frame inv.mem .x1 (.inl rfl) 0 0 hl (by simp [inv.a])
    obtain ⟨b, y⟩ := read_row h hi inv.frame inv.mem .x2 (.inr rfl) 0 0 hl (by simp [inv.b])
    obtain ⟨v, e, f, p, q, z⟩ := first_run u a b
    refine ⟨v, by simpa [accumulate] using e, f, p, q, ?_⟩
    intro k hk j hj
    rw [lane, (z k hk).1, (z k hk).2, product_lane _ _ _ _ _ j hj]
    simp only [BitVec.signExtend, x k hk j hj, y k hk j hj, accSum, zero_add, BitVec.ofInt_mul]
  | succ l ih =>
    obtain ⟨v, e, f, p, q, z⟩ := ih (by omega)
    have m : ∀ x, ¬ (out s).Contains x 1 → v.vg.mem x = s.vg.mem x := by
      rw [f.2.1]; exact inv.mem
    have next (a : Addr) : a + BitVec.ofNat 64 (64*i) + 64 + BitVec.ofNat 64 (960 + 1024*l) =
        a + BitVec.ofNat 64 (64*i + 1024*(l+1)) := by bv_omega
    obtain ⟨a, x⟩ := read_row h hi (inv.frame.trans f.1) m .x1 (.inl rfl) (l+1) (960 + 1024*l)
      hl (by rw [p, inv.a, next])
    obtain ⟨b, y⟩ := read_row h hi (inv.frame.trans f.1) m .x2 (.inr rfl) (l+1) (960 + 1024*l)
      hl (by rw [q, inv.b, next])
    obtain ⟨w, ew, fw, pw, qw, zw⟩ := row_run v _ (by omega) (by omega) a b
    refine ⟨w, ?_, f.trans fw, pw.trans p, qw.trans q, ?_⟩
    · simpa only [accumulate, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc] using e.append ew
    · intro k hk j hj
      rw [lane, (zw k hk).1, (zw k hk).2, product_lane _ _ _ _ _ j hj]
      change lane v k j + _ = _
      rw [accSum, z k hk j hj, BitVec.ofInt_add, BitVec.ofInt_mul]
      simp only [BitVec.signExtend, x k hk j hj, y k hk j hj]

theorem store_other (m : Mem) (a : Addr) (f : Nat → BitVec 128) (x : Addr)
    (hx : 64 ≤ (x - a).toNat) : storeFour m a f x = m x := by
  unfold storeFour
  repeat' rw [write_other _ _ _ _ _ (by bv_omega)]

theorem store_read (m : Mem) (a : Addr) (f : Nat → BitVec 128) (k : Nat) (hk : k < 4) :
    (storeFour m a f).read (a + BitVec.ofNat 64 (16*k)) 16 = f k := by
  have same (m : Mem) (a : Addr) (v : BitVec 128) : (m.write a 16 v).read a 16 = v := by
    apply Mem.read_eq_of_bytes
    intro i hi
    simp only [Mem.write, Mem.sub_ofNat_toNat _ (show i < 2^64 by omega), hi, ↓reduceIte]
  have far (m : Mem) (v : BitVec 128) (b c : Addr)
      (p : 16 ≤ (b-c).toNat) (q : 16 ≤ (c-b).toNat) :
      (m.write b 16 v).read c 16 = m.read c 16 := by
    apply Mem.read_write_sep _ (by decide)
    intro x hx hy
    bv_omega
  unfold storeFour
  interval_cases k <;> simp only [Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  · exact same _ _ _
  · rw [far _ _ _ _ (by bv_omega) (by bv_omega), far _ _ _ _ (by bv_omega) (by bv_omega),
        far _ _ _ _ (by bv_omega) (by bv_omega), same]
  · rw [far _ _ _ _ (by bv_omega) (by bv_omega), far _ _ _ _ (by bv_omega) (by bv_omega), same]
  · rw [far _ _ _ _ (by bv_omega) (by bv_omega), same]

theorem extend {s u : S} {n i : Nat} (inv : Inv s n i u) (hi : i < 16)
    (f : Nat → BitVec 128)
    (ok : ∀ k < 4, ∀ j < 4, (vword (f k) j).toInt ≡
      accSum (input s .x1) (input s .x2) (16*i + 4*k + j) n * montInv [ZMOD 8380417] ∧
      |(vword (f k) j).toInt| ≤ 8380416) :
    let m := storeFour u.vg.mem (u.vg.gpr .x0) f
    (∀ x, ¬ (out s).Contains x 1 → m x = s.vg.mem x) ∧
    ∀ l < 16*(i+1), ResultAt n (input s .x1) (input s .x2) (coeff m (s.vg.gpr .x0)) l := by
  constructor
  · intro x hx
    have := rind.asm.outside hx
    rw [store_other _ _ _ _ (by rw [inv.c]; bv_omega), inv.mem x hx]
  · intro l hl
    by_cases old : l < 16*i
    · have eq : coeff (storeFour u.vg.mem (u.vg.gpr .x0) f) (s.vg.gpr .x0) l =
          coeff u.vg.mem (s.vg.gpr .x0) l := by
        unfold coeff
        congr 1
        apply Mem.read_congr
        intro k hk
        apply store_other
        rw [inv.c]
        bv_omega
      unfold ResultAt
      rw [eq]
      exact inv.result l old
    · let k := (l - 16*i) / 4
      let j := l % 4
      have hk : k < 4 := by unfold k; omega
      have hj : j < 4 := by unfold j; omega
      have e : l = 16*i + 4*k + j := by unfold k j; omega
      have r := ok k hk j hj
      rw [← read_at k j hk hj] at r
      rw [e]
      exact r
where
  read_at (k j : Nat) (hk : k < 4) (hj : j < 4) :
      coeff (storeFour u.vg.mem (u.vg.gpr .x0) f) (s.vg.gpr .x0) (16*i + 4*k + j) =
      (vword (f k) j).toInt := by
    conv => rhs; rw [← store_read u.vg.mem (u.vg.gpr .x0) f k hk, read_lane _ _ j hj]
    unfold coeff
    rw [inv.c, add_ofNat, add_ofNat, show 64*i + (16*k + 4*j) = 4*(16*i + 4*k + j) by omega]

def body (n : Nat) : Prog I := .block (accumulate (n - 1) ++ reductions ++ stores)

theorem step {s u : S} {n i : Nat} (h : Pre n s) (hn : n ≤ 7) (pos : 0 < n) (hi : i < 16)
    (inv : Inv s n i u) :
    ∃ t v, Exec I (body n) u t v ∧ Inv s n (i+1) v := by
  obtain ⟨v, e, f, a, b, z⟩ := rows_run h hn hi inv (n-1) (by omega)
  rw [Nat.sub_add_cancel pos] at z
  obtain ⟨w, ew, fw, aw, bw, red⟩ := reduce_run v
  obtain ⟨fr, mm, c, d, q, r⟩ := f.trans fw
  have wr : InRegions w.vg.wr (w.vg.gpr .x0) 64 := by
    rw [fr.wr, inv.frame.wr, h.wr, c, inv.c]
    exact InRegions.sub (n := 1024) ⟨_, List.mem_cons_self, Region.contains_self _ _⟩ _ _ (by omega)
  obtain ⟨y, ey, fy, my, cy, ay, by', dy, qy, ry⟩ := store_run w wr
  obtain ⟨t, et⟩ := ((e.append ew).append ey)
  have ⟨_, _, _, _, qv, rv⟩ := f
  have ok := extend inv hi (fun k => w.vg.v (dst k)) (by
    intro k hk j hj
    rw [red k hk, qv, rv, inv.q, inv.inv, red_lane _ _ j hj]
    unfold lane at z
    rw [z k hk j hj]
    exact acc_correct _ _ _ _ hn (by omega) h.a h.b)
  rw [mm, c] at my
  refine ⟨t, y, .block et, ⟨(inv.frame.trans fr).trans fy, by rw [my]; exact ok.1,
    ?_, ?_, ?_, ?_, qy.trans (q.trans inv.q), ry.trans (r.trans inv.inv), by rw [my]; exact ok.2⟩⟩
  · rw [cy, c, inv.c]; bv_omega
  · rw [ay, aw, a, inv.a]; bv_omega
  · rw [by', bw, b, inv.b]; bv_omega
  · rw [dy, d, inv.counter]; bv_omega

theorem loop {s : S} {n : Nat} (h : Pre n s) (hn : n ≤ 7) (pos : 0 < n)
    (m i : Nat) (left : i + m = 15) (u : S) (inv : Inv s n i u) :
    ∃ t v, Exec I (.loop (body n) (.vg (.nonzero .x .x3))) u t v ∧ Inv s n 16 v := by
  induction m generalizing i u with
  | zero =>
    have : i = 15 := by omega
    subst i
    obtain ⟨_, v, e, b⟩ := step h hn pos (by decide) inv
    refine ⟨_, v, .loopExit e ?_, b⟩
    change some (v.vg.read .x .x3 != 0) = _
    rw [read_x, b.counter]
    rfl
  | succ m ih =>
    obtain ⟨_, v, e, b⟩ := step h hn pos (by omega) inv
    obtain ⟨_, w, ew, bw⟩ := ih (i+1) (by omega) v b
    refine ⟨_, w, .loopNext e ?_ ew, bw⟩
    change some (v.vg.read .x .x3 != 0) = _
    rw [read_x, b.counter]
    simp only [ne_eq, bne_iff_ne, Option.some.injEq]
    bv_omega

def Pub (s t : S) : Prop := s.vg.gpr .x0 = t.vg.gpr .x0 ∧ s.vg.gpr .x1 = t.vg.gpr .x1 ∧
  s.vg.gpr .x2 = t.vg.gpr .x2 ∧ s.vg.sp = t.vg.sp

theorem witness (n : Nat) (hn : n ≤ 7) : ∃ s, Pre n s := by
  let s : S := {
    x29 := 0
    vg := { gpr := fun r => if r = .x0 then 0 else 1024
            sp := 0
            mem := fun _ => 0
            rd := [⟨1024, 1024*n⟩, ⟨1024, 1024*n⟩]
            wr := [⟨0, 1024⟩] } }
  have sep : (src s n .x1).Disjoint (out s) := by
    intro x hx hy
    change (x - 1024).toNat + 1 ≤ 1024*n at hx
    change (x - 0).toNat + 1 ≤ 1024 at hy
    bv_omega
  refine ⟨s, rfl, rfl, sep, sep, ?_, ?_⟩ <;> intro k _ <;>
    simp only [input, coeff, Mem.read, s] <;> decide

/-- The registered widths specialize this proof. Their taint checks
need only the three pointers and sp, even when both inputs alias. -/
theorem correct (n : Nat) (pos : 0 < n) (hn : n ≤ 7)
    (ct : ConstantTime I (fun _ => True) MlDsaCt.PointwisePublic (pointwiseAcc n)) :
    (∀ s, Pre n s → ∃ t u, Exec I (pointwiseAcc n) s t u ∧ Post n s u) ∧
      ConstantTime I (Pre n) Pub (pointwiseAcc n) ∧ ∃ s, Pre n s := by
  refine ⟨?_, ?_, witness n hn⟩
  · intro s h
    obtain ⟨u, ⟨_, e⟩, f, m, c, a, b, d, q, r⟩ := init s
    have initial : Inv s n 0 u := by
      refine ⟨f, fun x _ => congrFun m x, ?_, ?_, ?_, d, q, r, fun l hl => by omega⟩ <;>
        simp [c, a, b]
    obtain ⟨_, v, ev, iv⟩ := loop h hn pos 15 0 rfl u initial
    exact ⟨_, v, .seq (.block e) ev, iv.frame, iv.mem, iv.result⟩
  · intro s t _ _ _ _ _ _ pub
    apply ct _ _ _ _ _ _ trivial trivial
    obtain ⟨a, b, c, sp⟩ := pub
    refine ⟨?_, by simp, sp, by simp⟩
    intro r hr
    cases r <;> first | assumption | contradiction

theorem l4_correct :
    (∀ s, Pre 4 s → ∃ t u, Exec I (pointwiseAcc 4) s t u ∧ Post 4 s u) ∧
      ConstantTime I (Pre 4) Pub (pointwiseAcc 4) ∧ ∃ s, Pre 4 s :=
  correct 4 (by decide) (by decide) MlDsaCt.pointwise_acc_l4_ct

theorem l5_correct :
    (∀ s, Pre 5 s → ∃ t u, Exec I (pointwiseAcc 5) s t u ∧ Post 5 s u) ∧
      ConstantTime I (Pre 5) Pub (pointwiseAcc 5) ∧ ∃ s, Pre 5 s :=
  correct 5 (by decide) (by decide) MlDsaCt.pointwise_acc_l5_ct

theorem l7_correct :
    (∀ s, Pre 7 s → ∃ t u, Exec I (pointwiseAcc 7) s t u ∧ Post 7 s u) ∧
      ConstantTime I (Pre 7) Pub (pointwiseAcc 7) ∧ ∃ s, Pre 7 s :=
  correct 7 (by decide) (by decide) MlDsaCt.pointwise_acc_l7_ct

end rind.aarch64.acc
