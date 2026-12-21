module
public import Rind.X86_64.RsazTable
public import Rind.X86_64.RsaWindow
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa
open rind.x86_64.rsa.low.x86_64.rsaz rind.x86_64.rsazBinding

namespace rind.x86_64.rsaz
set_option exponentiation.threshold 2100
set_option maxHeartbeats 1000000

def radix : Nat := 2^1044

/-- An almost Montgomery residue may still need one subtraction. -/
structure Power (m x i : Nat) (a : Red) : Prop where
  valid : Valid a
  small : value a < 2*m
  eq : value a ≡ x^i * radix [MOD m]

def Has (m x : Nat) (t : Table) (i : Nat) :=
  ∃ a, Power m x i a ∧ Contains t i a

variable {f : Routines} {m x i j : Nat} {a b z : Red}

theorem Product.result (h : Product m a b z) (lt : value a * value b < m * radix) :
    value z < 2*m ∧ value z * radix ≡ value a * value b [MOD m] := by
  obtain ⟨_, q, hq, eq⟩ := h
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := radix)
    change value z * 2^1044 < 2*m * 2^1044
    rw [eq, mul_assoc]
    have hq' : m*q ≤ m*2^1044 := Nat.mul_le_mul_left _ hq.le
    unfold radix at lt
    omega
  · change value z * 2^1044 % m = _
    rw [eq, Nat.add_mul_mod_self_left]

theorem product_lt (hf : Modulus f m) (ha : value a < 2*m) (hb : value b < 2*m) :
    value a * value b < m * radix := by
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha hb) ?_
  rw [show 2*m*(2*m) = m*(4*m) by ring]
  apply Nat.mul_le_mul_left
  have := hf.size
  unfold radix
  omega

theorem mul_power (hf : Modulus f m) (ha : Power m x i a) (hb : Power m x j b) :
    f.mul_by a b ⦃ r => Power m x (i+j) r ⦄ := by
  have lt := product_lt hf ha.small hb.small
  apply WP.spec_mono (product_spec hf a a b (.byWord b) rfl rfl ha.valid hb.valid lt)
  intro r h
  obtain ⟨small,eq⟩ := h.result lt
  exact ⟨h.1,small,mont_exp_add (coprime_two_pow_odd hf.odd _) ha.eq hb.eq eq⟩

theorem sqr_power (hf : Modulus f m) (z : Red) (src : Option Red) (c : I32)
    (hc : 0 < c.val) (hz : Padded z) (ha : Power m x i (src.getD z)) :
    sqrCall f z src c ⦃ r => Power m x (i*2^c.val.toNat) r ⦄ := by
  apply WP.spec_mono (square_spec hf z src c hc hz ha.valid ha.small)
  rintro r ⟨v,lt,h⟩
  refine ⟨v,lt,?_⟩
  apply mont_cancel (coprime_two_pow_odd hf.odd 1044 |>.pow_left (2^c.val.toNat-1))
  refine h.trans ((ha.eq.pow _).trans ?_)
  rw [mul_pow, ← pow_mul, mul_assoc, radix, ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]

theorem double_power (hf : Modulus f m) (ha : Power m x i a) :
    f.sqr_by a 1#i32 ⦃ r => Power m x (i*2) r ⦄ :=
  sqr_power hf a none 1#i32 (by decide) ha.valid.2 ha

theorem gather_power (t : Token) (z : Red) (tbl : Table) (i : U32)
    (hi : i.val < 32) (h : Has m x tbl i.val) :
    gather t z tbl i ⦃ r => Power m x i.val r ⦄ := by
  obtain ⟨a,ha,c⟩ := h
  apply WP.spec_mono (gather_spec t z tbl i hi a c ha.valid)
  rintro r ⟨v,e⟩
  exact ⟨v,e.symm ▸ ha.small, by rw [e]; exact ha.eq⟩

theorem scatter_power (t : Token) (tbl : Table) (a : Red) (i : U32)
    (hi : i.val < 32) (ha : Power m x i.val a) :
    scatter t tbl a i ⦃ out => Has m x out i.val ∧
      ∀ j < 32, Has m x tbl j → Has m x out j ⦄ := by
  apply WP.spec_mono (scatter_spec t tbl a i hi ha.valid)
  rintro out ⟨e,keep⟩
  refine ⟨⟨a,ha,e⟩,?_⟩
  rintro j hj ⟨b,p,b'⟩
  by_cases h : j = i.val
  · subst j; exact ⟨a,ha,e⟩
  exact ⟨b,p,keep j hj h _ b'⟩

/-- Powers with odd part below the next odd index have already been
computed. Including even starting indices makes the gather at i-1 immediate. -/
def Filled (m x : Nat) (t : Table) (i : Nat) :=
  ∀ d < i, ∀ k : Nat, d*2^k < 32 → Has m x t (d*2^k)

theorem Filled.atIndex {tbl : Table} (h : Filled m x tbl i) (hj : j < i) (h32 : j < 32) :
    Has m x tbl j := by simpa using h j hj 0 (by simpa)

/-- Square the odd power repeatedly, scattering it at each doubled index. -/
theorem doubles (hf : Modulus f m) (t : Token) (tbl : Table) (z : Red) (j : U32) (d : Nat)
    (hd : 0 < d) (odd : d % 2 = 1) (hfill : Filled m x tbl d) (l : Nat) (hj : j.val = d*2^l)
    (hp : Power m x (j.val/2) z)
    (done : ∀ k < l, d*2^k < 32 → Has m x tbl (d*2^k)) (hl : 0 < l) :
    mod_exp_loop1_loop0 t tbl f.m z f._token f.n0 j ⦃ r => Filled m x r.1 (d+2) ⦄ := by
  unfold mod_exp_loop1_loop0
  apply loop.spec_decr_nat (fun st => 32 - st.2.2.val)
    (fun st => Filled m x st.1 d ∧ Power m x (st.2.2.val/2) st.2.1 ∧
      ∃ n : Nat, 0 < n ∧ st.2.2.val = d*2^n ∧
      ∀ k < n, d*2^k < 32 → Has m x st.1 (d*2^k))
  · rintro ⟨tbl,z,j⟩ ⟨rows,p,n,hn,eq,written⟩
    simp only at rows p eq written ⊢
    unfold mod_exp_loop1_loop0.body
    split
    · rename_i h
      have lt : j.val < 32 := h
      have even : j.val/2*2 = j.val := by
        rw [eq, show n = n-1+1 by omega, pow_succ, ← mul_assoc]; omega
      have pos : 0 < j.val := eq.symm ▸ Nat.mul_pos hd (by positivity)
      step with double_power hf p as ⟨a,ha⟩
      rw [even] at ha
      step with scatter_power t tbl a j lt ha as ⟨out,here,keep⟩
      step as ⟨j',hj'⟩
      refine ⟨fun b hb k hk => keep _ hk (rows b hb k hk),?_,⟨n+1,by omega,?_,?_⟩,by omega⟩
      · rw [hj', Nat.mul_div_cancel _ (by decide)]; exact ha
      · rw [hj',eq,pow_succ,mul_assoc]
      · intro k hk hk'
        by_cases hkn : k = n
        · subst k; rw [← eq]; exact here
        exact keep _ hk' (written k (by omega) hk')
    · rename_i h
      have ge : 32 ≤ j.val := by simpa using h
      simp only [WP.spec_ok]
      intro b hb k hk
      by_cases hbd : b < d
      · exact rows b hbd k hk
      have current (k : Nat) (hk : d*2^k < 32) : Has m x tbl (d*2^k) := by
        apply written k _ hk
        by_contra! le
        have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide : 0 < 2) le)
        omega
      by_cases e : b = d
      · subst b; exact current k hk
      rw [show b*2^k = (b/2)*2^(k+1) by rw [pow_succ, mul_comm _ 2, ← mul_assoc, show b/2*2 = b by omega]] at hk ⊢
      by_cases e : b/2 = d
      · rw [e] at hk ⊢; exact current _ hk
      exact rows (b/2) (by omega) (k+1) hk
  · exact ⟨hfill,hp,l,hl,hj,done⟩


/-- Every odd index starts one chain. Its predecessor belongs to an earlier chain. -/
theorem odds (hf : Modulus f m) (t : Token) (tbl : Table) (z base : Red)
    (hb : Power m x 1 base) (rows : Filled m x tbl 3) :
    mod_exp_loop1 t tbl f.m z base f._token f.n0 3#u32 ⦃ r => ∀ i < 32, Has m x r.1 i ⦄ := by
  unfold mod_exp_loop1
  apply loop.spec_decr_nat (fun st => 32 - st.2.2.val)
    (fun st => 3 ≤ st.2.2.val ∧ st.2.2.val % 2 = 1 ∧ Filled m x st.1 st.2.2.val)
  · rintro ⟨tbl,z,i⟩ ⟨ge,odd,rows⟩
    simp only at ge odd rows ⊢
    unfold mod_exp_loop1.body
    split
    · rename_i hi
      have lt : i.val < 32 := hi
      step as ⟨prev,hprev⟩
      step with gather_power t z tbl prev (by omega) (rows.atIndex (by omega) (by omega)) as ⟨a,ha⟩
      step with mul_power hf ha hb as ⟨b,hb'⟩
      rw [show prev.val + 1 = i.val by omega] at hb'
      step with scatter_power t tbl b i lt hb' as ⟨out,here,keep⟩
      step as ⟨j,hj⟩
      step with doubles hf t out b j i.val (by omega) odd
        (fun d hd k hk => keep _ hk (rows d hd k hk)) 1 (by rw [hj,pow_one,mul_comm])
        (by rw [hj,Nat.mul_div_cancel_left _ (by decide)]; exact hb')
        (by intro k hk _; rw [show k = 0 by omega, pow_zero, mul_one]; exact here)
        (by decide) as ⟨out',b',rows'⟩
      step as ⟨i',hi'⟩
      exact ⟨by omega,by omega,by rw [hi']; exact rows',by omega⟩
    · rename_i hi
      have : 32 ≤ i.val := by simpa using hi
      simp only [WP.spec_ok]
      exact fun k hk => rows.atIndex (by omega) hk
  · exact ⟨by simp,by simp,rows⟩

theorem first_chain (hf : Modulus f m) (t : Token) (tbl : Table) (z : Red)
    (hz : Power m x 2 z) (h0 : Has m x tbl 0) (h1 : Has m x tbl 1) (h2 : Has m x tbl 2) :
    mod_exp_loop0 t tbl f.m z f._token f.n0 4#u32 ⦃ r => Filled m x r.1 3 ⦄ := by
  have rows : Filled m x tbl 1 := by
    intro d hd k _
    rw [show d = 0 by omega, zero_mul]
    exact h0
  exact doubles hf t tbl z 4#u32 1 (by decide) rfl rows 2 rfl (by simpa using hz)
    (by intro k hk _; interval_cases k; exact h1; exact h2) (by decide)

end rind.x86_64.rsaz
