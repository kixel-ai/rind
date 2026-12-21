module
public import Rind.X86_64.RsazPowers
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa
open rind.x86_64.rsa.low.x86_64.rsaz rind.x86_64.rsazBinding

namespace rind.x86_64.rsaz
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2100

variable {f : Routines} {m x i : Nat}

theorem read_window (e : Norm) (bit w : Usize) (hw : 1 ≤ w.val) (hw' : w.val ≤ 5)
    (h : bit.val + w.val ≤ 1024) :
    rsa.low.x86_64.mont_exp.bits (Array.to_slice e) bit w ⦃ r =>
      r.val = wordsNat e.val / 2^bit.val % 2^w.val ⦄ :=
  by simpa only [Array.val_to_slice] using bits_spec (Array.to_slice e) bit w hw hw' (by simpa using h)

theorem as_index (i : U64) (h : i.val < 32) :
    (UScalar.cast .U32 i).val = i.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_trans h (by decide))

theorem append_window (e b w : Nat) :
    e / 2^(b+w) * 2^w + e / 2^b % 2^w = e / 2^b := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, mul_comm, Nat.div_add_mod]

/-- The exponent prefix is exactly the quotient by 2^bit. The four
least significant bits are handled separately after the loop. -/
theorem windows (hf : Modulus f m) (t : Token) (e : Norm) (tbl : Table) (z base : Red)
    (h : ∀ j < 32, Has m x tbl j) (hz : Power m x (wordsNat e.val / 2^1019) z) :
    mod_exp_loop2 t e tbl f.m z base f._token f.n0 1019#usize ⦃ r =>
      Power m x (wordsNat e.val / 2^4) r.1 ⦄ := by
  unfold mod_exp_loop2
  apply loop.spec_decr_nat (fun st => st.2.2.val)
    (fun st => st.2.2.val % 5 = 4 ∧ st.2.2.val ≤ 1019 ∧
      Power m x (wordsNat e.val / 2^st.2.2.val) st.1)
  · rintro ⟨z,base,bit⟩ ⟨rem,le,hz⟩
    simp only at rem le hz ⊢
    unfold mod_exp_loop2.body
    split
    · rename_i pos
      have : 4 < bit.val := pos
      step as ⟨b,hb⟩
      have sq : f.sqr_by z 5#i32 ⦃ a => Power m x (wordsNat e.val / 2^bit.val * 2^5) a ⦄ :=
        sqr_power hf z none 5#i32 (by decide) hz.valid.2 hz
      step with sq as ⟨a,ha⟩
      simp only [lift,bind_ok]
      step with read_window e b 5#usize (by decide) (by decide) (by simp; omega) as ⟨w,hw⟩
      have lt : w.val < 32 := by rw [hw]; exact Nat.mod_lt _ (by decide)
      have idx := as_index w lt
      step with gather_power t base tbl (w.cast .U32) (by omega) (h _ (by omega)) as ⟨b',hb'⟩
      step with mul_power hf ha hb' as ⟨r,hr⟩
      rw [idx,hw,show bit.val = b.val + 5 by omega, append_window] at hr
      exact ⟨by omega,by omega,hr,by omega⟩
    · rename_i stop
      have : bit.val = 4 := by simp at stop; omega
      rw [this] at hz
      exact (WP.spec_ok _).mpr hz
  · exact ⟨by simp,by simp,hz⟩

end rind.x86_64.rsaz
