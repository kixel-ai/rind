module
public import Rind.HypothesisWitness
public import Rind.Aarch64.RsaWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.aarch64.witness

-- The two-word modulus 2^128 - 1 has negative inverse 1 modulo 2^64.
private abbrev m := (Array.repeat 2#usize 18446744073709551615#u64).to_slice
private abbrev z := (Array.repeat 2#usize 0#u64).to_slice

theorem modSub : hypotheses_of% bignum_modsub_spec :=
  ⟨z, z, z, m, rfl, rfl, rfl, by decide, by decide, trivial⟩

private theorem args : MontArgs z.val z.val m.val 1#u64 := by
  unfold MontArgs
  decide

theorem montMul : hypotheses_of% mont_mul_spec := ⟨z, z, z, m, 1#u64, rfl, args, trivial⟩

theorem montSqr : hypotheses_of% mont_sqr_spec := ⟨z, z, m, 1#u64, rfl, args, trivial⟩

theorem montProducts : hypotheses_of% mont_products := ⟨2, trivial⟩

theorem negModInv : hypotheses_of% bignum_negmodinv_spec := ⟨z, z, rfl, trivial⟩

end rind.aarch64.witness
