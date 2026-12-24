module
public import Rind.X86_64.Kraken.Oblivious
public import Rind.X86_64.Kraken.Routines
public import Rind.X86_64.Kraken.Sample
public meta import Rind.CallBoundary

@[expose] public section
namespace Rind.X86_64.Ground

/-- Each listed routine has both proofs over the text its linked object holds. -/
theorem routines_grounded : ∀ r ∈ routines, ∃ Pre Post Pub,
    Grounded r.needs r.code Pre Post ∧ Oblivious r.needs r.code Pre Pub := by
  simp only [routines, List.forall_mem_cons]
  exact ⟨⟨_, _, _, ct_compare_16, ct_compare_16_oblivious⟩,
    ⟨_, _, _, ct_compare_bytes, ct_compare_bytes_oblivious⟩,
    ⟨_, _, _, zero_bytes false, zero_bytes_oblivious false⟩,
    ⟨_, _, _, zero_bytes true, zero_bytes_oblivious true⟩,
    ⟨_, _, _, bn_mul_mont_nohw, bn_mul_mont_nohw_oblivious⟩,
    ⟨_, _, _, rsaz_1024_norm2red_avx2, rsaz_1024_norm2red_avx2_oblivious⟩,
    ⟨_, _, _, rsaz_1024_red2norm_avx2, rsaz_1024_red2norm_avx2_oblivious⟩,
    ⟨_, _, _, keccak4x_permute, keccak4x_permute_oblivious⟩,
    ⟨_, _, _, sha256_block_data_order_nohw, sha256_block_data_order_nohw_oblivious⟩,
    ⟨_, _, _, sha256x8_compress, sha256x8_compress_oblivious⟩,
    ⟨_, _, _, sha512_block_data_order_nohw, sha512_block_data_order_nohw_oblivious⟩, by simp⟩

/-- info: 'Rind.X86_64.Ground.routines_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms routines_grounded

/-! No contract above states VG's own specification. -/

#check_spec_boundary ct_compare_16
#check_spec_boundary ct_compare_bytes
#check_spec_boundary zero_bytes
#check_spec_boundary bn_mul_mont_nohw
#check_spec_boundary rsaz_1024_norm2red_avx2
#check_spec_boundary rsaz_1024_red2norm_avx2
#check_spec_boundary keccak4x_permute
#check_spec_boundary sha256_block_data_order_nohw
#check_spec_boundary sha256x8_compress
#check_spec_boundary sha512_block_data_order_nohw

end Rind.X86_64.Ground
