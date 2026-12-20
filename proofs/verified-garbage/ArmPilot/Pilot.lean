module
public import ArmPilot.Rust
public import ArmPilot.Data
public import ArmPilot.Pair
public import ArmPilot.Group
public import ArmPilot.Sha
public import ArmPilot.Compare
public import ArmPilot.Copy
public import ArmPilot.Masks
public import ArmPilot.Mix
public import ArmPilot.Bignum
public import ArmPilot.Products
public import ArmPilot.Shift
public import ArmPilot.Symbol
public import ArmPilot.Tables

public section
namespace ArmPilot
open VG.AArch64

/-- For each marked form and every legal operand, the emitted word refines
one successful step of either model in the EL0 projection. -/
theorem pilot (i : Instr) (hc : covered i) (hl : Legal i) :
    Refines execute i ∧ RindRefines execute (.vg i) := by
  suffices Refines execute i from ⟨this, this.rind⟩
  unfold covered at hc
  split at hc
  · exact add_refines _ _ _ _ hl
  · exact subImm_refines _ _ _ _ hl
  · exact addSp_refines _ _ hl
  · exact (reg_refines _ _ _ _).1
  · exact (reg_refines _ _ _ _).2
  · exact adds_refines _ _ _ _
  · exact subs_refines _ _ _ _
  · exact (carry_refines _ _ _ _).1
  · exact (carry_refines _ _ _ _).2.1
  · exact (carry_refines _ _ _ _).2.2.1
  · exact (carry_refines _ _ _ _).2.2.2
  · exact ldr_refines _ _ _ _ hl
  · exact str_refines _ _ _ _ hl
  · exact ldrSp_refines _ _ hl
  · exact strSp_refines _ _ hl
  · exact csel_refines _ _ _ _
  · exact cselc_refines _ _ _ _ _
  · exact csneg_refines _ _ _ _ _
  · exact ccmp_refines _ _ _ _ _ hl
  · exact tst_refines _ _ _
  · exact (multiply _ _ _ _ .x0).1
  · exact (multiply _ _ _ _ _).2
  · exact high_refines _ _ _
  · exact (wide_refines _ _ _ _ hl).1
  · exact (wide_refines _ _ _ _ hl).2.1
  · exact (wide_refines _ _ _ _ hl).2.2
  · exact (reverse_refines _ _).2
  · exact (reverse_refines _ _).1
  · exact reg_logic _ _ _ _ _
  · exact (shifts _ _ _ _ _ hl).2.2.2 _
  · exact (shifts _ _ _ _ _ hl).2.2.1
  · exact (shifts _ _ _ .x0 _ hl).2.1
  · exact (shifts _ _ _ _ _ hl).1
  · exact (bytes_refine _ _ _ hl).1
  · exact (bytes_refine _ _ _ hl).2
  · exact (quad_refines _ _ _ hl).1
  · exact (quad_refines _ _ _ hl).2
  · exact umov_refines _ _ _ _ hl
  · exact (vector_sum _ _ _ _).1
  · exact (vector_sum _ _ _ _).2
  · exact (vector_product _ _ _).1
  · exact (vector_product _ _ _).2.1
  · exact (vector_product _ _ _).2.2
  · exact not_refines _ _
  · exact ext_refines _ _ _ _ hl
  · exact mov_refines _ _
  · exact logic_refines _ _ _ _
  · exact bsel_refines _ _ _ _
  · exact eor3_refines _ _ _ _
  · exact bcax_refines _ _ _ _
  · exact rax1_refines _ _ _
  · exact xarD_refines _ _ _ _ hl
  · exact aese_refines _ _
  · exact xar_refines _ _ _ hl
  · exact pair_load _ _ _ _ hl
  · exact pair_store _ _ _ _ hl
  · exact quad_store _ _ _ _ hl
  · exact (sha1_ops _ _ _).1 _
  · exact (sha1_ops _ _ .v0).2.1
  · exact (sha1_ops _ _ _).2.2.1
  · exact (sha1_ops _ _ .v0).2.2.2
  · exact (sha256_ops _ _ _).1
  · exact (sha256_ops _ _ _).2.1
  · exact (sha256_ops _ _ .v0).2.2.1
  · exact (sha256_ops _ _ _).2.2.2
  · exact (sha512_ops _ _ _).1
  · exact (sha512_ops _ _ _).2.1
  · exact (sha512_ops _ _ .v0).2.2.1
  · exact (sha512_ops _ _ _).2.2.2
  · exact (scalar_shifts _ _ _ _ hl).2
  · exact (scalar_shifts _ _ _ _ hl).1
  · exact (movi_refines _).1
  · exact dup_refines _ _ _
  · exact ins_refines _ _ _ _ hl
  · exact dupS_refines _ _ _ hl
  · exact dupE_refines _ _ _ _ hl
  · exact insE_refines _ _ _ _ _ hl
  · exact (compare_refines _ _ _ _).1
  · exact (compare_refines _ _ _ _).2 _
  · exact umin_refines _ _ _
  · exact (reduce_refines _ _ _ hl).1
  · exact (reduce_refines _ _ _ hl).2
  · exact shift_refines _ _ _ _ _ hl
  · exact rev_refines _ _ _
  · exact perm_refines _ _ _ _ _
  · exact (tables_refine _ _ _).1
  · exact (tables_refine _ _ _).2 _ _ hl
  · exact umlalH_refines _ _ _ _
  · exact sqdmulh_refines _ _ _
  · exact (mulH_refines _ _ _ _).1
  · exact (mulH_refines _ _ _ _).2 _ hl
  · exact (poly_refines _ _ _ _).1
  · exact (poly_refines _ _ _ _).2
  · exact aesmc_refines _ _
  · contradiction

theorem framePilot (i : Instr) (hc : frame i) (hl : Legal i) :
    match i with
    | .push _ => Enters i 16
    | .pop _ => Leaves i 16
    | .alloc n => Enters i n
    | .free n => Leaves i n
    | _ => False := by
  unfold frame at hc
  split at hc
  · exact push_refines _
  · exact pop_refines _
  · exact alloc_refines _ hl.2.1
  · exact free_refines _ hl.2.1
  · contradiction

theorem rindPilot (i : Rind.AArch64.Instr) (hc : rindCovered i) (hl : RindLegal i) :
    RindRefines execute i := by
  unfold rindCovered at hc
  split at hc
  · exact movFp_refines
  · exact ldrFp_refines
  · exact cmpImm_refines _ _ hl
  · exact cmpReg_refines _ _
  · exact (flags_refine _ _ _ hl).1
  · exact (flags_refine _ _ _ hl).2
  · exact neg_refines _ _
  · exact (shifted_add _ _ _ _).1
  · exact adcZr_refines _ _
  · exact eor8_refines _ _ _
  · exact cselZr_refines _ _ _
  · exact (rind_logic _ .x0 _).2.1
  · exact (rind_logic _ .x0 .x0).2.2
  · exact (rind_logic _ _ _).1
  · exact byte_register _ _ _
  · exact (byte_update _ _ hl).1
  · exact (byte_update _ _ hl).2
  · exact ldrD_refines _ _
  · exact (quad_post _ _ _).1
  · exact (quad_post _ _ _).2
  · exact umovB_refines _ _ _ hl
  · exact ext8_refines _ _ _ _
  · exact pair_post _ _ _ _ hl
  · exact pair_zero _ _ hl
  · exact pair_frame
  · exact double_load _ _ _ hl
  · exact double_post _ _ _ hl
  · exact double_store _ _ _ hl
  · exact double_pre _ _ _ hl
  · exact signed_quad _ _ _ _ hl
  · exact (quad_pair_post _ _ _ _ hl.2).1 hl.1
  · exact (quad_pair_post _ _ _ _ hl).2
  · exact (blocks_refine _ _ _ _ _ hl).1
  · exact (blocks_refine _ _ _ _ _ hl).2
  · exact load_d _ _ _
  · exact store_bytes _ _
  · exact interleaved _ _ _
  · exact replicated _ _ _
  · exact (mask_refines _ _ _ _ hl).1
  · exact (movi_refines _).2.2 _
  · exact (movi_refines _).2.1
  · exact smulLong_refines _ _ _ _ _
  · exact sqrdmulhS_refines _ _ _
  · exact (word_logic _ _ _ 0).1
  · exact (word_logic _ _ _ _).2
  · exact (shifted_add _ _ _ _).2
  · exact cmpImmW_refines _ _
  · exact (mask_refines _ _ _ _ hl).2
  · exact tstBit_refines _ _
  · exact load_word_post _ _ hl
  · exact word_load _ _ _ _ hl
  · exact word_post _ _ _ hl
  · exact word_store _ _ _ _
  · exact (frame_single _ _ _ _).1
  · exact (frame_single _ _ _ _).2
  · exact frame_load _ _ _ _ hl
  · exact frame_store _ _ _ _
  · exact save_frame
  · exact restore_frame.1
  · exact restore_frame.2
  · exact (adjust_sp 16).1
  · exact (adjust_sp 16).2
  · exact (adjust_sp _).1
  · exact (adjust_sp _).2
  · exact stack_load _ _ _ hl
  · exact stack_store _ _ _
  · exact save_pair _ _
  · exact restore_pair _ _ hl
  · exact adds_lsl _ _ _ _
  · exact (constants _ 0 _ _).2
  · exact (constants _ _ 0 0).1
  · exact (zero_select _ .x0 .eq).2.1
  · exact (zero_carry _ .x0).1
  · exact (zero_select _ .x0 .eq).2.2
  · exact (zero_select _ _ _).1
  · exact (zero_carry _ _).2.1
  · exact (zero_carry _ _).2.2.1
  · exact (zero_carry _ _).2.2.2.1
  · exact (zero_carry .x0 _).2.2.2.2.1
  · exact (zero_carry .x0 _).2.2.2.2.2
  · exact stpQ_refines _ _ _ _
  · exact negW_refines _ _
  · exact ldrbSp_refines _ _
  · exact ldrSSp_refines _ _
  · exact ubfxW_refines _ _ _
  · exact andImmW_refines _ _ _
  · exact strQReg_refines _ _ _
  · exact ld1S_refines _ _ _
  · exact subhn_refines _ _ _ _
  · exact (bignum_refines _ .x0 .x0).1
  · exact (bignum_refines _ .x0 .x0).2.1
  · exact (bignum_refines .x0 _ _).2.2.1
  · exact (bignum_refines .x0 .x0 _).2.2.2.1
  · exact (bignum_refines _ _ .x0).2.2.2.2.1
  · exact (bignum_refines _ .x0 .x0).2.2.2.2.2.1
  · exact (bignum_refines _ .x0 .x0).2.2.2.2.2.2.1
  · exact (bignum_refines _ .x0 _).2.2.2.2.2.2.2
  · exact (register_transfers _ _ _).1
  · exact (register_transfers _ _ _).2.1
  · exact (register_transfers _ _ _).2.2
  · exact direct_register_transfer _ _ _
  · exact movZero_refines _
  · exact (montgomery_refines _ .x0 _).1
  · exact (montgomery_refines _ .x0 .x0).2.1
  · exact (montgomery_refines .x0 _ _).2.2
  · contradiction

end ArmPilot
