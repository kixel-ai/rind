module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Block
public import Rind.Argon2.Derive
@[expose] public section

/-! The shared Argon2id and BLAKE2b proofs use only Lean's standard axioms. -/

/-- info: 'Rind.Argon2.params_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.params_new_spec

/-- info: 'Rind.Argon2.geometry_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.geometry_new_spec

/-- info: 'Rind.Argon2.directRemainder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.directRemainder

/-- info: 'Rind.Argon2.lane_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.lane_of_spec

/-- info: 'Rind.Argon2.reference_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_index_spec

/-- info: 'Rind.Argon2.reference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_spec

/-- info: 'Rind.Argon2.reference_compressReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_compressReady

/-- info: 'Rind.Argon2.params_new_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.params_new_legal

/-- info: 'Rind.Argon2.recommended_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.recommended_legal

/-- info: 'Rind.Argon2.geometry_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.geometry_valid

/-- info: 'Rind.Argon2.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.compress_spec

/-- info: 'Rind.Argon2.fill_segments_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_segments_spec

/-- info: 'Rind.Argon2.fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_spec

/-- info: 'Rind.Argon2.traversal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.traversal_spec

/-- info: 'Rind.Argon2.fbla_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fbla_spec

/-- info: 'Rind.Argon2.gb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.gb_spec

/-- info: 'Rind.Argon2.blake2b_g_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_g_spec

/-- info: 'Rind.Argon2.permute16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute16_spec

/-- info: 'Rind.Argon2.blake2b_round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_round_spec

/-- info: 'Rind.Argon2.check_lengths_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.check_lengths_spec

/-- info: 'Rind.Argon2.allocation_failure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.allocation_failure_spec

/-- info: 'Rind.Argon2.wrong_length_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.wrong_length_spec

/-- info: 'Rind.Argon2.reserve_failure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reserve_failure_spec

/-- info: 'Rind.Argon2.update_buffered_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.update_buffered_spec

/-- info: 'Rind.Argon2.block_from_le_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.block_from_le_bytes_spec

/-- info: 'Rind.Argon2.blake2b_compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_compress_spec

/-- info: 'Rind.Argon2.blake2b_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_new_spec

/-- info: 'Rind.Argon2.blake2b_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_update_spec

/-- info: 'Rind.Argon2.blake2b_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_finish_spec

/-- info: 'Rind.Argon2.update_prefixed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.update_prefixed_spec

/-- info: 'Rind.Argon2.long_hash_init_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.long_hash_init_spec

/-- info: 'Rind.Argon2.long_hash_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.long_hash_finish_spec

/-- info: 'Rind.Argon2.seed_block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.seed_block_spec

/-- info: 'Rind.Argon2.next_addresses_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.next_addresses_spec

/-- info: 'Rind.Argon2.fill_streams_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_streams_spec

/-- info: 'Rind.Argon2.refresh_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.refresh_spec

/-- info: 'Rind.Argon2.fill_lane_body_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_lane_body_spec

/-- info: 'Rind.Argon2.xor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.xor_spec

/-- info: 'Rind.Argon2.final_block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.final_block_spec

/-- info: 'Rind.Argon2.block_to_le_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.block_to_le_bytes_spec

/-- info: 'Rind.Argon2.layout_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.layout_spec

/-- info: 'Rind.Argon2.argon2id_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.argon2id_spec

/-- info: 'Rind.Argon2.derive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.derive_spec

/-- info: 'Rind.Argon2.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.verify_spec

/-- info: 'Rind.Argon2.xor_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.xor_blocks_spec

/-- info: 'Rind.Argon2.permute_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute_row_spec

/-- info: 'Rind.Argon2.permute_column_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute_column_spec

/-- info: 'Rind.Argon2.permute_block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute_block_spec

/-- info: 'Rind.Argon2.scalar_compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.scalar_compress_spec

/-- info: 'Rind.Argon2.previous_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.previous_word_spec

/-- info: 'Rind.Argon2.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.push_spec

/-- info: 'Rind.Argon2.fill_seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_seed_spec

/-- info: 'Rind.Argon2.zeroise_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.zeroise_spec
