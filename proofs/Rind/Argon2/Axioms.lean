module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Block
public import Rind.Argon2.Derive
import Rind.Argon2.WitnessMarks
import all Rind.Argon2.FunsExternal
import Rind.Argon2.Witnesses
@[expose] public section
set_option rind.requireWitness true

/-! The shared Argon2id and BLAKE2b proofs use only Lean's standard axioms. -/

/-- info: Rind.Argon2.witness.paramsNew witnesses Rind.Argon2.params_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.params_new_spec using Rind.Argon2.witness.paramsNew

/-- info: 'Rind.Argon2.params_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.params_new_spec

/-- info: Rind.Argon2.witness.geometryNew witnesses Rind.Argon2.geometry_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.geometry_new_spec using Rind.Argon2.witness.geometryNew

/-- info: 'Rind.Argon2.geometry_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.geometry_new_spec

/-- info: Rind.Argon2.witness.remainder witnesses Rind.Argon2.directRemainder; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.directRemainder using Rind.Argon2.witness.remainder

/-- info: 'Rind.Argon2.directRemainder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.directRemainder

/-- info: Rind.Argon2.witness.lane witnesses Rind.Argon2.lane_of_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.lane_of_spec using Rind.Argon2.witness.lane

/-- info: 'Rind.Argon2.lane_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.lane_of_spec

/-- info: Rind.Argon2.witness.referenceIndex witnesses Rind.Argon2.reference_index_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.reference_index_spec using Rind.Argon2.witness.referenceIndex

/-- info: 'Rind.Argon2.reference_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_index_spec

/-- info: Rind.Argon2.witness.reference witnesses Rind.Argon2.reference_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.reference_spec using Rind.Argon2.witness.reference

/-- info: 'Rind.Argon2.reference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_spec

/-- info: Rind.Argon2.witness.ready witnesses Rind.Argon2.reference_compressReady; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.reference_compressReady using Rind.Argon2.witness.ready

/-- info: 'Rind.Argon2.reference_compressReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_compressReady

/-- info: Rind.Argon2.witness.paramsLegal witnesses Rind.Argon2.params_new_legal; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.params_new_legal using Rind.Argon2.witness.paramsLegal

/-- info: 'Rind.Argon2.params_new_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.params_new_legal

/-- info: rind.witness.noArguments witnesses Rind.Argon2.recommended_legal; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.recommended_legal using rind.witness.noArguments

/-- info: 'Rind.Argon2.recommended_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.recommended_legal

/-- info: Rind.Argon2.witness.geometry witnesses Rind.Argon2.geometry_valid; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.geometry_valid using Rind.Argon2.witness.geometry

/-- info: 'Rind.Argon2.geometry_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.geometry_valid

/-- info: Rind.Argon2.witness.compress witnesses Rind.Argon2.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.compress_spec using Rind.Argon2.witness.compress

/-- info: 'Rind.Argon2.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.compress_spec

/-- info: Rind.Argon2.witness.segments witnesses Rind.Argon2.fill_segments_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.fill_segments_spec using Rind.Argon2.witness.segments

/-- info: 'Rind.Argon2.fill_segments_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_segments_spec

/-- info: Rind.Argon2.witness.fill witnesses Rind.Argon2.fill_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.fill_spec using Rind.Argon2.witness.fill

/-- info: 'Rind.Argon2.fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_spec

/-- info: Rind.Argon2.witness.traversal witnesses Rind.Argon2.traversal_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.traversal_spec using Rind.Argon2.witness.traversal

/-- info: 'Rind.Argon2.traversal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.traversal_spec

/-- info: Rind.Argon2.witness.fbla witnesses Rind.Argon2.fbla_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.fbla_spec using Rind.Argon2.witness.fbla

/-- info: 'Rind.Argon2.fbla_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fbla_spec

/-- info: Rind.Argon2.witness.gb witnesses Rind.Argon2.gb_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.gb_spec using Rind.Argon2.witness.gb

/-- info: 'Rind.Argon2.gb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.gb_spec

/-- info: Rind.Argon2.witness.blakeG witnesses Rind.Argon2.blake2b_g_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.blake2b_g_spec using Rind.Argon2.witness.blakeG

/-- info: 'Rind.Argon2.blake2b_g_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_g_spec

/-- info: Rind.Argon2.witness.permute16 witnesses Rind.Argon2.permute16_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.permute16_spec using Rind.Argon2.witness.permute16

/-- info: 'Rind.Argon2.permute16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute16_spec

/-- info: Rind.Argon2.witness.blakeRound witnesses Rind.Argon2.blake2b_round_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.blake2b_round_spec using Rind.Argon2.witness.blakeRound

/-- info: 'Rind.Argon2.blake2b_round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_round_spec

/-- info: Rind.Argon2.witness.lengths witnesses Rind.Argon2.check_lengths_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.check_lengths_spec using Rind.Argon2.witness.lengths

/-- info: 'Rind.Argon2.check_lengths_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.check_lengths_spec

/-- info: Rind.Argon2.witness.allocationFailure witnesses Rind.Argon2.allocation_failure_spec; outside facts: [rind.argon2.low.argon2Allocates
     1#usize 8#usize =
   false] -/
#guard_msgs in
#check_witness Rind.Argon2.allocation_failure_spec using Rind.Argon2.witness.allocationFailure

/-- info: 'Rind.Argon2.allocation_failure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.allocation_failure_spec

/-- info: Rind.Argon2.witness.wrongLength witnesses Rind.Argon2.wrong_length_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.wrong_length_spec using Rind.Argon2.witness.wrongLength

/-- info: 'Rind.Argon2.wrong_length_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.wrong_length_spec

/-- info: Rind.Argon2.witness.reserveFailure witnesses Rind.Argon2.reserve_failure_spec; outside facts: [rind.argon2.reserveSucceeds
     0 32 =
   false] -/
#guard_msgs in
#check_witness Rind.Argon2.reserve_failure_spec using Rind.Argon2.witness.reserveFailure

/-- info: 'Rind.Argon2.reserve_failure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reserve_failure_spec

/-- info: Rind.Argon2.witness.buffered witnesses Rind.Argon2.update_buffered_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.update_buffered_spec using Rind.Argon2.witness.buffered

/-- info: 'Rind.Argon2.update_buffered_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.update_buffered_spec

/-- info: Rind.Argon2.witness.fromBytes witnesses Rind.Argon2.block_from_le_bytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.block_from_le_bytes_spec using Rind.Argon2.witness.fromBytes

/-- info: 'Rind.Argon2.block_from_le_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.block_from_le_bytes_spec

/-- info: Rind.Argon2.witness.blakeCompress witnesses Rind.Argon2.blake2b_compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.blake2b_compress_spec using Rind.Argon2.witness.blakeCompress

/-- info: 'Rind.Argon2.blake2b_compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_compress_spec

/-- info: Rind.Argon2.witness.blakeNew witnesses Rind.Argon2.blake2b_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.blake2b_new_spec using Rind.Argon2.witness.blakeNew

/-- info: 'Rind.Argon2.blake2b_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_new_spec

/-- info: Rind.Argon2.witness.blakeUpdate witnesses Rind.Argon2.blake2b_update_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.blake2b_update_spec using Rind.Argon2.witness.blakeUpdate

/-- info: 'Rind.Argon2.blake2b_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_update_spec

/-- info: Rind.Argon2.witness.blakeFinish witnesses Rind.Argon2.blake2b_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.blake2b_finish_spec using Rind.Argon2.witness.blakeFinish

/-- info: 'Rind.Argon2.blake2b_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.blake2b_finish_spec

/-- info: Rind.Argon2.witness.blakeUpdate witnesses Rind.Argon2.update_prefixed_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.update_prefixed_spec using Rind.Argon2.witness.blakeUpdate

/-- info: 'Rind.Argon2.update_prefixed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.update_prefixed_spec

/-- info: Rind.Argon2.witness.longInit witnesses Rind.Argon2.long_hash_init_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.long_hash_init_spec using Rind.Argon2.witness.longInit

/-- info: 'Rind.Argon2.long_hash_init_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.long_hash_init_spec

/-- info: Rind.Argon2.witness.longFinish witnesses Rind.Argon2.long_hash_finish_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.long_hash_finish_spec using Rind.Argon2.witness.longFinish

/-- info: 'Rind.Argon2.long_hash_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.long_hash_finish_spec

/-- info: Rind.Argon2.witness.seedBlock witnesses Rind.Argon2.seed_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.seed_block_spec using Rind.Argon2.witness.seedBlock

/-- info: 'Rind.Argon2.seed_block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.seed_block_spec

/-- info: Rind.Argon2.witness.addresses witnesses Rind.Argon2.next_addresses_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.next_addresses_spec using Rind.Argon2.witness.addresses

/-- info: 'Rind.Argon2.next_addresses_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.next_addresses_spec

/-- info: Rind.Argon2.witness.streams witnesses Rind.Argon2.fill_streams_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.fill_streams_spec using Rind.Argon2.witness.streams

/-- info: 'Rind.Argon2.fill_streams_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_streams_spec

/-- info: Rind.Argon2.witness.refresh witnesses Rind.Argon2.refresh_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.refresh_spec using Rind.Argon2.witness.refresh

/-- info: 'Rind.Argon2.refresh_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.refresh_spec

/-- info: Rind.Argon2.witness.laneBody witnesses Rind.Argon2.fill_lane_body_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.fill_lane_body_spec using Rind.Argon2.witness.laneBody

/-- info: 'Rind.Argon2.fill_lane_body_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_lane_body_spec

/-- info: Rind.Argon2.witness.xor witnesses Rind.Argon2.xor_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.xor_spec using Rind.Argon2.witness.xor

/-- info: 'Rind.Argon2.xor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.xor_spec

/-- info: Rind.Argon2.witness.finalBlock witnesses Rind.Argon2.final_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.final_block_spec using Rind.Argon2.witness.finalBlock

/-- info: 'Rind.Argon2.final_block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.final_block_spec

/-- info: Rind.Argon2.witness.toBytes witnesses Rind.Argon2.block_to_le_bytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.block_to_le_bytes_spec using Rind.Argon2.witness.toBytes

/-- info: 'Rind.Argon2.block_to_le_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.block_to_le_bytes_spec

/-- info: Rind.Argon2.witness.geometry witnesses Rind.Argon2.layout_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.layout_spec using Rind.Argon2.witness.geometry

/-- info: 'Rind.Argon2.layout_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.layout_spec

/-- info: Rind.Argon2.witness.argon witnesses Rind.Argon2.argon2id_spec; outside facts: [rind.argon2.low.argon2Allocates 1#usize
     8#usize =
   true] -/
#guard_msgs in
#check_witness Rind.Argon2.argon2id_spec using Rind.Argon2.witness.argon

/-- info: 'Rind.Argon2.argon2id_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.argon2id_spec

/-- info: Rind.Argon2.witness.derive witnesses Rind.Argon2.derive_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.derive_spec using Rind.Argon2.witness.derive

/-- info: 'Rind.Argon2.derive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.derive_spec

/-- info: Rind.Argon2.witness.verify witnesses Rind.Argon2.verify_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.verify_spec using Rind.Argon2.witness.verify

/-- info: 'Rind.Argon2.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.verify_spec

/-- info: Rind.Argon2.witness.xor witnesses Rind.Argon2.xor_blocks_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.xor_blocks_spec using Rind.Argon2.witness.xor

/-- info: 'Rind.Argon2.xor_blocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.xor_blocks_spec

/-- info: Rind.Argon2.witness.row witnesses Rind.Argon2.permute_row_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.permute_row_spec using Rind.Argon2.witness.row

/-- info: 'Rind.Argon2.permute_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute_row_spec

/-- info: Rind.Argon2.witness.row witnesses Rind.Argon2.permute_column_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.permute_column_spec using Rind.Argon2.witness.row

/-- info: 'Rind.Argon2.permute_column_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute_column_spec

/-- info: Rind.Argon2.witness.permuteBlock witnesses Rind.Argon2.permute_block_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.permute_block_spec using Rind.Argon2.witness.permuteBlock

/-- info: 'Rind.Argon2.permute_block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.permute_block_spec

/-- info: Rind.Argon2.witness.scalar witnesses Rind.Argon2.scalar_compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.scalar_compress_spec using Rind.Argon2.witness.scalar

/-- info: 'Rind.Argon2.scalar_compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.scalar_compress_spec

/-- info: Rind.Argon2.witness.previous witnesses Rind.Argon2.previous_word_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.previous_word_spec using Rind.Argon2.witness.previous

/-- info: 'Rind.Argon2.previous_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.previous_word_spec

/-- info: Rind.Argon2.witness.push witnesses Rind.Argon2.push_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.push_spec using Rind.Argon2.witness.push

/-- info: 'Rind.Argon2.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.push_spec

/-- info: Rind.Argon2.witness.seed witnesses Rind.Argon2.fill_seed_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.fill_seed_spec using Rind.Argon2.witness.seed

/-- info: 'Rind.Argon2.fill_seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_seed_spec

/-- info: Rind.Argon2.witness.zeroise witnesses Rind.Argon2.zeroise_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.zeroise_spec using Rind.Argon2.witness.zeroise

/-- info: 'Rind.Argon2.zeroise_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.zeroise_spec
