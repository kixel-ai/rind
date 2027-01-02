module
import Rind.X86_64.Abi.Sha256
import Rind.X86_64.Abi.Sha256Nohw
import Rind.X86_64.Abi.Compare
import Rind.X86_64.Abi.Keccak
import Rind.X86_64.Abi.Sha1
import Rind.X86_64.Abi.Sha512
import Rind.X86_64.Abi.VaesInit
import Rind.X86_64.ChaCha20Poly1305Audit
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.Generated.S2nMlKem
import Rind.X86_64.Generated.S2nSha3
import Rind.X86_64.HpkeAudit
import Rind.X86_64.VgHmacAudit
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.AesNohwKey
import all Rind.X86_64.AesOps.FunsExternal
import all Rind.X86_64.ChaCha20.FunsExternal
import all Rind.X86_64.Curve25519.AssemblyExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.GhashFold
import all Rind.X86_64.GhashNohw
import all Rind.X86_64.GhashSsse3
import all Rind.X86_64.GhashSsse3Product
import all Rind.X86_64.GhashSsse3Reduce
import all Rind.X86_64.GhashSsse3Table
import all Rind.X86_64.GhashWide
import all Rind.X86_64.Hash.FunsExternal
import all Rind.X86_64.MlKem.AssemblyExternal
import all Rind.X86_64.Nist.AssemblyExternal
import all Rind.X86_64.VpaesHelpers
import all Rind.X86_64.VpaesKeys
import all Rind.X86_64.VpaesRound

open rind.x86_64

private theorem discharge_witness_hpkeDh (h : RunsSha512) :
    hypotheses_of% kdf.shared_secret_dh_spec := witness.hpkeDh (runsHmac512 h)

private theorem discharge_witness_hpkeExport (h : RunsSha512) :
    hypotheses_of% kdf.exporter_export_spec := witness.hpkeExport (runsHmac512 h)

private theorem discharge_witness_hpke_context_export_spec (h : RunsSha512) :
    hypotheses_of% kdf.context_export_spec := witness.hpke.context_export_spec (runsHmac512 h)

private theorem discharge_witness_hpke_sender_seal_spec (h : RunsSha512) (hs : witness.SealFacts) :
    hypotheses_of% kdf.sender_seal_spec := witness.hpke.sender_seal_spec (runsHmac512 h) hs

private theorem discharge_witness_hpke_recipient_open_spec (h : RunsSha512)
    (hs : witness.OpenFacts) :
    hypotheses_of% kdf.recipient_open_spec := witness.hpke.recipient_open_spec (runsHmac512 h) hs

private theorem discharge_witness_hpke_sender_seal_separate_spec (h : RunsSha512)
    (hs : witness.SealFacts) :
    hypotheses_of% kdf.sender_seal_separate_spec :=
  witness.hpke.sender_seal_separate_spec (runsHmac512 h) hs

private theorem discharge_witness_hpke_recipient_open_separate_spec (h : RunsSha512)
    (hs : witness.OpenFacts) :
    hypotheses_of% kdf.recipient_open_separate_spec :=
  witness.hpke.recipient_open_separate_spec (runsHmac512 h) hs

private theorem discharge_witness_hpkeExporterSchedule (h : RunsSha512) :
    hypotheses_of% kdf.exporter_schedule_spec := witness.hpkeExporterSchedule (runsHmac512 h)

private theorem discharge_witness_hpkeSchedule (h : RunsSha512) :
    hypotheses_of% kdf.schedule_spec := witness.hpkeSchedule (runsHmac512 h)

private theorem discharge_witness_hpke_sender_result (h : Runs) (h3 : RunsSha3) (hm : witness.kem.Mcdt)
    (h5 : RunsSha512) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% setup.sender_result := witness.hpke.sender_result h h3 hm (runsHmac512 h5) hf

private theorem discharge_witness_hpke_recipient_result (h : Runs) (h3 : RunsSha3)
    (hm : witness.kem.Mcdt) (h5 : RunsSha512) :
    hypotheses_of% setup.recipient_result := witness.hpke.recipient_result h h3 hm (runsHmac512 h5)

private theorem discharge_witness_hpke_dh_derive_p384 (h : Runs) (hv : RunsP384) (h5 : RunsSha512) :
    hypotheses_of% setup.dh_derive_p384 := witness.hpke.dh_derive_p384 h hv (runsHmac512 h5)

private theorem discharge_witness_hpke_dh_derive_p521 (h : Runs) (h5 : RunsSha512) :
    hypotheses_of% setup.dh_derive_p521 := witness.hpke.dh_derive_p521 h (runsHmac512 h5)

private theorem discharge_witness_hpke_dh_decap_result (h : Runs) (h5 : RunsSha512) :
    hypotheses_of% setup.dh_decap_result := witness.hpke.dh_decap_result h (runsHmac512 h5)

private theorem discharge_witness_hpke_first_seal (h : RunsSha512) (hs : witness.SealFacts) :
    hypotheses_of% setup.first_seal := witness.hpke.first_seal (runsHmac512 h) hs

private theorem discharge_witness_hpke_first_open (h : RunsSha512) (hs : witness.OpenFacts) :
    hypotheses_of% setup.first_open := witness.hpke.first_open (runsHmac512 h) hs

private theorem discharge_witness_hpke_export_context (h : RunsSha512) :
    hypotheses_of% setup.export_context := witness.hpke.export_context (runsHmac512 h)

private theorem discharge_witness_hpke_export_only (h : RunsSha512) :
    hypotheses_of% setup.export_only := witness.hpke.export_only (runsHmac512 h)

private theorem discharge_witness_hpke_decapDh (h : Runs) (hh : Held) (h5 : RunsSha512) :
    hypotheses_of% constructors.decap_dh_panic_free := witness.hpke.decapDh h hh (runsHmac512 h5)

private theorem discharge_witness_hpke_derive_p384 (h : Runs) (hv : RunsP384) (h5 : RunsSha512) :
    hypotheses_of% constructors.derive_p384 := witness.hpke.derive_p384 h hv (runsHmac512 h5)

private theorem discharge_witness_hpke_derive_p521 (h : Runs) (h5 : RunsSha512) :
    hypotheses_of% constructors.derive_p521 := witness.hpke.derive_p521 h (runsHmac512 h5)

private theorem discharge_witness_hpke_decap_dh (h : Runs) (hh : Held) (h5 : RunsSha512) :
    hypotheses_of% constructors.decap_dh := witness.hpke.decap_dh h hh (runsHmac512 h5)

#check_witness rind.x86_64.kdf.shared_secret_dh_spec using discharge_witness_hpkeDh with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.shared_secret_kem_spec using rind.x86_64.witness.hpkeKem
#check_witness rind.x86_64.kdf.exporter_export_spec using discharge_witness_hpkeExport with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.context_export_spec using discharge_witness_hpke_context_export_spec with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.sealing_step_spec using rind.x86_64.witness.hpke.sealing_step_spec
#check_witness rind.x86_64.kdf.nonce_counter_new_spec using rind.x86_64.witness.hpke.nonce_counter_new_spec
#check_witness rind.x86_64.kdf.nonce_counter_next_spec using rind.x86_64.witness.hpke.nonce_counter_next_spec
#check_witness rind.x86_64.kdf.labeled_derive_seed_spec using rind.x86_64.witness.hpke.labeled_derive_seed_spec
#check_witness rind.x86_64.kdf.sender_seal_spec using discharge_witness_hpke_sender_seal_spec with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5,
  sysv_x86_64_call.ghash, sysv_x86_64_call.sha512, sysv_x86_64_call.vaesinit, sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.kdf.recipient_open_spec using discharge_witness_hpke_recipient_open_spec with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5,
  sysv_x86_64_call.ghash, sysv_x86_64_call.sha512, sysv_x86_64_call.vaesinit, sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.kdf.recipient_open_panic_free using discharge_witness_hpke_recipient_open_spec with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5,
  sysv_x86_64_call.ghash, sysv_x86_64_call.sha512, sysv_x86_64_call.vaesinit, sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.kdf.sender_seal_separate_spec using discharge_witness_hpke_sender_seal_separate_spec with [
  compress_avx_spec,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  join_masked._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  sha256_block_data_order_avx2_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  sysv_x86_64_call.ghash,
  sysv_x86_64_call.sha1,
  sysv_x86_64_call.sha256,
  sysv_x86_64_call.sha256nohw,
  sysv_x86_64_call.sha512,
  sysv_x86_64_call.vaesinit,
  sysv_x86_64_call.vgchacha20poly1305,
  sysv_x86_64_call.vghmac,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5]

#check_witness rind.x86_64.kdf.recipient_open_separate_spec using discharge_witness_hpke_recipient_open_separate_spec with [
  compress_avx_spec,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  join_masked._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  sha256_block_data_order_avx2_generated,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  sysv_x86_64_call.ghash,
  sysv_x86_64_call.sha1,
  sysv_x86_64_call.sha256,
  sysv_x86_64_call.sha256nohw,
  sysv_x86_64_call.sha512,
  sysv_x86_64_call.vaesinit,
  sysv_x86_64_call.vgchacha20poly1305,
  sysv_x86_64_call.vghmac,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5]
#check_witness rind.x86_64.kdf.exporter_schedule_spec using discharge_witness_hpkeExporterSchedule with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.schedule_spec using discharge_witness_hpkeSchedule with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.setup.sender_result using discharge_witness_hpke_sender_result with [sysv_x86_64_call.keccak,
  sysv_x86_64_call.vghmac,
    mlkem_basemul_k2_generated,
    mlkem_basemul_k3_generated,
    mlkem_basemul_k4_generated,
    mlkem_compress_d10_generated,
    mlkem_compress_d11_generated,
    mlkem_compress_d4_generated,
    mlkem_compress_d5_generated,
    mlkem_frombytes_generated,
    mlkem_intt_generated,
    mlkem_mulcache_compute_generated,
    mlkem_ntt_generated,
    mlkem_reduce_generated,
    mlkem_rej_uniform_vartime_unchecked_generated,
    mlkem_unpack_generated,
    sha3_keccak4_f1600_spec_generated,
    sha3_keccak_f1600_spec_generated,
    sysv_x86_64_call.vgmlkem]
#check_witness rind.x86_64.setup.recipient_result using discharge_witness_hpke_recipient_result with [sysv_x86_64_call.keccak,
  sysv_x86_64_call.vghmac,
  mlkem_basemul_k2_generated,
  mlkem_basemul_k3_generated,
  mlkem_basemul_k4_generated,
  mlkem_compress_d10_generated,
  mlkem_compress_d11_generated,
  mlkem_compress_d4_generated,
  mlkem_compress_d5_generated,
  mlkem_frombytes_generated,
  mlkem_intt_generated,
  mlkem_mulcache_compute_generated,
  mlkem_ntt_generated,
  mlkem_reduce_generated,
  mlkem_rej_uniform_vartime_unchecked_generated,
  mlkem_unpack_generated,
  sha3_keccak4_f1600_spec_generated,
  sha3_keccak_f1600_spec_generated,
  sysv_x86_64_call.vgmlkem, sysv_x86_64_call.compare]
#check_witness rind.x86_64.HpkeHacl.sender_x25519 using rind.x86_64.witness.hpke.sender_x25519
#check_witness rind.x86_64.HpkeHacl.recipient_x25519 using rind.x86_64.witness.hpke.recipient_x25519 with [curve25519_x25519base_alt_spec_generated,
  curve25519_x25519base_spec_generated]
#check_witness rind.x86_64.HpkeHacl.sender_x25519_aes128 using rind.x86_64.witness.hpke.sender_x25519_aes128
#check_witness rind.x86_64.HpkeHacl.recipient_x25519_aes128 using rind.x86_64.witness.hpke.recipient_x25519_aes128 with [curve25519_x25519base_alt_spec_generated,
  curve25519_x25519base_spec_generated]
#check_witness rind.x86_64.sha2.sender_x25519 using rind.x86_64.witness.hpke.sha2Sender
#check_witness rind.x86_64.sha2.recipient_x25519 using rind.x86_64.witness.hpke.sha2Recipient with [curve25519_x25519base_alt_spec_generated,
  curve25519_x25519base_spec_generated]
#check_witness rind.x86_64.setup.recipient_panic_free using rind.x86_64.witness.hpke.recipient_panic_free
#check_witness rind.x86_64.setup.recipient_mismatch using rind.x86_64.witness.hpke.recipientMismatch
#check_witness rind.x86_64.setup.x25519_parse using rind.x86_64.witness.hpke.x25519_parse
#check_witness rind.x86_64.setup.p256_parse using rind.x86_64.witness.hpke.p256_parse
#check_witness rind.x86_64.setup.agreement_spki_panic_free using rind.x86_64.witness.hpke.agreementSpki
#check_witness rind.x86_64.setup.p384_parse using rind.x86_64.witness.hpke.x25519_parse
#check_witness rind.x86_64.setup.p521_parse using rind.x86_64.witness.hpke.x25519_parse
#check_witness rind.x86_64.setup.recipient_length using rind.x86_64.witness.hpke.recipient_length
#check_witness rind.x86_64.setup.recipient_hybrid using rind.x86_64.witness.hpke.recipient_hybrid
#check_witness rind.x86_64.setup.dh_pair using rind.x86_64.witness.hpke.dh_pair
#check_witness rind.x86_64.setup.dh_derive_x25519 using rind.x86_64.witness.hpke.dh_derive_x25519
#check_witness rind.x86_64.setup.dh_derive_p256 using rind.x86_64.witness.hpke.dh_derive_p256
#check_witness rind.x86_64.setup.dh_derive_p384 using discharge_witness_hpke_dh_derive_p384 with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.setup.dh_derive_p521 using discharge_witness_hpke_dh_derive_p521 with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.setup.recipient_parse using rind.x86_64.witness.hpke.recipient_parse
#check_witness rind.x86_64.setup.dh_decap_result using discharge_witness_hpke_dh_decap_result with [
  sysv_x86_64_call.vghmac,
    bignum_add_p384_spec_generated,
    bignum_demont_p384_alt_spec_generated,
    bignum_demont_p384_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p384_spec_generated,
    bignum_montmul_p384_alt_spec_generated,
    bignum_montmul_p384_spec_generated,
    bignum_montsqr_p384_alt_spec_generated,
    bignum_montsqr_p384_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p384_spec_generated,
    bignum_tomont_p384_alt_spec_generated,
    bignum_tomont_p384_spec_generated,
    p384_montjscalarmul_alt_spec_generated,
    p384_montjscalarmul_spec_generated]
#check_witness rind.x86_64.setup.dh_encap_result using rind.x86_64.witness.hpke.dh_encap_result
#check_witness rind.x86_64.setup.pq_public using rind.x86_64.witness.hpke.pq_public
#check_witness rind.x86_64.setup.pq_ciphertext using rind.x86_64.witness.hpke.pq_ciphertext
#check_witness rind.x86_64.setup.pq_encap_result using rind.x86_64.witness.hpke.pq_public
#check_witness rind.x86_64.setup.pq_decap_result using rind.x86_64.witness.hpke.pq_decap_result
#check_witness rind.x86_64.setup.mlkem_seed using rind.x86_64.witness.hpke.mlkem_seed
#check_witness rind.x86_64.setup.xwing_seed using rind.x86_64.witness.hpke.xwing_seed
#check_witness rind.x86_64.setup.mlkem_bad_length using rind.x86_64.witness.hpke.mlkem_bad_length
#check_witness rind.x86_64.setup.xwing_bad_length using rind.x86_64.witness.hpke.xwing_bad_length
#check_witness rind.x86_64.setup.scalar_bytes using rind.x86_64.witness.hpke.scalar_bytes
#check_witness rind.x86_64.setup.dh_private using rind.x86_64.witness.hpke.dh_private
#check_witness rind.x86_64.setup.first_seal using discharge_witness_hpke_first_seal with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5,
  sysv_x86_64_call.ghash, sysv_x86_64_call.sha512, sysv_x86_64_call.vaesinit, sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.setup.first_open using discharge_witness_hpke_first_open with [
  sysv_x86_64_call.sha1, sysv_x86_64_call.vghmac,
  compress_avx_spec,
  sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
  sha256_compress_blocks_shaext_generated,
  sha256_finish_shaext_generated,
  sha512_block_data_order_avx2_generated,
  join_masked._native.bv_decide.ax_1_5,
  integer.join_halves._native.bv_decide.ax_1_5,
  integer.reduce_bv._native.bv_decide.ax_1_6,
  integer.skBV_halves._native.bv_decide.ax_1_5,
  integer.xor_halves._native.bv_decide.ax_1_5,
  ssse3.mask_high._native.bv_decide.ax_1_7,
  ssse3.round_len._native.bv_decide.ax_1_5,
  ssse3.advance_xor._native.bv_decide.ax_1_5,
  ssse3.rows_top._native.bv_decide.ax_1_14,
  ssse3.advance_eight._native.bv_decide.ax_1_5,
  ssse3.advance_low._native.bv_decide.ax_1_5,
  ssse3.fold_row._native.bv_decide.ax_1_5,
  ssse3.high_eq._native.bv_decide.ax_1_17,
  ssse3.reduce_eq._native.bv_decide.ax_1_17,
  ssse3.spill_bound._native.bv_decide.ax_1_10,
  ssse3.spill_bound._native.bv_decide.ax_1_15,
  ssse3.spill_bound._native.bv_decide.ax_1_20,
  ssse3.spill_bound._native.bv_decide.ax_1_25,
  ssse3.spill_bound._native.bv_decide.ax_1_30,
  ssse3.spill_bound._native.bv_decide.ax_1_5,
  ssse3.spill_eq._native.bv_decide.ax_1_17,
  ssse3.times_x_spec._native.bv_decide.ax_1_20,
  ssse3.xor_spec._native.bv_decide.ax_1_17,
  wide.distribute._native.bv_decide.ax_1_5,
  wide.extra_eq._native.bv_decide.ax_1_7,
  wide.mul_spec._native.bv_decide.ax_1_10,
  wide.mul_spec._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.scatter._native.bv_decide.ax_1_5,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_10,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_15,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_20,
  low.x86_64.aes_nohw.wbyte_gather._native.bv_decide.ax_1_5,
  sysv_x86_64_call.ghash, sysv_x86_64_call.sha512, sysv_x86_64_call.vaesinit, sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.setup.export_context using discharge_witness_hpke_export_context with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.setup.export_only using discharge_witness_hpke_export_only with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.constructors.generate_result using rind.x86_64.witness.hpke.generate_result
#check_witness rind.x86_64.constructors.encapsulated_from_bytes_panic_free using rind.x86_64.witness.hpke.parseEncapsulated
#check_witness rind.x86_64.constructors.parse_dh_panic_free using rind.x86_64.witness.hpke.parseDh
#check_witness rind.x86_64.constructors.mlkem_keys_panic_free using rind.x86_64.witness.hpke.mlkemKeys
#check_witness rind.x86_64.constructors.xwing_keys_panic_free using rind.x86_64.witness.hpke.xwingKeys
#check_witness rind.x86_64.constructors.decap_dh_panic_free using discharge_witness_hpke_decapDh with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.constructors.mlkem_decap_panic_free using rind.x86_64.witness.hpke.mlkem_decap_panic_free
#check_witness rind.x86_64.constructors.xwing_decap_panic_free using rind.x86_64.witness.hpke.xwing_decap_panic_free with [
  curve25519_x25519base_alt_spec_generated,
  curve25519_x25519base_spec_generated,
  mlkem_tobytes_generated,
  mlkem_tomont_generated]
#check_witness rind.x86_64.constructors.parse using rind.x86_64.witness.hpke.parse
#check_witness rind.x86_64.constructors.from_bytes using rind.x86_64.witness.hpke.from_bytes with [
    bignum_add_p521_spec_generated,
    bignum_copy_row_from_table_unchecked_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p521_spec_generated,
    bignum_mod_n521_alt_spec_generated,
    bignum_mod_n521_spec_generated,
    bignum_mul_p521_alt_spec_generated,
    bignum_mul_p521_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p521_spec_generated,
    bignum_sqr_p521_alt_spec_generated,
    bignum_sqr_p521_spec_generated,
    p521_jdouble_alt_spec_generated,
    p521_jdouble_spec_generated,
    p521_jmixadd_alt_spec_generated,
    p521_jmixadd_spec_generated,
    sysv_x86_64_call.copyrow]
#check_witness rind.x86_64.constructors.load_x25519 using rind.x86_64.witness.hpke.load_x25519
#check_witness rind.x86_64.constructors.load_x25519_panic_free using rind.x86_64.witness.hpke.load_x25519
#check_witness rind.x86_64.constructors.load_nist using rind.x86_64.witness.hpke.load_nist with [
    bignum_add_p521_spec_generated,
    bignum_copy_row_from_table_unchecked_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p521_spec_generated,
    bignum_mod_n521_alt_spec_generated,
    bignum_mod_n521_spec_generated,
    bignum_mul_p521_alt_spec_generated,
    bignum_mul_p521_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p521_spec_generated,
    bignum_sqr_p521_alt_spec_generated,
    bignum_sqr_p521_spec_generated,
    p521_jdouble_alt_spec_generated,
    p521_jdouble_spec_generated,
    p521_jmixadd_alt_spec_generated,
    p521_jmixadd_spec_generated,
    sysv_x86_64_call.copyrow]
#check_witness rind.x86_64.constructors.load_nist_panic_free using rind.x86_64.witness.hpke.load_nist with [
    bignum_add_p521_spec_generated,
    bignum_copy_row_from_table_unchecked_spec_generated,
    bignum_eq_spec_generated,
    bignum_inv_p521_spec_generated,
    bignum_mod_n521_alt_spec_generated,
    bignum_mod_n521_spec_generated,
    bignum_mul_p521_alt_spec_generated,
    bignum_mul_p521_spec_generated,
    bignum_mux_unchecked_spec_generated,
    bignum_neg_p521_spec_generated,
    bignum_sqr_p521_alt_spec_generated,
    bignum_sqr_p521_spec_generated,
    p521_jdouble_alt_spec_generated,
    p521_jdouble_spec_generated,
    p521_jmixadd_alt_spec_generated,
    p521_jmixadd_spec_generated,
    sysv_x86_64_call.copyrow]
#check_witness rind.x86_64.constructors.load_pq_result using rind.x86_64.witness.hpke.load_pq_result
#check_witness rind.x86_64.constructors.parse_pq_result using rind.x86_64.witness.hpke.parse_pq_result
#check_witness rind.x86_64.constructors.derive_x25519 using rind.x86_64.witness.hpke.derive_x25519
#check_witness rind.x86_64.constructors.derive_p256 using rind.x86_64.witness.hpke.derive_p256
#check_witness rind.x86_64.constructors.derive_p384 using discharge_witness_hpke_derive_p384 with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.constructors.derive_p521 using discharge_witness_hpke_derive_p521 with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.constructors.derive_mlkem_result using rind.x86_64.witness.hpke.derive_mlkem_result
#check_witness rind.x86_64.constructors.derive_xwing_result using rind.x86_64.witness.hpke.derive_xwing_result
#check_witness rind.x86_64.constructors.encap_dh using rind.x86_64.witness.hpke.encap_dh
#check_witness rind.x86_64.constructors.decap_dh using discharge_witness_hpke_decap_dh with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.constructors.mlkem_encap_result using rind.x86_64.witness.hpke.mlkem_encap_result
#check_witness rind.x86_64.constructors.mlkem_decap_result using rind.x86_64.witness.hpke.mlkem_decap_result
#check_witness rind.x86_64.constructors.xwing_encap_result using rind.x86_64.witness.hpke.xwing_encap_result with [
    mlkem_tobytes_generated,
    mlkem_tomont_generated]
#check_witness rind.x86_64.constructors.xwing_decap using rind.x86_64.witness.hpke.xwing_decap with [
    curve25519_x25519base_alt_spec_generated,
    curve25519_x25519base_spec_generated,
    mlkem_tobytes_generated,
    mlkem_tomont_generated]
