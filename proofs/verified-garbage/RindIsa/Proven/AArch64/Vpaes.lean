module
public import RindIsa.AArch64.Vpaes
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.Vpaes : List Proven :=
  [{ path := "rind::low::aarch64::vpaes_armv8::vpaes_set_encrypt_key", prog := Vpaes.setKey false,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_set_decrypt_key", prog := Vpaes.setKey true,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_core", prog := Vpaes.scheduleCore,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_mangle", prog := Vpaes.scheduleMangle,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_ctr32_encrypt_blocks", prog := Vpaes.ctr,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_cbc_encrypt", prog := Vpaes.cbc,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_core", prog := Vpaes.encryptOne,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_2x", prog := Vpaes.encryptPair,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt", prog := Vpaes.encrypt, statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_core", prog := Vpaes.decryptOne,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_2x", prog := Vpaes.decryptPair,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt", prog := Vpaes.decrypt, statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_key_preheat", prog := .block Vpaes.keyPreheat,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_preheat", prog := .block Vpaes.encryptPreheat,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_preheat", prog := .block Vpaes.decryptPreheat,
     statics := [(Vpaes.consts, "rind::low::aarch64::vpaes_armv8::VPAES_CONSTS", Vpaes.table)] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_transform", prog := .block Vpaes.transform,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_192_smear", prog := .block Vpaes.smear,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_low_round", prog := .block Vpaes.lowRound,
     statics := [] },
   { path := "rind::low::aarch64::vpaes_armv8::vpaes_schedule_round", prog := .block Vpaes.scheduleRound,
     statics := [] }]

end Rind.AArch64
