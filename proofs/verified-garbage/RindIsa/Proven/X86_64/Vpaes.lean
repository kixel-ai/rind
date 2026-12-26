module
public import RindIsa.X86_64.Vpaes
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

/-- The symbol and contents of the shared permutation table. -/
def vpaesStatics : List (String × String × List (BitVec 64)) :=
  [(Vpaes.constsName, "rind::low::x86_64::vpaes_x86_64::VPAES_CONSTS", Vpaes.consts)]

def functions.Vpaes : List Proven :=
  [{ path := "rind::low::x86_64::vpaes_x86_64::vpaes_cbc_encrypt",
     prog := Vpaes.cbcEncrypt, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_ctr32_encrypt_blocks",
     prog := Vpaes.ctr32EncryptBlocks, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_decrypt",
     prog := Vpaes.decrypt, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_decrypt_core",
     prog := Vpaes.decryptCore, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt",
     prog := Vpaes.encrypt, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt_core",
     prog := Vpaes.encryptCore, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_encrypt_core_2x",
     prog := Vpaes.encryptCore2x, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_preheat",
     prog := Vpaes.preheat, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_192_smear",
     prog := Vpaes.schedule192Smear, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_core",
     prog := Vpaes.scheduleCore, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_low_round",
     prog := Vpaes.scheduleLowRound, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_mangle",
     prog := Vpaes.scheduleMangle, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_round",
     prog := Vpaes.scheduleRound, ret := repRet, statics := vpaesStatics },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_schedule_transform",
     prog := Vpaes.scheduleTransform, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_set_decrypt_key",
     prog := Vpaes.setDecryptKey, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::vpaes_x86_64::vpaes_set_encrypt_key",
     prog := Vpaes.setEncryptKey, ret := repRet, statics := [] }]

end Rind.X86_64
