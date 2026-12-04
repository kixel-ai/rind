import Cosim.Progs
import VerifiedGarbage.Spec.Gcm.Powers8
import VerifiedGarbage.TCB.AArch64.Target

namespace rind.aarch64

open VG VG.Spec.Gcm

/-- `vg_aes_gcm_seal_with_powers_aes` under `sealWithPowersContract`.
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L112
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L130 -/
axiom vg_aes_gcm_seal_with_powers_aes_ct :
    ConstantTime AArch64.isa (sealWithPowersContract AArch64.abi 2592).pre
      (sealWithPowersContract AArch64.abi 2592).pub Cosim.Progs.aesGcmSealWithPowers

/-- `vg_aes_gcm_open_with_powers_aes` under `openWithPowersContract`, whose public leakage includes whether authentication succeeded.
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L150
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L134 -/
axiom vg_aes_gcm_open_with_powers_aes_ct :
    ConstantTime AArch64.isa (openWithPowersContract AArch64.abi 2592).pre
      (openWithPowersContract AArch64.abi 2592).pub Cosim.Progs.aesGcmOpenWithPowers

/-- `vg_aes_gcm_store_powers_aes` under `storePowersContract`.
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L76
https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L175 -/
axiom vg_aes_gcm_store_powers_aes_ct :
    ConstantTime AArch64.isa (storePowersContract AArch64.abi 0).pre
      (storePowersContract AArch64.abi 0).pub Cosim.Progs.aesGcmStorePowers

end rind.aarch64
