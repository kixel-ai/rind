module
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi.AesGcm
import all Rind.Aarch64.Abi.AesGcmShort
import all Rind.Aarch64.AesGcm8x192Asm
import all Rind.Aarch64.AesGcm8x192Kernel
import all Rind.Aarch64.AesGcm8x192Sail
import Rind.Aarch64.AesGcm192
import Rind.Aarch64.AesGcmShort
import all Rind.Aarch64.AesGcmShortSail
import Rind.Aarch64.Boundary

theorem rind.aarch64.aesGcm_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.AesGcmLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible_with

theorem rind.aarch64.aesGcmShort_possible {α} {c : rind.aarch64.aapcs64.Call α}
    (h : rind.aarch64.AesGcmShortLinked c) : rind.abi.Possible c := by
  cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible_with

namespace rind.aarch64
open VG aapcs64
-- The blocks, keys, table, counter and tag may differ, but not how many blocks there are.
theorem gcm8x192.enc_timing : release.aes_gcm.aesv8_gcm_8x_enc_192.ConstantTime
    (Described fun s => ∃ x : Input, KernelPre s x.n x.nonce x.c x.k x.H x.tag) (Public [0, 1, 2, 3, 4, 5, 6]) :=
  masked_constant_time _ (sail true) enc_released
theorem gcm8x192.dec_timing : release.aes_gcm.aesv8_gcm_8x_dec_192.ConstantTime
    (Described fun s => ∃ x : Input, KernelPre s x.n x.nonce x.c x.k x.H x.tag) (Public [0, 1, 2, 3, 4, 5, 6]) :=
  masked_constant_time _ (sail false) dec_released
-- The counter block, keys, table, AAD and message may differ, but not the lengths.
namespace gcmShort
local macro "timed " thm:ident code:ident n:term:max dec:ident words:ident : command =>
  `(theorem $thm : ($code).ConstantTime (Described fun s => ∃ x : Input, Pre $n x.rk x.H x.alen x.len s)
      (Public [2, 3, 4, 5, 6, 7]) := masked_constant_time _ (sail $dec (by simp)) $words)
timed seal128 release.aes_gcm_short.aes128_gcm_short_seal 10 false short.seal128_released
timed open128 release.aes_gcm_short.aes128_gcm_short_open 10 true short.open128_released
timed seal192 release.aes_gcm_short.aes192_gcm_short_seal 12 false short.seal192_released
timed open192 release.aes_gcm_short.aes192_gcm_short_open 12 true short.open192_released
timed seal256 release.aes_gcm_short.aes256_gcm_short_seal 14 false short.seal256_released
timed open256 release.aes_gcm_short.aes256_gcm_short_open 14 true short.open256_released
end gcmShort
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using rind.aarch64.aesGcm_possible
  timed [rind.aarch64.gcm8x192.enc_timing, rind.aarch64.gcm8x192.dec_timing]
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcmshort using rind.aarch64.aesGcmShort_possible
  timed [rind.aarch64.gcmShort.seal128, rind.aarch64.gcmShort.open128, rind.aarch64.gcmShort.seal192,
    rind.aarch64.gcmShort.open192, rind.aarch64.gcmShort.seal256, rind.aarch64.gcmShort.open256]
#check_spec_boundary rind.aarch64.gcm8x192.enc_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.dec_constant_time
#check_spec_boundary rind.aarch64.gcm8x192.enc_correct
#check_spec_boundary rind.aarch64.gcm8x192.dec_correct
#check_spec_boundary rind.aarch64.gcm8x192.sail
#check_spec_boundary rind.aarch64.gcmShort.correct
#check_spec_boundary rind.aarch64.gcmShort.constant_time
#check_spec_boundary rind.aarch64.gcmShort.sail
