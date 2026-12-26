module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.AesNiBridge
public import Rind.X86_64.Aes.Funs
import Rind.GcmSlices
@[expose] public section

/-!
# `aes::expand` is FIPS 197's key expansion

It hands the key to its size's block, which writes the 11, 13 or 15 round keys
to the front of the schedule.
-/

open Aeneas Aeneas.Std Result VG rind.vale rind.spec

namespace rind.x86_64
open rind.x86_64.aes

theorem expand_spec (alg : Algorithm) (schedule : Std.Array (Std.Array U8 16#usize) 15#usize) (key : Slice U8) (hk : key.length = 4 * nk alg)
    (t : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.expand schedule key t ⦃ r => ∀ i ≤ nr alg,
      (r.val.map decodeKeyBlock)[i]! = (keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val)))[i]! ⦄ := by
  have size : (Slice.len key).val = 4 * nk alg := by rw [Slice.len_val]; exact hk
  unfold low.x86_64.aes.expand
  cases alg <;> simp only [size, nk]
  · obtain ⟨a, ha, hv⟩ := try_from_len 16#usize key hk
    simp only [ha, bind_ok, core.result.Result.unwrap, ← hv]
    exact aesNi.aes128_expand_spec schedule a
  · obtain ⟨a, ha, hv⟩ := try_from_len 24#usize key hk
    simp only [ha, bind_ok, core.result.Result.unwrap, ← hv]
    exact aesNi.aes192_expand_spec schedule a
  · obtain ⟨a, ha, hv⟩ := try_from_len 32#usize key hk
    simp only [ha, bind_ok, core.result.Result.unwrap, ← hv]
    exact aesNi.aes256_expand_spec schedule a

end rind.x86_64
