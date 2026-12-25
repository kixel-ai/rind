module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi
public import Rind.X86_64.Generated.VgAesKey
public import Rind.X86_64.HashBlocksBridge
import Rind.VgAes
import VerifiedGarbage.Proof.Aes.X86_64.AesNi.ExpandKey
@[expose] public section

/-!
# `aes::expand` is FIPS 197's key expansion

VG proves its AES-NI routine against the schedule's bytes. `aes::expand`
writes 240 of them, whose first 11, 13 or 15 round keys are Vale's.
-/

open Aeneas Aeneas.Std Result VG rind.vale rind.simd rind.abi rind.spec

namespace rind.x86_64

/-- VG's proof, for the program that `VgAesKeyAudit` finds registered under the symbol Rust calls. -/
theorem aesKeyRuns_proof : AesKeyRuns where
  expand := VG.Proof.Aes.X86_64.AesNi.Key.expandKey3_verified.1

theorem expand_spec (alg : Algorithm) (schedule : Std.Array (Std.Array U8 16#usize) 15#usize) (key : Slice U8) (hk : key.length = 4 * nk alg)
    (t : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.aes.expand schedule key t ⦃ r => ∀ i ≤ nr alg,
      (r.val.map decodeKeyBlock)[i]! = (keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val)))[i]! ⦄ := by
  have size : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by rw [hk]; cases alg <;> decide
  refine WP.spec_mono (vg_aes_expand_key_scratch_aesni_ffi aesKeyRuns_proof.expand schedule key t
    (sysv_x86_64_call.vgaeskey (.expand schedule key t size))) ?_
  rintro r ⟨k, p, m, m', n, hn, held, written, post⟩
  intro i hi
  have rounds : VG.Spec.Aes.rounds (n.toNat / 4) = nr alg := by rw [hn, hk]; cases alg <;> rfl
  have bytes : memoryBytes m' p (16 * (nr alg + 1)) =
      le (keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val))) := by
    have := post (by rw [hn]; exact size)
    rw [rounds, hn] at this
    refine this.trans ?_
    rw [show VG.Spec.Aes.bytesAt m k key.length = bvs key.val from held,
      rind.vale.vg.expandKey_eq alg (bvs key.val) (by simpa [bvs] using hk), leSeqQuad32ToBytes, le]
    exact List.flatMap_congr fun x _ => (rind.vale.toLEBytes_eq x).symm
  have len : (keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val))).length = nr alg + 1 := by
    simp [keyToRoundKeys_eq]
  have most : nr alg ≤ 14 := by cases alg <;> decide
  have mine : i < r.val.length := by simp; omega
  rw [getElem!_pos _ i (by simp; omega), List.getElem_map, getElem!_pos _ i (by omega), ← row_of written mine]
  exact read_le (k := 16) (by decide) bytes i (by omega)

end rind.x86_64
