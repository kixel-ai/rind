module
public import Rind.HypothesisWitness
public import Rind.Mcu.ChaCha20Cipher
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `cipher::ChaCha20` on microcontrollers

`ChaCha20::apply_keystream` refuses a buffer its 32-bit block counter cannot
cover, and otherwise runs `low::portable::chacha20`, HACL*'s rounds in rind's
loop, which `Rind.Mcu.ChaCha20Cipher` proves. `admin/prove` writes the portable
backend's copy, which runs the same Rust.
-/

namespace rind.mcu

/-- The 32-bit block counter `counter` covers `len` bytes, or the check fails. -/
@[step]
theorem check_counter_spec (counter : U32) (len : Usize) :
    mid.chacha20.check_counter counter len ⦃ r =>
      r = if counter.val + (len.val + 63) / 64 ≤ 2 ^ 32 then .Ok () else .Err .WrongLength ⦄ := by
  unfold mid.chacha20.check_counter
  simp only [div_ceil_eq]
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from counter : U64).val = counter.val :=
    core.convert.num.FromU64U32.from_val_eq counter
  have hb : len.val < 2 ^ 64 := by
    have := len.hmax
    rcases System.Platform.numBits_eq with h | h
    · simp_all [UScalarTy.Usize_numBits_eq]; omega
    · simp_all [UScalarTy.Usize_numBits_eq]
  have hm : (len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits = (len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]; apply Nat.mod_eq_of_lt; omega
  have hc := counter.hBounds
  step*
  simp only [h1, UScalar.cast_val_eq, UScalar.ofNatCore_val_eq] at *
  simp only [hm] at *
  have h4 : i4.val = 2 ^ 32 := by rw [i4_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

/-- ChaCha20 at every length: RFC 8439's encryption of the buffer under the key,
the block counter, and the nonce, if the counter covers it before it wraps;
otherwise `WrongLength`, with the buffer unchanged. -/
theorem chacha20_apply_keystream (h : RunsChaCha20) (k : mid.chacha20.ChaCha20)
    (nonce : mid.chacha20.ChaChaNonce) (inout : Slice U8) :
    k.apply_keystream nonce inout ⦃ r inout' =>
      if nonce.counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) nonce.counter.bv (bvs nonce.nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ := by
  obtain ⟨nonce, counter⟩ := nonce
  dsimp only
  obtain ⟨e, he⟩ := h
  unfold mid.chacha20.ChaCha20.apply_keystream
  simp only [he, bind_ok, low.ct.secret_slice, low.ct.public_slice]
  step*
  · rw [Slice.len_val] at r_post
    split_ifs at r_post with hc
    · subst r_post
      simp only [hc, ↓reduceIte]
      have hT : counter.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
      have hB : vg.wordBytes cc.counter_nonce.val = counter.bv.toLEBytes ++ bvs nonce.val := by
        rw [cc_post1, s3_post2, s5_post, s4_post, s_post2, s2_post, s1_post]
        have hnl : nonce.val.length = 12 := nonce.property
        simp [List.setSlice!, a_post, hT, bvs, Function.comp_def]
        rw [List.take_of_length_le (by rw [hT]), List.take_of_length_le (by simp [hnl])]
      obtain ⟨hcn0, hcnd⟩ := vg.counter_nonce_words _ _ _ (by simp) hB
      have hcv : cc.counter_nonce.val[0]!.val = counter.val := by
        have := congrArg BitVec.toNat hcn0
        simpa only [UScalar.bv_toNat] using this
      step with chacha.cipher_spec cc inout as ⟨c', inout1, _, h1, _⟩
      step*
    · subst r_post
      simp_all
  · rw [Slice.len_val] at r_post
    split_ifs at r_post ⊢ <;> subst r_post <;> simp_all

theorem witness.chachaCipherApi (h : RunsChaCha20) : hypotheses_of% chacha20_apply_keystream :=
  ⟨h, ⟨Array.repeat 32#usize 0#u8⟩, ⟨Array.repeat 12#usize 0#u8, 0#u32⟩,
    (Array.repeat 1#usize 0#u8).to_slice, trivial⟩

end rind.mcu
