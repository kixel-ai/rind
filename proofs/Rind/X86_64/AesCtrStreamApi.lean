module
public import Rind.HypothesisWitness
public import Rind.X86_64.AesModesApi
public import Rind.X86_64.CipherConstants
public import Rind.StreamCursor
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# `cipher::AesCtrStream`, AES-CTR over a message in parts

`AesCtr::stream` starts a cursor and `AesCtrStream::apply_keystream` XORs the
next part of the message. `aes_ctr_stream` proves that any sequence of parts,
of any lengths, encrypts as SP 800-38A's CTR mode encrypts their
concatenation, which is what the one-shot `aes_ctr_apply_keystream_spec`
returns for it, and that a part past the last counter block is refused with
the cursor and the part unchanged. `aes_ctr_stream_apply_spec` proves one call,
over the bytes the cursor holds from its last block and the ones it computes.
-/

namespace rind.x86_64
open rind.x86_64.aes

/-- The buffered bytes XORed into a part. -/
theorem aes_xor_keystream_spec (ks : Nat → BitVec 8) (pos : Nat) (bytes block : Slice U8)
    (hlen : bytes.length ≤ block.length)
    (hks : ∀ i < bytes.length, (block.val[i]!).bv = ks (pos + i)) :
    mid.util.xor_keystream bytes block ⦃ r =>
      r.length = bytes.length ∧ bvs r.val = stream.xorFrom ks pos (bvs bytes.val) ⦄ :=
  stream.xor_loop_spec ks pos bytes block _ rfl (Slice.len_val _) hlen hks

/-- The block cipher under an AES-CTR key is FIPS 197's. -/
theorem aes_ctr_block_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesKey)
    (hk : AesIs alg key k) (block : Std.Array U8 16#usize) :
    low.x86_64.aes.AesKey.encrypt_block k block ⦃ r => bvs r.val = aesBlock alg key (bvs block.val) ⦄ := by
  -- COPY-BEGIN not-armv7
  rw [aes_encrypt alg key k hk, WP.spec_ok, store_bytes, aesBlock]
  -- COPY-END not-armv7
  -- armv7: exact mode_encrypt_block alg key k hk block

theorem ofBe_to_be_bytes128 (x : U128) : ofBe (bvs (core.num.U128.to_be_bytes x).val) = x.val := by
  rw [bvs_to_be_bytes128, ofBe_toBEBytes 128 _ (by norm_num)]
  rfl

/-- A cursor that has XORed `pos` bytes of the message whose first counter
block is `t0`: it counts from the first block it has not computed, holds the
last one's unused bytes, and is exhausted once the counter field has wrapped. -/
def AesCtrStreamIs {A KeyBytes : Type} {COUNTER_BITS : U8} (alg : Algorithm) (key : List (BitVec 8))
    (m : Nat) (t0 : List (BitVec 8)) (pos : Nat) (s : mid.aes.AesCtrStream A KeyBytes COUNTER_BITS) : Prop :=
  (∃ c, s.cipher = some c ∧ AesCtrIs alg key m c) ∧
  ofBe t0 % 2 ^ m + (pos + 15) / 16 ≤ 2 ^ m ∧
  s.offset.val + 16 * ((pos + 15) / 16) = pos + 16 ∧
  s.counter.val = (ofBe t0 + (pos + 15) / 16) % 2 ^ 128 ∧
  (s.exhausted = true ↔ ofBe t0 % 2 ^ m + (pos + 15) / 16 = 2 ^ m) ∧
  ∀ j < 16 - s.offset.val, (s.block.val[s.offset.val + j]!).bv = stream.aesStream alg key m t0 (pos + j)

/-- Starting a cursor: nothing is XORed and no block is buffered. -/
theorem aes_ctr_stream_new_spec {A KeyBytes : Type} {COUNTER_BITS : U8} (alg : Algorithm)
    (algorithm : cipher.Algorithm A KeyBytes) (key : List (BitVec 8)) (m : Nat)
    (c : mid.aes.AesCtr A KeyBytes COUNTER_BITS) (hc : AesCtrIs alg key m c) (nonce : mid.aes.CtrNonce) :
    mid.aes.AesCtr.stream algorithm c nonce ⦃ s => AesCtrStreamIs alg key m (bvs nonce.val) 0 s ⦄ := by
  unfold mid.aes.AesCtr.stream
  simp only [lift, bind_ok, WP.spec_ok]
  have h0 := Nat.mod_lt (ofBe (bvs nonce.val)) (Nat.two_pow_pos m)
  refine ⟨⟨c, rfl, hc⟩, by omega, by simp, ?_, by simp; omega, by simp⟩
  have := (core.num.U128.from_be_bytes nonce).hBounds
  rw [from_be_bytes128] at this ⊢
  simpa using (Nat.mod_eq_of_lt this).symm

/-- A cursor without a cipher, which only the drop wipe leaves, refuses every
part. -/
theorem aes_ctr_stream_wiped {A KeyBytes : Type} {COUNTER_BITS : U8}
    (algorithm : cipher.Algorithm A KeyBytes) (s : mid.aes.AesCtrStream A KeyBytes COUNTER_BITS)
    (hs : s.cipher = none) (inout : Slice U8) :
    mid.aes.AesCtrStream.apply_keystream algorithm s inout ⦃ r s' out =>
      r = .Err .WrongLength ∧ s' = s ∧ out = inout ⦄ := by
  unfold mid.aes.AesCtrStream.apply_keystream
  simp [hs]

/-- The next part of the message, if its counter blocks fit before the counter
field wraps: the part XORed with the key stream from where the last part ended,
whatever the cursor had buffered. Otherwise it is refused, and neither the
cursor nor the part changes. -/
theorem aes_ctr_stream_apply_spec (h : RunsAes) (alg : Algorithm) {A KeyBytes : Type}
    (algorithm : cipher.Algorithm A KeyBytes) (key : List (BitVec 8)) (m : Nat) {COUNTER_BITS : U8}
    (t0 : List (BitVec 8)) (ht0 : t0.length = 16) (pos : Nat)
    (s : mid.aes.AesCtrStream A KeyBytes COUNTER_BITS) (hs : AesCtrStreamIs alg key m t0 pos s)
    (inout : Slice U8) /- armv7: (hlen : inout.length < 2 ^ 32) -/ :
    mid.aes.AesCtrStream.apply_keystream algorithm s inout ⦃ r s' out =>
      if ofBe t0 % 2 ^ m + (pos + inout.length + 15) / 16 ≤ 2 ^ m then
        r = .Ok () ∧ AesCtrStreamIs alg key m t0 (pos + inout.length) s' ∧
          bvs out.val = stream.xorFrom (stream.aesStream alg key m t0) pos (bvs inout.val)
      else r = .Err .WrongLength ∧ s' = s ∧ out = inout ⦄ := by
  obtain ⟨⟨c, hcip, hc⟩, hroom, hoff, hctr, hex, hbuf⟩ := hs
  obtain ⟨hk, hmlo, hm, hbits⟩ := id hc
  obtain ⟨e, he⟩ := h.1
  have ht : ofBe t0 < 2 ^ 128 := by simpa [ht0] using ofBe_lt t0
  have hmdvd : 2 ^ m ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 hm
  have hm2 : 2 ^ m ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) hm
  have hbase : ofBe t0 % 2 ^ m + (2 ^ 128 - 2 ^ m) ≥ ofBe t0 := by
    have h1 := Nat.div_add_mod' (ofBe t0) (2 ^ m)
    obtain ⟨n, hn⟩ := hmdvd
    have h2 : ofBe t0 / 2 ^ m < n := Nat.div_lt_of_lt_mul (by rw [← hn]; exact ht)
    have h3 : (ofBe t0 / 2 ^ m + 1) * 2 ^ m ≤ n * 2 ^ m := Nat.mul_le_mul_right _ h2
    rw [Nat.mul_comm n, ← hn, Nat.add_mul] at h3
    omega
  have hinl : inout.val.length = inout.length := rfl
  have hmax := Slice.length_ineq inout
  have h64 := usize_lt_2_64
  generalize hq : (pos + 15) / 16 = q at hroom hoff hctr hex
  have ho16 : s.offset.val ≤ 16 := by omega
  have hsl : s.offset.val ≤ s.block.to_slice.length := by
    simpa [Slice.length, Std.Array.val_to_slice] using ho16
  unfold mid.aes.AesCtrStream.apply_keystream
  simp only [hcip]
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have hhead : (core.cmp.impls.OrdUsize.min inout.len i1).val = min inout.length (16 - s.offset.val) := by
    rw [core.cmp.impls.OrdUsize.min_val, Slice.len_val, hi1]
  generalize core.cmp.impls.OrdUsize.min inout.len i1 = head_len at hhead ⊢
  step as ⟨fresh, hfresh⟩
  rw [Slice.len_val] at hfresh
  apply WP.spec_bind (stream.div_ceil_spec fresh 16#usize (by decide))
  intro bs hbs
  have hblocks : (UScalar.cast .U128 bs : U128).val = (fresh.val + 15) / 16 := by
    rw [UScalar.cast_val_eq, hbs]
    have hb : bs.val ≤ Usize.max := by scalar_tac
    rw [hbs] at hb
    rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.U128_numBits_eq]; omega)]
    rfl
  generalize (UScalar.cast .U128 bs : U128) = blocks at hblocks ⊢
  apply WP.spec_bind (aes_ctr_mask_spec algorithm COUNTER_BITS (by omega))
  intro mask hmask
  rw [← hbits] at hmask
  have hand : (s.counter &&& mask).val = s.counter.val % 2 ^ m := by
    show (s.counter.bv &&& mask.bv).toNat = _
    rw [BitVec.toNat_and, show mask.bv.toNat = mask.val from rfl, hmask, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have hcm : s.counter.val % 2 ^ m = (ofBe t0 % 2 ^ m + q) % 2 ^ m := by
    rw [hctr, Nat.mod_mod_of_dvd _ hmdvd, Nat.mod_add_mod]
  step as ⟨remaining, hrem⟩
  rw [hand, hcm, hmask] at hrem
  -- The buffered bytes XORed into the part's head, whichever branch follows.
  have hxor : ∀ hd s1 : Slice U8, hd.length = head_len.val → s1.val = s.block.to_slice.val.drop s.offset.val →
      mid.util.xor_keystream hd s1 ⦃ r => r.length = hd.length ∧
        bvs r.val = stream.xorFrom (stream.aesStream alg key m t0) pos (bvs hd.val) ⦄ := by
    intro hd s1 hl h1
    have hbl : s.block.val.length = 16 := s.block.property
    rw [Std.Array.val_to_slice] at h1
    refine aes_xor_keystream_spec _ pos hd s1 (by simp only [Slice.length] at hl ⊢; rw [h1, List.length_drop]; omega)
      fun i hi => ?_
    rw [← hbuf i (by omega), h1]
    simp [getElem!_def]
  by_cases hf : fresh.val = 0
  · -- The buffered block covers the part.
    obtain rfl : fresh = 0#usize := UScalar.eq_of_val_eq hf
    have hfit : ofBe t0 % 2 ^ m + (pos + inout.length + 15) / 16 ≤ 2 ^ m := by
      have : (pos + inout.length + 15) / 16 = q := by omega
      omega
    simp only [hfit, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, he, bind_ok, low.ct.secret_slice,
      low.ct.public_slice]
    apply spec_bind3 (core.slice.Slice.split_at_mut.spec inout head_len (by omega))
    rintro hd rest back ⟨hdl, hrl, hdv, hrv, hback⟩
    dsimp only at hdl hrl hdv hrv
    step as ⟨s1, hs1⟩
    apply WP.spec_bind (hxor hd s1 hdl hs1)
    rintro hd1 ⟨hd1l, hd1v⟩
    step as ⟨o1, ho1⟩
    refine ⟨⟨⟨c, rfl, hc⟩, hfit, ?_, ?_, ?_, fun j hj => ?_⟩, ?_⟩
    · simp only; omega
    · rw [show (pos + inout.length + 15) / 16 = q by omega]; exact hctr
    · rw [show (pos + inout.length + 15) / 16 = q by omega]; exact hex
    · simp only at hj ⊢
      rw [ho1, Nat.add_assoc, hbuf _ (by omega)]
      congr 1; omega
    · rw [(hback hd1 rest (by rw [hd1l]; exact hdl) hrl).1, bvs, List.map_append, ← bvs, ← bvs, hd1v,
        show rest.val = [] from List.length_eq_zero_iff.1 (by simp only [Slice.length] at *; omega), hdv,
        List.take_of_length_le (by omega)]
      simp
  · -- The part needs new blocks, so the buffered ones finish.
    have hnz : (fresh != 0#usize) = true := by
      rw [bne_iff_ne]; rintro rfl; exact hf rfl
    have hhl : head_len.val = 16 - s.offset.val := by omega
    have hpos' : pos + inout.length = 16 * q + fresh.val := by omega
    have hq' : (pos + inout.length + 15) / 16 = q + blocks.val := by omega
    rw [hq']
    simp only [hnz, ↓reduceIte]
    by_cases hE : s.exhausted = true
    · have := hex.1 hE
      simp only [hE, ↓reduceIte, show ¬ ofBe t0 % 2 ^ m + (q + blocks.val) ≤ 2 ^ m by omega]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl⟩
    have hlt : ofBe t0 % 2 ^ m + q < 2 ^ m := by
      have := mt hex.2 hE; omega
    rw [Nat.mod_eq_of_lt hlt] at hrem
    simp only [hE, Bool.false_eq_true, ↓reduceIte]
    step as ⟨i5, hi5⟩
    by_cases hgt : i5 > remaining
    · have hgt' : remaining.val < i5.val := hgt
      simp only [hgt, ↓reduceIte, show ¬ ofBe t0 % 2 ^ m + (q + blocks.val) ≤ 2 ^ m by omega]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl⟩
    have hgt' : ¬ remaining.val < i5.val := hgt
    have hfit : ofBe t0 % 2 ^ m + (q + blocks.val) ≤ 2 ^ m := by omega
    have hc0 : s.counter.val = ofBe t0 + q := by rw [hctr, Nat.mod_eq_of_lt (by omega)]
    simp only [hgt, hfit, ↓reduceIte, he, bind_ok, low.ct.secret_slice, low.ct.public_slice]
    apply spec_bind3 (core.slice.Slice.split_at_mut.spec inout head_len (by omega))
    rintro hd rest back ⟨hdl, hrl, hdv, hrv, hback⟩
    dsimp only at hdl hrl hdv hrv
    step as ⟨s1, hs1⟩
    apply WP.spec_bind (hxor hd s1 hdl hs1)
    rintro hd1 ⟨hd1l, hd1v⟩
    step as ⟨o1, ho1⟩
    rw [ite_eq_right (by rintro rfl; exact hf rfl)]
    step as ⟨r16, hr16⟩
    step as ⟨wl, hwl⟩
    apply spec_bind3 (core.slice.Slice.split_at_mut.spec rest wl (by omega))
    rintro whole tail back1 ⟨hwhl, htl, hwhv, htv, hback1⟩
    dsimp only at hwhl htl hwhv htv
    step as ⟨b, hb⟩
    -- The tail starts a block, whose unused bytes stay buffered.
    apply WP.spec_bind (Pₘ := fun x : mid.aes.AesCtr A KeyBytes COUNTER_BITS × Usize × Std.Array U8 16#usize ×
        Slice U8 => x.1 = c ∧ x.2.1.val + 16 * blocks.val = fresh.val + 16 ∧ x.2.2.2.length = tail.length ∧
        bvs x.2.2.2.val =
          stream.xorFrom (stream.aesStream alg key m t0) (16 * q + wl.val) (bvs tail.val) ∧
        ∀ j < 16 - x.2.1.val, (x.2.2.1.val[x.2.1.val + j]!).bv =
          stream.aesStream alg key m t0 (pos + inout.length + j))
    · by_cases htz : tail.length = 0
      · have : b = true := by simp [hb, htz]
        simp only [this, ↓reduceIte]
        refine (WP.spec_ok _).2 ⟨rfl, by dsimp only; omega, rfl, ?_, fun j hj => ?_⟩
        · rw [List.length_eq_zero_iff.1 htz]; rfl
        · dsimp only at hj; omega
      · have : b = false := Bool.eq_false_iff.2 (by rw [ne_eq, hb]; exact htz)
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        step as ⟨last, hlast⟩
        apply WP.spec_bind (aes_ctr_block_spec alg key c.key hk _)
        intro blk hblk
        have hks : ∀ j < 16, (blk.val[j]!).bv = stream.aesStream alg key m t0 (16 * (q + i5.val) + j) := by
          intro j hj
          rw [stream.aesStream_block alg key m t0 _ j hj (by omega), show ofBe t0 + (q + i5.val) = last.val by omega]
          rw [show be128 last.val = bvs (core.num.U128.to_be_bytes last).val by
            rw [← ofBe_to_be_bytes128, be128_ofBe _ (by simp [bvs])], ← hblk]
          simp [bvs, show blk.val.length = 16 from blk.property, hj]
        apply WP.spec_bind (aes_xor_keystream_spec (stream.aesStream alg key m t0) (16 * q + wl.val) tail
          blk.to_slice (by simp [Slice.length] at *; omega) fun i hi => ?_)
        · rintro tail1 ⟨ht1l, ht1v⟩
          refine (WP.spec_ok _).2 ⟨rfl, ?_, ht1l, ht1v, fun j hj => ?_⟩
          · simp only [Slice.len_val]; omega
          · simp only [Slice.len_val] at hj ⊢
            rw [hks _ (by omega)]
            congr 1; omega
        · rw [Std.Array.val_to_slice, hks i (by omega)]
          congr 1; omega
    rintro ⟨c1, o2, blk, tail1⟩ ⟨hc1, ho2, ht1l, ht1v, hblk⟩
    dsimp only at hc1 ho2 ht1l ht1v hblk ⊢
    subst hc1
    step as ⟨b1, hb1⟩
    -- What the state and the buffer are, once the whole blocks are written.
    have hdone : ∀ w : Slice U8, w.length = whole.length →
        bvs w.val = stream.xorFrom (stream.aesStream alg key m t0) (16 * q) (bvs whole.val) →
        AesCtrStreamIs alg key m t0 (pos + inout.length) (⟨some c1, core.num.U128.wrapping_add s.counter blocks,
          o2, blk, decide (i5 = remaining)⟩ : mid.aes.AesCtrStream A KeyBytes COUNTER_BITS) ∧
        bvs (back (hd1, back1 (w, tail1))).val =
          stream.xorFrom (stream.aesStream alg key m t0) pos (bvs inout.val) := by
      intro w hw hwv
      refine ⟨⟨⟨c1, rfl, hc⟩, by rw [hq']; exact hfit, ?_, ?_, ?_, hblk⟩, ?_⟩
      · rw [hq']; dsimp only; omega
      · rw [hq', core.num.U128.wrapping_add_val_eq, hc0]
        simp only [UScalar.size, UScalarTy.numBits]
        rw [Nat.add_assoc]
      · rw [hq']
        simp only [decide_eq_true_eq, UScalar.eq_equiv]
        omega
      · obtain ⟨hv1, hl1⟩ := hback1 w tail1 (by omega) (by omega)
        rw [(hback hd1 _ (by omega) (by omega)).1, hv1]
        have hsplit : bvs inout.val = bvs hd.val ++ (bvs whole.val ++ bvs tail.val) := by
          simp only [bvs, ← List.map_append]
          rw [hwhv, htv, List.take_append_drop, hdv, hrv, List.take_append_drop]
        rw [hsplit, stream.xorFrom_append, stream.xorFrom_append]
        simp only [bvs, List.map_append, List.length_map] at hd1v hwv ht1v ⊢
        simp only [Slice.length] at hdl hwhl
        rw [hd1v, hwv, ht1v, hdl, hwhl, show pos + head_len.val = 16 * q by omega]
    by_cases hwz : whole.length = 0
    · have : b1 = true := by simp [hb1, hwz]
      simp only [this, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, hdone whole rfl (by rw [List.length_eq_zero_iff.1 hwz]; rfl)⟩
    · have : b1 = false := Bool.eq_false_iff.2 (by rw [ne_eq, hb1]; exact hwz)
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      have hbe : ofBe (bvs (core.num.U128.to_be_bytes s.counter).val) = ofBe t0 + q := by
        rw [ofBe_to_be_bytes128, hc0]
      have hmod : (ofBe t0 + q) % 2 ^ m = ofBe t0 % 2 ^ m + q := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
      apply WP.spec_bind (aes_ctr_apply_keystream_spec h alg algorithm key m c1 hc
        (core.num.U128.to_be_bytes s.counter) whole /- armv7: (by omega) -/)
      rintro ⟨r, w⟩ ⟨-, hw⟩
      rw [hbe, hmod] at hw
      obtain ⟨hr, hwv⟩ := hw (by omega)
      dsimp only at hr hwv
      rw [stream.aesCtr_resume alg key m t0 _ _ q hlt hbe] at hwv
      have hwl : w.length = whole.length := by
        have := congrArg List.length hwv
        simpa [stream.length_xorFrom, bvs, Slice.length] using this
      subst hr
      exact (WP.spec_ok _).2 ⟨rfl, hdone w hwl hwv⟩

/-! ## Any sequence of parts -/

/-- Applying `s` to each part in turn, after the parts `plain` became `ct`. A
part is refused, with the cursor and itself unchanged, exactly when the message
so far with it needs more counter blocks than the field's `m` bits have left
from `t0`. The accepted parts' output is SP 800-38A's CTR mode of their
concatenation, wherever the message was split. -/
def AesCtrStreams {A KeyBytes : Type} {COUNTER_BITS : U8} (algorithm : cipher.Algorithm A KeyBytes)
    (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 : List (BitVec 8))
    (s : mid.aes.AesCtrStream A KeyBytes COUNTER_BITS) (plain ct : List (BitVec 8)) : List (Slice U8) → Prop
  | [] => ct = aesCtr alg key m t0 plain
  | part :: rest => mid.aes.AesCtrStream.apply_keystream algorithm s part ⦃ r s' out =>
      if ofBe t0 % 2 ^ m + (plain.length + part.length + 15) / 16 > 2 ^ m then
        r = .Err .WrongLength ∧ s' = s ∧ out = part ∧ AesCtrStreams algorithm alg key m t0 s plain ct rest
      else r = .Ok () ∧ out.length = part.length ∧
        AesCtrStreams algorithm alg key m t0 s' (plain ++ bvs part.val) (ct ++ bvs out.val) rest ⦄

theorem aes_ctr_streams (h : RunsAes) (alg : Algorithm) {A KeyBytes : Type}
    (algorithm : cipher.Algorithm A KeyBytes) (key : List (BitVec 8)) (m : Nat) {COUNTER_BITS : U8}
    (t0 : List (BitVec 8)) (ht0 : t0.length = 16) (parts : List (Slice U8))
    /- armv7: (hlen : ∀ part ∈ parts, part.length < 2 ^ 32) -/
    (s : mid.aes.AesCtrStream A KeyBytes COUNTER_BITS) (plain : List (BitVec 8))
    (hs : AesCtrStreamIs alg key m t0 plain.length s) :
    AesCtrStreams algorithm alg key m t0 s plain (aesCtr alg key m t0 plain) parts := by
  induction parts generalizing s plain with
  | nil => rfl
  | cons part rest ih =>
    -- armv7: have hrest := fun p hp => hlen p (List.mem_cons_of_mem _ hp)
    refine WP.spec_mono (aes_ctr_stream_apply_spec h alg algorithm key m t0 ht0 plain.length s hs part
      /- armv7: (hlen part List.mem_cons_self) -/) ?_
    rintro ⟨r, s', out⟩ hr
    split_ifs at hr with hfit
    · obtain ⟨hok, hs', hout⟩ := hr
      simp only [WP.uncurry'_pair]
      rw [ite_eq_right (by omega)]
      have hl : (bvs part.val).length = part.length := List.length_map _
      refine ⟨hok, ?_, ?_⟩
      · have := congrArg List.length hout
        simpa [stream.length_xorFrom, bvs, Slice.length] using this
      · have happ : aesCtr alg key m t0 plain ++ bvs out.val = aesCtr alg key m t0 (plain ++ bvs part.val) := by
          rw [hout, stream.aesCtr_eq_xorFrom, stream.aesCtr_eq_xorFrom, stream.xorFrom_append, Nat.zero_add]
        rw [happ]
        exact ih /- armv7: hrest -/ s' _ (by rw [List.length_append, hl]; exact hs')
    · obtain ⟨herr, rfl, rfl⟩ := hr
      simp only [WP.uncurry'_pair]
      rw [ite_eq_left (by omega)]
      exact ⟨herr, by simp, by simp, ih /- armv7: hrest -/ _ _ hs⟩

/-- `AesCtr::stream` and any sequence of `apply_keystream` calls on its cursor:
the parts it accepts become SP 800-38A's CTR mode of their concatenation from
the nonce's counter block, the one-shot call's output for it, however the
message is split. A part whose blocks the counter field cannot cover is refused
with the cursor and the part unchanged, so the message can go on. -/
theorem aes_ctr_stream (h : RunsAes) (alg : Algorithm) {A KeyBytes : Type}
    (algorithm : cipher.Algorithm A KeyBytes) (key : List (BitVec 8)) (m : Nat) {COUNTER_BITS : U8}
    (c : mid.aes.AesCtr A KeyBytes COUNTER_BITS) (hc : AesCtrIs alg key m c) (nonce : mid.aes.CtrNonce)
    (parts : List (Slice U8)) /- armv7: (hlen : ∀ part ∈ parts, part.length < 2 ^ 32) -/ :
    mid.aes.AesCtr.stream algorithm c nonce ⦃ s =>
      AesCtrStreams algorithm alg key m (bvs nonce.val) s [] [] parts ⦄ :=
  WP.spec_mono (aes_ctr_stream_new_spec alg algorithm key m c hc nonce) fun s hs =>
    aes_ctr_streams h alg algorithm key m _ (by simp [bvs]) parts /- armv7: hlen -/ s [] hs

/-! Inputs that meet the cursor theorems' hypotheses, from those that meet the
one-shot call's. -/
namespace witness

theorem ctrStreamOf (w : hypotheses_of% aes_ctr_apply_keystream_spec) : hypotheses_of% aes_ctr_stream := by
  obtain ⟨h, alg, A, K, algorithm, key, m, bits, c, hc, iv, part, /- armv7: hlen, -/ -⟩ := w
  exact ⟨h, alg, A, K, algorithm, key, m, bits, c, hc, iv, [part], /- armv7: by simpa using hlen, -/ trivial⟩

theorem ctrStreamApplyOf (w : hypotheses_of% aes_ctr_apply_keystream_spec) :
    hypotheses_of% aes_ctr_stream_apply_spec := by
  obtain ⟨h, alg, A, K, algorithm, key, m, bits, c, hc, iv, part, /- armv7: hlen, -/ -⟩ := w
  obtain ⟨s, hs⟩ := WP.spec_exists (aes_ctr_stream_new_spec alg algorithm key m c hc iv)
  exact ⟨h, alg, A, K, algorithm, key, m, bits, _, by simp [bvs], 0, s, hs, part, /- armv7: hlen, -/ trivial⟩

theorem ctrStreamWiped : hypotheses_of% aes_ctr_stream_wiped :=
  ⟨(cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0), 32#u8, cipher.AES_128,
    ⟨none, 0#u128, 0#usize, Array.repeat 16#usize 0#u8, false⟩, rfl, (Array.repeat 1#usize 0#u8).to_slice, trivial⟩

end witness

end rind.x86_64
