module
public import Rind.HypothesisWitness
public import Rind.X86_64.ChaCha20Audit
public import Rind.StreamCursor
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.modes

/-!
# `cipher::ChaCha20Stream`, ChaCha20 over a message in parts

`ChaCha20::stream` starts a cursor and `ChaCha20Stream::apply_keystream` XORs
the next part of the message. `chacha20_stream` proves that any sequence of
parts, of any lengths, encrypts as RFC 8439 encrypts their concatenation, which
is what the one-shot `chacha20_apply_keystream` returns for it, and that a part
past the last block is refused with the cursor and the part unchanged.
`chacha20_stream_apply_spec` proves one call, over the bytes the cursor holds
from its last block and the ones it computes.
-/

namespace rind.x86_64
open rind.x86_64.chacha20

/-- The buffered bytes XORed into a part. -/
theorem chacha20_xor_keystream_spec (ks : Nat → BitVec 8) (pos : Nat) (bytes block : Slice U8)
    (hlen : bytes.length ≤ block.length)
    (hks : ∀ i < bytes.length, (block.val[i]!).bv = ks (pos + i)) :
    mid.util.xor_keystream bytes block ⦃ r =>
      r.length = bytes.length ∧ bvs r.val = stream.xorFrom ks pos (bvs bytes.val) ⦄ :=
  stream.xor_loop_spec ks pos bytes block _ rfl (Slice.len_val _) hlen hks

/-- A cursor that has XORed `pos` bytes of the message from block `ctr`: it
counts from the first block it has not computed, holds the last one's unused
bytes, and is exhausted once the block counter has wrapped. -/
def ChaCha20StreamIs (key nonce : List (BitVec 8)) (ctr : U32) (pos : Nat)
    (s : mid.chacha20.ChaCha20Stream) : Prop :=
  (∃ k, s.cipher = some k ∧ bvs k.key.val = key) ∧ bvs s.nonce.val = nonce ∧
  ctr.val + (pos + 63) / 64 ≤ 2 ^ 32 ∧
  s.offset.val + 64 * ((pos + 63) / 64) = pos + 64 ∧
  s.counter.val = (ctr.val + (pos + 63) / 64) % 2 ^ 32 ∧
  (s.exhausted = true ↔ ctr.val + (pos + 63) / 64 = 2 ^ 32) ∧
  ∀ j < 64 - s.offset.val, (s.block.val[s.offset.val + j]!).bv = stream.chachaStream key ctr.bv nonce (pos + j)

/-- Starting a cursor: nothing is XORed and no block is buffered. -/
theorem chacha20_stream_new_spec (k : mid.chacha20.ChaCha20) (nonce : mid.chacha20.ChaChaNonce) :
    mid.chacha20.ChaCha20.stream k nonce ⦃ s =>
      ChaCha20StreamIs (bvs k.key.val) (bvs nonce.nonce.val) nonce.counter 0 s ⦄ := by
  unfold mid.chacha20.ChaCha20.stream
  have h0 := nonce.counter.hBounds
  simp only [UScalarTy.U32_numBits_eq] at h0
  refine (WP.spec_ok _).2 ⟨⟨k, rfl, rfl⟩, rfl, by omega, by simp, ?_, by simp; omega, by simp⟩
  simp

/-- A cursor without a cipher, which only the drop wipe leaves, refuses every
part. -/
theorem chacha20_stream_wiped (s : mid.chacha20.ChaCha20Stream) (hs : s.cipher = none) (inout : Slice U8) :
    mid.chacha20.ChaCha20Stream.apply_keystream s inout ⦃ r s' out =>
      r = .Err .WrongLength ∧ s' = s ∧ out = inout ⦄ := by
  unfold mid.chacha20.ChaCha20Stream.apply_keystream
  simp [hs]

/-- The next part of the message, if its blocks fit before the block counter
wraps: the part XORed with the key stream from where the last part ended,
whatever the cursor had buffered. Otherwise it is refused, and neither the
cursor nor the part changes. -/
theorem chacha20_stream_apply_spec (h : RunsCipher) (key nonce : List (BitVec 8)) (ctr : U32) (pos : Nat)
    (s : mid.chacha20.ChaCha20Stream) (hs : ChaCha20StreamIs key nonce ctr pos s)
    (inout : Slice U8) /- armv7: (hlen : inout.length < 2 ^ 32) -/ :
    mid.chacha20.ChaCha20Stream.apply_keystream s inout ⦃ r s' out =>
      if ctr.val + (pos + inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧ ChaCha20StreamIs key nonce ctr (pos + inout.length) s' ∧
          bvs out.val = stream.xorFrom (stream.chachaStream key ctr.bv nonce) pos (bvs inout.val)
      else r = .Err .WrongLength ∧ s' = s ∧ out = inout ⦄ := by
  obtain ⟨⟨k, hcip, hk⟩, hn, hroom, hoff, hctr, hex, hbuf⟩ := hs
  obtain ⟨e, he⟩ : ∃ e, low.entry.Entry.new_secret = ok e := h.1
  have hk32 : key.length = 32 := by rw [← hk]; simp [bvs]
  have hn12 : nonce.length = 12 := by rw [← hn]; simp [bvs]
  have hinl : inout.val.length = inout.length := rfl
  generalize hq : (pos + 63) / 64 = q at hroom hoff hctr hex
  have ho64 : s.offset.val ≤ 64 := by omega
  have hsl : s.offset.val ≤ s.block.to_slice.length := by
    simpa [Slice.length, Std.Array.val_to_slice] using ho64
  unfold mid.chacha20.ChaCha20Stream.apply_keystream
  simp only [hcip]
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have hhead : (core.cmp.impls.OrdUsize.min inout.len i1).val = min inout.length (64 - s.offset.val) := by
    rw [core.cmp.impls.OrdUsize.min_val, Slice.len_val, hi1]
  generalize core.cmp.impls.OrdUsize.min inout.len i1 = head_len at hhead ⊢
  have hadd : s.offset.val + head_len.val ≤ Usize.max := by
    have : 64 ≤ Usize.max := by scalar_tac
    omega
  step as ⟨fresh, hfresh⟩
  rw [Slice.len_val] at hfresh
  have hcb := s.counter.hBounds
  simp only [UScalarTy.U32_numBits_eq] at hcb
  -- The buffered bytes XORed into the part's head, whichever branch follows.
  have hxor : ∀ hd s1 : Slice U8, hd.length = head_len.val → s1.val = s.block.to_slice.val.drop s.offset.val →
      mid.util.xor_keystream hd s1 ⦃ r => r.length = hd.length ∧
        bvs r.val = stream.xorFrom (stream.chachaStream key ctr.bv nonce) pos (bvs hd.val) ⦄ := by
    intro hd s1 hl h1
    have hbl : s.block.val.length = 64 := s.block.property
    rw [Std.Array.val_to_slice] at h1
    refine chacha20_xor_keystream_spec _ pos hd s1
      (by simp only [Slice.length] at hl ⊢; rw [h1, List.length_drop]; omega) fun i hi => ?_
    rw [← hbuf i (by omega), h1]
    simp [getElem!_def]
  by_cases hf : fresh.val = 0
  · -- The buffered block covers the part.
    obtain rfl : fresh = 0#usize := UScalar.eq_of_val_eq hf
    have hfit : ctr.val + (pos + inout.length + 63) / 64 ≤ 2 ^ 32 := by
      have : (pos + inout.length + 63) / 64 = q := by omega
      omega
    simp only [hfit, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, ite_self]
    apply WP.spec_bind (check_counter_spec s.counter 0#usize)
    intro r hr
    rw [ite_eq_left (by simp; omega)] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, he, bind_ok, low.ct.secret_slice, low.ct.public_slice]
    apply spec_bind3 (core.slice.Slice.split_at_mut.spec inout head_len (by omega))
    rintro hd rest back ⟨hdl, hrl, hdv, hrv, hback⟩
    dsimp only at hdl hrl hdv hrv
    step as ⟨s1, hs1⟩
    apply WP.spec_bind (hxor hd s1 hdl hs1)
    rintro hd1 ⟨hd1l, hd1v⟩
    step as ⟨o1, ho1⟩
    refine ⟨⟨⟨k, rfl, hk⟩, hn, hfit, ?_, ?_, ?_, fun j hj => ?_⟩, ?_⟩
    · simp only; omega
    · rw [show (pos + inout.length + 63) / 64 = q by omega]; exact hctr
    · rw [show (pos + inout.length + 63) / 64 = q by omega]; exact hex
    · simp only at hj ⊢
      rw [ho1, Nat.add_assoc, hbuf _ (by omega)]
      congr 1; omega
    · rw [(hback hd1 rest (by rw [hd1l]; exact hdl) hrl).1, bvs, List.map_append, ← bvs, ← bvs, hd1v,
        show rest.val = [] from List.length_eq_zero_iff.1 (by simp only [Slice.length] at *; omega), hdv,
        List.take_of_length_le (by omega)]
      simp [bvs]
  · -- The part needs new blocks, so the buffered ones finish.
    have hnz : (fresh != 0#usize) = true := by
      rw [bne_iff_ne]; rintro rfl; exact hf rfl
    have hhl : head_len.val = 64 - s.offset.val := by omega
    have hpos' : pos + inout.length = 64 * q + fresh.val := by omega
    generalize hblocks : (fresh.val + 63) / 64 = blocks
    have hq' : (pos + inout.length + 63) / 64 = q + blocks := by omega
    rw [hq']
    simp only [hnz, ↓reduceIte]
    by_cases hE : s.exhausted = true
    · have := hex.1 hE
      simp only [hE, ↓reduceIte, show ¬ ctr.val + (q + blocks) ≤ 2 ^ 32 by omega]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl⟩
    have hlt : ctr.val + q < 2 ^ 32 := by
      have := mt hex.2 hE; omega
    rw [Nat.mod_eq_of_lt hlt] at hctr
    simp only [hE, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (check_counter_spec s.counter fresh)
    intro r hr
    rw [hblocks, hctr] at hr
    by_cases hfit : ctr.val + (q + blocks) ≤ 2 ^ 32
    swap
    · rw [ite_eq_right (by omega)] at hr
      subst hr
      simp only [hfit, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl⟩
    rw [ite_eq_left (by omega)] at hr
    subst hr
    simp only [hfit, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, he, bind_ok, low.ct.secret_slice,
      low.ct.public_slice]
    apply spec_bind3 (core.slice.Slice.split_at_mut.spec inout head_len (by omega))
    rintro hd rest back ⟨hdl, hrl, hdv, hrv, hback⟩
    dsimp only at hdl hrl hdv hrv
    step as ⟨s1, hs1⟩
    apply WP.spec_bind (hxor hd s1 hdl hs1)
    rintro hd1 ⟨hd1l, hd1v⟩
    step as ⟨o1, ho1⟩
    rw [ite_eq_right (by rintro rfl; exact hf rfl)]
    step as ⟨r64, hr64⟩
    step as ⟨wl, hwl⟩
    apply spec_bind3 (core.slice.Slice.split_at_mut.spec rest wl (by omega))
    rintro whole tail back1 ⟨hwhl, htl, hwhv, htv, hback1⟩
    dsimp only at hwhl htl hwhv htv
    step as ⟨b, hb⟩
    -- The tail starts a block, whose unused bytes stay buffered.
    apply WP.spec_bind (Pₘ := fun x : mid.chacha20.ChaCha20 × Usize × Std.Array U8 64#usize × Slice U8 =>
        x.1 = k ∧ x.2.1.val + 64 * blocks = fresh.val + 64 ∧ x.2.2.2.length = tail.length ∧
        bvs x.2.2.2.val =
          stream.xorFrom (stream.chachaStream key ctr.bv nonce) (64 * q + wl.val) (bvs tail.val) ∧
        ∀ j < 64 - x.2.1.val, (x.2.2.1.val[x.2.1.val + j]!).bv =
          stream.chachaStream key ctr.bv nonce (pos + inout.length + j))
    · by_cases htz : tail.length = 0
      · have : b = true := by simp [hb, htz]
        simp only [this, ↓reduceIte]
        refine (WP.spec_ok _).2 ⟨rfl, by dsimp only; omega, rfl, ?_, fun j hj => ?_⟩
        · rw [List.length_eq_zero_iff.1 htz]; rfl
        · dsimp only at hj; omega
      · have : b = false := Bool.eq_false_iff.2 (by rw [ne_eq, hb]; exact htz)
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        step as ⟨n, hn64⟩
        have hnv : (UScalar.cast .U32 n : U32).val = fresh.val / 64 := by
          rw [UScalar.cast_val_eq, hn64, Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)]
        have hmaxu : U32.max = 2 ^ 32 - 1 := by simp [U32.max_eq]
        have hfits : s.counter.val + (UScalar.cast .U32 n : U32).val ≤ U32.max := by rw [hnv]; omega
        step as ⟨last, hlast⟩
        rw [hnv, hctr] at hlast
        step as ⟨a0, back2, ha0, ha0l, hback2⟩
        step as ⟨a1, ha1⟩
        · simp [Slice.length, ha0, Std.Array.val_to_slice]
        step as ⟨a4, back3, ha4, ha4l, hback3⟩
        have ha4n : a4.length = s.nonce.to_slice.length := by
          have hnl : s.nonce.val.length = 12 := s.nonce.property
          simp [ha4l, Slice.length, hnl]
        step as ⟨a6, ha6⟩
        have hcn : bvs (back3 a6).val = last.bv.toLEBytes ++ nonce := by
          have hT : last.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
          have hnl : s.nonce.val.length = 12 := s.nonce.property
          rw [hback3, ha6, hback2, ha1, ← hn]
          simp [List.setSlice!, core.num.U32.to_le_bytes, bvs, Function.comp_def, Array.repeat_val]
          rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp [hnl])]
        step with chacha20_block_spec as ⟨blk, hblk⟩
        have hlbv : last.bv = ctr.bv + BitVec.ofNat 32 (q + fresh.val / 64) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, UScalar.bv_toNat, UScalar.bv_toNat, hlast]
          omega
        have hks : ∀ j < 64, (blk.val[j]!).bv =
            stream.chachaStream key ctr.bv nonce (64 * (q + fresh.val / 64) + j) := by
          intro j hj
          change bvs blk.val = chacha20.block (bvs k.key.val) (chacha20.le32 (bvs (back3 a6).val)[0]!
            (bvs (back3 a6).val)[1]! (bvs (back3 a6).val)[2]! (bvs (back3 a6).val)[3]!)
            ((bvs (back3 a6).val).drop 4) at hblk
          rw [hcn, stream.le32_toLEBytes, List.drop_left' (by simp [BitVec.toLEBytes_length]), hk] at hblk
          rw [stream.chachaStream_block key nonce ctr.bv _ j hj, ← hlbv, ← hblk]
          simp [bvs, show blk.val.length = 64 from blk.property, hj]
        apply WP.spec_bind (chacha20_xor_keystream_spec (stream.chachaStream key ctr.bv nonce)
          (64 * q + wl.val) tail blk.to_slice (by simp [Slice.length] at *; omega) fun i hi => ?_)
        · rintro tail1 ⟨ht1l, ht1v⟩
          refine (WP.spec_ok _).2 ⟨rfl, ?_, ht1l, ht1v, fun j hj => ?_⟩
          · simp only [Slice.len_val]; omega
          · simp only [Slice.len_val] at hj ⊢
            rw [hks _ (by omega)]
            congr 1; omega
        · rw [Std.Array.val_to_slice, hks i (by omega)]
          congr 1; omega
    rintro ⟨k1, o2, blk, tail1⟩ ⟨hk1, ho2, ht1l, ht1v, hblk⟩
    dsimp only at hk1 ho2 ht1l ht1v hblk ⊢
    subst hk1
    apply WP.spec_bind (stream.div_ceil_spec fresh 64#usize (by decide))
    intro bs hbs
    have hbsv : bs.val = blocks := by rw [hbs, ← hblocks]; rfl
    step as ⟨b1, hb1⟩
    have hctr' : (core.num.U32.wrapping_add s.counter (UScalar.cast .U32 bs)).val =
        (ctr.val + (q + blocks)) % 2 ^ 32 := by
      rw [core.num.U32.wrapping_add_val_eq, UScalar.cast_val_eq, hbsv, hctr]
      simp only [UScalar.size, UScalarTy.numBits]
      rw [Nat.add_mod_mod, Nat.add_assoc]
    -- What the state and the buffer are, once the whole blocks are written.
    have hdone : ∀ w : Slice U8, w.length = whole.length →
        bvs w.val = stream.xorFrom (stream.chachaStream key ctr.bv nonce) (64 * q) (bvs whole.val) →
        ChaCha20StreamIs key nonce ctr (pos + inout.length) (⟨some k1, s.nonce,
          core.num.U32.wrapping_add s.counter (UScalar.cast .U32 bs), o2, blk,
          decide (core.num.U32.wrapping_add s.counter (UScalar.cast .U32 bs) = 0#u32)⟩ :
            mid.chacha20.ChaCha20Stream) ∧
        bvs (back (hd1, back1 (w, tail1))).val =
          stream.xorFrom (stream.chachaStream key ctr.bv nonce) pos (bvs inout.val) := by
      intro w hw hwv
      refine ⟨⟨⟨k1, rfl, hk⟩, hn, by rw [hq']; exact hfit, ?_, ?_, ?_, hblk⟩, ?_⟩
      · rw [hq']; dsimp only; omega
      · rw [hq']; exact hctr'
      · rw [hq']
        simp only [decide_eq_true_eq, UScalar.eq_equiv, hctr', UScalar.ofNatCore_val_eq]
        omega
      · obtain ⟨hv1, hl1⟩ := hback1 w tail1 (by omega) (by omega)
        rw [(hback hd1 _ (by omega) (by omega)).1, hv1]
        have hsplit : bvs inout.val = bvs hd.val ++ (bvs whole.val ++ bvs tail.val) := by
          simp only [bvs, ← List.map_append]
          rw [hwhv, htv, List.take_append_drop, hdv, hrv, List.take_append_drop]
        rw [hsplit, stream.xorFrom_append, stream.xorFrom_append]
        simp only [bvs, List.map_append, List.length_map] at hd1v hwv ht1v ⊢
        simp only [Slice.length] at hdl hwhl
        rw [hd1v, hwv, ht1v, hdl, hwhl, show pos + head_len.val = 64 * q by omega]
    by_cases hwz : whole.length = 0
    · have : b1 = true := by simp [hb1, hwz]
      simp only [this, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, hdone whole rfl (by rw [List.length_eq_zero_iff.1 hwz]; rfl)⟩
    · have : b1 = false := Bool.eq_false_iff.2 (by rw [ne_eq, hb1]; exact hwz)
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (chacha20_apply_keystream h k1 ⟨s.nonce, s.counter⟩ whole /- armv7: (by omega) -/)
      rintro ⟨r, w⟩ hw
      simp only [WP.uncurry'_pair] at hw
      rw [ite_eq_left (by omega)] at hw
      obtain ⟨hr, hwv⟩ := hw
      have hcbv : s.counter.bv = ctr.bv + BitVec.ofNat 32 q := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, UScalar.bv_toNat, UScalar.bv_toNat, hctr]
        omega
      rw [hk, hn, hcbv, stream.encrypt_resume key nonce _ _ q hk32 hn12] at hwv
      have hwl : w.length = whole.length := by
        have := congrArg List.length hwv
        simpa [stream.length_xorFrom, bvs, Slice.length] using this
      subst hr
      exact (WP.spec_ok _).2 ⟨rfl, hdone w hwl hwv⟩

/-! ## Any sequence of parts -/

/-- Applying `s` to each part in turn, after the parts `plain` became `ct`. A
part is refused, with the cursor and itself unchanged, exactly when the message
so far with it needs more blocks than the block counter has left from `ctr`.
The accepted parts' output is RFC 8439's encryption of their concatenation,
wherever the message was split. -/
def ChaCha20Streams (key nonce : List (BitVec 8)) (ctr : U32) (s : mid.chacha20.ChaCha20Stream)
    (plain ct : List (BitVec 8)) : List (Slice U8) → Prop
  | [] => ct = chacha20.encrypt key ctr.bv nonce plain
  | part :: rest => mid.chacha20.ChaCha20Stream.apply_keystream s part ⦃ r s' out =>
      if ctr.val + (plain.length + part.length + 63) / 64 > 2 ^ 32 then
        r = .Err .WrongLength ∧ s' = s ∧ out = part ∧ ChaCha20Streams key nonce ctr s plain ct rest
      else r = .Ok () ∧ out.length = part.length ∧
        ChaCha20Streams key nonce ctr s' (plain ++ bvs part.val) (ct ++ bvs out.val) rest ⦄

theorem chacha20_streams (h : RunsCipher) (key nonce : List (BitVec 8)) (hk : key.length = 32)
    (hn : nonce.length = 12) (ctr : U32) (parts : List (Slice U8))
    /- armv7: (hlen : ∀ part ∈ parts, part.length < 2 ^ 32) -/
    (s : mid.chacha20.ChaCha20Stream) (plain : List (BitVec 8))
    (hs : ChaCha20StreamIs key nonce ctr plain.length s) :
    ChaCha20Streams key nonce ctr s plain (chacha20.encrypt key ctr.bv nonce plain) parts := by
  induction parts generalizing s plain with
  | nil => rfl
  | cons part rest ih =>
    -- armv7: have hrest := fun p hp => hlen p (List.mem_cons_of_mem _ hp)
    refine WP.spec_mono (chacha20_stream_apply_spec h key nonce ctr plain.length s hs part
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
      · have happ : chacha20.encrypt key ctr.bv nonce plain ++ bvs out.val =
            chacha20.encrypt key ctr.bv nonce (plain ++ bvs part.val) := by
          rw [hout, stream.encrypt_eq_xorFrom key nonce _ _ hk hn, stream.encrypt_eq_xorFrom key nonce _ _ hk hn,
            stream.xorFrom_append, Nat.zero_add]
        rw [happ]
        exact ih /- armv7: hrest -/ s' _ (by rw [List.length_append, hl]; exact hs')
    · obtain ⟨herr, rfl, rfl⟩ := hr
      simp only [WP.uncurry'_pair]
      rw [ite_eq_left (by omega)]
      exact ⟨herr, by simp, by simp, ih /- armv7: hrest -/ _ _ hs⟩

/-- `ChaCha20::stream` and any sequence of `apply_keystream` calls on its
cursor: the parts it accepts become RFC 8439's encryption of their
concatenation from the nonce's block counter, the one-shot call's output for
it, however the message is split. A part whose blocks the counter cannot cover
is refused with the cursor and the part unchanged, so the message can go on. -/
theorem chacha20_stream (h : RunsCipher) (k : mid.chacha20.ChaCha20) (nonce : mid.chacha20.ChaChaNonce)
    (parts : List (Slice U8)) /- armv7: (hlen : ∀ part ∈ parts, part.length < 2 ^ 32) -/ :
    mid.chacha20.ChaCha20.stream k nonce ⦃ s =>
      ChaCha20Streams (bvs k.key.val) (bvs nonce.nonce.val) nonce.counter s [] [] parts ⦄ :=
  WP.spec_mono (chacha20_stream_new_spec k nonce) fun s hs =>
    chacha20_streams h _ _ (by simp [bvs]) (by simp [bvs]) nonce.counter parts /- armv7: hlen -/ s [] hs

/-! Inputs that meet the theorems' hypotheses. -/
namespace witness

private abbrev streamKey : mid.chacha20.ChaCha20 := ⟨Array.repeat 32#usize 0#u8⟩
private abbrev streamNonce : mid.chacha20.ChaChaNonce := ⟨Array.repeat 12#usize 0#u8, 0#u32⟩
private abbrev streamPart : Slice U8 := (Array.repeat 1#usize 0#u8).to_slice

theorem chachaStream (h : RunsCipher) : hypotheses_of% chacha20_stream :=
  ⟨h, streamKey, streamNonce, [streamPart], /- armv7: by simp [Slice.length], -/ trivial⟩

theorem chachaStreamApply (h : RunsCipher) : hypotheses_of% chacha20_stream_apply_spec := by
  obtain ⟨s, hs⟩ := WP.spec_exists (chacha20_stream_new_spec streamKey streamNonce)
  exact ⟨h, _, _, _, 0, s, hs, streamPart, /- armv7: by simp [Slice.length], -/ trivial⟩

theorem chachaStreamWiped : hypotheses_of% chacha20_stream_wiped :=
  ⟨⟨none, streamNonce.nonce, 0#u32, 0#usize, Array.repeat 64#usize 0#u8, false⟩, rfl, streamPart, trivial⟩

end witness

end rind.x86_64
