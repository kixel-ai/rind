module
public import Rind.X86_64.RsaPss
public import Rind.X86_64.Rng
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-! # RSA padding for signing and encryption on x86_64

These proofs use the hash and random source interfaces independently of
the private exponentiation backend. -/

namespace rind.x86_64
open rind.x86_64.rsa

theorem get_mut_prefix_spec (s : Slice U8) (n : Usize) (hn : n.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨n⟩
      ⦃ r back => ∃ p, r = some p ∧ p.length = n.val ∧
        p.val = s.val.take n.val ∧
        ∀ p', p'.length = n.val → (back (some p')).val = s.val.setSlice! 0 p'.val ⦄ := by
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hn, ite_true, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [Slice.length, List.slice, Nat.min_eq_left hn]
  · simp [List.slice]
  · intro p' hp'
    simp [hp']

theorem get_mut_range_spec (s : Slice U8) (i j : Usize) (hij : i.val ≤ j.val) (hj : j.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨i, j⟩
      ⦃ r back => ∃ p, r = some p ∧ p.length = j.val - i.val ∧ p.val = s.val.slice i.val j.val ∧
        ∀ p', (back (some p')).val =
          if p'.length = j.val - i.val then s.val.setSlice! i.val p'.val else s.val ⦄ := by
  have hij' : i ≤ j := by scalar_tac
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut, hij', hj, and_self, ite_true, WP.spec_ok,
    WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, by rw [Slice.from_val], ?_⟩
  · simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by unfold Slice.length at hj; omega)
  · intro p'
    split <;> simp

theorem get_mut_byte_spec (s : Slice U8) (n : Usize) (hn : n.val < s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice U8) s n
      ⦃ r back => r = some s.val[n.val]! ∧ ∀ b, (back (some b)).val = s.val.set n.val b ⦄ := by
  have setSome (values : List U8) (i : Nat) (b : U8) : values.set_opt i (some b) = values.set i b := by
    induction values generalizing i with
    | nil => simp
    | cons _ _ ih =>
      cases i with
      | zero => simp
      | succ i => rw [List.set_opt_cons_nzero' _ _ _ _ (Nat.succ_pos _)]; simp [ih]
  unfold core.slice.Slice.get_mut
  simp [hn, WP.uncurry'_pair, setSome]

private theorem get_range_spec (s : Slice U8) (i j : Usize) (hij : i.val ≤ j.val) (hj : j.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨i, j⟩
      ⦃ r => ∃ p, r = some p ∧ p.length = j.val - i.val ∧ p.val = s.val.slice i.val j.val ⦄ := by
  have hij' : i ≤ j := by scalar_tac
  unfold core.slice.Slice.get
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get, hij', hj, and_self, ite_true, WP.spec_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by unfold Slice.length at hj; omega)
  · simp

/-! ## EMSA-PSS-ENCODE -/

theorem setSlice!_take_prefix {α : Type _} (r s : List α) (i : Nat) (hi : i ≤ r.length) :
    (r.setSlice! i s).take i = r.take i := by
  simp only [List.setSlice!]
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take, min_self]

/-- What `encode_pss_sig` writes after masking, from the encoded message's
parts: `maskedDB`, then `H`, then `0xbc`. -/
theorem pss_encoded (Z s8 h : List U8) (dbLen emLen : Nat) (m : U8) (hZ : Z.length = emLen)
    (hs8 : s8.length = dbLen) (hd : 1 ≤ dbLen) (hh : dbLen + h.length + 1 = emLen) :
    (((s8 ++ Z.drop dbLen).set 0 ((s8 ++ Z.drop dbLen)[0]! &&& m)).setSlice! dbLen h).set (emLen - 1) 188#u8 =
      s8.set 0 (s8[0]! &&& m) ++ h ++ [188#u8] := by
  have hhd : (s8 ++ Z.drop dbLen)[0]! = s8[0]! := by
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_append_left]
  rw [hhd, List.set_append_left _ _ (by omega)]
  have hl : (Z.drop dbLen).length = h.length + 1 := by simp; omega
  obtain ⟨Y, y, hY⟩ : ∃ Y y, Z.drop dbLen = Y ++ [y] := by
    refine ⟨(Z.drop dbLen).dropLast, (Z.drop dbLen).getLast (by intro h'; simp [h'] at hl), ?_⟩
    exact (List.dropLast_append_getLast _).symm
  have hYl : Y.length = h.length := by
    have := congrArg List.length hY; simp at this; omega
  rw [hY, ← List.append_assoc]
  have hsl : (s8.set 0 (s8[0]! &&& m)).length = dbLen := by simp [hs8]
  rw [show dbLen = (s8.set 0 (s8[0]! &&& m)).length from hsl.symm, setSlice!_append _ _ _ _ hYl.symm]
  have : emLen - 1 = (s8.set 0 (s8[0]! &&& m) ++ h).length := by simp only [List.length_append, hsl]; omega
  rw [this, List.set_append_right _ _ (le_refl _), Nat.sub_self]
  simp

section
variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B L max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

-- Neither the padding nor its separator overwrites any salt byte.
private theorem salt_range (out pad : List U8) (i j n : Nat) (hz : out = List.replicate out.length 0#u8)
    (hp : pad.length < i) (hj : j ≤ out.length) (hn : j - i = n) :
    ((out.setSlice! 0 pad).set pad.length 1#u8).slice i j = List.replicate n 0#u8 := by
  by_cases hij : i ≤ j
  · simp only [List.slice, List.drop_set, ite_eq_left hp, List.setSlice!, List.take_zero, List.nil_append,
      Nat.sub_zero, Nat.zero_add, Nat.min_eq_left (show pad.length ≤ out.length by omega), List.take_length]
    rw [List.drop_append, List.drop_eq_nil_of_le hp.le, List.nil_append, List.drop_drop,
      Nat.add_sub_of_le hp.le, hz, List.drop_replicate, List.take_replicate,
      Nat.min_eq_left (by omega), hn]
  · simp [List.slice, show j - i = 0 by omega, show n = 0 by omega]

set_option maxHeartbeats 2000000 in
/-- EMSA-PSS-ENCODE: `encode_pss_sig` refuses a salt too long for `out`, and
otherwise writes RFC 8017's encoding of `M` with the salt it reads back from
the buffer `rng` filled, or fails as the draw does. -/
theorem encode_pss_sig_spec (hs : HashSpec inst H B L max Abs CAbs) (hnew : inst.new ⦃ c => CAbs [] c ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) {T : Type} (rinst : mid.rng.RandomSource T) {n : Usize}
    (hd : DrawsAt rinst n (fun _ => True)) (rng : T)
    (out : Slice U8) (em_bits : Usize) (hem : out.length = (em_bits.val + 7) / 8) (hem1024 : out.length ≤ 1024)
    (hash : Slice U8) (M : List Byte) (hmh : bv hash.val = H M) (s_len : Usize) (hsl : s_len.val ≤ 65535)
    (hz : out.val = List.replicate ((em_bits.val + 7) / 8) 0#u8) (hn : s_len.val = n.val) :
    high.pkcs1.encode_pss_sig inst rinst out em_bits rng hash s_len ⦃ r =>
      match r.1 with
      | .Ok () => ∃ salt : List U8, salt.length = s_len.val ∧
          emsaPssEncode H L M (bv salt) em_bits.val = some (bv r.2.1.val)
      | .Err e => e = .RngFailed ∨ (out.length < L + s_len.val + 2 ∧ e = .KeyRejected .RsaModulus) ⦄ := by
  have hHL := hs.out.2.2.2.2
  have hmL : hash.length = L := by rw [← hHL M, ← hmh, bv_length]
  have hn : out.len.val = out.length := rfl
  have hhn : hash.len.val = L := hmL
  have hoL : out.length = out.val.length := rfl
  unfold high.pkcs1.encode_pss_sig
  simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, lift, bind_ok]
  have hcut := Usize.checked_sub_bv_spec out.len hash.len
  split
  · rename_i hnone
    rw [hnone] at hcut
    exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
  · rename_i non_hash_len hsome
    rw [hsome] at hcut
    obtain ⟨hHfit, hnH, _⟩ := hcut
    have hcut := Usize.checked_sub_bv_spec non_hash_len 1#usize
    split
    · rename_i hnone
      rw [hnone] at hcut
      exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
    · rename_i db_len hsome
      rw [hsome] at hcut
      obtain ⟨hDbfit, hdb, _⟩ := hcut
      have hcut := Usize.checked_sub_bv_spec db_len s_len
      split
      · rename_i hnone
        rw [hnone] at hcut
        exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
      · rename_i salt_start hsome
        rw [hsome] at hcut
        obtain ⟨hSaltfit, hss, _⟩ := hcut
        have hcut := Usize.checked_sub_bv_spec salt_start 1#usize
        split
        · rename_i hnone
          rw [hnone] at hcut
          exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
        · rename_i ps_len hsome
          rw [hsome] at hcut
          obtain ⟨hPsfit, hps, _⟩ := hcut
          have hge : L + s_len.val + 2 ≤ out.length := by scalar_tac
          have hpsv : ps_len.val = out.length - L - s_len.val - 2 := by scalar_tac
          have hssv : salt_start.val = out.length - L - 1 - s_len.val := by scalar_tac
          have hdbv : db_len.val = out.length - L - 1 := by scalar_tac
          step with get_mut_prefix_spec out ps_len (by omega) as ⟨psResult, back, ps, hpsResult, hpsl, _, hback⟩
          subst psResult
          step as ⟨ps0, hps0l, hps0v⟩
          have hps0L : ps0.length = ps_len.val := hps0l.trans hpsl
          have hpreL : (back (some ps0)).length = out.length := by
            show (back (some ps0)).val.length = out.val.length
            rw [hback ps0 hps0L, List.length_setSlice!]
          step with get_mut_byte_spec (back (some ps0)) ps_len (by omega) as ⟨sepResult, backSep, hsepResult, hbackSep⟩
          subst sepResult
          set Z0 := backSep (some 1#u8) with hZ0
          have hZ0l : Z0.length = out.length := by
            show Z0.val.length = out.val.length
            rw [hZ0, hbackSep, List.length_set]
            exact hpreL
          step with get_mut_range_spec Z0 salt_start db_len (by omega) (by omega) as
            ⟨saltResult, backSalt, salt, hsaltResult, _, hsaltVal, hbackSalt⟩
          subst saltResult
          have hsalt : salt = (Array.repeat n 0#u8).to_slice := by
            apply Slice.ext
            rw [hsaltVal, hbackSep, hback ps0 hps0L, Array.val_to_slice, Array.repeat_val]
            have hpad : ps0.val.length = ps_len.val := hps0L
            rw [← hpad]
            exact salt_range _ _ _ _ _ (by rw [hz, List.length_replicate]) (by omega) (by omega) (by omega)
          have hdraw := hd rng trivial
          rw [← hsalt] at hdraw
          step with hdraw as ⟨r, rng1, salt1, hr⟩
          clear hsaltVal hsalt hz hdraw
          rcases r with ⟨⟩ | e
          · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            set Z := backSalt (some salt1) with hZ
            have hZl : Z.length = out.length := by
              show Z.val.length = out.val.length
              rw [hZ, hbackSalt]
              split
              · rw [List.length_setSlice!]
                exact hZ0l
              · exact hZ0l
            step with get_range_spec Z salt_start db_len (by omega) (by omega) as
              ⟨drawnResult, drawn, hdrawnResult, hdrawnl, hdrawnv⟩
            subst drawnResult
            have hdrawnL : drawn.val.length = s_len.val := by show drawn.length = _; omega
            step with hnew as ⟨ctx, hctx⟩
            let zero8 := (Array.repeat 8#usize 0#u8).to_slice
            have hzv : zero8.val = List.replicate 8 0#u8 := by
              simp only [zero8, Std.Array.to_slice, Array.repeat_val]; rfl
            have hzl : zero8.length = 8 := by
              show zero8.val.length = 8
              rw [hzv, List.length_replicate]
            step with hs.update [] ctx zero8 hctx (by simp only [List.length_nil, hzl]; omega) /- armv7: (by omega) -/
              as ⟨ctx1, hctx1⟩
            step with hs.update zero8.val ctx1 hash hctx1 (by simp only [hzv, List.length_replicate]; omega) /- armv7: (by omega) -/
              as ⟨ctx2, hctx2⟩
            have hhL : hash.val.length = L := hmL
            step with hs.update (zero8.val ++ hash.val) ctx2 drawn hctx2
              (by simp only [List.length_append, hzv, List.length_replicate]; omega) /- armv7: (by omega) -/ as ⟨ctx3, hctx3⟩
            step with hs.finish (zero8.val ++ hash.val ++ drawn.val) ctx3 hctx3
              (by simp only [List.length_append, hzv, List.length_replicate]; omega) as ⟨d, hdl, hdv⟩
            step with digest_as_ref_spec d as ⟨sh, hshl, hshv⟩
            rw [hdl] at hshl
            have hhEq : sh.len = hash.len := by rw [UScalar.eq_equiv]; exact hshl.trans hhn.symm
            simp only [hhEq, massert, ite_true, bind_ok]
            step with get_mut_prefix_spec Z db_len (by omega) as ⟨dbResult, backDb, db, hdbResult, hdbL, hdbv', hbackDb⟩
            subst dbResult
            step with mgf1_xor_spec hs hnew hL sh (by omega) /- armv7: (by omega) -/ hash.len hhn db (by omega) as ⟨masked, hmaskedl, hmaskedv⟩
            have hmaskedL : masked.length = db_len.val := hmaskedl.trans hdbL
            set W := backDb (some masked) with hW
            have hWl : W.length = out.length := by
              show W.val.length = out.val.length
              rw [hW, hbackDb masked hmaskedL, List.length_setSlice!]
              exact hZl
            step as ⟨bits, hbits⟩ by scalar_tac
            step as ⟨excess, hexcess⟩
            step as ⟨mask, hmaskVal, _⟩
            step with get_mut_byte_spec W 0#usize (by scalar_tac) as ⟨topResult, backTop, htopResult, hbackTop⟩
            subst topResult
            dsimp only
            set V := backTop (some (W.val[0]! &&& mask)) with hV
            have hVl : V.length = out.length := by
              show V.val.length = out.val.length
              rw [hV, hbackTop, List.length_set]
              exact hWl
            have hcut := Usize.checked_sub_bv_spec out.len 1#usize
            split
            · rename_i hnone
              rw [hnone] at hcut
              scalar_tac
            · rename_i trailer hsome
              rw [hsome] at hcut
              obtain ⟨_, htrailer, _⟩ := hcut
              have htrailer' : trailer.val = out.length - 1 := by scalar_tac
              step with get_mut_range_spec V db_len trailer (by omega) (by omega) as
                ⟨hOutResult, backHash, hOut, hhOutResult, hhOutl, _, hbackHash⟩
              subst hOutResult
              have hcopyLen : hOut.length = sh.length := by omega
              step as ⟨copied, hcopied⟩
              have hshL : sh.val.length = L := hshl
              have hcopiedL : copied.length = trailer.val - db_len.val := by
                show copied.val.length = _
                rw [hcopied]
                omega
              set V' := backHash (some copied) with hV'
              have hV'v : V'.val = V.val.setSlice! db_len.val sh.val := by
                rw [hV', hbackHash, ite_eq_left hcopiedL, hcopied]
              have hV'l : V'.length = out.length := by
                show V'.val.length = out.val.length
                rw [hV'v, List.length_setSlice!]
                exact hVl
              step with get_mut_byte_spec V' trailer (by omega) as ⟨endResult, backEnd, hendResult, hbackEnd⟩
              subst endResult
              simp only [WP.spec_ok]
              refine ⟨drawn.val, hdrawnL, ?_⟩
              have hps0v' : ps0.val = List.replicate ps_len.val 0#u8 := by rw [hps0v, hpsl]
              have hpre : (back (some ps0)).val.take ps_len.val = List.replicate ps_len.val 0#u8 := by
                rw [hback ps0 hps0L]
                have hfit : 0 + ps0.val.length ≤ out.val.length := by
                  rw [hps0v', List.length_replicate, zero_add, ← hoL]
                  omega
                simpa only [hps0v', List.length_replicate, zero_add, List.take_zero, List.nil_append] using
                  take_setSlice! out.val ps0.val 0 hfit
              have hZ0pre : Z0.val.take salt_start.val = List.replicate ps_len.val 0#u8 ++ [1#u8] := by
                have hfit : ps_len.val < (back (some ps0)).val.length := by
                  change ps_len.val < (back (some ps0)).length
                  omega
                rw [hZ0, hbackSep, show salt_start.val = ps_len.val + 1 by omega, take_set_succ _ _ _ hfit, hpre]
              have hZpre : Z.val.take salt_start.val = List.replicate ps_len.val 0#u8 ++ [1#u8] := by
                have hfit : salt_start.val ≤ Z0.val.length := by
                  change salt_start.val ≤ Z0.length
                  omega
                rw [hZ, hbackSalt]
                split
                · rw [setSlice!_take_prefix _ _ _ hfit, hZ0pre]
                · exact hZ0pre
              have hDB : db.val = List.replicate ps_len.val 0#u8 ++ [1#u8] ++ drawn.val := by
                have htake : db.val = Z.val.take db_len.val := hdbv'
                have hslice : drawn.val = Z.val.slice salt_start.val db_len.val := hdrawnv
                rw [htake, take_eq_take_append_slice _ salt_start.val _ (by omega), hZpre, hslice]
              have hmaskedVLen : masked.val.length = db_len.val := hmaskedL
              have hWv : W.val = masked.val ++ Z.val.drop db_len.val := by
                have hfit : masked.val.length ≤ Z.val.length := by change masked.length ≤ Z.length; omega
                rw [hW, hbackDb masked hmaskedL, setSlice!_zero _ _ hfit, hmaskedVLen]
              have hfinal : (backEnd (some 188#u8)).val =
                  masked.val.set 0 (masked.val[0]! &&& mask) ++ sh.val ++ [188#u8] := by
                rw [hbackEnd, hV'v, hV, hbackTop, hWv, htrailer']
                exact pss_encoded Z.val masked.val sh.val db_len.val out.length mask hZl hmaskedL (by omega) (by omega)
              have hmask : mask.bv = BitVec.ofNat 8 (2 ^ (8 - (8 * out.length - em_bits.val)) - 1) := by
                apply BitVec.eq_of_toNat_eq
                rw [mask_toNat _ (by omega)]
                show mask.val = _
                rw [hmaskVal, hexcess, hbits, hn]
                rfl
              have hH' : bv sh.val = H (List.replicate 8 0x00 ++ H M ++ bv drawn.val) := by
                rw [hshv, hdv, ← hmh]
                have hz : (Array.repeat 8#usize 0#u8).to_slice.val = List.replicate 8 0#u8 := hzv
                simp [bv, hz]
              have hDBb : List.replicate (out.length - s_len.val - L - 2) (0x00 : Byte) ++ [0x01] ++ bv drawn.val =
                  bv db.val := by
                rw [hDB, show ps_len.val = out.length - s_len.val - L - 2 by omega]
                simp [bv, List.map_replicate]
              unfold emsaPssEncode
              have hsL : (bv drawn.val).length = s_len.val := by rw [bv_length, hdrawnL]
              dsimp only
              rw [hsL, ← hem, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
              congr 1
              rw [hfinal, ← hH', hDBb, show out.length - L - 1 = db.length by omega, ← hmaskedv, ← hmask,
                ← bv_set_head _ (by omega)]
              simp [bv]
          · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
            left
            exact hr e rfl

end

end rind.x86_64
