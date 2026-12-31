module
public import Rind.X86_64.RsaKey
public import Rind.Der.Encode
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa
open rind.der (derTlv derUInt derUInt_length derTlv_length beNat_cons_zero beMin beMin_length_le
  encRsaPub)

/-!
# The PKCS#1 public key cached by OAEP

`der::write_uint_pair`, which `Rind.Der.Encode` proves, writes the modulus and
the public exponent, whose encoding fits the buffer OAEP caches it in.
-/

namespace rind.x86_64
open rind.x86_64.rsa

namespace rsaDer

private theorem get_mut_prefix_spec (s : Slice U8) (n : Usize) (hn : n.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨n⟩
      ⦃ r back => ∃ p, r = some p ∧ p.length = n.val ∧
        p.val = s.val.take n.val ∧
        ∀ p', p'.length = n.val → (back (some p')).val = s.val.setSlice! 0 p'.val ⦄ := by
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hn, ite_true, WP.spec_ok,
    WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [Slice.length, List.slice, Nat.min_eq_left hn]
  · simp [List.slice]
  · intro p' hp'
    simp [hp']

/-- The indexed loop shared by `to_bytes` and `to_bytes_asn1` writes the low
`i` words at the back, preserving any prefix before the first word. -/
theorem to_bytes_asn1_loop_spec {N : Usize} (words : Std.Array U64 N) (req : Usize) (out0 : Slice U8)
    (iter : core.ops.range.Range Usize) (hreq : 8 * iter.end.val ≤ req.val) (hlen : out0.length = req.val)
    (hN : iter.end.val ≤ N.val) (hstart : iter.start.val ≤ iter.end.val) (out : Slice U8)
    (hinv : out.length = req.val ∧ ∃ L : List U8, L.length = 8 * iter.start.val ∧
      out.val = out0.val.take (req.val - 8 * iter.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take iter.start.val)) :
    low.posint.PosInt.to_bytes_asn1_loop iter words req out ⦃ o =>
      o.length = req.val ∧ ∃ L, o.val = out0.val.take (req.val - 8 * iter.end.val) ++ L ∧
        beNat L = wordsNat (words.val.take iter.end.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes_asn1_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × Slice U8 => x.1.end = iter.end ∧ x.1.start.val ≤ x.1.end.val ∧
      x.2.length = req.val ∧ ∃ L : List U8, L.length = 8 * x.1.start.val ∧
      x.2.val = out0.val.take (req.val - 8 * x.1.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take x.1.start.val))
  · rintro ⟨it, o⟩ ⟨he, hs, hol, L, hL, ho, hLv⟩
    simp only at he hs hol hL ho hLv
    have h2 : it.end.val = iter.end.val := by rw [he]
    unfold low.posint.PosInt.to_bytes_asn1_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = iter.end.val := by
        split at hop
        · simp at hop
        · omega
      rw [this] at hLv hL ho
      simp only [WP.spec_ok]
      exact ⟨hol, L, ho, hLv⟩
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have h3 : iter1.end.val = it.end.val := by rw [hend1]
      have hwl : words.val.length = N.val := by simp
      have hoL : o.length = o.val.length := rfl
      have h0L : out0.length = out0.val.length := rfl
      step as ⟨i1, hi1⟩
      step as ⟨e, he1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s, back, hs1, hs2, hback⟩
      step as ⟨w, hw⟩
      step as ⟨a1, ha1⟩
      step as ⟨s1, hs1v⟩
      step as ⟨s2, hs2v⟩
      have hbl : s1.val.length = 8 := by simp [hs1v, ha1]
      have hs1' : s1.val = w.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by simp [hs1v, ha1]
      refine ⟨by rw [hend1, he], by omega, by simp [hback, hs2v]; omega,
        ⟨s1.val ++ L, by simp [hbl, hL, hst]; ring, ?_, ?_⟩, by omega⟩
      · rw [hback, hs2v]
        rw [Slice.setSlice!_val]
        have hsplit := take_eq_take_append_slice out0.val i2.val e.val (by omega)
        have hA : (out0.val.take i2.val).length = i2.val := by simp; omega
        have hset := setSlice!_append (out0.val.take i2.val) (out0.val.slice i2.val e.val) L s1.val
          (by rw [hbl, length_slice _ _ _ (by omega)]; omega)
        rw [hA] at hset
        rw [ho, show req.val - 8 * it.start.val = e.val by omega, hsplit, hset, hst,
          show req.val - 8 * (it.start.val + 1) = i2.val by omega]
        simp
      · rw [beNat_append, hLv, hL, hst, List.take_add_one, wordsNat_append,
          List.getElem?_eq_getElem (by omega)]
        rw [hs1', beNat_toBEBytes, hw]
        simp [wordsNat, List.length_take, hwl, show min it.start.val N.val = it.start.val by omega]
        rw [show (256 : Nat) ^ (8 * it.start.val) = 2 ^ (64 * it.start.val) by
          rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]; ring_nf]
        ring
  · exact ⟨rfl, hstart, hinv⟩


private theorem to_bytes_asn1_spec {N : Usize} (p : low.posint.PosInt N) (out : Slice U8)
    (hN : p.used.val ≤ N.val) (hlen : 8 * p.used.val + 1 ≤ out.length) :
    low.posint.PosInt.to_bytes_asn1 p out ⦃ r _ => ∃ s, r = .Ok s ∧ s.length ≤ out.length ∧
      beNat s.val = wordsNat (p.words.val.take p.used.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes_asn1
  step as ⟨n, hn⟩
  step as ⟨req, hreq⟩
  step with get_mut_prefix_spec out req (by scalar_tac) as ⟨opt, back, buf, hopt, hbuf, _, _⟩
  simp only [hopt]
  step as ⟨s, hs⟩
  have hl : s.length = req.val := by simp [hs, hbuf]
  have hz : s.val.take 1 = [0#u8] := by
    have hne : buf.val ≠ [] := by
      intro he
      simp [Slice.length, he] at hbuf
      scalar_tac
    rw [hs, Slice.set_val_eq]
    cases hb : buf.val
    · contradiction
    · rfl
  step with to_bytes_asn1_loop_spec p.words req s { start := 0#usize, «end» := p.used } (by simp; scalar_tac)
    hl (by simpa using hN) (by simp) s ⟨hl, [], by simp, by simp; exact hl.le, by simp [beNat, leNat, wordsNat_nil]⟩
    as ⟨o, hol, L, ho, hov⟩
  refine ⟨o, rfl, ?_⟩
  refine ⟨by scalar_tac, ?_⟩
  rw [ho, show req.val - 8 * p.used.val = 1 by scalar_tac, hz]
  exact (beNat_cons_zero _).trans hov

/-- The modulus has room for one sign octet, and the exponent fits in 33 bits. -/
private theorem encRsaPub_length {N E : Nat} (h1 : (beMin N).length ≤ 1024) (hE : E < 2 ^ 33) :
    (encRsaPub N E).length ≤ 1088 := by
  have h2 : (beMin E).length ≤ 5 := (beMin_length_le _ _).mpr (by norm_num at hE ⊢; omega)
  have h3 := derUInt_length N
  have h4 := derUInt_length E
  have h5 := derTlv_length 2#u8 (derUInt N)
  have h6 := derTlv_length 2#u8 (derUInt E)
  rw [encRsaPub, derTlv_length, List.length_append]
  split_ifs at * <;> omega

theorem to_pkcs1_der_spec (h : Runs) (key : high.rsa.VerifyingKey) {N E : Nat}
    (hk : KeyLoaded key N E) (he : E < 2 ^ 33) (out : Slice U8) (hl : out.length = 1088) :
    high.rsa.VerifyingKey.to_pkcs1_der key out ⦃ r out' => ∃ s, r = .Ok s ∧ s.val = encRsaPub N E ∧
      out'.length = 1088 ∧ out'.val.take s.length = s.val ⦄ := by
  have hw : key.nInt.used.val ≤ 128 := hk.1.2.1
  have hN : (beMin N).length ≤ 1024 := by
    have hN := wordsNat_lt' (lowWords key.nInt key.nInt.used.val)
    rw [hk.2.1, lowWords_length _ (by exact hw)] at hN
    rw [beMin_length_le, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
    exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega))
  unfold high.rsa.VerifyingKey.to_pkcs1_der
  step with new_public_spec h
  step with key_modulus_spec key hw as ⟨m, hm⟩
  subst m
  step as ⟨buf, back, hbuf, _⟩
  have hb : buf.length = 1025 := by rw [Slice.length, hbuf]; exact Array.property _
  step with to_bytes_asn1_spec key.nInt buf hw (by omega) as ⟨r, _, bytes, hr, hs, hv⟩
  simp only [hr]
  step as ⟨exp, hexp⟩
  step as ⟨b, hb'⟩
  have hbv : beNat b.val = E := by
    rw [← hk.2.2.1, ← beNat_toBEBytes key.e]
    simp [hb', hexp]
  have hbl : b.length = 8 := by simp [Slice.length, hb', hexp]
  have hn : beNat bytes.val = N := hv.trans hk.2.1
  unfold high.asn1.der.write_uint_pair
  step with rind.der.write_uint_pair_spec out bytes b (by omega) (by omega) as ⟨x, hwr⟩
  obtain ⟨r, o⟩ := x
  dsimp only at hwr
  rw [hn, hbv] at hwr
  have hol := hwr.1
  have hw := hwr.zero
  rw [ite_eq_left (by rw [hl]; exact encRsaPub_length hN he)] at hw
  obtain ⟨used, rfl, hu, hfit, ho⟩ := hw
  simp only [asn1ResultOfDer, bind_ok]
  step as ⟨s, hsl, hsv⟩
  refine ⟨s, rfl, ?_, hol.trans hl, ?_⟩
  · simpa [hsl, List.slice] using ho
  · simp [hsl, List.slice]

/-- The encoding of a loaded key fits the public-key buffer. -/
theorem pkcs1_der_fits (h : Runs) {key : high.rsa.VerifyingKey} {N E : Nat}
    (hk : KeyLoaded key N E) (he : E < 2 ^ 33) :
    high.rsa.VerifyingKey.to_pkcs1_der key (Array.repeat 1088#usize 0#u8).to_slice ⦃ r _ =>
      ∃ s, r = .Ok s ∧ s.val = encRsaPub N E ∧ s.length ≤ 1088 ⦄ := by
  apply WP.spec_mono (to_pkcs1_der_spec h key hk he _ (by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 1088#usize 0#u8).property))
  rintro ⟨r, out⟩ ⟨s, rfl, hs, hl, ht⟩
  refine ⟨s, rfl, hs, ?_⟩
  have h := congrArg List.length ht
  rw [List.length_take] at h
  unfold Slice.length at *
  omega

end rsaDer
end rind.x86_64
