module
public import Rind.X86_64.AesNohwBlock
public import Rind.X86_64.Symmetric.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd
set_option linter.dupNamespace false

/-! # Bitslicing the SSE2 round keys

Each call starts from compact round keys. The inner loop replicates a
key into eight registers. Transposing them gives every block of the
batch the same key. The outer loop stops at the last active round.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.symmetric rind.x86_64.symmetric.low.x86_64.aes_nohw

private abbrev CompactKeys := Std.Array (Std.Array core.core_arch.x86.__m128i 1#usize) 15#usize

private theorem replicate_key (a : CompactKeys) (r : Usize) (hr : r.val < 15)
    (keys : Std.Array Batch 15#usize) :
    NohwKey.schedule_loop0_loop0 { start := 0#usize, «end» := word.BATCH_SIZE } a keys r ⦃ ks =>
      (∀ q < r.val, ks.val[q]! = keys.val[q]!) ∧
      ∀ i < 8, (ks.val[r.val]!).compact i = (a.val[r.val]!).val[0]! ⦄ := by
  unfold NohwKey.schedule_loop0_loop0
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧ (∀ q < r.val, x.2.val[q]! = keys.val[q]!) ∧
      ∀ i < x.1.start.val, (x.2.val[r.val]!).compact i = (a.val[r.val]!).val[0]!)
  · rintro ⟨it, st⟩ ⟨hs, he, hk, hb⟩
    simp only at hs he hk hb ⊢
    unfold NohwKey.schedule_loop0_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step as ⟨b, back, hbv, hback⟩
      step as ⟨a1, ha1⟩
      step with set_spec b a1 it.start (by omega) as ⟨b1, hb1⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · intro q hq
        rw [hback, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), ite_eq_right (by omega), hk q hq]
      · intro j hj
        rw [hback, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), ite_eq_left rfl, hb1 j (by omega)]
        split
        · rw [ha1, ← getElem!_pos]
        · rw [hbv, ← getElem!_pos, hb j (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact ⟨hk, fun j hj => hb j (by omega)⟩
  · simp [word.BATCH_SIZE]

private theorem schedule_loop_spec (a : CompactKeys) (n : Usize) (hn : n.val ≤ 15)
    (keys : Std.Array Batch 15#usize) :
    NohwKey.schedule_loop0 { start := 0#usize, «end» := n } a keys ⦃ ks =>
      ∀ q < n.val, ∀ i < 8, (ks.val[q]!).block i = (a.val[q]!).val[0]! ⦄ := by
  unfold NohwKey.schedule_loop0
  apply loop.spec_decr_nat (fun x => n.val - x.1.start.val)
    (fun x => x.1.start.val ≤ n.val ∧ x.1.end.val = n.val ∧
      ∀ q < x.1.start.val, ∀ i < 8, (x.2.val[q]!).block i = (a.val[q]!).val[0]!)
  · rintro ⟨it, st⟩ ⟨hs, he, hk⟩
    simp only at hs he hk ⊢
    unfold NohwKey.schedule_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with replicate_key a it.start (by omega) st as ⟨k1, hk1, hk1'⟩
      step as ⟨b, back, hbv, hback⟩
      step with transpose_spec b as ⟨b1, hb1⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro q hq i hi
      rw [hback, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
      split
      · subst q
        rw [hb1 i hi, hbv, ← getElem!_pos, hk1' i hi]
      · rw [hk1 q (by omega), hk q (by omega) i hi]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact fun q hq => hk q (by omega)
  · simp

/-- Every active round of every block holds the stored round key. -/
theorem schedule_spec (k : NohwKey) (hr : k.rounds.val ≤ 14) :
    k.schedule ⦃ s => s.rounds = k.rounds ∧
      ∀ q ≤ k.rounds.val, ∀ i < 8, (s.keys.val[q]!).block i = (k.rd_key.val[q]!).val[0]! ⦄ := by
  simp only [NohwKey.schedule, EMPTY, word.ZERO, word.splat, bind_ok]
  step as ⟨n, hn⟩
  step with schedule_loop_spec k.rd_key n (by omega) _ as ⟨ks, hks⟩
  exact fun q hq => hks q (by omega)

/-- The compact expansion stores the FIPS 197 round keys. -/
def KeyIs (alg : Algorithm) (kw : List (BitVec 32)) (k : NohwKey) : Prop :=
  k.rounds.val = nr alg ∧ ∀ q ≤ nr alg, (k.rd_key.val[q]!).val[0]! = roundKey alg kw q

/-- A batch is keyed independently of the position of its input block. -/
def ScheduleIs (alg : Algorithm) (kw : List (BitVec 32)) (s : Schedule) : Prop :=
  s.rounds.val = nr alg ∧ ∀ i < 8, (s.roundKeys i).take (nr alg + 1) = keyToRoundKeys alg kw

theorem KeyIs.schedule {alg : Algorithm} {kw : List (BitVec 32)} {k : NohwKey} (h : KeyIs alg kw k) :
    k.schedule ⦃ s => ScheduleIs alg kw s ⦄ := by
  obtain ⟨hn, hk⟩ := h
  have hr : nr alg ≤ 14 := by cases alg <;> decide
  apply WP.spec_mono (schedule_spec k (by omega))
  rintro s ⟨hs, hq⟩
  refine ⟨by rw [hs, hn], ?_⟩
  intro i hi
  rw [keyToRoundKeys_eq]
  apply eq_range_map _ _ (by simp [Schedule.roundKeys]; omega)
  intro q h
  have hl : q < (s.roundKeys i).length := by simp [Schedule.roundKeys]; omega
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_take, ← getElem!_pos, roundKeys_get _ _ _ (by omega),
    hq q (by omega) i hi, hk q (by omega)]

variable {alg : Algorithm} {kw : List (BitVec 32)} {s : Schedule} {k : NohwKey}

/-- Extra slots after the final round cannot change the forward cipher. -/
theorem ScheduleIs.cipher (h : ScheduleIs alg kw s) (x : Quad32) (i : Nat) (hi : i < 8) :
    evalCipher alg x (s.roundKeys i) = aesEncrypt alg kw x := by
  have hn : 1 ≤ nr alg ∧ nr alg ≤ 14 := by cases alg <;> decide
  have hl : (s.roundKeys i).length = 15 := by simp [Schedule.roundKeys]
  rw [aesEncrypt, ← h.2 i hi, evalCipher, evalCipher,
    evalRounds_foldl _ _ (by omega), evalRounds_foldl _ _ (by simp; omega)]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, Nat.lt_add_one,
    Nat.zero_lt_succ, ite_true]

/-- Encrypt one block under a key with the FIPS 197 expansion. -/
theorem KeyIs.encrypt (h : KeyIs alg kw k) (block : Std.Array U8 16#usize) :
    NohwKey.encrypt_block k block ⦃ r => r = storeBytes (aesEncrypt alg kw (loadBytes block.val)) ⦄ := by
  unfold NohwKey.encrypt_block
  apply WP.spec_bind h.schedule
  intro s hs
  apply WP.spec_mono (encrypt_block_spec s block alg hs.1)
  intro r hr
  rw [hr, hs.cipher _ 0 (by decide)]

/-- Decrypt one block under the same expansion, in reverse. -/
theorem KeyIs.decrypt (h : KeyIs alg kw k) (block : Std.Array U8 16#usize) :
    NohwKey.decrypt_block k block ⦃ r => r = storeBytes (aesDecrypt alg kw (loadBytes block.val)) ⦄ := by
  unfold NohwKey.decrypt_block
  apply WP.spec_bind h.schedule
  intro s hs
  apply WP.spec_mono (decrypt_block_spec s block alg hs.1)
  intro r hr
  rw [hr, hs.2 0 (by decide), aesDecrypt]

end rind.x86_64.low.x86_64.aes_nohw
