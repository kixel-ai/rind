module
public import Rind.Aarch64.Sha1NohwCode
@[expose] public section

/-!
Rounds 0–13 of one block. Each pair of rounds splits the reversed pair of
message words loaded before it, loads the next raw pair and reverses it
between the two rounds. Afterwards the sixteen slots hold the block's words.
-/

namespace rind.aarch64.sha1Nohw
open ArmPilot VG rind.spec holSha1

theorem slot_val (j : Nat) : (slot j).val = if j % 16 = 15 then 19 else 3 + j % 16 := rfl

/-- Slots avoid the arguments, x18, the working variables and the key. -/
theorem slot_ne (j r : Nat) (hr : r < 3 ∨ r = 18 ∨ 20 ≤ r) : (slot j).val ≠ r := by
  rw [slot_val]; split <;> omega

theorem slot_ne_slot {j j' : Nat} (h : j % 16 ≠ j' % 16) : (slot j).val ≠ (slot j').val := by
  rw [slot_val, slot_val]; split <;> split <;> omega

/-- Every slot is one of round t's logical schedule registers. -/
theorem alloc_slot (t j : Nat) : ∃ i : R, 3 ≤ i.val ∧ i.val ≤ 18 ∧ alloc t i = slot j := by
  refine ⟨⟨3 + (j % 16 + 30 - t % 16) % 16, by omega⟩, by simp, by simp; omega, ?_⟩
  have lo : ¬ (3 + (j % 16 + 30 - t % 16) % 16 < 3) := by omega
  have hi : 3 + (j % 16 + 30 - t % 16) % 16 < 19 := by omega
  simp only [alloc, lo, hi, ite_false, ite_true]
  apply Fin.ext
  rw [slot_val, slot_val]
  split_ifs <;> omega

theorem alloc18 (t : Nat) : alloc t 18 = slot (t+1) := by
  simp only [alloc, show ¬ (18 : R).val < 3 by decide, show (18 : R).val < 19 by decide, ite_false, ite_true]
  apply Fin.ext
  rw [slot_val, slot_val]
  split_ifs <;> simp_all <;> omega

theorem alloc_work (t : Nat) (i : R) (lo : 20 ≤ i.val) (hi : i.val ≤ 24) :
    20 ≤ (alloc t i).val ∧ (alloc t i).val ≤ 24 := by
  simp only [alloc, show ¬ i.val < 3 by omega, show ¬ i.val < 19 by omega, show i.val ≠ 19 by omega,
    show i.val < 25 by omega, ite_false, ite_true]
  omega

theorem Effect.slot {s u : Machine} {t : Nat} (e : Effect s u (alloc t) t) (ht : t < 14) (j : Nat) :
    u.x (slot j).val = s.x (slot j).val := by
  obtain ⟨i, lo, hi, eq⟩ := alloc_slot t j
  rw [← eq]
  by_cases h3 : i = 3
  · subst h3; exact e.input ht
  · apply e.keep <;> intro h <;> subst h <;> simp_all

/-- Working variables live in x20–x24 under every rotation. -/
theorem Working.congr {s u : Machine} {t : Nat} {m h : List W} (a : Working s t m h)
    (eq : ∀ i : R, 20 ≤ i.val → i.val ≤ 24 → u.x i.val = s.x i.val) : Working u t m h := by
  have r (i : R) (lo : 20 ≤ i.val) (hi : i.val ≤ 24) : w u (alloc t i) = w s (alloc t i) := by
    unfold w
    rw [eq _ (alloc_work t i lo hi).1 (alloc_work t i lo hi).2]
  exact ⟨(r 20 (by decide) (by decide)).trans a.a, (r 21 (by decide) (by decide)).trans a.b,
    (r 22 (by decide) (by decide)).trans a.c, (r 23 (by decide) (by decide)).trans a.d,
    (r 24 (by decide) (by decide)).trans a.e⟩

theorem low_append (a b : W) : (a ++ b).setWidth 32 = b := by bv_decide

theorem offset_succ (p : Addr) (j : Nat) (k : Nat) :
    offset p (j+1) + BitVec.ofNat 64 k = offset p j + BitVec.ofNat 64 (4 + k) := by
  unfold offset
  bv_omega

/-- The 64-bit pair at `offset p j`, reversed, is W[j+1] ++ W[j]. -/
theorem rev_words (mem : Mem) (p : Addr) (j : Nat) (hj : j + 1 < 16) :
    be32 (mem (offset p j + 4)) (mem (offset p j + 5)) (mem (offset p j + 6)) (mem (offset p j + 7)) ++
      be32 (mem (offset p j)) (mem (offset p j + 1)) (mem (offset p j + 2)) (mem (offset p j + 3)) =
    msgSchedule (inputWords mem p) (j+1) ++ msgSchedule (inputWords mem p) j := by
  rw [word_eq _ _ _ hj, word_eq _ _ _ (by omega)]
  have e (k : Nat) (hk : k < 4) : offset p (j+1) + BitVec.ofNat 64 k = offset p j + BitVec.ofNat 64 (4 + k) := by
    unfold offset; bv_omega
  have e0 := e 0 (by omega)
  simp only [BitVec.add_zero] at e0
  rw [show offset p (j+1) + 1 = offset p j + 5 from e 1 (by omega),
    show offset p (j+1) + 2 = offset p j + 6 from e 2 (by omega),
    show offset p (j+1) + 3 = offset p j + 7 from e 3 (by omega), e0]
  rfl

/-- Before rounds 2i and 2i+1: slot 2i holds W[2i+1] ++ W[2i] and the slots below it their words. -/
structure Early (s : Machine) (i : Nat) (p : Addr) (m h : List W) : Prop where
  work : Working s (2*i) m h
  key : w s 28 = k 0
  next : s.x (slot (2*i)).val = msgSchedule m (2*i+1) ++ msgSchedule m (2*i)
  loaded : ∀ j < 2*i, w s (slot j) = msgSchedule m j
  data : s.x 1 = p + 64

theorem rev_ok (s : Machine) (j : Nat) (q : Addr) (h : s.x (slot j).val = readLE s.mem q 8) :
    line [revPair j] s = some { s.writeX (slot j).val
      (be32 (s.mem (q + 4)) (s.mem (q + 5)) (s.mem (q + 6)) (s.mem (q + 7)) ++
       be32 (s.mem q) (s.mem (q + 1)) (s.mem (q + 2)) (s.mem (q + 3))) with pc := s.pc + 4 } := by
  have e := rev32_pair s (reg (slot j)) (by rw [regVal]; exact regOk _) q (by rw [regVal]; exact h)
  rw [regVal] at e
  exact one e rfl rfl

/-- A write to one slot keeps every register `Fixed` names. -/
theorem fixed_slot {s u : Machine} (j : Nat) (x : ∀ n, n ≠ (slot j).val → u.x n = s.x n)
    (mem : u.mem = s.mem) (sp : u.sp = s.sp) (z : u.z = s.z) (vl : u.vl = s.vl) (dit : u.dit = s.dit) :
    Fixed s u :=
  ⟨x 0 (slot_ne _ _ (by omega)).symm, x 1 (slot_ne _ _ (by omega)).symm, x 2 (slot_ne _ _ (by omega)).symm,
   x 18 (slot_ne _ _ (by omega)).symm, x 29 (slot_ne _ _ (by omega)).symm, x 30 (slot_ne _ _ (by omega)).symm,
   mem, sp, z, vl, dit⟩

theorem k_early {t : Nat} (ht : t < 20) : k t = k 0 := by
  simp [k, ht]

theorem low_wide (v : W) : (v.setWidth 64).setWidth 32 = v := by bv_decide

theorem pair_ok {s : Machine} {i : Nat} {p : Addr} {h : List W} (hi : i < 7)
    (e : Early s i p (inputWords s.mem p) h) :
    ∃ u, line (pairCode i) s = some u ∧ Early u (i+1) p (inputWords s.mem p) h ∧ Fixed s u ∧
      u.trace = s.trace ++ [offset p (2*i+2)] := by
  generalize hm : inputWords s.mem p = m at e
  -- Split the high word of the reversed pair.
  let s1 := setW s (slot (2*i+1)) (msgSchedule m (2*i+1))
  have l1 : line [splitPair (2*i)] s = some s1 := split_ok s (2*i) _ _ e.next
  have s1x (n : Nat) (hn : n ≠ (slot (2*i+1)).val) : s1.x n = s.x n := by rw [setX, ite_eq_right hn]
  -- Load the next raw pair.
  let s2 := fetched s1 p (2*i+2)
  have l2 : line [loadPair (2*i)] s1 = some s2 :=
    load_ok s1 p (2*i) (by omega) ((s1x 1 (slot_ne _ _ (by omega)).symm).trans e.data)
  have s2x (n : Nat) (hn : n ≠ (slot (2*i+2)).val) : s2.x n = s1.x n := by
    simp [s2, fetched, Machine.writeX, hn]
  have far (n : Nat) (hn : n < 3 ∨ n = 18 ∨ 20 ≤ n) : s2.x n = s.x n :=
    (s2x n (slot_ne _ _ hn).symm).trans (s1x n (slot_ne _ _ hn).symm)
  have work2 : Working s2 (2*i) m h := e.work.congr fun r lo _ => far r (by omega)
  have key2 : w s2 28 = k (2*i+1) := by
    rw [k_early (by omega)]; change (s2.x 28).setWidth 32 = _; rw [far 28 (by omega)]; exact e.key
  have word2 : w s2 (alloc (2*i) 18) = msgSchedule m (2*i+1) := by
    rw [alloc18]; unfold w
    rw [s2x _ (slot_ne_slot (by omega)), setX, ite_eq_left rfl, low_wide]
  -- Round 2i.
  obtain ⟨u1, l3, eff1⟩ := round_effect s2 (alloc (2*i)) (alloc_inj _) (2*i)
  have work3 := advance work2 eff1 key2 word2
  have mem1 : u1.mem = s.mem := eff1.mem
  have raw : u1.x (slot (2*i+2)).val = readLE u1.mem (offset p (2*i+2)) 8 := by
    rw [eff1.slot (by omega), mem1]
    simp [s2, fetched, Machine.writeX]
    rfl
  -- Reverse the loaded pair.
  let u2 := { u1.writeX (slot (2*i+2)).val (msgSchedule m (2*i+3) ++ msgSchedule m (2*i+2)) with
    pc := u1.pc + 4 }
  have l4 : line [revPair (2*i+2)] u1 = some u2 := by
    rw [rev_ok u1 (2*i+2) _ raw, mem1, rev_words s.mem p (2*i+2) (by omega), hm]
  have u2x (n : Nat) (hn : n ≠ (slot (2*i+2)).val) : u2.x n = u1.x n := by
    simp [u2, Machine.writeX, hn]
  have work4 : Working u2 (2*i+1) m h := work3.congr fun r lo _ => u2x r (slot_ne _ _ (by omega)).symm
  have key4 : w u2 28 = k (2*i+2) := by
    rw [k_early (by omega)]; change (u2.x 28).setWidth 32 = _; rw [u2x 28 (slot_ne _ _ (by omega)).symm]
    exact eff1.fixed.2.trans (key2.trans (k_early (by omega)))
  have word4 : w u2 (alloc (2*i+1) 18) = msgSchedule m (2*i+2) := by
    rw [alloc18]
    simp [u2, w, Machine.writeX, low_append]
  -- Round 2i+1.
  obtain ⟨u, l5, eff2⟩ := round_effect u2 (alloc (2*i+1)) (alloc_inj _) (2*i+1)
  refine ⟨u, join (join (join (join l1 l2) l3) l4) l5, ⟨advance work4 eff2 key4 word4, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · exact eff2.fixed.2.trans (key4.trans (k_early (by omega)))
  · rw [show 2*(i+1) = 2*i+2 by omega, show 2*i+2+1 = 2*i+3 by omega, eff2.slot (by omega)]
    simp [u2, Machine.writeX]
  · intro j hj
    unfold w
    rw [eff2.slot (by omega), u2x _ (slot_ne_slot (by omega)), eff1.slot (by omega),
      s2x _ (slot_ne_slot (by omega))]
    by_cases h1 : j = 2*i+1
    · subst h1; rw [setX, ite_eq_left rfl, low_wide]
    · rw [s1x _ (slot_ne_slot (by omega))]
      by_cases h0 : j = 2*i
      · subst h0; rw [e.next, low_append]
      · exact e.loaded j (by omega)
  · exact eff2.fixed.1.data.trans ((u2x 1 (slot_ne _ _ (by omega)).symm).trans
      (eff1.fixed.1.data.trans ((far 1 (by omega)).trans e.data)))
  · exact Fixed.trans ⟨far 0 (by omega), far 1 (by omega), far 2 (by omega), far 18 (by omega),
      far 29 (by omega), far 30 (by omega), rfl, rfl, rfl, rfl, rfl⟩
      (Fixed.trans eff1.fixed.1 (Fixed.trans (fixed_slot (2*i+2) u2x rfl rfl rfl rfl rfl) eff2.fixed.1))
  · rw [eff2.trace]
    change u1.trace = _
    rw [eff1.trace]
    rfl

theorem input_ok {s : Machine} {p : Addr} {h : List W} (e : Early s 0 p (inputWords s.mem p) h) (n : Nat)
    (hn : n ≤ 7) : ∃ u, line ((List.range n).flatMap pairCode) s = some u ∧
      Early u n p (inputWords s.mem p) h ∧ Fixed s u ∧
      u.trace = s.trace ++ (List.range n).map (fun i => offset p (2*i+2)) := by
  induction n with
  | zero => exact ⟨s, rfl, e, by constructor <;> rfl, by simp⟩
  | succ n ih =>
    obtain ⟨v, lv, ev, fv, tv⟩ := ih (by omega)
    rw [← fv.mem] at ev
    obtain ⟨u, lu, eu, fu, tu⟩ := pair_ok (by omega) ev
    rw [fv.mem] at eu
    refine ⟨u, ?_, eu, fv.trans fu, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact join lv lu
    · rw [tu, tv, List.range_succ, List.map_append, List.append_assoc]
      rfl

theorem slot_mod (j : Nat) : slot j = slot (j % 16) := by
  apply Fin.ext; rw [slot_val, slot_val, Nat.mod_mod]

/-- Splitting W[15] into x19 fills the ring for round 14. -/
theorem start_ok {s : Machine} {p : Addr} {m h : List W} (e : Early s 7 p m h) :
    ∃ u, line [splitPair 14] s = some u ∧ Ready u 14 m h ∧ Fixed s u ∧ u.trace = s.trace := by
  let u := setW s (slot 15) (msgSchedule m 15)
  have ux (n : Nat) (hn : n ≠ (slot 15).val) : u.x n = s.x n := by rw [setX, ite_eq_right hn]
  refine ⟨u, split_ok s 14 _ _ e.next, ⟨e.work.congr fun r lo _ => ux r (slot_ne _ _ (by omega)).symm,
    ?_, ?_⟩, fixed_slot 15 ux rfl rfl rfl rfl rfl, rfl⟩
  · intro i lo hi
    have a : alloc 14 i = slot (i.val - 3) := by
      simp only [alloc, show ¬ i.val < 3 by omega, show i.val < 19 by omega, ite_false, ite_true]
      rw [slot_mod, show (14 + i.val - 1) % 16 = i.val - 3 by omega]
    rw [a, show 14 + i.val - 17 = i.val - 3 by omega]
    by_cases h15 : i.val - 3 = 15
    · rw [h15, getW, ite_eq_left rfl]
    · unfold w
      rw [ux _ (slot_ne_slot (by omega))]
      by_cases h14 : i.val - 3 = 14
      · rw [h14, e.next, low_append]
      · exact e.loaded _ (by omega)
  · change (u.x 28).setWidth 32 = _
    rw [ux 28 (slot_ne _ _ (by omega)).symm, k_early (by omega)]
    exact e.key

theorem rev_cons (s : Machine) (j : Nat) (q : Addr) (fs : List Fields) (h : s.x (slot j).val = readLE s.mem q 8) :
    line (revPair j :: fs) s = line fs { s.writeX (slot j).val
      (be32 (s.mem (q + 4)) (s.mem (q + 5)) (s.mem (q + 6)) (s.mem (q + 7)) ++
       be32 (s.mem q) (s.mem (q + 1)) (s.mem (q + 2)) (s.mem (q + 3))) with pc := s.pc + 4 } := by
  have e := rev32_pair s (reg (slot j)) (by rw [regVal]; exact regOk _) q (by rw [regVal]; exact h)
  rw [regVal] at e
  exact line_cons e rfl rfl

/-- From the loop head: the first pair of words, the count and K[0] + W[0] in e. -/
theorem head_ok {s : Machine} {p : Addr} {H : List W} (hp : s.x 1 = p) (h0 : w s 20 = H[0]!)
    (h1 : w s 21 = H[1]!) (h2 : w s 22 = H[2]!) (h3 : w s 23 = H[3]!) (h4 : w s 24 = H[4]!) :
    ∃ u, line head s = some u ∧ Early u 0 p (inputWords s.mem p) H ∧ u.x 2 = s.x 2 - 1 ∧
      (∀ n, n = 0 ∨ n = 18 ∨ n = 29 ∨ n = 30 → u.x n = s.x n) ∧ u.mem = s.mem ∧ u.sp = s.sp ∧
      u.z = s.z ∧ u.vl = s.vl ∧ u.dit = s.dit ∧ u.trace = s.trace ++ [p] := by
  have e1 : execute (.ldrPost 3 1 64 1 3) s = some { (s.writeX 3 (Mem.read s.mem (s.x 1) 8)).writeX 1
      (s.x 1 + 64) with trace := s.trace ++ [s.x 1] } := by
    have e := run_ldrPostX s 3 1 64 (by decide)
    rw [show sign_extend (64 : BitVec 9) 64 = 64 by decide] at e
    exact e
  unfold head
  rw [line_cons e1 rfl rfl, line_cons (run_movz _ _) rfl rfl, line_cons (run_dec _) rfl rfl,
    line_cons (run_movk _ _) rfl rfl, rev_cons _ 0 p _ (by simp [put, Machine.writeX, hp, slot_val]; rfl),
    line_add, line_add]
  have o0 : offset p 0 = p := by simp [offset]
  have w0 := word_eq s.mem p 0 (by omega)
  have w1 := word_eq s.mem p 1 (by omega)
  rw [o0] at w0
  rw [show offset p 1 = p + 4 by unfold offset; bv_omega, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_assoc] at w1
  simp only [BitVec.reduceAdd] at w1
  have a0 : alloc 0 20 = 20 := by decide
  have a1 : alloc 0 21 = 21 := by decide
  have a2 : alloc 0 22 = 22 := by decide
  have a3 : alloc 0 23 = 23 := by decide
  have a4 : alloc 0 24 = 24 := by decide
  replace h0 : (s.x 20).setWidth 32 = H[0]! := h0
  replace h1 : (s.x 21).setWidth 32 = H[1]! := h1
  replace h2 : (s.x 22).setWidth 32 = H[2]! := h2
  replace h3 : (s.x 23).setWidth 32 = H[3]! := h3
  replace h4 : (s.x 24).setWidth 32 = H[4]! := h4
  refine ⟨_, rfl, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun j hj => absurd hj (by omega), ?_⟩, ?_, ?_, ?_⟩
  all_goals simp [setW, put, w, Machine.writeX, slot_val, a0, a1, a2, a3, a4, w0, w1, low_append,
    compressRounds, h0, h1, h2, h3, h4, k, hp]

end rind.aarch64.sha1Nohw
