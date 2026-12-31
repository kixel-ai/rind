module
public import Rind.Aarch64.Sha1HwCode
public import Rind.Aarch64.Sha1NohwInput
@[expose] public section

/-!
One block of the crypto-extension loop for an arbitrary chaining value and
input. v0 holds a, b, c and d, and each group of four rounds reads `e` from
the low lane of the register the previous group's SHA1H wrote. The message
schedule cycles through v4–v7, four words at a time. `hash_ok` and `sched_ok`
relate a group's SHA1C, SHA1P or SHA1M and its SHA1SU0 and SHA1SU1 to
`HolSha1`'s steps and schedule; `Inv` is the register state at the start of
each group and `groups_ok` runs all nineteen after the prelude.
-/

namespace rind.aarch64.sha1Hw
open ArmPilot VG rind.spec holSha1
open rind.aarch64.sha1Nohw (line line_cons join inputWords word_eq)

/-- The working variables after rounds `0` to `4g - 1`. -/
def R4 (m H : List W) (g : Nat) : List W := compressRounds m H (4 * g)

/-- a, b, c and d at the start of group `g`, as v0 holds them. -/
def stateQ (m H : List W) (g : Nat) : BitVec 128 :=
  quad (R4 m H g)[0]! (R4 m H g)[1]! (R4 m H g)[2]! (R4 m H g)[3]!

/-- Message words `4j` to `4j+3`. -/
def chunk (m : List W) (j : Nat) : BitVec 128 :=
  quad (msgSchedule m (4*j)) (msgSchedule m (4*j+1)) (msgSchedule m (4*j+2)) (msgSchedule m (4*j+3))

/-- The constant of rounds `20i` to `20i+19` in every lane. -/
def kq (i : Nat) : BitVec 128 := quad (k (20*i)) (k (20*i)) (k (20*i)) (k (20*i))

/-- K plus the message words of group `g`. -/
def kwq (m : List W) (g : Nat) : BitVec 128 := add4 (kq (g / 5)) (chunk m g)

/-! ## Rounds -/

theorem round1_quad (G : W → W → W → W) (w y a b c d : W) :
    round1 G w (y, quad a b c d) = (d, quad (y + a.rotateLeft 5 + G b c d + w) a (b.rotateLeft 30) c) := by
  have e0 : (quad a b c d).extractLsb' 0 32 = a := by simp only [quad]; bv_decide
  have e1 : (quad a b c d).extractLsb' 32 32 = b := by simp only [quad]; bv_decide
  have e2 : (quad a b c d).extractLsb' 64 32 = c := by simp only [quad]; bv_decide
  have e3 : (quad a b c d).extractLsb' 96 32 = d := by simp only [quad]; bv_decide
  simp only [round1, e0, e1, e2, e3]
  generalize G b c d = t
  apply Prod.ext <;> simp only [replaceBits, quad] <;> bv_decide

theorem F_eq (g i : Nat) (hg : g < 20) (hi : i < 4) : F g = f (4*g + i) := by
  funext x y z
  unfold F f
  by_cases h0 : g / 5 = 0
  · simp only [h0, ite_true, show 4*g + i < 20 by omega]
    rfl
  · by_cases h2 : g / 5 = 2
    · simp only [h2, ite_false, ite_true, show ¬ 4*g + i < 20 by omega,
        show 40 ≤ 4*g + i ∧ 4*g + i < 60 by omega, and_self]
      rfl
    · simp only [h0, h2, ite_false, show ¬ 4*g + i < 20 by omega,
        show ¬ (40 ≤ 4*g + i ∧ 4*g + i < 60) by omega]
      exact BitVec.xor_assoc x y z

theorem k_eq (g i : Nat) (hg : g < 20) (hi : i < 4) : k (20 * (g / 5)) = k (4*g + i) := by
  unfold k
  have : g / 5 = 0 ∨ g / 5 = 1 ∨ g / 5 = 2 ∨ g / 5 = 3 := by omega
  rcases this with h | h | h | h <;> simp only [h] <;>
    simp only [show 20 * 0 = 0 by rfl, show 20 * 1 = 20 by rfl, show 20 * 2 = 40 by rfl, show 20 * 3 = 60 by rfl]
  · simp only [show 4*g + i < 20 by omega, ite_true]; rfl
  · simp only [show ¬ 4*g + i < 20 by omega, show 4*g + i < 40 by omega, ite_true, ite_false]; rfl
  · simp only [show ¬ 4*g + i < 20 by omega, show ¬ 4*g + i < 40 by omega, show 4*g + i < 60 by omega,
      ite_true, ite_false]; rfl
  · simp only [show ¬ 4*g + i < 20 by omega, show ¬ 4*g + i < 40 by omega, show ¬ 4*g + i < 60 by omega,
      ite_false]; rfl

theorem kwq_lanes (m : List W) (g : Nat) (hg : g < 20) :
    (kwq m g).extractLsb' 0 32 = k (4*g) + msgSchedule m (4*g) ∧
    (kwq m g).extractLsb' 32 32 = k (4*g+1) + msgSchedule m (4*g+1) ∧
    (kwq m g).extractLsb' 64 32 = k (4*g+2) + msgSchedule m (4*g+2) ∧
    (kwq m g).extractLsb' 96 32 = k (4*g+3) + msgSchedule m (4*g+3) := by
  have l := lane_quad
  simp only [lane] at l
  simp only [kwq, add4, kq, chunk, lane]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [l, Nat.reduceMul]
  · rw [k_eq g 0 hg (by omega), Nat.add_zero]
  · rw [k_eq g 1 hg (by omega)]
  · rw [k_eq g 2 hg (by omega)]
  · rw [k_eq g 3 hg (by omega)]

theorem length_R4 (m H : List W) (hH : H.length = 5) (g : Nat) : (R4 m H g).length = 5 :=
  length_compressRounds m H hH _

/-- A group's four ArmPilot rounds are FIPS 180-4's rounds `4g` to `4g+3`. -/
theorem hash_ok (m H : List W) (hH : H.length = 5) (g : Nat) (hg : g < 20) :
    hashQ (F g) (stateQ m H g) (R4 m H g)[4]! (kwq m g) = stateQ m H (g+1) := by
  obtain ⟨w0, w1, w2, w3⟩ := kwq_lanes m g hg
  have step (n : Nat) : compressRounds m H (n+1) = workingStep (f n) (k n + msgSchedule m n)
      (compressRounds m H n) := rfl
  have e : 4 * (g+1) = 4*g + 3 + 1 := by omega
  unfold stateQ R4
  rw [e, step, step (4*g+2), step (4*g+1), step (4*g)]
  have hl := length_compressRounds m H hH (4*g)
  generalize compressRounds m H (4*g) = S at *
  match S, hl with
  | [s0, s1, s2, s3, s4], _ =>
    have f0 : f (4*g) = F g := by rw [F_eq g 0 hg (by omega)]; rfl
    have f1 : f (4*g+1) = F g := by rw [F_eq g 1 hg (by omega)]
    have f2 : f (4*g+2) = F g := by rw [F_eq g 2 hg (by omega)]
    have f3 : f (4*g+3) = F g := by rw [F_eq g 3 hg (by omega)]
    simp only [hashQ, w0, w1, w2, w3, round1_quad, workingStep, f0, f1, f2, f3, List.getElem!_cons_zero,
      List.getElem!_cons_succ, BitVec.add_assoc]

/-- SHA1H of a at the start of group `g` is `e` four rounds later. -/
theorem e_next (m H : List W) (hH : H.length = 5) (g : Nat) :
    (R4 m H (g+1))[4]! = (lane (stateQ m H g) 0).rotateLeft 30 := by
  have step (n : Nat) : compressRounds m H (n+1) = workingStep (f n) (k n + msgSchedule m n)
      (compressRounds m H n) := rfl
  have e : 4 * (g+1) = 4*g + 3 + 1 := by omega
  unfold stateQ R4
  rw [e, step, step (4*g+2), step (4*g+1), step (4*g), (lane_quad _ _ _ _).1]
  have hl := length_compressRounds m H hH (4*g)
  generalize compressRounds m H (4*g) = S at *
  match S, hl with
  | [s0, s1, s2, s3, s4], _ => rfl

/-! ## Message schedule -/

/-- SHA1SU0 and SHA1SU1 extend the schedule by four words. -/
theorem sched_ok (m : List W) (j : Nat) :
    su1 (su0 (chunk m j) (chunk m (j+1)) (chunk m (j+2))) (chunk m (j+3)) = chunk m (j+4) := by
  have h0 := msgSchedule_add16 m (4*j)
  have h1 := msgSchedule_add16 m (4*j+1)
  have h2 := msgSchedule_add16 m (4*j+2)
  have h3 := msgSchedule_add16 m (4*j+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3
  simp only [chunk, Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd]
  rw [h3, h0, h1, h2]
  generalize msgSchedule m (4*j) = x0
  generalize msgSchedule m (4*j+1) = x1
  generalize msgSchedule m (4*j+2) = x2
  generalize msgSchedule m (4*j+3) = x3
  generalize msgSchedule m (4*j+4) = x4
  generalize msgSchedule m (4*j+5) = x5
  generalize msgSchedule m (4*j+6) = x6
  generalize msgSchedule m (4*j+7) = x7
  generalize msgSchedule m (4*j+8) = x8
  generalize msgSchedule m (4*j+9) = x9
  generalize msgSchedule m (4*j+10) = x10
  generalize msgSchedule m (4*j+11) = x11
  generalize msgSchedule m (4*j+12) = x12
  generalize msgSchedule m (4*j+13) = x13
  generalize msgSchedule m (4*j+14) = x14
  generalize msgSchedule m (4*j+15) = x15
  simp only [su1, su0, quad, lane]
  bv_decide

/-! ## Groups -/

theorem line_nil (s : Machine) : line [] s = some s := rfl

theorem lane_ext (y : W) : lane (y.setWidth 128) 0 = y := by
  simp only [lane, Nat.mul_zero]
  bv_decide

/-- Everything the body leaves alone but the PC: the scalar state and the
vector registers outside v0–v7 and v16–v22. -/
structure Rest (b s : Machine) : Prop where
  x : s.x = b.x
  sp : s.sp = b.sp
  dit : s.dit = b.dit
  vl : s.vl = b.vl
  mem : s.mem = b.mem
  trace : s.trace = b.trace
  z : ∀ i, (8 ≤ i ∧ i < 16) ∨ 23 ≤ i → s.z i = b.z i

theorem rest_setV {b s : Machine} {d : Nat} (hd : d < 8 ∨ (16 ≤ d ∧ d < 23)) (x : BitVec 128) :
    Rest b (setV s d x) ↔ Rest b s := by
  constructor
  · intro h
    refine ⟨h.x, h.sp, h.dit, h.vl, h.mem, h.trace, fun i hi => ?_⟩
    rw [← z_setV s d i x (by omega)]
    exact h.z i hi
  · intro h
    exact ⟨h.x, h.sp, h.dit, h.vl, h.mem, h.trace, fun i hi => by rw [z_setV s d i x (by omega)]; exact h.z i hi⟩

/-- The registers at the start of group `g` of message `m` from chaining value `H`.
Each schedule fact holds while a later group still reads it. -/
structure Inv (m H : List W) (b : Machine) (g : Nat) (s : Machine) : Prop where
  abcd : v s 0 = stateQ m H g
  e : lane (v s (2 + g % 2)) 0 = (R4 m H g)[4]!
  kw : g ≤ 19 → v s (20 + g % 2) = kwq m g
  cur : g ≤ 16 → v s (4 + g % 4) = chunk m g
  next : g ≤ 18 → v s (4 + (g+1) % 4) = chunk m (g+1)
  part : 2 ≤ g → g ≤ 17 → v s (4 + (g+2) % 4) = su0 (chunk m (g-2)) (chunk m (g-1)) (chunk m g)
  three : g = 1 → v s 7 = chunk m 3
  prev : g ≤ 16 → v s (4 + (g+3) % 4) = chunk m (g-1)
  k0 : v s 16 = kq 0
  k1 : v s 17 = kq 1
  k2 : v s 18 = kq 2
  k3 : v s 19 = kq 3
  e0 : lane (v s 1) 0 = H[4]!
  h22 : v s 22 = quad H[0]! H[1]! H[2]! H[3]!
  rest : Rest b s

/-- One group's straight-line code, for each of groups 1 to 19. -/
theorem seg_ok (m H : List W) (hH : H.length = 5) (b : Machine) (g : Nat) (lo : 1 ≤ g) (hi : g ≤ 19)
    (s : Machine) (hs : Inv m H b g s) : ∃ t, line (seg g) s = some t ∧ Inv m H b (g+1) t := by
  have hh := hash_ok m H hH g (by omega)
  have he := e_next m H hH g
  have hkw : add4 (kq ((g+1) / 5)) (chunk m (g+1)) = kwq m (g+1) := rfl
  have hsch : 2 ≤ g → su1 (su0 (chunk m (g-2)) (chunk m (g-1)) (chunk m g)) (chunk m (g+1)) =
      chunk m (g+2) := by
    intro h
    have := sched_ok m (g-2)
    rwa [show g-2+1 = g-1 by omega, show g-2+2 = g by omega, show g-2+3 = g+1 by omega,
      show g-2+4 = g+2 by omega] at this
  obtain ⟨abcd, e, kw, cur, next, part, three, prev, k0, k1, k2, k3, e0, h22, rest⟩ := hs
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨
      g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15 ∨ g = 16 ∨ g = 17 ∨ g = 18 ∨ g = 19 := by omega
  all_goals
    simp only [Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceLeDiff,
      Nat.reduceEqDiff, true_implies] at hh he hkw hsch abcd e kw cur next part three prev
    simp only [seg, slot, kwReg, eReg, kReg, Nat.reduceMod, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceLeDiff,
      Nat.reduceEqDiff, ↓reduceIte, and_self, and_true, and_false, List.cons_append, List.nil_append,
      List.append_nil, line_vadd, line_su0, line_su1, line_sha1h, line_hash, line_nil, BitVec.reduceToNat]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [v_setV, rest_setV, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, true_implies, false_implies, lane_ext, abcd, e, kw, cur,
      next, part, three, prev, k0, k1, k2, k3, e0, h22, rest, hh, he, hkw, hsch]

/-! ## One block -/

theorem groups_ok (m H : List W) (hH : H.length = 5) (b s : Machine) (hs : Inv m H b 1 s) :
    ∃ t, line groups s = some t ∧ Inv m H b 20 t := by
  suffices ∀ n ≤ 19, ∃ t, line ((List.range n).flatMap fun i => seg (i+1)) s = some t ∧ Inv m H b (n+1) t from
    this 19 le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨s, rfl, hs⟩
  | succ n ih =>
    obtain ⟨t, l, ht⟩ := ih (by omega)
    obtain ⟨u, l', hu⟩ := seg_ok m H hH b (n+1) (by omega) (by omega) t ht
    refine ⟨u, ?_, hu⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact join l l'

/-- Sixteen bytes in ascending address order, as four little-endian words. -/
theorem readLE_quad (mem : Mem) (q : Addr) :
    readLE mem q 16 = quad (readLE mem q 4) (readLE mem (q + 4) 4) (readLE mem (q + 8) 4) (readLE mem (q + 12) 4) := by
  simp only [readLE, BitVec.add_assoc, BitVec.reduceAdd, quad]
  generalize mem q = b0
  generalize mem (q + 1) = b1
  generalize mem (q + 2) = b2
  generalize mem (q + 3) = b3
  generalize mem (q + 4) = b4
  generalize mem (q + 5) = b5
  generalize mem (q + 6) = b6
  generalize mem (q + 7) = b7
  generalize mem (q + 8) = b8
  generalize mem (q + 9) = b9
  generalize mem (q + 10) = b10
  generalize mem (q + 11) = b11
  generalize mem (q + 12) = b12
  generalize mem (q + 13) = b13
  generalize mem (q + 14) = b14
  generalize mem (q + 15) = b15
  bv_decide

/-- REV32 of sixteen loaded bytes is four FIPS 180-4 big-endian words. -/
theorem rev32_read (mem : Mem) (q : Addr) :
    rev32q (readLE mem q 16) = quad (be32 (mem q) (mem (q + 1)) (mem (q + 2)) (mem (q + 3)))
      (be32 (mem (q + 4)) (mem (q + 5)) (mem (q + 6)) (mem (q + 7)))
      (be32 (mem (q + 8)) (mem (q + 9)) (mem (q + 10)) (mem (q + 11)))
      (be32 (mem (q + 12)) (mem (q + 13)) (mem (q + 14)) (mem (q + 15))) := by
  have word (x y z w : BitVec 8) : be32 x y z w = BitVec.fromLEBytes [w, z, y, x] := rfl
  simp [rev32q, lanes, readLE, BitVec.add_assoc, word, BitVec.fromLEBytes, quad]
  bv_decide

theorem rev32_chunk (mem : Mem) (p : Addr) (j : Nat) (hj : j < 4) :
    rev32q (readLE mem (p + BitVec.ofNat 64 (16 * j)) 16) = chunk (inputWords mem p) j := by
  rw [rev32_read]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals
    simp (disch := decide) only [chunk, word_eq, sha1Nohw.offset, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

theorem elements_add (p : Addr) (d n k : Nat) :
    elements p d (n + k) = elements p d n ++ elements (p + BitVec.ofNat 64 (d * n)) d k := by
  have succ (q : Addr) (j : Nat) : elements q d (j+1) = elements q d j ++ [q + BitVec.ofNat 64 (d*j)] := by
    simp [elements, List.range_succ]
  induction k with
  | zero => simp [elements]
  | succ k ih =>
    rw [← Nat.add_assoc, succ, ih, succ, List.append_assoc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

/-- LD1 of four 16-byte registers reports every byte of the block. -/
theorem load64 (p : Addr) :
    starts p 1 16 ++ starts (p + 16) 1 16 ++ starts (p + 16 + 16) 1 16 ++ starts (p + 16 + 16 + 16) 1 16 =
      elements p 1 64 := by
  have e : ∀ q d n, starts q d n = elements q d n := fun _ _ _ => rfl
  have split : elements p 1 64 = elements p 1 (16 + 16 + 16 + 16) := rfl
  rw [e, e, e, e, split, elements_add, elements_add, elements_add]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]

theorem v_writeX (s : Machine) (d : Nat) (x : Addr) (j : Nat) : v (s.writeX d x) j = v s j := rfl
theorem v_writeZ (s : Machine) (d : Nat) (x : BitVec 2048) (j : Nat) :
    v (s.writeZ d x) j = if j = d then x.setWidth 128 else v s j := by
  unfold v Machine.writeZ
  split <;> simp_all
theorem v_wide (x : BitVec 128) : (x.setWidth 2048).setWidth 128 = x := by
  rw [BitVec.setWidth_setWidth_of_le x (by decide : 128 ≤ 2048), BitVec.setWidth_eq]

/-- The state after LD1 of a block into v4–v7. -/
def loaded (s : Machine) : Machine :=
  { ({ ((((s.writeZ 4 ((readLE s.mem (s.x 1) 16).setWidth 2048)).writeZ 5
      ((readLE s.mem (s.x 1 + 16) 16).setWidth 2048)).writeZ 6
      ((readLE s.mem (s.x 1 + 16 + 16) 16).setWidth 2048)).writeZ 7
      ((readLE s.mem (s.x 1 + 16 + 16 + 16) 16).setWidth 2048)) with
      trace := s.trace ++ starts (s.x 1) 1 16 ++ starts (s.x 1 + 16) 1 16 ++ starts (s.x 1 + 16 + 16) 1 16 ++
        starts (s.x 1 + 16 + 16 + 16) 1 16 }.writeX 1 (s.x 1 + 64)) with pc := s.pc + 4 }

theorem v_loaded (s : Machine) (j : Nat) : v (loaded s) j =
    if j = 7 then readLE s.mem (s.x 1 + 16 + 16 + 16) 16 else if j = 6 then readLE s.mem (s.x 1 + 16 + 16) 16
    else if j = 5 then readLE s.mem (s.x 1 + 16) 16 else if j = 4 then readLE s.mem (s.x 1) 16 else v s j := by
  change (if j = 7 then _ else if j = 6 then _ else if j = 5 then _ else if j = 4 then _ else s.z j).setWidth 128 = _
  split <;> [rw [v_wide]; split <;> [rw [v_wide]; split <;> [rw [v_wide]; split <;> [rw [v_wide]; rfl]]]]

theorem line_ld1m (s : Machine) (fs : List Fields) :
    line (.ld1Post 4 1 0 2 31 1 1 :: fs) s = line fs (loaded s) :=
  line_cons (run_ld1m s) rfl rfl

/-- The state after SUB of the count. -/
def dec (s : Machine) : Machine := { s.writeX 2 (s.x 2 - 1) with pc := s.pc + 4 }

theorem v_dec (s : Machine) (j : Nat) : v (dec s) j = v s j := rfl

theorem line_dec (s : Machine) (fs : List Fields) : line (.subImm 2 2 1 0 0 1 1 :: fs) s = line fs (dec s) :=
  line_cons (sha1Nohw.run_dec s) rfl rfl

/-- The scalar state after the block's load and count. -/
def counted (s : Machine) : Machine :=
  { (s.writeX 1 (s.x 1 + 64)).writeX 2 (s.x 2 - 1) with trace := s.trace ++ elements (s.x 1) 1 64 }

/-- The registers the body reads at the loop head. -/
structure Head (H : List W) (s : Machine) : Prop where
  abcd : v s 0 = quad H[0]! H[1]! H[2]! H[3]!
  e : lane (v s 1) 0 = H[4]!
  k0 : v s 16 = kq 0
  k1 : v s 17 = kq 1
  k2 : v s 18 = kq 2
  k3 : v s 19 = kq 3

theorem prelude_ok (H : List W) (hH : H.length = 5) (s : Machine) (hd : Head H s) :
    ∃ t, line prelude s = some t ∧ Inv (inputWords s.mem (s.x 1)) H (counted s) 1 t := by
  have c0 : rev32q (readLE s.mem (s.x 1) 16) = chunk (inputWords s.mem (s.x 1)) 0 := by
    simpa using rev32_chunk s.mem (s.x 1) 0 (by decide)
  have c1 : rev32q (readLE s.mem (s.x 1 + 16) 16) = chunk (inputWords s.mem (s.x 1)) 1 :=
    rev32_chunk s.mem (s.x 1) 1 (by decide)
  have c2 : rev32q (readLE s.mem (s.x 1 + 16 + 16) 16) = chunk (inputWords s.mem (s.x 1)) 2 := by
    rw [BitVec.add_assoc]; exact rev32_chunk s.mem (s.x 1) 2 (by decide)
  have c3 : rev32q (readLE s.mem (s.x 1 + 16 + 16 + 16) 16) = chunk (inputWords s.mem (s.x 1)) 3 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; exact rev32_chunk s.mem (s.x 1) 3 (by decide)
  have hh := hash_ok (inputWords s.mem (s.x 1)) H hH 0 (by decide)
  have he := e_next (inputWords s.mem (s.x 1)) H hH 0
  have s0 : stateQ (inputWords s.mem (s.x 1)) H 0 = quad H[0]! H[1]! H[2]! H[3]! := rfl
  have r0 : (R4 (inputWords s.mem (s.x 1)) H 0)[4]! = H[4]! := rfl
  have kw0 : add4 (kq 0) (chunk (inputWords s.mem (s.x 1)) 0) = kwq (inputWords s.mem (s.x 1)) 0 := rfl
  have kw1 : add4 (kq 0) (chunk (inputWords s.mem (s.x 1)) 1) = kwq (inputWords s.mem (s.x 1)) 1 := rfl
  obtain ⟨a0, e0, k0, k1, k2, k3⟩ := hd
  simp only [Nat.reduceAdd] at hh he
  rw [s0, r0] at hh
  simp only [prelude, line_ld1m, line_dec, line_rev32, line_vadd, line_vmov, line_sha1h, line_hash, line_nil,
    BitVec.reduceToNat]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?rest⟩
  case rest =>
    simp (disch := decide) only [rest_setV]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun i hi => ?_⟩
    · simp only [dec, loaded, counted, ← load64, List.append_assoc]
      rfl
    · have : i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := by omega
      simp [dec, loaded, counted, Machine.writeX, Machine.writeZ, this]
  all_goals
    simp (disch := decide) only [v_setV, v_loaded, v_dec, Nat.reduceMod, Nat.reduceAdd,
      Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, true_implies, false_implies, lane_ext, c0, c1, c2, c3, hh,
      he, s0, kw0, kw1, a0, e0, k0, k1, k2, k3]

theorem add4_quad (a b c d a' b' c' d' : W) :
    add4 (quad a b c d) (quad a' b' c' d') = quad (a + a') (b + b') (c + c') (d + d') := by
  obtain ⟨l0, l1, l2, l3⟩ := lane_quad a b c d
  obtain ⟨m0, m1, m2, m3⟩ := lane_quad a' b' c' d'
  rw [add4, l0, l1, l2, l3, m0, m1, m2, m3]

/-- The feed-forward: v0 and the low lane of v1 hold `HolSha1.block`. -/
theorem tail_ok (m H : List W) (b t : Machine) (ht : Inv m H b 20 t) :
    ∃ u, line [vadd 1 1 2, vadd 0 0 22] t = some u ∧ Head (block m H) u ∧ Rest b u := by
  obtain ⟨abcd, e, -, -, -, -, -, -, k0, k1, k2, k3, e0, h22, rest⟩ := ht
  simp only [Nat.reduceMod, Nat.reduceAdd] at e
  have r : R4 m H 20 = compressRounds m H 80 := rfl
  simp only [line_vadd, line_nil, BitVec.reduceToNat]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp (disch := decide) only [v_setV, rest_setV, Nat.reduceEqDiff, ↓reduceIte, abcd, h22, k0, k1, k2, k3,
    rest, stateQ, add4_quad, block, r, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [add4, e0, e, r, BitVec.add_comm]
  exact (lane_quad _ _ _ _).1

/-- One block from the loop head, for an arbitrary chaining value: the body
leaves `HolSha1.block` of the 64 bytes at x1 in v0 and v1, advances x1, counts
x2 down and reports each input byte. -/
theorem body_ok (H : List W) (hH : H.length = 5) (s : Machine) (hd : Head H s) :
    ∃ u, line body s = some u ∧ Head (block (inputWords s.mem (s.x 1)) H) u ∧ Rest (counted s) u := by
  obtain ⟨t, lt, ht⟩ := prelude_ok H hH s hd
  obtain ⟨t', lt', ht'⟩ := groups_ok _ H hH _ t ht
  obtain ⟨u, lu, hu, ru⟩ := tail_ok _ H _ t' ht'
  exact ⟨u, join (join lt lt') lu, hu, ru⟩

end rind.aarch64.sha1Hw
