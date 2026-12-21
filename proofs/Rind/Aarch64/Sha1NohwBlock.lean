module
public import Rind.Aarch64.Sha1NohwEarly
@[expose] public section

/-!
One block of the loop body for an arbitrary chaining value and input.
`tail_ok` covers rounds 78 and 79, the feed-forward and the stores: round 78
expands no further word, round 79 folds no future K or W into e, and the
chaining value is reloaded from the state pointer between them. `body_ok`
composes it with the first pair of words, rounds 0–13 and the ring rounds.
-/

namespace rind.aarch64.sha1Nohw
open ArmPilot VG rind.spec holSha1

theorem line_ldpW (s : Machine) (t t2 : R) (imm : BitVec 7) (ne : t ≠ t2) (fs : List Fields) :
    line (ldpW t t2 imm :: fs) s = line fs { put (put s t (Mem.read s.mem (wordAt s imm) 4)) t2
      (Mem.read s.mem (wordAt s imm + 4) 4) with
        trace := s.trace ++ [wordAt s imm, wordAt s imm + 4], pc := s.pc + 4 } :=
  line_cons (run_ldpW s t t2 imm ne) rfl rfl

theorem line_ldrW (s : Machine) (t : R) (fs : List Fields) :
    line (ldrW t :: fs) s = line fs { put s t (Mem.read s.mem (s.x 0 + 16) 4) with
      trace := s.trace ++ [s.x 0 + 16], pc := s.pc + 4 } := by
  have e := run_ldrW s t 4
  rw [show extend (4 : BitVec 12) 64 <<< 2 = 16 by decide] at e
  exact line_cons e rfl rfl

theorem line_stpW (s : Machine) (t t2 : R) (imm : BitVec 7) (fs : List Fields) :
    line (stpW t t2 imm :: fs) s = line fs { s with
      mem := Mem.write (Mem.write s.mem (wordAt s imm) 4 (w s t)) (wordAt s imm + 4) 4 (w s t2),
      trace := s.trace ++ [wordAt s imm, wordAt s imm + 4], pc := s.pc + 4 } :=
  line_cons (run_stpW s t t2 imm) rfl rfl

theorem line_strW (s : Machine) (t : R) (fs : List Fields) :
    line (strW t :: fs) s = line fs { s with
      mem := Mem.write s.mem (s.x 0 + 16) 4 (w s t), trace := s.trace ++ [s.x 0 + 16], pc := s.pc + 4 } := by
  have e := run_strW s t 4
  rw [show extend (4 : BitVec 12) 64 <<< 2 = 16 by decide] at e
  exact line_cons e rfl rfl

theorem wordAt0 (s : Machine) : wordAt s 0#7 = s.x 0 := by simp [wordAt, sign_extend]
theorem wordAt2 (s : Machine) : wordAt s 2#7 = s.x 0 + 8 := by
  simp only [wordAt, sign_extend]
  congr 1

/-- The five words of the chaining value at `q`. -/
def state (mem : Mem) (q : Addr) : List W := (elements q 4 5).map fun a => Mem.read mem a 4

/-- The five words `v` written at `q`, in the order of the final stores. -/
def store (mem : Mem) (q : Addr) (v : List W) : Mem :=
  Mem.write (Mem.write (Mem.write (Mem.write (Mem.write mem q 4 v[0]!) (q + 4) 4 v[1]!)
    (q + 8) 4 v[2]!) (q + 12) 4 v[3]!) (q + 16) 4 v[4]!

/-- The working variables x20–x24 hold `H`. -/
structure Holds (s : Machine) (H : List W) : Prop where
  a : w s 20 = H[0]!
  b : w s 21 = H[1]!
  c : w s 22 = H[2]!
  d : w s 23 = H[3]!
  e : w s 24 = H[4]!

theorem state_get (mem : Mem) (q : Addr) (j : Nat) (hj : j < 5) :
    (state mem q)[j]! = Mem.read mem (q + BitVec.ofNat 64 (4*j)) 4 := by
  simp [state, elements, hj]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem tail_ok {s : Machine} {m h : List W} (r : Ready s 78 m h) (hs : state s.mem (s.x 0) = h) :
    ∃ u, line tail s = some u ∧ Holds u (block m h) ∧ u.mem = store s.mem (s.x 0) (block m h) ∧
      (∀ n, n < 3 ∨ n = 18 ∨ n = 29 ∨ n = 30 → u.x n = s.x n) ∧
      u.sp = s.sp ∧ u.z = s.z ∧ u.vl = s.vl ∧ u.dit = s.dit ∧
      u.trace = s.trace ++ (elements (s.x 0) 4 5 ++ elements (s.x 0) 4 5) := by
  obtain ⟨work, ring, key⟩ := r
  have A : (s.x 22).setWidth 32 = (compressRounds m h 78)[0]! := work.a
  have B : (s.x 23).setWidth 32 = (compressRounds m h 78)[1]! := work.b
  have C : (s.x 24).setWidth 32 = (compressRounds m h 78)[2]! := work.c
  have D : (s.x 20).setWidth 32 = (compressRounds m h 78)[3]! := work.d
  have E : (s.x 21).setWidth 32 = (compressRounds m h 78)[4]! + k 78 + msgSchedule m 78 := work.e
  have W79 : (s.x 19).setWidth 32 = msgSchedule m 79 := ring 18 (by decide) (by decide)
  have K : (s.x 28).setWidth 32 = k 79 := key
  have H0 : Mem.read s.mem (s.x 0) 4 = h[0]! := by rw [← hs, state_get _ _ 0 (by omega)]; simp
  have H1 : Mem.read s.mem (s.x 0 + 4#64) 4 = h[1]! := by rw [← hs, state_get _ _ 1 (by omega)]
  have H2 : Mem.read s.mem (s.x 0 + 8#64) 4 = h[2]! := by rw [← hs, state_get _ _ 2 (by omega)]
  have H3 : Mem.read s.mem (s.x 0 + 12#64) 4 = h[3]! := by rw [← hs, state_get _ _ 3 (by omega)]
  have H4 : Mem.read s.mem (s.x 0 + 16#64) 4 = h[4]! := by rw [← hs, state_get _ _ 4 (by omega)]
  have blk : compressRounds m h 80 = workingStep (f 79) (k 79 + msgSchedule m 79)
      (workingStep (f 78) (k 78 + msgSchedule m 78) (compressRounds m h 78)) := rfl
  simp only [block, blk]
  generalize compressRounds m h 78 = R at A B C D E ⊢
  unfold tail
  simp (disch := decide) only [line_ldpW, line_xor, line_rot, line_add, line_ldrW, line_stpW, line_strW]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [w, setW, put, Machine.writeX, wordAt0, wordAt2, BitVec.add_assoc, A, B, C, D, E, W79, K,
    H0, H1, H2, H3, H4, workingStep, f, k, store]
  all_goals try ac_rfl
  · intro n hn
    have : n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 22 ∧ n ≠ 23 ∧ n ≠ 24 ∧
      n ≠ 25 ∧ n ≠ 27 := by omega
    simp only [this, ↓reduceIte]
  · simp [elements, List.range_succ]

theorem trace_block (p : Addr) :
    [p] ++ (List.range 7).map (fun i => offset p (2*i+2)) = elements p 8 8 := by
  simp [elements, offset, List.range_succ]

/-- One block from the loop head: the chaining value in x20–x24 and at x0
becomes `block` of the 16 words at x1, in both places. -/
theorem body_ok {s : Machine} {H : List W} (hold : Holds s H) (hs : state s.mem (s.x 0) = H) :
    ∃ u, line body s = some u ∧ Holds u (block (inputWords s.mem (s.x 1)) H) ∧
      u.mem = store s.mem (s.x 0) (block (inputWords s.mem (s.x 1)) H) ∧
      u.x 0 = s.x 0 ∧ u.x 1 = s.x 1 + 64 ∧ u.x 2 = s.x 2 - 1 ∧
      (∀ n, n = 18 ∨ n = 29 ∨ n = 30 → u.x n = s.x n) ∧
      u.sp = s.sp ∧ u.z = s.z ∧ u.vl = s.vl ∧ u.dit = s.dit ∧
      u.trace = s.trace ++ (elements (s.x 1) 8 8 ++ elements (s.x 0) 4 5 ++ elements (s.x 0) 4 5) := by
  obtain ⟨s1, l1, early, c1, keep1, m1, sp1, z1, vl1, dit1, t1⟩ :=
    head_ok (p := s.x 1) rfl hold.a hold.b hold.c hold.d hold.e
  rw [← m1] at early
  obtain ⟨s2, l2, e2, f2, t2⟩ := input_ok early 7 le_rfl
  obtain ⟨s3, l3, r3, f3, t3⟩ := start_ok e2
  obtain ⟨s4, l4, r4, f4, t4⟩ := middle_ok r3 64
  have f := f2.trans (f3.trans f4)
  have x0 : s4.x 0 = s.x 0 := f.state.trans (keep1 0 (by omega))
  have mem : s4.mem = s.mem := f.mem.trans m1
  obtain ⟨u, l5, hu, mu, xu, spu, zu, vlu, ditu, tu⟩ := tail_ok r4 (by rw [x0, mem, hs])
  simp only [m1, mem, x0] at hu mu
  refine ⟨u, join (join (join (join l1 l2) l3) l4) l5, hu, mu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [xu 0 (by omega), x0]
  · rw [xu 1 (by omega), f.data, early.data]
  · rw [xu 2 (by omega), f.count, c1]
  · intro n hn
    rw [xu n (by omega)]
    rcases hn with rfl | rfl | rfl
    · rw [f.platform, keep1 18 (by omega)]
    · rw [f.fp, keep1 29 (by omega)]
    · rw [f.lr, keep1 30 (by omega)]
  · rw [spu, f.sp, sp1]
  · rw [zu, f.z, z1]
  · rw [vlu, f.vl, vl1]
  · rw [ditu, f.dit, dit1]
  · rw [tu, t4, t3, t2, t1, x0, ← trace_block]
    simp only [List.append_assoc]

end rind.aarch64.sha1Nohw
