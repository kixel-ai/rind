module
public import Rind.Aarch64.VpaesKeyMemory
@[expose] public section

/-! The three key sizes share a loop shape: compute a group of keys,
test x0 before storing the group's final key, and use a different
transform for the last group. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def left (n j : Nat) := BitVec.ofNat 64 (n-j)
def moreKeys : Rind.AArch64.Cond := .vg (.nonzero .x .x0)

variable {s u : S} {i j n : Nat} {k : Setup}

theorem testKeys (h : s.vg.gpr .x0 = left n j) (hn : n < 2^64) :
    I.eval moreKeys s = some (decide (j < n)) := by
  change some (s.vg.read .x .x0 != 0) = _
  rw [read_x, h, left]
  by_cases a : j < n
  · have ne : BitVec.ofNat 64 (n-j) ≠ 0 := by bv_omega
    simp [a]; exact ne
  · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j), a]

theorem schedule_loop {init head tail : Prog I} (before after : Nat → S → Prop)
    (hn : 1 < n) (hb : n < 2^64)
    (first : ∃ t u, Exec I init s t u ∧ before 0 u)
    (step : ∀ j < n, ∀ a, before j a → ∃ t b, Exec I head a t b ∧ after (j+1) b)
    (next : ∀ j, 0 < j → j < n → ∀ a, after j a → ∃ t b, Exec I tail a t b ∧ before j b)
    (count : ∀ j a, after j a → a.vg.gpr .x0 = left n j) :
    ∃ t u, Exec I (scheduleLoop init head tail) s t u ∧ after n u := by
  have loop (m j : Nat) (hj : 0 < j) (hm : j+m+1 = n) (a : S) (ha : after j a) :
      ∃ t v, Exec I (.loop (.seq tail head) moreKeys) a t v ∧ after n v := by
    induction m generalizing j a with
    | zero =>
      obtain ⟨_, _, e, h⟩ := next j hj (by omega) _ ha
      obtain ⟨_, v, f, p⟩ := step j (by omega) _ h
      rw [show j+1 = n by omega] at p
      exact ⟨_, v, .loopExit (.seq e f) (by rw [testKeys (count n _ p) hb]; simp), p⟩
    | succ m ih =>
      obtain ⟨_, _, e, h⟩ := next j hj (by omega) _ ha
      obtain ⟨_, _, f, p⟩ := step j (by omega) _ h
      obtain ⟨_, v, g, q⟩ := ih (j+1) (by omega) (by omega) _ p
      have test := testKeys (count _ _ p) hb
      rw [decide_eq_true (show j+1 < n by omega)] at test
      exact ⟨_, v, .loopNext (.seq e f) test g, q⟩
  obtain ⟨_, a, e, h⟩ := first
  obtain ⟨_, b, f, p⟩ := step 0 (by omega) a h
  obtain ⟨_, v, g, q⟩ := loop (n-2) 1 (by decide) (by omega) b p
  have test := testKeys (count _ _ p) hb
  rw [decide_eq_true hn] at test
  exact ⟨_, v, .seq e (.seq f (.iteT test g)), q⟩

def decX0 (s : S) : S := {s with vg := s.vg.write .x .x0 (s.vg.gpr .x0 - 1)}

theorem Written.dec (h : Written k i s) (hc : s.vg.gpr .x0 = left n j) (hj : j < n) (hn : n < 2^64) :
    Exec I decrement s [] (decX0 s) ∧ Written k i (decX0 s) ∧ (decX0 s).vg.gpr .x0 = left n (j+1) := by
  have f : Frame s (decX0 s) [] [.x0] := by unfold decX0; a64_out
  refine ⟨.block (by rw [execBlock_acc]; a64_run [decrement, decX0]; rfl),
    h.step rfl f (by decide) (by decide), ?_⟩
  change s.vg.gpr .x0 - 1 = _
  rw [hc, left, left, show n - (j+1) = n-j-1 by omega]
  exact ofNat_sub (n-j) 1 (by omega) (by omega)

def full (i : Nat) (x y : Quad32) :=
  nextKey y (subWord (rotWord (vword x 3)) ^^^ aesRcon i)

/-- BL to the schedule round changes v0, v7 and the round constant.
In particular it keeps the other half of a long key in v6. -/
theorem Written.round (h : Written k i s) (hj : j < 10) {x y z : Quad32}
    (v0 : s.vg.v .v0 = encode x) (v7 : s.vg.v .v7 = encode y) (rc : s.vg.v .v8 = rcon j)
    (eq : full j x y = z) :
    ∃ t u, Exec I roundCall s t u ∧ Written k i u ∧ u.vg.gpr .x0 = s.vg.gpr .x0 ∧
      u.vg.v .v0 = encode z ∧ u.vg.v .v7 = encode z ∧ u.vg.v .v8 = rcon (j+1) ∧ u.vg.v .v6 = s.vg.v .v6 := by
  obtain ⟨u, e, a, b, r, m, f⟩ := scheduleRound_correct (jump s) x y j hj h.call.tables.toTables v0 v7 rc
  have out : u.vg.v .v0 = encode z := a.trans (congrArg encode eq)
  exact ⟨_, u, called _ (.block e) (f.gpr .x30 (by decide)), h.call.step m f (by decide) (by decide),
    f.gpr .x0 (by decide), out, b.trans out, r, f.v .v6 (by decide)⟩

/-- State shared by all three paths on entry to the final transform. -/
structure FinalKey (k : Setup) (s : S) : Prop extends Written k (nr k.alg - 1) s where
  zero : s.vg.gpr .x0 = 0
  key : s.vg.v .v0 = encode (k.key (nr k.alg))

structure Key128 (k : Setup) (j : Nat) (s : S) : Prop where
  count : s.vg.gpr .x0 = left 10 j
  v0 : s.vg.v .v0 = encode (k.key j)
  v7 : s.vg.v .v7 = encode (k.key j)
  rc : s.vg.v .v8 = rcon j

theorem full128 (a : k.alg = .AES_128) (j : Nat) : full j (k.key j) (k.key j) = k.key (j+1) := by
  simp only [Setup.key, a, full, roundKey128_succ]
  have lane : vword (roundKey .AES_128 k.kw j) 3 = keyWord .AES_128 k.kw (4*j+3) :=
    (lane32_mkfour _ _ _ _).2.2.2
  rw [lane]

theorem run128 (a : k.alg = .AES_128) (b : Buffers k) (h : Written k 0 s)
    (v0 : s.vg.v .v0 = encode (k.key 0)) (v7 : s.vg.v .v7 = encode (k.key 0)) (rc : s.vg.v .v8 = rcon 0) :
    ∃ t u, Exec I schedule128 s t u ∧ FinalKey k u := by
  have nr10 : nr k.alg = 10 := by rw [a]; rfl
  suffices ∃ t u, Exec I schedule128 s t u ∧ Written k (10-1) u ∧ Key128 k 10 u by
    obtain ⟨_, v, e, w, r⟩ := this
    exact ⟨_, v, e, by rw [← nr10] at w; exact ⟨w, r.count, by rw [nr10]; exact r.v0⟩⟩
  unfold schedule128
  apply schedule_loop (n := 10) (fun j u => Written k j u ∧ Key128 k j u)
    (fun j u => Written k (j-1) u ∧ Key128 k j u) (by decide) (by decide)
  · let u : S := {s with vg := s.vg.write .x .x0 10}
    have f : Frame s u [] [.x0] := by unfold u; a64_out
    exact ⟨[], u, .block rfl, h.step rfl f (by decide) (by decide), rfl, v0, v7, rc⟩
  · rintro j hj u ⟨w, r⟩
    obtain ⟨e, q, c⟩ := w.dec r.count hj (by decide)
    obtain ⟨_, v, f, p, count, x, y, z, _⟩ := q.round hj r.v0 r.v7 r.rc (full128 a j)
    exact ⟨_, v, .seq e f, p, count.trans c, x, y, z⟩
  · rintro j hj hn u ⟨w, r⟩
    have e : j-1+1 = j := by omega
    obtain ⟨_, v, f, p, c, keep⟩ := w.store b (by omega) (by rw [e]; exact r.v0)
    rw [e] at p
    exact ⟨_, v, f, p, c.trans r.count, (keep _ (by decide)).trans r.v0, (keep _ (by decide)).trans r.v7,
      (keep _ (by decide)).trans r.rc⟩
  · exact fun _ _ h => h.2.count

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.run128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.run128
