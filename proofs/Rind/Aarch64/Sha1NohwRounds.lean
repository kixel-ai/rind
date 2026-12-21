module
public import Rind.Aarch64.Sha1NohwSteps
public import Rind.HolSha1
@[expose] public section

namespace rind.aarch64.sha1Nohw
open ArmPilot VG rind.spec holSha1

set_option maxRecDepth 8000

/-- Logical registers 3–18 name the schedule from oldest to newest.
20–24 name a–e. Register 24 already includes K[t] and W[t]. -/
abbrev Layout := R → R

def chooseCode (r : Layout) : List Fields :=
  [bic (r 25) (r 23) (r 21), andW (r 26) (r 22) (r 21), rot (r 27) (r 20) 27,
   add (r 23) (r 23) (r 28), orW (r 25) (r 25) (r 26), add (r 24) (r 24) (r 27),
   rot (r 21) (r 21) 2, add (r 23) (r 23) (r 18), add (r 24) (r 24) (r 25)]

def expandChoose (r : Layout) : List Fields :=
  [xorW (r 3) (r 3) (r 5), bic (r 25) (r 23) (r 21), andW (r 26) (r 22) (r 21),
   rot (r 27) (r 20) 27, xorW (r 3) (r 3) (r 11), add (r 23) (r 23) (r 28),
   orW (r 25) (r 25) (r 26), add (r 24) (r 24) (r 27), xorW (r 3) (r 3) (r 16),
   rot (r 21) (r 21) 2, add (r 23) (r 23) (r 18), add (r 24) (r 24) (r 25), rot (r 3) (r 3) 31]

def expandParity (r : Layout) : List Fields :=
  [xorW (r 3) (r 3) (r 5), xorW (r 25) (r 23) (r 21), rot (r 27) (r 20) 27,
   add (r 23) (r 23) (r 28), xorW (r 3) (r 3) (r 11), xorW (r 25) (r 25) (r 22),
   add (r 24) (r 24) (r 27), rot (r 21) (r 21) 2, xorW (r 3) (r 3) (r 16),
   add (r 23) (r 23) (r 18), add (r 24) (r 24) (r 25), rot (r 3) (r 3) 31]

def expandMaj (r : Layout) : List Fields :=
  [orW (r 25) (r 21) (r 22), andW (r 26) (r 21) (r 22), xorW (r 3) (r 3) (r 5),
   rot (r 27) (r 20) 27, andW (r 25) (r 25) (r 23), add (r 23) (r 23) (r 28),
   xorW (r 3) (r 3) (r 11), add (r 24) (r 24) (r 27), orW (r 25) (r 25) (r 26),
   rot (r 21) (r 21) 2, xorW (r 3) (r 3) (r 16), add (r 23) (r 23) (r 18),
   add (r 24) (r 24) (r 25), rot (r 3) (r 3) 31]

def roundCode (r : Layout) (t : Nat) : List Fields :=
  if t < 14 then chooseCode r else if t < 20 then expandChoose r
  else if 40 ≤ t ∧ t < 60 then expandMaj r else expandParity r

structure Effect (s u : Machine) (r : Layout) (t : Nat) : Prop where
  a : w u (r 24) = w s (r 24) + (w s (r 20)).rotateLeft 5 +
    sha1.f t (w s (r 21)) (w s (r 22)) (w s (r 23))
  c : w u (r 21) = (w s (r 21)).rotateLeft 30
  e : w u (r 23) = w s (r 23) + w s (r 28) + w s (r 18)
  schedule : w u (r 3) = if t < 14 then w s (r 3) else
    (w s (r 3) ^^^ w s (r 5) ^^^ w s (r 11) ^^^ w s (r 16)).rotateLeft 1
  keep : ∀ i : R, i ≠ 3 → i ≠ 21 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 →
    u.x (r i).val = s.x (r i).val
  input : t < 14 → u.x (r 3).val = s.x (r 3).val
  mem : u.mem = s.mem
  sp : u.sp = s.sp
  trace : u.trace = s.trace
  z : u.z = s.z
  vl : u.vl = s.vl
  dit : u.dit = s.dit

theorem choose_eq (x y z : W) : (z &&& ~~~x) ||| (y &&& x) = ch x y z := by
  unfold ch
  bv_decide
theorem majority_eq (x y z : W) : ((x ||| y) &&& z) ||| (x &&& y) = maj x y z := by
  unfold maj
  bv_decide
theorem parity_eq (x y z : W) : z ^^^ x ^^^ y = x ^^^ y ^^^ z := by ac_rfl

theorem exists_line {fs : List Fields} {s u : Machine} {P : Machine → Prop}
    (h : line fs s = some u) (p : P u) : ∃ b, line fs s = some b ∧ P b := ⟨_, h, p⟩

set_option maxHeartbeats 3000000 in
theorem round_effect (s : Machine) (r : Layout) (hr : Function.Injective r) (t : Nat) :
    ∃ u, line (roundCode r t) s = some u ∧ Effect s u r t := by
  unfold roundCode
  split_ifs with h14 h20 hm
  all_goals
    apply exists_line
    · simp (disch := decide) only [chooseCode, expandChoose, expandMaj, expandParity,
        line_add, line_bic, line_and, line_or, line_xor, line_rot,
        getW, hr.eq_iff, Fin.reduceEq, ↓reduceIte]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [getW, hr.eq_iff, Fin.reduceEq, ↓reduceIte, sha1.f, choose_eq, majority_eq, parity_eq]
      split_ifs <;> first | rfl | omega
    · simp only [getW, hr.eq_iff, Fin.reduceEq, ↓reduceIte]
      rfl
    · simp only [getW, hr.eq_iff, Fin.reduceEq, ↓reduceIte]
    · simp only [getW, hr.eq_iff, Fin.reduceEq, ↓reduceIte, h14, show 32 - (31 : BitVec 6).toNat = 1 by rfl]
    · intro i h1 h2 h3 h4 h5 h6 h7
      simp only [setX, Fin.val_inj, hr.eq_iff, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    · intro h
      first | contradiction | simp only [setX, Fin.val_inj, hr.eq_iff, Fin.reduceEq, ↓reduceIte]

/-- x18 is platform-reserved, so the sixteenth schedule slot uses x19. -/
def slot (j : Nat) : R :=
  ⟨if j % 16 = 15 then 19 else 3 + j%16, by split <;> omega⟩

def alloc (t : Nat) (i : R) : R :=
  if i.val < 3 then i
  else if i.val < 19 then slot (t + i.val - 1)
  else if i.val = 19 then 18
  else if i.val < 25 then ⟨20 + (i.val + 5 - t%5) % 5, by omega⟩
  else i

theorem alloc_inj (t : Nat) : Function.Injective (alloc t) := by
  intro i j h
  apply Fin.ext
  replace h := congrArg Fin.val h
  simp only [alloc, slot, apply_ite Fin.val] at h
  split_ifs at h <;> omega

theorem next_work (t : Nat) :
    alloc (t+1) 20 = alloc t 24 ∧ alloc (t+1) 21 = alloc t 20 ∧
    alloc (t+1) 22 = alloc t 21 ∧ alloc (t+1) 23 = alloc t 22 ∧
    alloc (t+1) 24 = alloc t 23 := by
  simp [alloc, Fin.ext_iff]
  omega

structure Working (s : Machine) (t : Nat) (m h : List W) : Prop where
  a : w s (alloc t 20) = (compressRounds m h t)[0]!
  b : w s (alloc t 21) = (compressRounds m h t)[1]!
  c : w s (alloc t 22) = (compressRounds m h t)[2]!
  d : w s (alloc t 23) = (compressRounds m h t)[3]!
  e : w s (alloc t 24) = (compressRounds m h t)[4]! + k t + msgSchedule m t

theorem advance {s u : Machine} {t : Nat} {m h : List W}
    (work : Working s t m h) (step : Effect s u (alloc t) t)
    (key : w s 28 = k (t+1)) (word : w s (alloc t 18) = msgSchedule m (t+1)) :
    Working u (t+1) m h := by
  obtain ⟨a,b,c,d,e⟩ := next_work t
  have same (i : R) (hi : i = 20 ∨ i = 22) : w u (alloc t i) = w s (alloc t i) := by
    unfold w
    rcases hi with rfl | rfl <;> rw [step.keep _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  have hk : w s (alloc t 28) = k (t+1) := key
  constructor <;> simp only [a,b,c,d,e, step.a, step.c, step.e, same 20 (.inl rfl), same 22 (.inr rfl),
    work.a, work.b, work.c, work.d, work.e, word, hk, compressRounds, workingStep,
    List.getElem!_cons_zero, List.getElem!_cons_succ, holSha1.f_eq]
  ac_rfl

/-- After the last input pair is loaded, every iteration replaces the oldest
slot with W[t+2], one round ahead of its use. -/
def Ring (s : Machine) (t : Nat) (m : List W) :=
  ∀ i : R, 3 ≤ i.val → i.val ≤ 18 → w s (alloc t i) = msgSchedule m (t + i.val - 17)

theorem expand {s u : Machine} {t : Nat} {m : List W} (ht : 14 ≤ t)
    (ring : Ring s t m) (step : Effect s u (alloc t) t) : Ring u (t+1) m := by
  intro i lo hi
  by_cases last : i = 18
  · subst i
    have wrap : alloc (t+1) 18 = alloc t 3 := by
      simp [alloc, slot, Fin.ext_iff]
      split_ifs <;> omega
    rw [wrap, step.schedule, ite_eq_right (by omega), ring 3 (by decide) (by decide),
        ring 5 (by decide) (by decide), ring 11 (by decide) (by decide),
        ring 16 (by decide) (by decide)]
    have sched := msgSchedule_add16 m (t-14)
    simp only [show (3 : R).val = 3 by rfl, show (5 : R).val = 5 by rfl,
      show (11 : R).val = 11 by rfl, show (16 : R).val = 16 by rfl,
      show (18 : R).val = 18 by rfl]
    rw [show t+1+18-17 = t-14+16 by omega, sched,
      show t+3-17 = t-14 by omega, show t+5-17 = t-14+2 by omega,
      show t+11-17 = t-14+8 by omega, show t+16-17 = t-14+13 by omega]
    congr 1
    ac_rfl
  · have h : i.val < 18 := by
      by_contra! hn
      exact last (Fin.ext (by change i.val = 18; omega))
    let j : R := ⟨i.val+1, by omega⟩
    have next : alloc (t+1) i = alloc t j := by
      simp only [alloc, j, ite_eq_right (show ¬ i.val < 3 by omega),
        ite_eq_left (show i.val < 19 by omega), ite_eq_right (show ¬ i.val+1 < 3 by omega),
        ite_eq_left (show i.val+1 < 19 by omega), show t+1+i.val = t+(i.val+1) by omega]
    rw [next, show t+1+i.val = t+j.val by dsimp [j]; omega,
        ← ring j (by dsimp [j]; omega) (by dsimp [j]; omega)]
    unfold w
    rw [step.keep j] <;> simp [j, Fin.ext_iff] <;> omega

structure Fixed (s u : Machine) : Prop where
  state : u.x 0 = s.x 0
  data : u.x 1 = s.x 1
  count : u.x 2 = s.x 2
  platform : u.x 18 = s.x 18
  fp : u.x 29 = s.x 29
  lr : u.x 30 = s.x 30
  mem : u.mem = s.mem
  sp : u.sp = s.sp
  z : u.z = s.z
  vl : u.vl = s.vl
  dit : u.dit = s.dit

theorem Fixed.trans {s u v : Machine} (a : Fixed s u) (b : Fixed u v) : Fixed s v :=
  ⟨b.state.trans a.state, b.data.trans a.data, b.count.trans a.count,
   b.platform.trans a.platform, b.fp.trans a.fp, b.lr.trans a.lr, b.mem.trans a.mem,
   b.sp.trans a.sp, b.z.trans a.z, b.vl.trans a.vl, b.dit.trans a.dit⟩

theorem Effect.fixed {s u : Machine} {t : Nat} (e : Effect s u (alloc t) t) :
    Fixed s u ∧ w u 28 = w s 28 := by
  have keep (i : R) (h : i.val < 3 ∨ i.val = 19 ∨ 28 ≤ i.val) :
      u.x (alloc t i).val = s.x (alloc t i).val := by
    apply e.keep <;> simp [Fin.ext_iff] <;> omega
  exact ⟨⟨keep 0 (by decide), keep 1 (by decide), keep 2 (by decide), keep 19 (by decide),
    keep 29 (by decide), keep 30 (by decide), e.mem, e.sp, e.z, e.vl, e.dit⟩,
    congrArg (BitVec.setWidth 32) (keep 28 (by decide))⟩

def keyCode (v : W) : List Fields :=
  [.movz 28 (v.extractLsb' 0 16) 0 2 0, .movk 28 (v.extractLsb' 16 16) 1 3 0]

theorem loadKey (s : Machine) (v : W) :
    line (keyCode v) s = some { put s 28 v with pc := s.pc + 8 } := by
  let a := put s 28 ((0#32 &&& ~~~(0xffff#32 <<< 0)) ||| ((v.extractLsb' 0 16).setWidth 32 <<< 0))
  let b := put a 28 ((w a 28 &&& ~~~(0xffff#32 <<< 16)) ||| ((v.extractLsb' 16 16).setWidth 32 <<< 16))
  have h : line (keyCode v) s = some { b with pc := s.pc + 4 + 4 } := by
    have z : execute (.movz 28 (v.extractLsb' 0 16) 0 2 0) s = some a := by rfl
    have y : execute (.movk 28 (v.extractLsb' 16 16) 1 3 0) { a with pc := s.pc + 4 } =
        some { b with pc := s.pc + 4 } := by rfl
    rw [keyCode, line, z]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change (if false || s.pc != s.pc then none else _) = _
    rw [show (false || s.pc != s.pc) = false by simp, ite_eq_right (by decide), line, y]
    simp [Fields.branch, line]
  have he : b = put s 28 v := by
    have z : w a 28 = ((v.extractLsb' 0 16).setWidth 32) := by
      simp [a, w, put, Machine.writeX]
    unfold b
    rw [z, show ((v.extractLsb' 0 16).setWidth 32 &&& ~~~(0xffff#32 <<< 16)) |||
       ((v.extractLsb' 16 16).setWidth 32 <<< 16) = v by bv_decide]
    simp [put, a, Machine.writeX]
    funext i
    by_cases hi : i = 28 <;> simp [hi]
  rw [h, he, BitVec.add_assoc]
  rfl

def changeKey (t : Nat) : List Fields :=
  if k t = k (t+1) then [] else keyCode (k (t+1))

structure Ready (s : Machine) (t : Nat) (m h : List W) : Prop where
  work : Working s t m h
  ring : Ring s t m
  key : w s 28 = k t

theorem key_ready {s : Machine} {t : Nat} {m h : List W} (a : Ready s t m h) :
    ∃ u, line (changeKey t) s = some u ∧ Working u t m h ∧ Ring u t m ∧
      w u 28 = k (t+1) ∧ Fixed s u ∧ u.trace = s.trace := by
  unfold changeKey
  split
  next same => exact ⟨s,rfl,a.work,a.ring,a.key.trans same, by constructor <;> rfl, rfl⟩
  next =>
    refine ⟨_, loadKey s _, ?_, ?_, ?_, by constructor <;> rfl, rfl⟩
    · have keep (i : R) (hi : i ≠ 28) : w { put s 28 (k (t+1)) with pc := s.pc + 8 }
          (alloc t i) = w s (alloc t i) := by
        have ne : alloc t i ≠ (28 : R) := fun e => hi (alloc_inj t (show alloc t i = alloc t 28 from e))
        simp only [w, put, Machine.writeX, Fin.val_inj, ne, ↓reduceIte]
      constructor <;> rw [keep _ (by decide)]
      · exact a.work.a
      · exact a.work.b
      · exact a.work.c
      · exact a.work.d
      · exact a.work.e
    · intro i lo hi
      have ne : alloc t i ≠ (28 : R) := by
        intro he
        have eq : i = 28 := alloc_inj t he
        subst i
        contradiction
      simpa only [w, put, Machine.writeX, Fin.val_inj, ne, ↓reduceIte] using a.ring i lo hi
    · simp [w, put, Machine.writeX]

def middle (n : Nat) :=
  (List.range n).flatMap fun i => changeKey (14+i) ++ roundCode (alloc (14+i)) (14+i)

theorem middle_ok {s : Machine} {m h : List W} (a : Ready s 14 m h) (n : Nat) :
    ∃ u, line (middle n) s = some u ∧ Ready u (14+n) m h ∧ Fixed s u ∧ u.trace = s.trace := by
  induction n with
  | zero => exact ⟨s,rfl,a,by constructor <;> rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v, ev, av, fv, tv⟩ := ih
    obtain ⟨b, eb, work, ring, hk, fb, tb⟩ := key_ready av
    obtain ⟨u, eu, step⟩ := round_effect b _ (alloc_inj (14+n)) (14+n)
    have word := ring 18 (by decide) (by decide)
    rw [show 14+n+(18:R).val-17 = 14+n+1 by change 14+n+18-17 = _; omega] at word
    rw [middle, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨u, join ev (join eb eu), ⟨advance work step hk word, expand (Nat.le_add_right 14 n) ring step,
      step.fixed.2.trans hk⟩, (fv.trans fb).trans step.fixed.1, step.trace.trans (tb.trans tv)⟩

end rind.aarch64.sha1Nohw
