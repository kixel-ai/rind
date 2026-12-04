-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
import Rind.Argon2.Spec

namespace Rind.Argon2

/-- The initialized prefix before `index` in a fill. In pass zero, earlier
lanes have finished the current slice and later lanes have only finished the
earlier slices (plus the seed blocks). On later passes every block is set. -/
def initialized (segment pass slice lane index other : Nat) : Nat :=
  if pass ≠ 0 then 4 * segment
  else if other < lane then (slice + 1) * segment
  else if other = lane then slice * segment + index
  else max 2 (slice * segment)

/-- The preceding column, with the lane wrap used in later passes. -/
def previousColumn (segment column : Nat) : Nat :=
  if column = 0 then 4 * segment - 1 else column - 1

theorem cyclicColumn_eq {laneLength column : Nat} (h : column < 2 * laneLength) :
    column % laneLength = if laneLength ≤ column then column - laneLength else column := by
  split
  · rename_i hw
    rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- On a repeated pass, wrapping the ordered same-lane candidates never
returns to the destination. -/
private theorem sameLaneCandidate_ne {segment pass slice index offset : Nat}
    (hsegment : 2 ≤ segment) (hslice : slice < 4)
    (hindex : index < segment) (hcount : offset < referenceCount segment pass slice index true) :
    (referenceStart segment pass slice + offset) % (4 * segment) ≠ slice * segment + index := by
  have hsum : referenceStart segment pass slice + offset < 2 * (4 * segment) := by
    by_cases hp : pass = 0 <;> interval_cases slice <;>
      simp_all [referenceCount, referenceStart] <;> omega
  rw [cyclicColumn_eq hsum]
  by_cases hp : pass = 0 <;> interval_cases slice <;>
    simp_all [referenceCount, referenceStart] <;> split <;> omega

/-- Preconditions on the indexes and initialized prefixes for
`Argon2Memory::compress`. Inputs may alias each other. The destination
starts at the end of its prefix in pass zero and inside its prefix later. -/
theorem compressReady {lanes segment pass slice lane index referenceLane offset : Nat}
    (hsegment : 2 ≤ segment) (hslice : slice < 4)
    (hfirst : firstIndex pass slice ≤ index) (hindex : index < segment)
    (hlane : lane < lanes) (hrefLane : referenceLane < lanes)
    (hoffset : offset < referenceCount segment pass slice index (decide (referenceLane = lane))) :
    let column := slice * segment + index
    let reference := (referenceStart segment pass slice + offset) % (4 * segment)
    let previous := previousColumn segment column
    let set := initialized segment pass slice lane index
    lane < lanes ∧ referenceLane < lanes ∧ column < 4 * segment ∧
      (if pass = 0 then column = set lane else column < set lane) ∧
      previous < set lane ∧ reference < set referenceLane ∧
      previous ≠ column ∧ (referenceLane, reference) ≠ (lane, column) := by
  let column := slice * segment + index
  let reference := (referenceStart segment pass slice + offset) % (4 * segment)
  let previous := previousColumn segment column
  let set := initialized segment pass slice lane index
  have hcolumn : column < 4 * segment := by
    have h := Nat.mul_le_mul_right segment (show slice + 1 ≤ 4 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp [column]
    omega
  have hpositive (hp : pass = 0) : 0 < column := by
    by_cases hs0 : slice = 0
    · have hi : 2 ≤ index := by simpa [firstIndex, hp, hs0] using hfirst
      simp [column, hs0]
      omega
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hs0) (by omega))
        (Nat.le_add_right _ _)
  have hset : set lane = if pass = 0 then column else 4 * segment := by
    simp [set, initialized, column]
  have hrange : reference < 4 * segment := Nat.mod_lt _ (by omega)
  refine ⟨hlane, hrefLane, hcolumn, ?_, ?_, ?_, ?_, ?_⟩
  · change if pass = 0 then column = set lane else column < set lane
    by_cases hp : pass = 0 <;> simp [hset, hp, hcolumn]
  · change previous < set lane
    by_cases hp : pass = 0
    · have := hpositive hp
      simp [hset, hp, previous, previousColumn, Nat.ne_of_gt this]
      omega
    · simp only [hset, hp, ite_false, previous, previousColumn]
      split <;> omega
  · change reference < set referenceLane
    by_cases hp : pass = 0
    · by_cases heq : referenceLane = lane
      · subst referenceLane
        simp [hp, referenceCount] at hoffset
        simpa [reference, referenceStart, hp, Nat.mod_eq_of_lt (show offset < 4 * segment by omega),
          hset] using (show offset < column by simpa [column] using Nat.lt_of_lt_of_le hoffset (Nat.sub_le _ _))
      · have hcutoff : offset < slice * segment := by
          simpa [hp, heq, referenceCount] using
            Nat.lt_of_lt_of_le hoffset (Nat.sub_le _ _)
        have hbefore : slice * segment ≤ set referenceLane := by
          simp only [set, initialized, hp, ne_eq, not_true_eq_false, ite_false, heq]
          split
          · rw [Nat.add_mul, Nat.one_mul]; omega
          · omega
        simpa [reference, referenceStart, hp, Nat.mod_eq_of_lt (show offset < 4 * segment by omega)]
          using Nat.lt_of_lt_of_le hcutoff hbefore
    · simpa [set, initialized, hp] using hrange
  · change previous ≠ column
    by_cases hzero : column = 0 <;> simp [previous, previousColumn, hzero] <;> omega
  · intro heq
    have hl := (Prod.mk.inj heq).1
    subst referenceLane
    have href := (Prod.mk.inj heq).2
    exact sameLaneCandidate_ne hsegment hslice hindex (by simpa using hoffset) href

/-- Seeding leaves all lanes ready to start slice zero at column two. -/
theorem initialized_seed (segment other : Nat) :
    initialized segment 0 0 0 2 other = 2 := by
  simp [initialized]

/-- Writing the current destination extends only its prefix in pass zero.
Later passes overwrite an initialized destination by XOR. -/
theorem initialized_step {segment pass slice lane index other : Nat} :
    initialized segment pass slice lane (index + 1) other =
      if pass = 0 ∧ other = lane then initialized segment pass slice lane index other + 1
      else initialized segment pass slice lane index other := by
  by_cases hp : pass = 0 <;> by_cases heq : other = lane <;> simp [initialized, hp, heq, Nat.add_assoc]

/-- Finishing one lane and starting the next preserves every prefix. -/
theorem initialized_nextLane {segment pass slice lane other : Nat} (hs : 2 ≤ segment) :
    initialized segment pass slice lane segment other =
      initialized segment pass slice (lane + 1) (firstIndex pass slice) other := by
  by_cases hp : pass = 0
  · by_cases h₁ : other < lane
    · have h₂ : other < lane + 1 := by omega
      simp [initialized, hp, h₁, h₂]
    · by_cases heq : other = lane
      · subst other
        simp [initialized, hp, Nat.add_mul]
      · have h₂ : ¬ other < lane + 1 := by omega
        by_cases heq' : other = lane + 1
        · subst other
          by_cases hslice : slice = 0
          · simp [initialized, hp, firstIndex, hslice]
          · have h := Nat.mul_le_mul_right segment (show 1 ≤ slice by omega)
            simp at h
            simp [initialized, hp, firstIndex, hslice]
            omega
        · simp [initialized, hp, h₁, h₂, heq, heq']
  · simp [initialized, hp]

/-- When all lanes finish a slice, initialization agrees at the next slice. -/
theorem initialized_nextSlice {lanes segment pass slice other : Nat}
    (hother : other < lanes) (hsegment : 2 ≤ segment) :
    initialized segment pass slice lanes segment other =
      initialized segment pass (slice + 1) 0 (firstIndex pass (slice + 1)) other := by
  by_cases hp : pass = 0
  · have h := Nat.mul_le_mul_right segment (show 1 ≤ slice + 1 by omega)
    simp at h
    by_cases ho : other = 0
    · subst other
      simp [initialized, hp, hother, firstIndex]
    · simp [initialized, hp, hother, ho]
      omega
  · simp [initialized, hp]

/-- After the fourth slice of pass zero, all lanes are initialized. -/
theorem initialized_nextPass {lanes segment pass other : Nat} (hother : other < lanes) :
    initialized segment pass 3 lanes segment other =
      initialized segment (pass + 1) 0 0 0 other := by
  by_cases hp : pass = 0 <;> simp [initialized, hp, hother]

/-- Run a half-open range, indexed by its first value and length. -/
private def visit (f : Nat → (Nat → Nat) → Nat → Nat) (start : Nat) :
    Nat → (Nat → Nat) → Nat → Nat
  | 0, set => set
  | size + 1, set => visit f (start + 1) size (f start set)

private theorem visit_invariant (f : Nat → (Nat → Nat) → Nat → Nat)
    (P : Nat → (Nat → Nat) → Prop)
    (step : ∀ i set, P i set → P (i + 1) (f i set))
    (count start : Nat) (set : Nat → Nat) (h : P start set) :
    P (start + count) (visit f start count set) := by
  induction count generalizing start set with
  | zero => simpa [visit] using h
  | succ count ih =>
    simpa [visit, Nat.add_assoc, Nat.add_comm 1 count] using
      ih (start + 1) (f start set) (step start set h)

private def visitSegment (segment pass slice lane : Nat) (set : Nat → Nat) : Nat → Nat :=
  let start := firstIndex pass slice
  visit (fun _ before other =>
    if pass = 0 ∧ other = lane then before other + 1 else before other) start (segment - start) set

private theorem visitSegment_invariant {lanes segment pass slice lane : Nat}
    (hsegment : 2 ≤ segment) (set : Nat → Nat)
    (h : ∀ other < lanes, set other = initialized segment pass slice lane (firstIndex pass slice) other) :
    ∀ other < lanes, visitSegment segment pass slice lane set other =
      initialized segment pass slice lane segment other := by
  let start := firstIndex pass slice
  have hs : start ≤ segment := by
    unfold start firstIndex
    split <;> omega
  simpa only [visitSegment, Nat.add_sub_of_le hs] using
    visit_invariant _ (fun index set =>
      ∀ other < lanes, set other = initialized segment pass slice lane index other)
      (by
        intro i before hbefore other hother
        simp only [initialized_step, hbefore other hother])
      (segment - start) start set h

private def visitSlice (lanes segment pass slice : Nat) (set : Nat → Nat) : Nat → Nat :=
  visit (fun lane => visitSegment segment pass slice lane) 0 lanes set

private theorem visitSlice_invariant {lanes segment pass slice : Nat}
    (hsegment : 2 ≤ segment) (set : Nat → Nat)
    (h : ∀ other < lanes, set other = initialized segment pass slice 0 (firstIndex pass slice) other) :
    ∀ other < lanes, visitSlice lanes segment pass slice set other =
      initialized segment pass (slice + 1) 0 (firstIndex pass (slice + 1)) other := by
  have hi := visit_invariant (fun lane => visitSegment segment pass slice lane)
    (fun lane set => ∀ other < lanes,
      set other = initialized segment pass slice lane (firstIndex pass slice) other)
    (by
      intro lane before hbefore other hother
      rw [visitSegment_invariant hsegment before hbefore other hother, initialized_nextLane hsegment])
    lanes 0 set h
  intro other hother
  rw [show visitSlice lanes segment pass slice set other =
      initialized segment pass slice lanes (firstIndex pass slice) other by simpa [visitSlice] using hi other hother,
    ← initialized_nextSlice hother hsegment]
  by_cases hp : pass = 0 <;> simp [initialized, hp, hother]

private def visitPass (lanes segment pass : Nat) (set : Nat → Nat) : Nat → Nat :=
  visit (fun slice => visitSlice lanes segment pass slice) 0 4 set

private theorem visitPass_invariant {lanes segment pass : Nat}
    (hsegment : 2 ≤ segment) (set : Nat → Nat)
    (h : ∀ other < lanes, set other = initialized segment pass 0 0 (firstIndex pass 0) other) :
    ∀ other < lanes, visitPass lanes segment pass set other =
      initialized segment (pass + 1) 0 0 (firstIndex (pass + 1) 0) other := by
  have hi := visit_invariant (fun slice => visitSlice lanes segment pass slice)
    (fun slice set => ∀ other < lanes,
      set other = initialized segment pass slice 0 (firstIndex pass slice) other)
    (fun _ before hbefore => visitSlice_invariant hsegment before hbefore)
    4 0 set h
  intro other hother
  simp only [Nat.zero_add] at hi
  rw [visitPass, hi other hother, ← initialized_nextSlice (slice := 3) hother hsegment,
    initialized_nextPass hother]
  simp [firstIndex]

/-- The prefix state after the pass, slice, lane and index ranges in order,
starting with two seeded blocks per lane. Only first-pass writes extend a prefix. -/
def fillPrefixes (lanes segment passes : Nat) : Nat → Nat :=
  visit (fun pass => visitPass lanes segment pass) 0 passes (fun _ => 2)

theorem fillPrefixes_full {lanes segment passes : Nat} (hsegment : 2 ≤ segment)
    (hpasses : 0 < passes) {other : Nat} (hother : other < lanes) :
    fillPrefixes lanes segment passes other = 4 * segment := by
  have hi := visit_invariant (fun pass => visitPass lanes segment pass)
    (fun pass set => ∀ other < lanes,
      set other = initialized segment pass 0 0 (firstIndex pass 0) other)
    (fun _ before hbefore => visitPass_invariant hsegment before hbefore)
    passes 0 (fun _ => 2) (by
      intro i _
      rw [show firstIndex 0 0 = 2 by decide, initialized_seed])
  simpa [fillPrefixes, initialized, Nat.ne_of_gt hpasses] using hi other hother


end Rind.Argon2
