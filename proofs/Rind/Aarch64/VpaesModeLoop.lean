module
public import Rind.Aarch64.VpaesModeCounter
@[expose] public section

/-! One iteration and its trace. The same induction runs over CBC
encryption's single blocks and the other modes' block pairs. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {j : Job} {i : Nat} {s u : S} {pair : Bool}

def advanceCode (m : Mode) (pair : Bool) : List Ins :=
  [.st1 (batch pair) .b16 .v0 .x1 true, .subsImm .x12 .x12 (m.scale * batch pair)] ++
    (if m = .ctr then bump pair else [])

def iteration (m : Mode) (pair : Bool) : Prog I :=
  seqs [.block (beforeCall m pair), invoke m pair, .block (afterCall m pair ++ advanceCode m pair)]

noncomputable def Layout.stepTrace (l : Layout) (i : Nat) (pair : Bool) :=
  l.access i pair ++ (l.coreTrace pair ++ l.access i pair)

theorem Carry.keep (p : Carry j i pair s) (x : u.vg.gpr .x6 = s.vg.gpr .x6)
    (v : u.vg.v = s.vg.v) : Carry j i pair u := by
  simp only [Carry, v, VG.AArch64.State.read, x]
  exact p

theorem Results.advance (p : Results j i pair s) (h : Valid j) (hi : i+batch pair ≤ j.n) :
    ∃ u, execBlock I (advanceCode j.mode pair) s = some (u,j.access i pair) ∧
      Tested j (i+batch pair) u ∧ Carry j (i+batch pair) pair u := by
  obtain ⟨v,e,q,x,vec⟩ := p.toWalk.advance h pair hi p.src p.first p.second
  unfold advanceCode
  split
  · next m =>
    obtain ⟨u,g,f,c⟩ := bump_run m ((p.ctr m).keep x vec)
    exact ⟨u,by simpa using execBlock_append_of e g,q.bump m f,c⟩
  · next m => exact ⟨v,by simpa using e,q,(p.cbc m).keep x vec⟩

theorem Live.step (p : Live j i pair s) (h : Valid j) (hi : i+batch pair ≤ j.n)
    (safe : j.mode = .enc → pair = false) :
    ∃ u, Exec I (iteration j.mode pair) s (j.stepTrace i pair) u ∧
      Live j (i+batch pair) pair u ∧ Tested j (i+batch pair) u := by
  obtain ⟨a,e,p'⟩ := p.load h hi safe
  obtain ⟨v,b,f,g,q⟩ := p'.run h hi safe
  obtain ⟨u,z,r,c⟩ := q.advance h hi
  exact ⟨u, .seq (.block e) (.seq f (.block (execBlock_append_of g z))), ⟨r.toAtBlock,c⟩,r⟩

def iterations (m : Mode) (pair : Bool) : Prog I := .loop (iteration m pair) (.flags .hi)

/-- One mandatory iteration, followed by n additional iterations. -/
noncomputable def Layout.loopTrace (l : Layout) (pair : Bool) (i : Nat) : Nat → List Leak
  | 0 => l.stepTrace i pair ++ [.branch false]
  | n+1 => l.stepTrace i pair ++ .branch true :: l.loopTrace pair (i+batch pair) n

theorem Live.loop (p : Live j i pair s) (h : Valid j) (safe : j.mode = .enc → pair = false)
    (n : Nat) (len : i + batch pair * (n+1) = j.n) :
    ∃ u, Exec I (iterations j.mode pair) s (j.loopTrace pair i n) u ∧ Live j j.n pair u := by
  have pos : 0 < batch pair := by cases pair <;> decide
  induction n generalizing i s with
  | zero =>
    rw [Nat.mul_one] at len
    obtain ⟨u,e,q,r⟩ := p.step h len.le safe
    have stop := r.hi
    rw [len] at stop q
    rw [Layout.loopTrace]
    exact ⟨u,.loopExit e (by simpa using stop),q⟩
  | succ n ih =>
    rw [Nat.mul_succ] at len
    have more : i+batch pair < j.n := by rw [Nat.mul_succ] at len; omega
    obtain ⟨u,e,q,r⟩ := p.step h more.le safe
    obtain ⟨v,g,t⟩ := ih q (by omega)
    rw [Layout.loopTrace]
    exact ⟨v,.loopNext e (by simpa [more] using r.hi) g,t⟩

def pairInit (m : Mode) : List Ins := if m = .ctr then initPair else [.vg (.align 4)]
def pairLoop (m : Mode) : Prog I := .seq (.block (pairInit m)) (iterations m true)
def oddLoop (m : Mode) : Prog I := oddFirst (iteration m false) (pairLoop m)

theorem pair_init (p : Live j i false s) (m : j.mode ≠ .enc) :
    ∃ u, Exec I (.block (pairInit j.mode)) s [] u ∧ Live j i true u := by
  unfold pairInit
  split
  · next e =>
    obtain ⟨u,g,q⟩ := init_pair e p
    exact ⟨u,.block g,q⟩
  · next e =>
    refine ⟨s,.block rfl,p.toAtBlock,?_⟩
    have mode : j.mode = .dec := by cases eq : j.mode <;> simp_all
    simpa only [Carry,mode] using p.carry

noncomputable def Layout.pairsTrace (l : Layout) (i : Nat) :=
  l.loopTrace true i ((l.n-i)/2-1)

theorem pairs_run (p : Live j i false s) (h : Valid j) (m : j.mode ≠ .enc) (lt : i < j.n)
    (even : (j.n-i)%2 = 0) :
    ∃ u, Exec I (pairLoop j.mode) s (j.pairsTrace i) u ∧ Live j j.n true u := by
  obtain ⟨a,e,q⟩ := pair_init p m
  obtain ⟨u,f,r⟩ := q.loop h (fun e => (m e).elim) ((j.n-i)/2-1) (by change i + 2 * _ = j.n; omega)
  exact ⟨u,.seq e f,r⟩

noncomputable def Layout.oddTrace (l : Layout) :=
  if l.n%2 = 0 then .branch true :: l.pairsTrace 0
  else .branch false :: (l.stepTrace 0 false ++
    if l.n ≤ 1 then [.branch true] else .branch false :: l.pairsTrace 1)

/-- For CBC, the last iteration leaves the next IV in v0 or v6.
There is no IV store for CTR. -/
structure Finished (j : Job) (s : S) : Prop extends AtBlock j j.n s where
  enc : j.mode = .enc → s.vg.v .v0 = j.chain j.n
  dec : j.mode = .dec → s.vg.v .v6 = j.chain j.n

theorem Live.done (p : Live j j.n pair s) : Finished j s := by
  refine ⟨p.toAtBlock, ?_, ?_⟩ <;> intro e <;> simpa only [Carry,e] using p.carry

theorem odd_run (p : Live j 0 false s) (h : Valid j) (m : j.mode ≠ .enc) (pos : 0 < j.n)
    (eq : I.eval (.flags .eq) s = some (decide (j.n%2 = 0))) :
    ∃ u, Exec I (oddLoop j.mode) s j.oddTrace u ∧ Finished j u := by
  unfold Layout.oddTrace
  split
  · next even =>
    obtain ⟨u,e,q⟩ := pairs_run p h m pos (by simpa using even)
    exact ⟨u,.iteT (by simpa [even] using eq) e,q.done⟩
  · next odd =>
    obtain ⟨a,e,q,t⟩ := p.step h pos (fun _ => rfl)
    have test : I.eval (.flags .ls) a = some (decide (j.n ≤ 1)) := t.ls
    have no : I.eval (.flags .eq) s = some false := by simpa [odd] using eq
    split
    · next one =>
      have len : 0+batch false = j.n := by change 1 = j.n; omega
      rw [len] at q
      exact ⟨a,.iteF no (.seq e (.iteT (by simpa [one] using test) (.block rfl))),q.done⟩
    · next many =>
      obtain ⟨u,g,r⟩ := pairs_run (i := 1) q h m (by omega) (by omega)
      exact ⟨u,.iteF no (.seq e (.iteF (by simpa [many] using test) g)),r.done⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.Live.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Live.loop

/-- info: 'rind.aarch64.vpaes.odd_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.odd_run
