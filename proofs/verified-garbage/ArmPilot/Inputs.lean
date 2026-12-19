module
public import ArmPilot.Link
public import ArmPilot.Frame
public import VerifiedGarbage.TCB.AArch64.Target

@[expose] public section
namespace ArmPilot
open VG VG.AArch64

abbrev Inputs := Nat → BitVec 64

/-- Attach exactly the consumed words to any future environment choices. -/
def supply (words : List (BitVec 64)) (tail : Inputs) (i : Nat) : BitVec 64 :=
  if h : i < words.length then words[i] else tail (i - words.length)

theorem supply_append (xs ys : List (BitVec 64)) (tail : Inputs) :
    supply (xs ++ ys) tail = supply xs (supply ys tail) := by
  funext i
  by_cases h : i < xs.length
  · simp [supply, h, List.getElem_append_left, show i < xs.length + ys.length by omega]
  · simp only [supply, List.length_append, h, ↓reduceDIte]
    split
    · next hi => rw [List.getElem_append_right (by omega), dite_eq_left (by omega)]
    · next hi => rw [dite_eq_right (by omega), Nat.sub_sub]

/-- All tails reproduce the same run, up to the remaining input field. -/
def Consumes (c : Prog isa) (s : State) (t : List Leak) (u : State) (xs : List (BitVec 64)) :=
  ∀ tail, Exec isa c { s with unknowns := supply xs tail } t { u with unknowns := tail }

theorem Consumes.seq {c d s t u v w xs ys}
    (left : Consumes c s t u xs) (right : Consumes d u v w ys) :
    Consumes (.seq c d) s (t ++ v) w (xs ++ ys) := by
  intro tail
  rw [supply_append]
  exact .seq (left _) (right _)

/-- The machine determines all four call words before the callee starts.
The tail is free to contain nested calls and later frame releases. -/
theorem callPrefix {s a} (rel : Related s a) (via dest ip0 ip1 : Addr) (flags : BitVec 4) :
    ∃ xs : List (BitVec 64), xs.length = 4 ∧ ∃ entry : State,
      VGEffects entry a (veneer (linked a via) dest ip0 ip1 flags) [] dest ∧
      ∀ tail, call { s with unknowns := supply xs tail } = some { entry with unknowns := tail } := by
  obtain ⟨u, entry, ok, _, r⟩ := enter s a rel via dest ip0 ip1 flags
  refine ⟨[u 0, u 1, u 2, u 3], rfl, entry, r, ?_⟩
  simp only [call, Option.some.injEq] at ok
  subst entry
  intro tail
  have rest : (fun i => supply [u 0, u 1, u 2, u 3] tail (i + 4)) = tail := by
    funext i
    simp [supply] <;> omega
  simp only [call, rest]
  rfl

theorem Consumes.call {s entry u body t xs ys} (name : String)
    (first : ∀ tail, AArch64.call { s with unknowns := supply xs tail } =
      some { entry with unknowns := tail })
    (callee : Consumes body entry t u ys) (lr : u.gpr .x30 = entry.gpr .x30) :
    Consumes (.call name body) s t u (xs ++ ys) := by
  intro tail
  rw [supply_append]
  have retOk : ret { entry with unknowns := supply ys tail } { u with unknowns := tail } =
      some { u with unknowns := tail } := by simp [ret, lr]
  simpa using (Exec.call (M := isa) (name := name) (first (supply ys tail)) (callee tail) retOk)

/-- Each eight released bytes use two words, including a mask for untouched bytes. -/
theorem framePrefix (bytes : Nat) (aligned : bytes % 16 = 0) (u : Inputs) :
    ∃ xs : List (BitVec 64), xs.length = bytes / 4 ∧ ∀ tail,
      (∀ m p, lose m p bytes (supply xs tail) = lose m p bytes u) ∧
      (fun i => supply xs tail (i + bytes / 4)) = tail := by
  refine ⟨List.ofFn (fun i : Fin (bytes / 4) => u i.val), by simp, fun tail => ⟨?_, ?_⟩⟩
  · intro m p
    funext q
    simp only [lose]
    split
    · next h =>
      have h0 : 2 * ((q - p).toNat / 8) < bytes / 4 := by omega
      have h1 : 2 * ((q - p).toNat / 8) + 1 < bytes / 4 := by omega
      simp only [supply, List.length_ofFn, h0, h1, ↓reduceDIte, List.getElem_ofFn]
    · rfl
  · funext i
    simp [supply] <;> omega

/-- Push and allocation inspect no environment input. A nested body can
consume any prefix before the matching pop consults the release masks. -/
theorem Consumes.frame {s saved b out : State} {i j : Instr} {body t xs}
    (enter : push i s = some saved) (inside : Consumes body saved t b xs)
    (leave : pop j saved b = some out) :
    ∃ ys, Consumes (.frame i body j) s
      ((addrs i s).map Leak.addr ++ t ++ (addrs j b).map Leak.addr) out (xs ++ ys) := by
  have start (u : Inputs) : push i { s with unknowns := u } = some { saved with unknowns := u } ∧
      addrs i { s with unknowns := u } = addrs i s := by
    cases i <;> simp only [push, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at enter
    all_goals first | contradiction | obtain ⟨h, rfl⟩ := enter; simp only [push, h, ↓reduceIte]; constructor <;> trivial
  have finish : ∃ ys, ∀ u v,
      pop j { saved with unknowns := u } { b with unknowns := supply ys v } =
        some { out with unknowns := v } ∧
      addrs j { b with unknowns := supply ys v } = addrs j b := by
    cases j <;> simp only [pop, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at leave
    all_goals try contradiction
    case free bytes =>
      obtain ⟨h, rfl⟩ := leave
      obtain ⟨ys, _, eq⟩ := framePrefix bytes h.2.2.1 b.unknowns
      refine ⟨ys, fun _ v => ⟨?_, rfl⟩⟩
      simp only [pop, ite_eq_left h, (eq v).1, (eq v).2]
    case pop r =>
      obtain ⟨h, rfl⟩ := leave
      obtain ⟨ys, _, eq⟩ := framePrefix 16 (by decide) b.unknowns
      refine ⟨ys, fun _ v => ⟨?_, rfl⟩⟩
      have rest : (fun i => supply ys v (i + 4)) = v := (eq v).2
      simp only [pop, ite_eq_left h, (eq v).1, rest]
      rfl
  obtain ⟨ys, finish⟩ := finish
  refine ⟨ys, fun tail => ?_⟩
  rw [supply_append, ← (start (supply xs (supply ys tail))).2, ← (finish (supply ys tail) tail).2]
  exact .frame (start _).1 (inside (supply ys tail)) (finish _ tail).1

/-- BLR reads the destination before setting x30, including BLR x30. -/
theorem Consumes.icall {s entry u body t xs ys} (name : String) (n : Reg) (next : Prog isa)
    (dest : s.gpr n = s.syms name)
    (first : ∀ tail, AArch64.call { s with unknowns := supply xs tail } =
      some { entry with unknowns := tail })
    (callee : Consumes body entry t u ys) (lr : u.gpr .x30 = entry.gpr .x30) :
    Consumes (.icall (.blr n) name body next) s (.addr (s.syms name) :: t) u (xs ++ ys) := by
  intro tail
  rw [supply_append]
  have retOk : ret { entry with unknowns := supply ys tail } { u with unknowns := tail } =
      some { u with unknowns := tail } := by simp [ret, lr]
  have go : isa.icall (.blr n) { s with unknowns := supply xs (supply ys tail) } =
      some (s.syms name) := congrArg some dest
  simpa [addrs] using (Exec.icall (M := isa) (i := .blr n) (name := name) (next := next)
    (s := { s with unknowns := supply xs (supply ys tail) }) go (first _) (callee tail) retOk)

/-- Total correctness supplies one run per stream. Constant time fixes a single
finite trace, including all loop decisions, before any stream is selected. -/
theorem commonTrace {c : Prog isa} {k : Contract isa} (verified : Verified VG.AArch64.target c k)
    (s : State) (pre : ∀ u, k.pre { s with unknowns := u })
    (pub : ∀ u, k.pub s { s with unknowns := u }) :
    ∃ t, ∀ u, ∃ b, Exec isa c { s with unknowns := u } t b ∧
      abiPreserved s b ∧ k.post { s with unknowns := u } b := by
  obtain ⟨t, b, e, _⟩ := verified.1 s (pre s.unknowns)
  refine ⟨t, fun u => ?_⟩
  obtain ⟨v, a, run, saved, post⟩ := verified.1 _ (pre u)
  have eq := verified.2.1 _ _ _ _ _ _ (pre s.unknowns) (pre u) (pub u) e run
  exact ⟨a, eq.symm ▸ run, saved, post⟩

theorem args_inputs (ws : List Nat) {vals} (h : abi.args ws = some vals)
    (s : State) (u : Inputs) : vals { s with unknowns := u } = vals s := by
  simp only [abi] at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h <;> cases h
      rfl

/-- Even stack arguments and explicitly permitted leakage depend only on
entry registers and memory, never on later call or frame choices. -/
theorem contractInputs (sig : Sig) (pre : Curry (sig.words 64) (Mem → Prop))
    (post : sig.Post 64) (writeArgs : Bool) (stack : Nat)
    (leak : Option (Curry (sig.words 64) (Mem → List Nat))) (s : State) (u : Inputs) :
    let k := sig.contract abi pre post writeArgs stack leak
    k.pre s → k.pre { s with unknowns := u } ∧ k.pub s { s with unknowns := u } := by
  intro k h
  simp only [k, Sig.contract] at h ⊢
  generalize (List.map _ (sig.words abi.ptrBits)) = ws at h ⊢
  cases e : abi.args ws with
  | none => simp [e] at h
  | some vals =>
    simp only [e, args_inputs ws e s u] at h ⊢
    refine ⟨h, ?_, fun _ _ => trivial, fun _ _ _ _ => rfl⟩
    cases leak
    · exact ⟨rfl, rfl⟩
    · exact ⟨⟨rfl, rfl⟩, rfl⟩


/-- A nested call replaces the link with 12. Popping the caller's frame
restores 4 and the release mask changes byte 8 before a second push. -/
example :
    let s : State := { gpr := fun _ => 0, sp := 16, mem := fun _ => 0, rd := [], wr := [] }
    ∃ b xs, Consumes (.call "outer" (.frame (.push .x30)
        (.call "inner" (.block [])) (.pop .x30))) s [.addr 0, .addr 0] b xs ∧
      b.gpr .x30 = 4 ∧ (b.mem.write 0 8 12) 8 = 42 := by
  intro s
  let outer := { s with gpr := fun (r : Reg) => if r = Reg.x30 then 4 else 0 }
  let saved := { outer with sp := 0, mem := s.mem.write 0 8 4, wr := [⟨0, 16⟩] }
  let inner := { saved with
    gpr := fun (r : Reg) => if r = Reg.x30 then 12 else 0,
    unknowns := supply [0, 0, 1, 42] (fun _ => 0) }
  let b := { inner.write .x .x30 (inner.mem.read 0 8) with
    sp := 16, wr := [], unknowns := fun i => inner.unknowns (i + 4),
    mem := lose inner.mem 0 16 inner.unknowns }
  have first (tail : Inputs) : call { s with unknowns := supply [4,0,0,0] tail } =
      some { outer with unknowns := tail } := by
    simp only [call, Option.some.injEq]
    congr 1
    · funext r; cases r <;> rfl
    all_goals simp [supply, outer, s]
  have second (tail : Inputs) : call { saved with unknowns := supply [12,0,0,0] tail } =
      some { inner with unknowns := tail } := by
    simp only [call, Option.some.injEq]
    congr 1
    · funext r; cases r <;> rfl
    all_goals simp [supply, outer, inner, saved, s]
  have empty : Consumes (.block []) inner [] inner [] := by
    intro tail
    rw [show supply [] tail = tail by funext i; simp [supply]]
    exact .block rfl
  have nested := Consumes.call "inner" second empty rfl
  obtain ⟨ys, frame⟩ := Consumes.frame (s := outer) (i := .push .x30) (j := .pop .x30)
    (saved := saved) (b := inner) (out := b) (by simp [push, outer, saved, s]) nested (by simp [pop, saved, inner, b])
  have lr : b.gpr .x30 = 4 := by decide +kernel
  have reuse : (b.mem.write 0 8 12) 8 = 42 := by decide +kernel
  have trace : addrs (.push .x30) outer = [0] := by decide +kernel
  rw [trace] at frame
  exact ⟨b, _, Consumes.call "outer" first frame lr, lr, reuse⟩

end ArmPilot
