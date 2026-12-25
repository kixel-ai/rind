module
public import Trial.Vector
@[expose] public section

/-! The rounds of SHA-1 and SHA-256. -/

namespace Trial
open Armv9
set_option maxHeartbeats 1000000
set_option autoImplicit true

/-- `n` steps of the slice's round. -/
def rounds (step : Nat → γ → γ) (c : γ) : Nat → γ
  | 0 => c
  | n + 1 => step n (rounds step c n)

/-- Rotation, as the slice's rounds write it. -/
theorem rolLeft [Hooks] (x : BitVec w) (k : Nat) (h : k < w) (pos : 0 < k) :
    Functions.ROL x k = (Pure.pure (x.rotateLeft k) : Armv9.SailM _) := by
  have e : ((w : Int) - k).nat! = w - k := by rw [nat!_eq (by omega)]; omega
  unfold Functions.ROL
  rw [assert_pure (by simp [Sail.BitVec.length]; omega)]
  simp only [pure_bind, Sail.BitVec.length, e, ror _ _ (show 0 < w by omega)]
  rw [ite_eq_right (by simp; omega)]
  refine congrArg Pure.pure ?_
  simp only [ArmPilot.ROR, BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, show Nat.mod (w - k) w = w - k from Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_right (by simp; omega), BitVec.or_comm, show w - (w - k) = k by omega]
theorem rol5 [Hooks] (x : BitVec 32) : Functions.ROL x 5 = (Pure.pure (x.rotateLeft 5) : Armv9.SailM _) := rolLeft x 5 (by decide) (by decide)
theorem rol30 [Hooks] (x : BitVec 32) : Functions.ROL x 30 = (Pure.pure (x.rotateLeft 30) : Armv9.SailM _) := rolLeft x 30 (by decide) (by decide)
theorem rolWord [Hooks] (x : BitVec 160) : Functions.ROL x 32 = (Pure.pure (x.rotateLeft 32) : Armv9.SailM _) := rolLeft x 32 (by decide) (by decide)
theorem rolWord' [Hooks] (x : BitVec 256) : Functions.ROL x 32 = (Pure.pure (x.rotateLeft 32) : Armv9.SailM _) := rolLeft x 32 (by decide) (by decide)

/-- Sail's loop whose every step is a round of the slice. -/
theorem Refines.rounds [Hooks] [Cpu] {f : Int → β → Armv9.SailM (ForInStep β)} {K : Int} (k : Nat) (step : Nat → γ → γ) (view : β → γ) {s : β}
    {p : β → Armv9.SailM δ} {R : δ → ε → Prop} {q : ArmPilot.SailM ε} (hK : K = (k : Int) - 1)
    (body : ∀ i : Nat, i < k → ∀ s, Reports (f i s) fun r => ∃ s', r = .yield s' ∧ view s' = step i (view s))
    (done : ∀ s', view s' = Trial.rounds step (view s) k → Refines R (p s') q) :
    Refines R (forIn ({ start := 0, stop := K, step := 1, step_pos := ne } : Sail.IntRange) s f >>= p) q := by
  rw [Trial.loop _ k hK]
  refine Refines.loop (fun i s' => view s' = Trial.rounds step (view s) i) rfl ?_ done
  intro i hi s' h
  refine (body i hi s').mono ?_
  rintro _ _ ⟨s'', rfl, e⟩
  exact ⟨s'', rfl, by rw [e, h]; rfl⟩

variable [Hooks] [El0]

/-- One round of SHA-1, whichever function `F` it uses. -/
theorem sha1Round {F f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32} (same : F = f) (w : BitVec 128) {i : Nat} (hi : i < 4)
    (s : BitVec 32 × BitVec 128 × BitVec 32) : Reports (do
      let a ← Functions.ROL (s.2.1.extractLsb' 0 32) 5
      let b ← Functions.Elem_read w i 32
      let c ← Functions.ROL (s.2.1.extractLsb' 32 32) 30
      let d ← Functions.ROL (s.2.2 + a + F (s.2.1.extractLsb' 32 32) (s.2.1.extractLsb' 64 32) (s.2.1.extractLsb' 96 32) + b ++
        Sail.BitVec.updateSubrange' s.2.1 32 32 c) 32
      Pure.pure (ForInStep.yield (F (s.2.1.extractLsb' 32 32) (s.2.1.extractLsb' 64 32) (s.2.1.extractLsb' 96 32), d.extractLsb' 0 128, d.extractLsb' 128 32)))
    fun r => ∃ s', r = .yield s' ∧ (s'.2.2, s'.2.1) = ArmPilot.round1 f (w.extractLsb' (i * 32) 32) (s.2.2, s.2.1) := by
  subst same
  have read : Functions.Elem_read w i 32 = (Pure.pure (w.extractLsb' (i * 32) 32) : Armv9.SailM _) := elem_read w i 32 (by omega) (by decide)
  rw [read]
  simp only [rol5, rol30, rolWord, pure_bind, replace]
  exact Refines.pure ⟨_, rfl, rfl⟩

/-- The three SHA-1 hash instructions. -/
scoped macro "sha1" f:term : tactic => `(tactic| (
  heads; go
  refine Refines.rounds 4 (fun i => ArmPilot.round1 $f (BitVec.extractLsb' (i * 32) 32 ‹BitVec 128›)) (fun s => (s.2.2, s.2.1)) rfl ?_ ?_
  · intro i hi s; widths; exact sha1Round rfl _ hi s
  · intro s e; exact V_set' ‹_› (by simp) (congrArg Prod.snd e)))

theorem sha1cExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose d m n) := by
  sha1 ArmPilot.SHAchoose

theorem sha1mExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority d m n) := by
  sha1 ArmPilot.SHAmajority

theorem sha1pExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity d m n) := by
  sha1 ArmPilot.SHAparity

omit [Hooks] [El0] in
theorem sigma0 (x : BitVec 32) : Functions.SHAhashSIGMA0 x = ArmPilot.SHAhashSIGMA0 x := by
  simp only [Functions.SHAhashSIGMA0, ArmPilot.SHAhashSIGMA0, ror _ _ (show 0 < 32 by decide)]
omit [Hooks] [El0] in
theorem sigma1 (x : BitVec 32) : Functions.SHAhashSIGMA1 x = ArmPilot.SHAhashSIGMA1 x := by
  simp only [Functions.SHAhashSIGMA1, ArmPilot.SHAhashSIGMA1, ror _ _ (show 0 < 32 by decide)]

theorem sha256hash (x y w : BitVec 128) (p : Bool) :
    Refines Eq (Functions.SHA256hash x y w p) (ArmPilot.SHA256hash x y w p) := by
  cases p <;> (
    heads; go
    refine Refines.rounds 4 (fun i => ArmPilot.round256 (w.extractLsb' (i * 32) 32)) (fun s => s.2.2.2) rfl ?_ ?_
    · intro i hi s
      have read : Functions.Elem_read w i 32 = (Pure.pure (w.extractLsb' (i * 32) 32) : Armv9.SailM _) := elem_read w i 32 (by omega) (by decide)
      simp only [read, rolWord', pure_bind, Sail.BitVec.updateSubrange, replace, sigma0, sigma1]
      exact Refines.pure ⟨_, rfl, rfl⟩
    · intro s e; first | exact Refines.pure (congrArg Prod.fst e) | exact Refines.pure (congrArg Prod.snd e))

macro_rules | `(tactic| go1) => `(tactic| (with_reducible refine Refines.bind (sha256hash _ _ _ _) ?_; intro _ _ e; subst e))

theorem sha256hExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash d m n p)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash d m n p) := by
  cases p <;> (heads; go)

/-- A loop over the four words of a register. -/
theorem V_setWords {f : Int → β → Armv9.SailM (ForInStep β)} {g : Nat → BitVec 32} {result : β → BitVec 128} {s : β} {r : Nat} (hr : r ≤ 31)
    (body : ∀ i : Nat, i < 4 → ∀ s, Puts (f i s) result (result s) (i * 32) 32 (g i)) :
    Refines Eq (forIn ({ start := 0, stop := 3, step := 1, step_pos := ne } : Sail.IntRange) s f >>= fun s => Functions.V_set r 128 (result s))
      (ArmPilot.V_set r 128 (ArmPilot.lanes g 3)) := by
  rw [← BitVec.setWidth_eq (ArmPilot.lanes g 3)]
  exact V_setLanes (D := 128) (k := 4) (K := 4) (ne := ne) hr (by simp) rfl (by decide) rfl body

omit [Hooks] [El0] in
/-- A loop of two steps. -/
theorem twoSteps [Monad m] [LawfulMonad m] (f : Int → β → m (ForInStep β)) {a b : Int} (h : b = a + 1) :
    forIn ({ start := a, stop := b, step := 1, step_pos := ne } : Sail.IntRange) s f = (do
      match ← f a s with
      | .done s => pure s
      | .yield s => match ← f (a + 1) s with
        | .done s => pure s
        | .yield s => pure s) := by
  have v : Sail.IntRange.values { start := a, stop := b, step := 1, step_pos := ne } = [a, a + 1] := by
    subst h; simp [Sail.IntRange.values, show (a + 1 - a + 1 : Int).toNat = 2 by omega, List.range, List.range.loop]
  show forIn (Sail.IntRange.values _) s f = _
  rw [v]; simp only [List.forIn_cons, List.forIn_nil]
  refine bind_congr fun x => ?_
  cases x with
  | done => rfl
  | yield => exact bind_congr fun x => by cases x <;> rfl

omit [Hooks] [El0] in
theorem lowWords (v : BitVec 128) (a b : BitVec 32) :
    (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v 0 32 a) 32 32 b).extractLsb' 0 64 = b ++ a := by
  simp only [Sail.BitVec.updateSubrange']; bv_decide
omit [Hooks] [El0] in
theorem allWords (v : BitVec 128) (a b c d : BitVec 32) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v 0 32 a) 32 32 b) 64 32 c) 96 32 d = (d ++ c) ++ (b ++ a) := by
  simp only [Sail.BitVec.updateSubrange']; bv_decide

theorem sha256su0Exec (hd : d ≤ 31) (hn : n ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 d n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 d n) := by
  heads; go
  refine V_setWords ‹_› ?_; intro i _ s
  widths; step

theorem sha256su1Exec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 d m n) := by
  heads; go
  simp (disch := decide) only [twoSteps, show ∀ g : Nat → BitVec 32, ArmPilot.lanes g 1 = g 1 ++ g 0 from fun _ => rfl]
  widths
  simp (disch := decide) only [elem_read', elem_set', pure_bind]
  closed
  simp only [lowWords, allWords, ror _ _ (show 0 < 32 by decide)]
  exact V_set' ‹_› (by simp) rfl

/-- Hash instructions with a loop over words. -/
def isRounds : ArmPilot.Fields → Bool
  | .sha1c .. | .sha1m .. | .sha1p .. | .sha256h .. | .sha256h2 .. | .sha256su0 .. | .sha256su1 .. => true
  | _ => false

theorem roundForms : ∀ f, isRounds f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form skip by [sha1cExec, sha1mExec, sha1pExec, sha256hExec, sha256su0Exec, sha256su1Exec]
