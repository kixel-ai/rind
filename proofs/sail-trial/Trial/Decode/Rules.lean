module
public import Trial.Table
public import Trial.Bits
@[expose] public section

/-! `dispatch` agrees with Sail's `__DecodeA64`: both test the same masks in the same order. -/
namespace Trial
open scoped Sail
open Armv9 Register
variable [Hooks]

/-- The extension whose presence each form's decoder asks about. -/
def needs : ArmPilot.Fields → Option Feature
  | .aesd .. | .aese .. | .aesimc .. | .aesmc .. => some .FEAT_AES
  | .pmull _ _ _ size _ => if size = 3#2 then some .FEAT_PMULL else none
  | .sha1c .. | .sha1h .. | .sha1m .. | .sha1p .. | .sha1su0 .. | .sha1su1 .. => some .FEAT_SHA1
  | .sha256h .. | .sha256h2 .. | .sha256su0 .. | .sha256su1 .. => some .FEAT_SHA256
  | .sha512h .. | .sha512h2 .. | .sha512su0 .. | .sha512su1 .. => some .FEAT_SHA512
  | .bcax .. | .eor3 .. | .rax1 .. | .xarD .. => some .FEAT_SHA3
  | .xar .. => some .FEAT_SVE2
  | _ => none
/-- `extended` says so of the word `w`. -/
def Listed (w : BitVec 32) (rows : List (BitVec 32 × BitVec 32 × Feature)) (g : Feature) : Prop := ∃ e ∈ rows, e.2.2 = g ∧ w &&& e.1 = e.2.1
omit [Hooks] in
theorem Listed.next (h : Listed w l g) : Listed w (a :: l) g := let ⟨e, i, r⟩ := h; ⟨e, .tail _ i, r⟩
theorem Supported.needs [Cpu] (h : Supported w) (l : needs f = some g → Listed w extended g) (n : needs f = some g) : Cpu.has g :=
  let ⟨e, i, r, c⟩ := l n; r ▸ h e i c

/-- When the slice selects `f`, Sail's `p` marks the clause as taken and runs `f`'s decoder. -/
def Decodes (w : BitVec 32) (p : Armv9.SailM Unit) (o : Option ArmPilot.Fields) : Prop :=
  ∀ f, o = some f → Fixed f ∧ (∀ g, needs f = some g → Listed w extended g) ∧ ∃ n, ∀ σ : State, σ.regs.get? .SEE = some (-1) → p σ = (writeReg SEE n >>= fun _ => sailRun f) σ

theorem Decodes.none : Decodes w p .none := by simp [Decodes]

/-- One clause of a group. The slice may narrow it, if it refuses the rest of the clause's words. -/
theorem Decodes.clause {c : Prop} [Decidable c] {g : Bool} {n : Int} (guard : c → g = true) (pos : 0 ≤ n)
    (hit : c → leaf = sailRun f) (fixed : c → Fixed f) (need : c → ∀ g, needs f = some g → Listed w extended g) (rest : g = true → ¬ c → o = .none) (miss : Decodes w p o) :
    Decodes w (readReg SEE >>= fun see => if (g && (see <b n)) = true then writeReg SEE n >>= fun _ => leaf else p)
      (if c then some f else o) := by
  have read (σ : State) (h : σ.regs.get? .SEE = some (-1)) : (readReg SEE : Armv9.SailM _) σ = .ok (-1) σ := by
    simp [readReg, Sail.PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h, Pure.pure, EStateM.pure]
  have run (σ : State) (h : σ.regs.get? .SEE = some (-1)) {k : Int → Armv9.SailM Unit} : (readReg SEE >>= k) σ = k (-1) σ := by
    simp [bind, EStateM.bind, read σ h]
  have lt : ((-1 : Int) <b n) = true := by simp; omega
  intro f' h
  split at h
  · next yes =>
    obtain rfl := Option.some.inj h
    refine ⟨fixed yes, need yes, n, fun σ hσ => ?_⟩
    rw [run σ hσ]
    simp [guard yes, lt, hit yes]
  · next no =>
    cases hg : g
    · obtain ⟨fixed, need, n, h⟩ := miss f' h
      exact ⟨fixed, need, n, fun σ hσ => by rw [run σ hσ, ← h σ hσ]; simp⟩
    · simp [rest hg no] at h

theorem Decodes.branch {g : Bool} (yes : g = true → Decodes w p o) (no : g ≠ true → Decodes w p' o) :
    Decodes w (if g = true then p else p') o := by
  split
  · exact yes ‹_›
  · exact no ‹_›

scoped macro "guard" : tactic => `(tactic| (simp only [Sail.BitVec.extractLsb]; bv_decide))
/-- No clause left in the chain has a word the hypotheses allow. -/
scoped macro "nothing" : tactic => `(tactic| ((repeat rw [ite_eq_right (by bv_decide)]); try rfl))
scoped macro "row" : tactic => `(tactic| repeat' first | exact ⟨_, .head _, rfl, by dsimp only; bv_decide⟩ | refine Listed.next ?_)
scoped macro "listed" : tactic => `(tactic| (intro _ _ h; first | (cases h; done) | (cases h; row) | (simp only [needs] at h; split at h <;> cases h; row)))
scoped macro "walk" : tactic => `(tactic| repeat' first
  | exact Decodes.none
  | refine Decodes.clause (by guard) (by decide) (fun _ => rfl) (fun _ => by simp only [Fixed] <;> bv_decide) (by listed)
      (by first | (intro _ _; exfalso; simp only [Sail.BitVec.extractLsb] at *; bv_decide)
                | (intros; simp only [Sail.BitVec.extractLsb] at *; nothing; done)) ?_
  | fail)
/-- Pass the groups before this one, then enter it. -/
scoped macro "enter" : tactic => `(tactic| (unfold ArmPilot.dispatch; (repeat rw [ite_eq_right (by bv_decide)]); rw [ite_eq_left (by bv_decide)]))

end Trial
