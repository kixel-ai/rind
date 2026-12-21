module
import all ArmPilot.Scope
public import Rind.Aarch64.RindRoutines
public import Rind.Aarch64.AesCbc

/-! # AES-CBC encryption from the linked entry through RET -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64 rind.aarch64.aesBlock rind.aarch64.taint

variable {im : Image} {p : Addr}

/-- The IV, round keys, input and count meet the kernel's precondition. -/
def AesCbcEncPre (n : Nat) (s : State) : Prop := ∃ (args : Cbc) (count : Nat), args.n = n ∧ CbcPre args count s

/-- The registry entry of the `n`-round kernel. -/
def aesCbcEncProven : Nat → Proven
  | 10 => proven[18]
  | 12 => proven[19]
  | _ => proven[20]

private theorem aesCbcEnc_proven (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    aesCbcEncProven n ∈ proven ∧ (aesCbcEncProven n).prog = AesBlock.cbcEnc n ∧
      callFree (aesCbcEncProven n).prog ∧ (aesCbcEncProven n).path ∉ pending ∧
      placed (aesCbcEncProven n).prog := by
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨List.getElem_mem _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem aesCbcEnc_preservesX30 (n : Nat) : PreservesX30 (AesBlock.cbcEnc n) (AesCbcEncPre n) := by
  intro s t u ⟨args, _, eq, pre⟩ run
  subst n
  obtain ⟨_, _, correct, post⟩ := cbcEnc_correct pre
  rw [(run.det correct).2]
  exact post.frame.gpr .x30 (by decide)

theorem aesCbcEnc_returned (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (h : LoadedCode im (AesBlock.cbcEnc n) p) : Returned im (AesBlock.cbcEnc n) p (AesCbcEncPre n) := by
  obtain ⟨mem, prog, flat, ready, fits⟩ := aesCbcEnc_proven n hn
  have := proven_loaded (Pre := AesCbcEncPre n) mem flat ready fits (prog ▸ h)
    (prog ▸ aesCbcEnc_preservesX30 n)
  rwa [prog] at this

theorem aesCbcEnc (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) (h : LoadedCode im (AesBlock.cbcEnc n) p) :
    ReturnedConstant im (AesBlock.cbcEnc n) p (AesCbcEncPre n) (Agree [] ⟨15, false⟩) :=
  (aesCbcEnc_returned n hn h).constant fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ pub e e' =>
    cbcEnc_constant_time n hn s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial pub e e'

/-- Both calls return with their own CBC ciphertext, fetching the same
instructions and touching the same addresses, including for empty slices. -/
theorem aesCbcEncSail {x y : Cbc} {count count' : Nat} {a b : Machine} {s u : State}
    (h : LoadedCode im (AesBlock.cbcEnc x.n) a.pc) (pc : b.pc = a.pc) (same : y.n = x.n)
    (pre : CbcPre x count s) (other : CbcPre y count' u)
    (pub : Agree [] ⟨15, false⟩ s u) (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (CbcPost false x count s) (CbcPost false y count' u) := by
  obtain ⟨v, _, run, post⟩ := cbcEnc_correct pre
  obtain ⟨w, _, run', post'⟩ := cbcEnc_correct other
  rw [same] at run'
  obtain ⟨pcs, data, m, m', path, path', rv, rw, lr, lr', log, log'⟩ :=
    aesCbcEnc x.n pre.rounds (im := im.direct) ⟨h.plain, h.address⟩ ⟨x, count, rfl, pre⟩
      ⟨y, count', same, other⟩ pub run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, m, m', v, w, path.run, path'.run, rv, rw, post, post', lr, lr', log, log'⟩

end ArmPilot.Routine
