module
import all ArmPilot.Scope
public import Rind.Aarch64.RindRoutines
public import Rind.Aarch64.AesCtr8

/-! # AES-CTR by eight from the linked entry through RET -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64 rind.aarch64.aesBlock rind.aarch64.taint

variable {im : Image} {p : Addr}

/-- Some round keys and chunk count meet the kernel's precondition. -/
def AesCtr8Pre (n : Nat) (s : State) : Prop := ∃ rk count, Ctr8Pre n rk count s

/-- The registry entry of the `n`-round kernel. -/
def aesCtr8Proven : Nat → Proven
  | 10 => proven[15]
  | 12 => proven[16]
  | _ => proven[17]

private theorem aesCtr8_proven (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    aesCtr8Proven n ∈ proven ∧ (aesCtr8Proven n).prog = AesBlock.ctr8 n ∧
      callFree (aesCtr8Proven n).prog ∧ (aesCtr8Proven n).path ∉ pending ∧
      placed (aesCtr8Proven n).prog := by
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨List.getElem_mem _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem aesCtr8_preservesX30 (n : Nat) : PreservesX30 (AesBlock.ctr8 n) (AesCtr8Pre n) := by
  intro s t u ⟨_, _, pre⟩ run
  obtain ⟨_, _, correct, post⟩ := ctr8_correct pre
  rw [(run.det correct).2]
  exact post.frame.gpr .x30 (by decide)

theorem aesCtr8_returned (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (h : LoadedCode im (AesBlock.ctr8 n) p) : Returned im (AesBlock.ctr8 n) p (AesCtr8Pre n) := by
  obtain ⟨mem, prog, flat, ready, fits⟩ := aesCtr8_proven n hn
  have := proven_loaded (Pre := AesCtr8Pre n) mem flat ready fits (prog ▸ h)
    (prog ▸ aesCtr8_preservesX30 n)
  rwa [prog] at this

theorem aesCtr8 (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) (h : LoadedCode im (AesBlock.ctr8 n) p) :
    ReturnedConstant im (AesBlock.ctr8 n) p (AesCtr8Pre n) (Agree [] ⟨15, false⟩) :=
  (aesCtr8_returned n hn h).constant fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ pub e e' =>
    ctr8_constant_time n hn s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial pub e e'

/-- Each call XORs its own keystream into its own chunks, with the memory and
register guarantees. Both machines' own word-by-word runs fetch the same PCs
and append the same data addresses. -/
theorem aesCtr8Sail {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) {rk rk' : List (BitVec 128)}
    {count count' : Nat} {a b : Machine} {s u : State} (h : LoadedCode im (AesBlock.ctr8 n) a.pc)
    (pc : b.pc = a.pc) (pre : Ctr8Pre n rk count s) (other : Ctr8Pre n rk' count' u)
    (pub : Agree [] ⟨15, false⟩ s u) (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (Ctr8Post n rk count s) (Ctr8Post n rk' count' u) := by
  obtain ⟨v, _, run, post⟩ := ctr8_correct pre
  obtain ⟨w, _, run', post'⟩ := ctr8_correct other
  obtain ⟨pcs, data, x, y, path, path', rv, rw, lr, lr', log, log'⟩ :=
    aesCtr8 n hn (im := im.direct) ⟨h.plain, h.address⟩ ⟨rk, count, pre⟩ ⟨rk', count', other⟩ pub
      run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, x, y, v, w, path.run, path'.run, rv, rw, post, post', lr, lr', log, log'⟩

end ArmPilot.Routine

