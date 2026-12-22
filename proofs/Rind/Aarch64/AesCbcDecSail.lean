module
import all ArmPilot.Scope
public import Rind.Aarch64.RindRoutines
public import Rind.Aarch64.AesCbc
public import Rind.Aarch64.AesBlockSail

/-! # AES-CBC decryption from the linked entry through RET -/

@[expose] public section
namespace ArmPilot.Routine
open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.aarch64.aesBlock rind.aarch64.taint

variable {im : Image} {p : Addr}

def AesCbcDecPre (n : Nat) (s : S) : Prop :=
  ∃ (args : Cbc) (count : Nat), args.n = n ∧ CbcPre args count s

def aesCbcDecProven : Nat → Proven
  | 10 => proven[21]
  | 12 => proven[22]
  | _ => proven[23]

private theorem aesCbcDec_proven (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    aesCbcDecProven n ∈ proven ∧ (aesCbcDecProven n).prog = AesBlock.cbcDec n ∧
      callFree (aesCbcDecProven n).prog ∧ (aesCbcDecProven n).path ∉ pending ∧
      placed (aesCbcDecProven n).prog := by
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨List.getElem_mem _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem aesCbcDec_preservesX30 (n : Nat) : PreservesX30 (AesBlock.cbcDec n) (AesCbcDecPre n) := by
  intro s t u ⟨args, _, eq, pre⟩ run
  subst n
  obtain ⟨_, _, canonical, post⟩ := cbcDec_correct pre
  rw [(run.det canonical).2]
  exact post.frame.gpr .x30 (by decide)

theorem aesCbcDec_returned (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (h : LoadedCode im (AesBlock.cbcDec n) p) : Returned im (AesBlock.cbcDec n) p (AesCbcDecPre n) := by
  obtain ⟨mem, prog, flat, ready, fits⟩ := aesCbcDec_proven n hn
  have := proven_loaded (Pre := AesCbcDecPre n) mem flat ready fits (prog ▸ h)
    (prog ▸ aesCbcDec_preservesX30 n)
  rwa [prog] at this

theorem aesCbcDec (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (h : LoadedCode im (AesBlock.cbcDec n) p) :
    ReturnedConstant im (AesBlock.cbcDec n) p (AesCbcDecPre n) (Agree [] ⟨15, false⟩) :=
  (aesCbcDec_returned n hn h).constant fun s₁ s₂ t₁ t₂ s₁' s₂' pre pre' pub e e' =>
    cbcDec_constant_time n hn s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial pub e e'

theorem aesCbcDecSail {x y : Cbc} {count count' : Nat} {a b : Machine} {s u : S}
    (h : LoadedCode im (AesBlock.cbcDec x.n) a.pc) (pc : b.pc = a.pc) (same : y.n = x.n)
    (pre : CbcPre x count s) (other : CbcPre y count' u)
    (pub : Agree [] ⟨15, false⟩ s u) (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (CbcPost true x count s) (CbcPost true y count' u) := by
  obtain ⟨v, _, run, post⟩ := cbcDec_correct pre
  obtain ⟨w, _, run', post'⟩ := cbcDec_correct other
  rw [same] at run'
  obtain ⟨pcs, data, m, m', path, path', rv, rw, lr, lr', log, log'⟩ :=
    aesCbcDec x.n pre.rounds (im := im.direct) ⟨h.plain, h.address⟩
      ⟨x, count, rfl, pre⟩ ⟨y, count', same, other⟩ pub run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, m, m', v, w, path.run, path'.run, rv, rw, post, post', lr, lr', log, log'⟩

end ArmPilot.Routine
