module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.Sha2
@[expose] public section

/-!
# SHA-2's straight-line address traces

At the beginning of a block the message and stack pointers are public.
The first sixteen rounds also set the round-constant pointer. Each pass
of the inner loop keeps all three public, including on the SSSE3 and AVX
paths which interleave the next schedule words with the current rounds.
The checker treats the entire contents of memory as secret. In particular
these facts do not assume equality of either the state or the message.

The comparison byte at the end of each pass, and the pointers reloaded
from the frame after the rounds, need separate value arguments.
-/

namespace rind.x86_64.sha2asm

open VG Rind.X86_64.Sha2 taint

def args : Taint := ⟨2^2 + 2^4 + 2^6 + 2^7, false, false, 0⟩
def input : Taint := ⟨2^4 + 2^6, false, false, 0⟩
def pointers : Taint := ⟨2^4 + 2^5 + 2^6, false, false, 0⟩

/-- Both traces coincide and the registers required by the next
straight-line fragment are still public. -/
def Preserves (p : Path) (code : List Rind.X86_64.Instr) (a b : Taint) : Prop :=
  ∀ {s₁ s₂ u₁ u₂ : Rind.X86_64.State} {t₁ t₂ : List Leak},
    Agree [p.name] a s₁ s₂ →
    execBlock Rind.X86_64.isa code s₁ = some (u₁, t₁) →
    execBlock Rind.X86_64.isa code s₂ = some (u₂, t₂) →
    t₁ = t₂ ∧ Agree [p.name] b u₁ u₂

theorem preserves {p : Path} {code : List Rind.X86_64.Instr} {a b : Taint}
    (h : ((check [p.name] (.block code) a).any b.le) = true) : Preserves p code a b := by
  intro s₁ s₂ u₁ u₂ t₁ t₂ ha h₁ h₂
  cases he : check [p.name] (.block code) a with
  | none => simp [he] at h
  | some c =>
    rw [he] at h
    obtain ⟨ht, hc⟩ := block_sound (a' := c) he ha h₁ h₂
    exact ⟨ht, hc.mono h⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem prologue_trace (p : Path) : Preserves p (prologue p) args input := by
  cases p <;> apply preserves <;> decide +kernel

theorem head_trace (p : Path) : Preserves p
    (if p = .scalar256 ∨ p = .scalar512 then scalarHead p else vectorHead p) input pointers := by
  cases p <;> apply preserves <;> decide +kernel

theorem pass_trace (p : Path) : Preserves p
    (if p = .scalar256 ∨ p = .scalar512 then scalarBody p else vectorBody p) pointers pointers := by
  cases p <;> apply preserves <;> decide +kernel

theorem drain_trace (p : Path) (hp : p = .ssse3 ∨ p = .avx) :
    Preserves p ((List.range 16).flatMap (vectorRound p)) pointers pointers := by
  rcases hp with rfl | rfl <;> apply preserves <;> decide +kernel

/-- From the reload of the public state pointer in rdi up to the
outer loop test. -/
theorem feed_trace (p : Path) :
    Preserves p (feedForward p).tail (input.set .rdi true) input := by
  cases p <;> apply preserves <;> decide +kernel

end rind.x86_64.sha2asm
