module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.RsazSqr
@[expose] public section

open VG VG.X86_64 Rind.X86_64 Rind.X86_64.RsazSqr rind.x86_64.taint

/-!
# Constant-time trace for `rsaz_1024_sqr_avx2`

Only the pointers, stack address and repetition count are public. Both
the input limbs and Montgomery factor may vary between runs. The static
mask is embedded in the RIP-relative instruction model.
-/

namespace rind.x86_64.rsaz_sqr

/-- Addresses and repetition count at entry. -/
def Pub (s₁ s₂ : Rind.X86_64.State) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧
  s₁.vg.gpr .rdx = s₂.vg.gpr .rdx ∧ s₁.vg.gpr .r8 = s₂.vg.gpr .r8 ∧
  s₁.vg.gpr .rsp = s₂.vg.gpr .rsp

def start := entry [.rdi, .rsi, .rdx, .r8, .rsp]

theorem agree_of_pub {s₁ s₂ : Rind.X86_64.State} (h : Pub s₁ s₂) :
    Agree [] start s₁ s₂ := by
  obtain ⟨hdi, hsi, hdx, h8, hsp⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), by simp⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check_prog : (check [] prog start).isSome = true := by
  decide +kernel

/-- The square's branch and address trace depends only on its public inputs. -/
theorem constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Pub prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_prog
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree_of_pub hp) e₁ e₂

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.constant_time
