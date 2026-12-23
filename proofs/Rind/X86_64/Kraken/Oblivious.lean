module
public import Rind.X86_64.Kraken.Compare
public import Rind.X86_64.Kraken.Keccak
public import Rind.X86_64.Kraken.Leakage
public import Rind.X86_64.Kraken.Rsa
public import Rind.X86_64.Kraken.Sha2
public import Rind.X86_64.Kraken.Zeroing
public import Rind.X86_64.Taint

/-!
# What the observer sees of a bound routine

The observer is unaudited, so these claims stay apart from `Grounded`.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

/-- The observer cannot tell apart two runs that agree on the public inputs,
wherever the linker puts the routine. -/
def Oblivious (N : Needs) (code : VG.Prog isa) (Pre : State → Prop) (Pub : State → State → Prop) : Prop :=
  ∀ (S : Site N (text code)) {s₁ s₂ k₁ k₂}, Enters S code s₁ k₁ → Enters S code s₂ k₂ →
    Pre s₁ → Pre s₂ → Pub s₁ s₂ → ∃ trace t₁ t₂,
      Observes S.program S.start S.stop k₁ t₁ trace ∧ Observes S.program S.start S.stop k₂ t₂ trace

theorem oblivious {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post Pub : State → State → Prop}
    (g : Grounded N code Pre Post) (noCL : code.all quiet = true) (free : code.calls = [])
    (ct : VG.ConstantTime isa Pre Pub code) : Oblivious N code Pre Pub := by
  intro S s₁ s₂ k₁ k₂ h₁ h₂ p₁ p₂ eq
  obtain ⟨_, t₁, e₁, _⟩ := g.source s₁ p₁
  obtain ⟨_, t₂, e₂, _⟩ := g.source s₂ p₂
  obtain ⟨trace, x, y⟩ := Text.constantTime g.runs S ct noCL free p₁ p₂ eq e₁ e₂ h₁.same h₂.same
    h₁.link h₂.link h₁.calm h₂.calm
  exact ⟨trace, t₁, t₂, x, y⟩

/-- info: 'Rind.X86_64.Ground.oblivious' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oblivious

namespace Zeroing
open taint

/-- A zeroing call's pointer and length are public. What it writes is zeros. -/
def Pub (s t : State) : Prop := s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi

theorem constantTime (avx : Bool) : VG.ConstantTime isa Pre Pub (Rind.X86_64.Zero.prog avx) := by
  have checked : (check [] (Rind.X86_64.Zero.prog avx) (taint.entry [.rdi, .rsi])).isSome = true := by
    cases avx <;> decide +kernel
  intro _ _ _ _ _ _ _ _ ⟨rdi, rsi⟩
  refine constantTime_of_regs checked _ _ _ _ _ _ trivial trivial ?_
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), fun _ hn => absurd hn (by simp)⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

end Zeroing

set_option maxRecDepth 100000

theorem zero_bytes_oblivious (avx : Bool) :
    Oblivious {} (Rind.X86_64.Zero.prog avx) Zeroing.Pre Zeroing.Pub :=
  oblivious (zero_bytes avx) (by cases avx <;> decide +kernel) (by cases avx <;> rfl) (Zeroing.constantTime avx)

theorem ct_compare_16_oblivious : Oblivious {} Compare.fixed compare.FixedPre fun _ _ => True :=
  oblivious ct_compare_16 (by decide +kernel) rfl compare.ct_compare_16_correct.2.1

theorem ct_compare_bytes_oblivious : Oblivious {} Compare.bytes compare.Pre compare.Pub :=
  oblivious ct_compare_bytes (by decide +kernel) rfl compare.ct_compare_bytes_correct.2.1

theorem bn_mul_mont_nohw_oblivious : Oblivious { stack := true } MontNohw.prog montNohw.Pre mul4x.Pub :=
  oblivious bn_mul_mont_nohw (by decide +kernel) rfl montNohw.bn_mul_mont_nohw_correct.2.1

theorem rsaz_1024_norm2red_avx2_oblivious :
    Oblivious {} RsazNorm2Red.prog rsaz_norm2red.PreAny rsaz_norm2red.Pub :=
  oblivious rsaz_1024_norm2red_avx2 (by decide +kernel) rfl rsaz_norm2red.constant_time

theorem rsaz_1024_red2norm_avx2_oblivious :
    Oblivious {} RsazRed2Norm.prog rsaz_red2norm.PreAny rsaz_red2norm.Pub :=
  oblivious rsaz_1024_red2norm_avx2 (by decide +kernel) rfl rsaz_red2norm.constant_time

theorem keccak4x_permute_oblivious :
    Oblivious { stack := true } KeccakPermute.prog keccakPermute.Pre keccakPermute.Public :=
  oblivious keccak4x_permute (by decide +kernel) rfl keccakPermute.permute_correct.2.1

theorem sha256_block_data_order_nohw_oblivious :
    Oblivious { symbols := ["K256"], stack := true } (Sha2.prog .scalar256)
      (sha2asm.Pre .scalar256) (sha2asm.Pub .scalar256) :=
  oblivious sha256_block_data_order_nohw (by decide +kernel) rfl sha2asm.sha256_block_data_order_nohw_correct.2.1

theorem sha256x8_compress_oblivious : Oblivious { stack := true } Sha256x8.prog sha256x8.Pre sha256x8.Public :=
  oblivious sha256x8_compress (by decide +kernel) rfl sha256x8.compress_correct.2.1

theorem sha512_block_data_order_nohw_oblivious :
    Oblivious { symbols := ["K512"], stack := true } (Sha2.prog .scalar512)
      (sha2asm.Pre .scalar512) (sha2asm.Pub .scalar512) :=
  oblivious sha512_block_data_order_nohw (by decide +kernel) rfl sha2asm.sha512_block_data_order_nohw_correct.2.1

end Rind.X86_64.Ground
