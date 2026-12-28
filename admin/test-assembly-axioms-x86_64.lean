import RindIsa.Proven.X86_64.ChaCha20
import Rind.X86_64.ChaCha20Ssse3Proof
import Rind.X86_64.ChaCha20Ssse3Binding

namespace GraphTest
open Rind.X86_64.ChaCha20Ssse3
open rind.x86_64.chacha20ssse3

/-- Even a checked trace proof and witness cannot justify starting at the exit. -/
theorem skippedEntry :
    (∀ s, rind.x86_64.chacha20ssse3.Pre s → ∃ t u, Run none s t u ∧ True) ∧
      GraphCT rind.x86_64.chacha20ssse3.Pre rind.x86_64.chacha20ssse3.Pub ∧
      ∃ s, rind.x86_64.chacha20ssse3.Pre s :=
  ⟨fun s _ => ⟨[], s, .stop, trivial⟩, chacha20_ctr32_ssse3_4x_correct.2⟩

#assembly_axiom "../.tmp/prove/assembly-axioms/skipped-entry.lean"
  "Rind.X86_64.ChaCha20Ssse3Binding" "rejected"
  "rind::low::x86_64::chacha20::chacha20_ctr32_ssse3_4x"
  GraphTest.skippedEntry rind.x86_64.chacha20ssse3.wrapperCall buffer
  (rind.x86_64.chacha20ssse3.binding .rdi .rsi .rdx .rcx .r8)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-source.lean"
  "Rind.X86_64.ChaCha20Ssse3Binding" "rejected"
  "rind::low::x86_64::chacha20::chacha20_ctr32_ssse3_4x"
  rind.x86_64.chacha20ssse3.chacha20_ctr32_ssse3_4x_correct rind.x86_64.chacha20ssse3.wrapperCall buffer
  (rind.x86_64.chacha20ssse3.binding .rdi .rdi .rdx .rcx .r8)

end GraphTest
