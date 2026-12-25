import Rind.X86_64.ChaCha20Ssse3Proof
import Rind.X86_64.ChaCha20Ssse3Binding
import Rind.X86_64.ChaCha20Poly1305Correct
import Rind.X86_64.OnePassBinding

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

namespace OnePassTest
open Rind.X86_64.ChaCha20Poly1305 rind.x86_64.chacha20poly1305asm

theorem sealed :
    (∀ s, Entry.Pre s → ∃ t u, VG.Exec Rind.X86_64.isa sealAvx2 s t u ∧ Entry.Post true s u) ∧
      VG.ConstantTime Rind.X86_64.isa Entry.Pre Pub sealAvx2 ∧ ∃ s, Entry.Pre s := seal_avx2_correct

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-output.lean"
  "Rind.X86_64.OnePassBinding" "rejected"
  "rind::low::x86_64::chacha20poly1305::seal_avx2"
  OnePassTest.sealed rind.x86_64.onePass.sealAvx2 nonce
  (rind.x86_64.onePass.binding rind.x86_64.onePass.Avx .rdi .rsi .rdx .rcx .r8 .r9 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/nonscalar.lean"
  "Rind.X86_64.OnePassBinding" "rejected"
  "rind::low::x86_64::chacha20poly1305::seal_avx2"
  OnePassTest.sealed rind.x86_64.onePass.sealAvx2 _
  (rind.x86_64.onePass.binding rind.x86_64.onePass.Avx .rdi .rsi .rdx .rcx .r8 .r9 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-offset.lean"
  "Rind.X86_64.OnePassBinding" "rejected"
  "rind::low::x86_64::chacha20poly1305::seal_avx2"
  OnePassTest.sealed rind.x86_64.onePass.sealAvx2 msg
  (rind.x86_64.onePass.binding rind.x86_64.onePass.Avx .rdi .rsi .rdx .rcx .r8 .r9 32 40)

end OnePassTest
