import Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import Rind.Aarch64.VgAeadAudit
import Rind.Aarch64.VgStreamAudit
import Rind.VgAvxIfma

/-! Check the same definitional equality the generated Source requires.
Each positive control uses the same proof as the rejected variants. -/

open VG rind.vg.aarch64

example : Cosim.Progs.aarch64Routines.lookup "vg_chacha20_poly1305_seal_sve2" =
    some vg_chacha20_poly1305_seal_sve2.code := by
  let symbol := "vg_chacha20_poly1305_seal_sve2"
  let code := vg_chacha20_poly1305_seal_sve2.code
  let swapped := [(symbol, Cosim.Progs.chacha20Poly1305OpenSve2)]
  fail_if_success have : ([] : List (String × Prog AArch64.isa)).lookup symbol = some code := rfl
  fail_if_success have : swapped.lookup symbol = some code := rfl
  rfl

-- X25519 changes the program as well as the encoding.
example : AvxIfma.vexRoutines.lookup "vg_x25519_exchange_ifma" =
    some rind.vg.x86_64.vexExchange.code := by
  let symbol := "vg_x25519_exchange_ifma"
  let code := rind.vg.x86_64.vexExchange.code
  fail_if_success have : Cosim.ProgsX86_64.x86_64Routines.lookup symbol = some code := rfl
  rfl

-- Keep the registered execution tied to its exact program, layout and result.
open rind.aarch64 in
example : seal_sve2_exec := by
  let claim := fun code stack (post : AArch64.isa.State → AArch64.isa.State → Prop) =>
    ∀ s, (rind.leakage.sealContract AArch64.abi stack).pre s → ∃ tr u,
      Exec AArch64.isa code s tr u ∧ AArch64.abiPreserved s u ∧ post s u
  let sealPost := (Spec.ChaCha20Poly1305.sealContract AArch64.abi 1280).post
  let wrong := (Spec.ChaCha20Poly1305.openZeroContract AArch64.abi 1312).post
  fail_if_success have : claim seal_neon_code 1280 sealPost := aeadRuns.seal_sve2
  fail_if_success have : claim seal_sve2_code 0 sealPost := aeadRuns.seal_sve2
  fail_if_success have : claim seal_sve2_code 1280 wrong := aeadRuns.seal_sve2
  exact (show claim seal_sve2_code 1280 sealPost from aeadRuns.seal_sve2)

open rind.aarch64 in
example : chacha20_apply_neon_exec := by
  let claim := fun code (post : AArch64.isa.State → AArch64.isa.State → Prop) =>
    ∀ s, (rind.leakage.chacha20ApplyContract AArch64.abi 0).pre s → ∃ tr u,
      Exec AArch64.isa code s tr u ∧ AArch64.abiPreserved s u ∧ post s u
  let applyPost := (Spec.ChaCha20.applyContract AArch64.abi 0).post
  let wrong := (Spec.ChaCha20.setNonceContract AArch64.abi 0).post
  fail_if_success have : claim chacha20_apply_sve2_code applyPost := streamRuns.apply_neon
  fail_if_success have : claim chacha20_apply_neon_code wrong := streamRuns.apply_neon
  exact (show claim chacha20_apply_neon_code applyPost from streamRuns.apply_neon)
