import Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import Rind.VgAvxIfma

/-! Check the same definitional equality the generated Source requires.
Each positive control uses the same proof as the rejected variants. -/

open VG rind.vg.aarch64

example : Cosim.Progs.aarch64Routines.lookup "vg_chacha20_poly1305_seal_sve2" =
    some vg_chacha20_poly1305_seal_sve2.code := by
  let name := "vg_chacha20_poly1305_seal_sve2"
  let code := vg_chacha20_poly1305_seal_sve2.code
  let swapped := [(name, Cosim.Progs.chacha20Poly1305OpenSve2)]
  fail_if_success have : ([] : List (String × Prog AArch64.isa)).lookup name = some code := rfl
  fail_if_success have : swapped.lookup name = some code := rfl
  rfl

-- X25519 changes the program as well as the encoding.
example : AvxIfma.vexRoutines.lookup "vg_x25519_exchange_ifma" =
    some rind.vg.x86_64.vexExchange.code := by
  let name := "vg_x25519_exchange_ifma"
  let code := rind.vg.x86_64.vexExchange.code
  fail_if_success have : Cosim.ProgsX86_64.x86_64Routines.lookup name = some code := rfl
  rfl
