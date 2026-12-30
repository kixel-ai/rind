module
public import Rind.Armv7.ChaCha20Poly1305
public import Rind.Armv7.ChaChaState
public import Rind.Armv7.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# What the ChaCha20-Poly1305 API runs on armv7

`ChaCha20Poly1305Api`'s theorems take `SealsAad` and `OpensAad`. One part of
associated data or none runs `low::generic::chacha20poly1305`, whose Poly1305
is HACL*'s without NEON, so the part, the message and its 200-byte state must
fit one 32-bit address space, which they cannot fail to and the contracts'
fields ask. More parts run `ChaChaState`'s separate passes, whose Poly1305 has
no such limit.
-/

namespace rind.armv7
open rind.armv7.chacha20

/-- Sealing, for every length. -/
theorem seals_aad (runs : RunsCipher) (aad : Slice (Slice U8)) (len : Nat) : SealsAad aad len :=
  ⟨runs.1, fun _ hfit s hs => ⟨runs.1, fun _ key nonce inout hl _ => by
      obtain ⟨_, _, ho⟩ := runs
      exact chacha20poly1305.seal_spec key nonce s inout ho
        (chacha20poly1305.macData_fits _ _ (by rw [Slice.length, hs, hl]; exact hfit))⟩,
    fun _ hlen g nonce inout tag hl => by
      subst hl
      exact seal_parts_spec runs.2 runs g nonce aad inout hlen tag⟩

/-- Opening, as `seals_aad`. -/
theorem opens_aad (runs : RunsCipher) (hheld : low.entry.Entry.assert_held = ok ())
    (aad : Slice (Slice U8)) (len : Nat) : OpensAad aad len :=
  ⟨runs.1, fun _ hfit s hs => ⟨runs.1, fun _ key nonce inout tag hl _ => by
      obtain ⟨_, _, ho⟩ := runs
      exact WP.spec_mono (chacha20poly1305.open_spec hheld key nonce s inout tag ho
        (chacha20poly1305.macData_fits _ _ (by rw [Slice.length, hs, hl]; exact hfit)))
        fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩⟩,
    fun _ hlen g nonce inout tag hl => by
      subst hl
      exact open_parts_spec runs.2 runs hheld g nonce aad inout hlen tag⟩

end rind.armv7
