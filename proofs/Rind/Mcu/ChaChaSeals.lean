module
public import Rind.Mcu.ChaCha20Poly1305
public import Rind.Mcu.ChaChaState
public import Rind.Mcu.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# What the ChaCha20-Poly1305 API runs on 32-bit microcontrollers

`ChaCha20Poly1305Api`'s theorems take `SealsAad` and `OpensAad`. Here both hold
for any parts of associated data and any message length: one part or none
through `low::generic::chacha20poly1305`, and more through `ChaChaState`'s
separate passes. Both hash with the 26-bit Poly1305, which counts no total.
-/

namespace rind.mcu

/-- `Seals` from the portable glue. -/
theorem seals (he : ∃ e, low.entry.Entry.new_secret = ok e) (aad : Slice U8) (len : Nat) : Seals aad len :=
  ⟨he, fun _ key nonce inout _ _ => chacha20poly1305.seal_spec key nonce aad inout⟩

/-- `Opens`, as `seals`. -/
theorem opens (he : ∃ e, low.entry.Entry.new_secret = ok e) (hheld : low.entry.Entry.assert_held = ok ())
    (aad : Slice U8) (len : Nat) : Opens aad len :=
  ⟨he, fun _ key nonce inout tag _ _ =>
    WP.spec_mono (chacha20poly1305.open_spec hheld key nonce aad inout tag) fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩⟩

theorem seals_aad (he : ∃ e, low.entry.Entry.new_secret = ok e) (aad : Slice (Slice U8)) (len : Nat) :
    SealsAad aad len :=
  ⟨he, fun _ s _ => seals he s len, fun _ g nonce inout tag hl => by
    subst hl
    exact seal_parts_spec ⟨he⟩ g nonce aad inout tag⟩

theorem opens_aad (he : ∃ e, low.entry.Entry.new_secret = ok e) (hheld : low.entry.Entry.assert_held = ok ())
    (aad : Slice (Slice U8)) (len : Nat) : OpensAad aad len :=
  ⟨he, fun _ s _ => opens he hheld s len, fun _ g nonce inout tag hl => by
    subst hl
    exact open_parts_spec ⟨he⟩ hheld g nonce aad inout tag⟩

end rind.mcu
