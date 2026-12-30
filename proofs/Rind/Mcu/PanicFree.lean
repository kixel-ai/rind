module
public import Rind.PanicFree
public import Rind.Mcu.ChaChaSeals
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Panic freedom for AEAD opening over the 26-bit Poly1305

It covers ChaCha20-Poly1305 with appended or
separate tags and XChaCha20-Poly1305 with appended tags. Each result follows
from `ChaCha20Poly1305Api.lean` and `ChaChaSeals.lean` under the entry checks.
-/

namespace rind.mcu

open rind.mcu.symmetric

theorem chacha20_poly1305_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (key : List (BitVec 8)) (k : ChaChaKey)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63) :
    PanicFree (aead.Key.open_in_place ChaCha k nonce aad in_out) :=
  .of_spec (chacha20_poly1305_open key k hk nonce aad in_out (opens_aad he hheld aad _) had)

theorem chacha20_poly1305_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (key : List (BitVec 8)) (k : ChaChaKey)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (tag : aead.Tag)
    (in_out : Slice U8) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63) :
    PanicFree (aead.Key.open_in_place_separate_tag ChaCha k nonce aad tag in_out) :=
  .of_spec (chacha20_poly1305_open_separate_tag key k hk nonce aad tag in_out (opens_aad he hheld aad _) had)

theorem randomized_nonce_key_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad : Slice (Slice U8)) (in_out : Slice U8) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63) :
    PanicFree (aead.RandomizedNonceKey.open_in_place k nonce aad in_out) :=
  .of_spec (randomized_nonce_key_open k nonce aad in_out (opens_aad he hheld aad _) had)

end rind.mcu
