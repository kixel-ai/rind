module
public import Rind.PanicFree
public import Rind.Mcu.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Hostile-input entry points never panic, on 32-bit microcontrollers

As `Rind/X86_64/PanicFree.lean` states x86_64's: ChaCha20-Poly1305 and
XChaCha20-Poly1305 opening, with the tag after the ciphertext or apart from
it, from their total-correctness theorems in `ChaCha20Poly1305Api.lean`, for
any nonce, AAD, ciphertext, and tag, under the entry checks those theorems
take and a ciphertext that fits a 32-bit address space, as theirs do.
-/

namespace rind.mcu

open chacha20poly1305

theorem chacha20_poly1305_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce)
    (aad in_out : Slice U8) (hfit : in_out.length < 2^32) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (chacha20_poly1305_open he hheld key k hk nonce aad in_out hfit)

theorem chacha20_poly1305_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (in_out : Slice U8) (hfit : in_out.length < 2^32) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (chacha20_poly1305_open_separate_tag he hheld key k hk nonce aad tag in_out hfit)

theorem randomized_nonce_key_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (hfit : in_out.length < 2^32) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (randomized_nonce_key_open he hheld k nonce aad in_out hfit)

end rind.mcu
