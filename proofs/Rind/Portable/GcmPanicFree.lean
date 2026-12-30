module
public import Rind.PanicFree
public import Rind.Portable.GcmKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale

/-!
# Opening AES-GCM never panics on the portable backend

As `Rind/X86_64/PanicFree.lean` states x86_64's: whatever the ciphertext, tag
and AAD, for `aead::Key` and the custom-IV key. `admin/prove` copies this module
for the MCUs.
-/

namespace rind.portable
open rind.portable.aes rind.portable.symmetric

variable {A : Type} {n : Usize}

theorem aes_gcm_open_panic_free {alg : Algorithm}
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (a : Algorithm) (key : List (BitVec 8))
    (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8) :
    PanicFree (aead.Key.open_in_place (gcmApi a) k nonce aad in_out) :=
  .of_spec (aes_gcm_open he hheld a key k hk nonce aad in_out)

theorem aes_gcm_open_separate_tag_panic_free {alg : Algorithm}
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (a : Algorithm) (key : List (BitVec 8))
    (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (tag : aead.Tag) (in_out : Slice U8) :
    PanicFree (aead.Key.open_in_place_separate_tag (gcmApi a) k nonce aad tag in_out) :=
  .of_spec (aes_gcm_open_separate_tag he hheld a key k hk nonce aad tag in_out)

theorem gcm_key_open_panic_free
    (J : aead.gcm.AesGcmAlgorithm A (Std.Array U8 n) mid.gcm_sealer.State) (alg : Algorithm)
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State)
    (hk : KeyReady alg key k.key) (iv : Slice U8)
    (aad : Slice (Slice U8)) (in_out : Slice U8) :
    PanicFree (aead.gcm.Key.open_in_place J k iv aad in_out) :=
  .of_spec (gcm_key_open he hheld key k hk iv aad in_out)

theorem gcm_key_open_separate_tag_panic_free
    (J : aead.gcm.AesGcmAlgorithm A (Std.Array U8 n) mid.gcm_sealer.State) (alg : Algorithm)
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State)
    (hk : KeyReady alg key k.key) (iv : Slice U8)
    (aad : Slice (Slice U8)) (tag in_out : Slice U8) :
    PanicFree (aead.gcm.Key.open_in_place_separate_tag J k iv aad tag in_out) :=
  .of_spec (gcm_key_open_separate_tag he hheld key k hk iv aad tag in_out)

end rind.portable
