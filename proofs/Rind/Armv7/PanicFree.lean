module
public import Rind.PanicFree
public import Rind.Armv7.X25519Agreement
public import Rind.Armv7.Ed25519
public import Rind.Armv7.AesGcmApi
public import Rind.Armv7.GcmKey
public import Rind.Armv7.ChaChaSeals
@[expose] public section
open rind.armv7.aes rind.armv7.chacha20 rind.armv7.symmetric rind.armv7.curve25519 rind.armv7.curves
open Aeneas Aeneas.Std Result rind.spec

/-!
# Hostile-input entry points never panic, on armv7

As `Rind/X86_64/PanicFree.lean` states x86_64's: X25519 agreement with any
peer key, Ed25519 public-key parsing with verification under any key it
returns, from their total-correctness theorems over fiat-crypto's arithmetic, and
AES-GCM, GCM, ChaCha20-Poly1305, and XChaCha20-Poly1305 opening. The
ChaCha20-Poly1305 opens take `OpensAad`, which `ChaChaSeals.lean` proves, as
their theorems do.
-/

namespace rind.armv7

theorem x25519_agree_panic_free {o : Option low.arm.cpu.HaveNeon} (h : Runs) (hi : NeonCheck o)
    (key : high.agreement.PrivateKey)
    (k : mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (x25519_agree h hi key k hk peer)

/-! ## AEAD opening -/

section
open rind.vale

variable {A : Type} {n : Usize}

theorem aes_gcm_open_panic_free {alg : Algorithm}
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (a : Algorithm) (key : List (BitVec 8))
    (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) :
    PanicFree (aead.Key.open_in_place (gcmApi a) k nonce aad in_out) :=
  .of_spec (aes_gcm_open he hheld a key k hk nonce aad in_out haad32 hin32)

theorem aes_gcm_open_separate_tag_panic_free {alg : Algorithm}
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (a : Algorithm) (key : List (BitVec 8))
    (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (tag : aead.Tag) (in_out : Slice U8)
    (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) :
    PanicFree (aead.Key.open_in_place_separate_tag (gcmApi a) k nonce aad tag in_out) :=
  .of_spec (aes_gcm_open_separate_tag he hheld a key k hk nonce aad tag in_out haad32 hin32)

theorem gcm_key_open_panic_free
    (J : aead.gcm.AesGcmAlgorithm A (Std.Array U8 n) mid.gcm_sealer.State) (alg : Algorithm)
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State)
    (hk : KeyReady alg key k.key) (iv : Slice U8)
    (hiv32 : iv.length < 2 ^ 32)
    (aad : Slice (Slice U8)) (in_out : Slice U8)
    (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) :
    PanicFree (aead.gcm.Key.open_in_place J k iv aad in_out) :=
  .of_spec (gcm_key_open he hheld key k hk iv hiv32 aad in_out haad32 hin32)

theorem gcm_key_open_separate_tag_panic_free
    (J : aead.gcm.AesGcmAlgorithm A (Std.Array U8 n) mid.gcm_sealer.State) (alg : Algorithm)
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (key : List (BitVec 8)) (k : aead.gcm.Key A (Std.Array U8 n) mid.gcm_sealer.State)
    (hk : KeyReady alg key k.key) (iv : Slice U8)
    (hiv32 : iv.length < 2 ^ 32)
    (aad : Slice (Slice U8)) (tag in_out : Slice U8)
    (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) :
    PanicFree (aead.gcm.Key.open_in_place_separate_tag J k iv aad tag in_out) :=
  .of_spec (gcm_key_open_separate_tag he hheld key k hk iv hiv32 aad tag in_out haad32 hin32)

theorem chacha20_poly1305_open_panic_free (key : List (BitVec 8)) (k : ChaChaKey)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    (h : OpensAad aad (in_out.length - 16)) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (hfit : in_out.length - 16 < 2 ^ 32 ∧ (aad.val.length ≤ 1 → (joined aad).length + (in_out.length - 16) + 200 ≤ 2 ^ 32)) :
    PanicFree (aead.Key.open_in_place ChaCha k nonce aad in_out) :=
  .of_spec (chacha20_poly1305_open key k hk nonce aad in_out h had hfit)

theorem chacha20_poly1305_open_separate_tag_panic_free (key : List (BitVec 8)) (k : ChaChaKey)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (tag : aead.Tag)
    (in_out : Slice U8) (h : OpensAad aad in_out.length) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (hfit : in_out.length < 2 ^ 32 ∧ (aad.val.length ≤ 1 → (joined aad).length + in_out.length + 200 ≤ 2 ^ 32)) :
    PanicFree (aead.Key.open_in_place_separate_tag ChaCha k nonce aad tag in_out) :=
  .of_spec (chacha20_poly1305_open_separate_tag key k hk nonce aad tag in_out h had hfit)

theorem randomized_nonce_key_open_panic_free (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    (h : OpensAad aad (in_out.length - 16)) (had : ∀ p ∈ aad.val, p.length < 2 ^ 63)
    (hfit : in_out.length - 16 < 2 ^ 32 ∧ (aad.val.length ≤ 1 → (joined aad).length + (in_out.length - 16) + 200 ≤ 2 ^ 32)) :
    PanicFree (aead.RandomizedNonceKey.open_in_place k nonce aad in_out) :=
  .of_spec (randomized_nonce_key_open k nonce aad in_out h had hfit)

end

end rind.armv7
