module
public import Rind.Aarch64.AesKey
public import Rind.Vale
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-192-GCM on pyca/verified-garbage's routines, on aarch64 cores without SHA-3

A core with the crypto extension but without the SHA-3 instructions has no
eight-way kernel for AES-192, so `low::aarch64::aes_gcm`'s `seal` and `open`
run pyca/verified-garbage's (VG's) `vg_aes_gcm_seal_with_powers_aes` and
`vg_aes_gcm_open_with_powers_aes` on an AES-192 key's messages past the
one-pass short path's blocks. `low::aarch64::aes_gcm_vg` holds the key
context they read, and the powers `vg_aes_gcm_store_powers_aes` writes, in
one cell the key's first such message fills.

The three axioms restate VG's contracts, `Spec/Gcm/Powers8.lean`, in the
vocabulary `Rind.Vale` states AES-GCM in, for the key bytes the AES-192 key
schedule `HwKeyIs` holds came from. Two things are trusted beyond VG's
proofs, as each restatement is:

- `gcmEncrypt` and `gcmDecrypt`, which `Rind.Vale` reads from Vale's AES-GCM
  spec, are the AES-GCM VG's `Spec.Gcm.aesGcmEncrypt` and `decryptWith` are:
  both are NIST SP 800-38D with a 96-bit IV and a 128-bit tag. No theorem
  here proves the two equal.
- `LazyVgKey::get` makes VG's key context as VG's `KeyRepr` and `Powers8Repr`
  say, from rind's round keys, which `HwKeyIs` says are FIPS 197's, and the
  hash subkey `AESENC` computes.

A filled cell's `get` returns the context it holds without reading its key
argument, so the get axiom asks that the cell be `VgCellFor` that key: empty,
or holding that key's context. `Rind.Aarch64.AesGcmAead` carries the
invariant from `AesGcm::new`, where the table's cell is made beside its key,
through `AesGcm`'s clone to every `seal` and `open`, taking that
`LazyVgKey::new` makes an empty cell (`RunsAesGcm`) and that its `clone`
keeps either state as hypotheses, as the Rust they quote is opaque to
Aeneas. `get` takes `&self`, so the Lean model cannot see it fill the cell;
the invariant still holds after it, as what it stores is the context of the
key the invariant names. An empty cell is `VgCellFor` every key, and only
`GcmReady`, which names one key, pairs it with one.

Each axiom states only what its wrapper returns, not VG's wipe of its stack
scratch, its memory safety, or that it runs in constant time. VG's contracts
set no bound on the lengths: the AEAD API refuses a message past GCM's limits
before it reaches these.
-/

namespace rind.aarch64

/-- The key context and powers `LazyVgKey::get` made are VG's for the AES key
bytes `key`: its `KeyRepr` (the key schedule from byte 0, and the hash subkey
`CIPH_K(0¹²⁸)` at bytes 240 to 255) and the `Powers8Repr` of that subkey:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm.lean#L245
No proof assumes more about it than the axioms below. -/
opaque vgKeyRepr (vk : low.aarch64.aes_gcm_vg.VgKey) (key : List (BitVec 8)) : Prop

/-- The cell holds no context, as `LazyVgKey::new` leaves it:

```rust
Self { ctx: AtomicPtr::new(ptr::null_mut()), token }
```
-/
opaque VgCellEmpty (c : low.aarch64.aes_gcm_vg.LazyVgKey) : Prop

/-- The cell holds a context `vgKeyRepr` says is VG's for the AES key bytes
`key`, as `LazyVgKey::init` stores for the key it is handed. -/
opaque VgCellHolds (c : low.aarch64.aes_gcm_vg.LazyVgKey) (key : List (BitVec 8)) : Prop

/-- The cell's invariant for the key bytes `key` it belongs to: empty, or
holding that key's context, so `get` with that key returns that key's context. -/
def VgCellFor (c : low.aarch64.aes_gcm_vg.LazyVgKey) (key : List (BitVec 8)) : Prop :=
  VgCellEmpty c ∨ VgCellHolds c key

/-- `LazyVgKey::get`, on a cell `VgCellFor` the key whose round keys it is
handed, returns that key's context: the one it holds, or one it makes, whose
key schedule and hash subkey rind writes and whose powers
`vg_aes_gcm_store_powers_aes`'s `storePowersContract` then writes (VG's
`Powers8Repr` of the context's hash subkey):
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L149
(the `_aes` registration of `storePowersApi`, whose `Spec.Gcm.storePowersContract`
is https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L76). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1930. -/
axiom vg_aes_gcm_store_powers_aes_spec (c : low.aarch64.aes_gcm_vg.LazyVgKey)
    (k : low.aarch64.aes.AesKey192) (kw : List (BitVec 32))
    (hk : HwKeyIs .AES_192 kw (.Aes192 k)) (hc : VgCellFor c (seqNat32ToSeqNat8LE kw)) :
    low.aarch64.aes_gcm_vg.LazyVgKey.get c k ⦃ vk => vgKeyRepr vk (seqNat32ToSeqNat8LE kw) ⦄

/-- `vg_aes_gcm_seal_with_powers_aes`'s `sealWithPowersContract`, whose
ciphertext the wrapper leaves in `inout` and whose tag it returns:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L112
(`sealApi`'s `sealPost`, which `sealWithPowersPost` restates, registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L106
with the `aes` variant, whose emitted code is proven by
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1862 ). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/AArch64.lean#L12. -/
axiom vg_aes_gcm_seal_with_powers_aes_spec (vk : low.aarch64.aes_gcm_vg.VgKey)
    (key : List (BitVec 8)) (hr : vgKeyRepr vk key) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) :
    low.aarch64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
        (bvs r.2.val, bvs r.1.val) = gcmEncrypt .AES_192 key (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄

/-- `vg_aes_gcm_open_with_powers_aes`'s `openWithPowersContract`, whose 1 the
wrapper returns as `true`, leaving the plaintext in `inout`, and whose 0 as
`false`, leaving the ciphertext (`openPost`, which `openWithPowersPost`
restates; `openWithPowersLeak` lets it reveal which):
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L150
(registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L110
with the `aes` variant, whose emitted code is proven by
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1872 ). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/AArch64.lean#L12. -/
axiom vg_aes_gcm_open_with_powers_aes_spec (vk : low.aarch64.aes_gcm_vg.VgKey)
    (key : List (BitVec 8)) (hr : vgKeyRepr vk key) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.aarch64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
        let out := gcmDecrypt .AES_192 key (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
        if out.2 then r.1 = true ∧ bvs r.2.val = out.1
        else r.1 = false ∧ r.2 = inout ⦄

end rind.aarch64
