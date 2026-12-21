module
public import Rind.Aarch64.Generated.VgRsa
public import Rind.Spec
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.aarch64.rsa

/-!
# pyca/verified-garbage's RSA `R² mod n` on aarch64

`rsa_vg::Precompute::precompute` runs VG's `vg_rsa_public_precompute` for every
modulus RSA's public keys take, on every aarch64 CPU. `admin/prove` fails
unless this quote of its Rust, whose length check
`Rind.Aarch64.Rsa.AssemblyExternal` models, is still that Rust, and
`admin/vg-bridges` checks the call's arguments against the generated bridge:

```rust
const MAX_WORDS: usize = 128;

    pub(crate) fn precompute(self, pre: &mut [u64], n: &[u8]) -> bool {
        let k = n.len();
        let w = k.div_ceil(8);
        if !(64..=MAX_WORDS * 8).contains(&k) || pre.len() != 2 * w {
            pre.fill(0);
            return false;
        }
        // The routine accepts any initial contents. It leaves `n`'s values
        // and the pointers and lengths it was passed, which are public.
        let mut scratch = MaybeUninit::<[u64; 8 * MAX_WORDS + 48]>::uninit();
        // SAFETY: `pre` is `2w` writable words, `n` `k` readable bytes, and
        // `scratch` `8w + 48` writable words, with `64 <= k <= 1024`. They
        // are distinct objects, so none overlaps another or wraps the
        // address space.
        let r = unsafe {
            asm_call!(unsafe extern "C" (vg::vg_rsa_public_precompute::vg_rsa_public_precompute)(
                pre.as_mut_ptr(),
                pre.len(),
                n.as_ptr(),
                k,
                scratch.as_mut_ptr().cast::<u64>(),
                8 * w + 48,
            ))
        };
        r == 1
    }

```
-/

namespace rind.aarch64

@[step]
theorem rsa_vg_precompute_spec (self : low.aarch64.rsa_vg.Precompute) (pre : Slice U64) (n : Slice U8)
    (hk : VG.Spec.Rsa.lenValid n.length) (hpre : pre.length = VG.Spec.Rsa.precomputedWords n.length) :
    low.aarch64.rsa_vg.Precompute.precompute self pre n ⦃ r => r.2.length = pre.length ∧
      match VG.Spec.Rsa.publicPrecompute (n.val.map (·.bv)) with
      | some ws => r.1 = true ∧ r.2.val.map (·.bv) = ws
      | none => r.1 = false ∧ r.2.val.map (·.bv) = List.replicate pre.length 0 ⦄ := by
  unfold low.aarch64.rsa_vg.Precompute.precompute
  rw [ite_eq_left ⟨hk.1, hk.2, hpre⟩]
  apply WP.spec_mono (rsa_vg_precompute_ffi self pre n (by
    intro p q s i j k m hi hj hk'
    change VG.Spec.Rsa.lenValid j.toNat ∧ i.toNat = VG.Spec.Rsa.precomputedWords j.toNat ∧
      VG.Spec.Rsa.publicScratchWords j.toNat ≤ k.toNat
    rw [hi, hj, hk']
    exact ⟨hk, hpre, le_rfl⟩))
  rintro r ⟨hl, p, q, s, i, j, k, m, m', v, hi, hn, ho, hv, post⟩
  unfold rsa_vg_precompute_post at post
  erw [hn, ho, hi] at post
  refine ⟨hl, ?_⟩
  split at post <;> rename_i h <;> rw [h, hv, post.1] <;> exact ⟨rfl, post.2⟩

end rind.aarch64
