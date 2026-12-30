module
public import Rind.X86_64.Generated.VgChaCha20Poly1305
public import Rind.X86_64.Abi.VgChaCha20Poly1305
public import Rind.X86_64.ChaCha20.Funs
public import Rind.X86_64.CipherBytes
public import Rind.VgChaCha20Poly1305
public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305's one pass on x86_64 with AVX-512 IFMA

On a CPU that passes `HaveIfmaForVgChaCha20Poly1305`'s check,
`low::x86_64::chacha20poly1305`'s `seal` and `open` run
pyca/verified-garbage's (VG's) `vg_chacha20_poly1305_seal_ifma` and
`vg_chacha20_poly1305_open_ifma`, each behind one wrapper, whose contracts
the two proofs use over VG's spec, `Spec/ChaCha20Poly1305.lean`.
`Rind.VgChaCha20Poly1305` proves that spec is `Rind.Exec.Rfc8439`'s RFC 8439, so the
theorems here state the one pass in `Rind.Exec.Rfc8439`'s terms. Each theorem states
only what its wrapper returns, not VG's wipe of its stack scratch and
registers, its memory safety, or that it runs in constant time.

The mutable data and seal tag are exclusive borrows. Read-only inputs
may overlap one another. The caller bounds the AAD by Rust's object limit
and the data by RFC 8439's counter limit, leaving room for the stack and
all the buffers. The ABI rule fixes the entry layout and readback.
`VgAeadAudit` supplies the executions from the checked registrations.
-/

namespace rind.x86_64
open rind.x86_64.chacha20

theorem vg_chacha20_poly1305_seal_ifma_spec (runs : AeadRuns) (t : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.seal_ifma t key nonce aad inout ⦃ r =>
      VG.Spec.ChaCha20Poly1305.encrypt (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) =
        (bvs r.2.val, bvs r.1.val) ⦄ := by
  apply WP.spec_mono (vg_chacha20_poly1305_seal_ifma_ffi runs.seal_ifma t key nonce aad inout had hl
    (sysv_x86_64_call.vgchacha20poly1305 (.seal_ifma t key nonce aad inout had hl)))
  rintro r ⟨k, iv, a, d, t', m, m', an, n, ha, hn, hk, hiv, had, hd, hout, ht, post⟩
  unfold VG.Spec.ChaCha20Poly1305.sealPost at post
  rw [ha, hn, hk, hiv, had, hd, hout, ht] at post
  exact post

theorem vg_chacha20_poly1305_open_ifma_spec (runs : AeadRuns) (t : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.open_ifma t key nonce aad inout tag ⦃ r =>
      match VG.Spec.ChaCha20Poly1305.decrypt (bvs key.val) (bvs nonce.val) (bvs aad.val)
          (bvs inout.val) (bvs tag.val) with
      | some pt => r.1 = true ∧ bvs r.2.val = pt
      | none => r.1 = false ∧ bvs r.2.val = List.replicate inout.length 0 ⦄ := by
  apply WP.spec_mono (vg_chacha20_poly1305_open_ifma_ffi runs.open_ifma t key nonce aad inout tag had hl
    (sysv_x86_64_call.vgchacha20poly1305 (.open_ifma t key nonce aad inout tag had hl)))
  rintro r ⟨k, iv, a, d, t', m, m', an, n, ha, hn, hk, hiv, had, hd, hout, ht, v, hv, post⟩
  unfold VG.Spec.ChaCha20Poly1305.openZeroPost at post
  rw [ha, hn, hk, hiv, had, hd, hout, ht] at post
  unfold bvs
  split at post <;> rename_i h <;> rw [h] <;> exact ⟨by rw [hv, post.1]; rfl, post.2⟩

/-- VG's one-pass seal leaves RFC 8439's ciphertext in place and returns its
tag over the AAD and it. -/
theorem seal_ifma_spec_of_runs (runs : AeadRuns) (t : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.seal_ifma t key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  have hk : (bvs key.val).length = 32 := by simp
  have hn : (bvs nonce.val).length = 12 := by simp
  apply WP.spec_mono (vg_chacha20_poly1305_seal_ifma_spec runs t key nonce aad inout had hl)
  rintro ⟨tag, ct⟩ hr
  rw [spec.vg.vgSeal_eq _ _ _ _ hk hn] at hr
  refine ⟨?_, hr.symm⟩
  have hl := congrArg (fun p => p.1.length) hr
  simp only [chacha20poly1305.seal, spec.vg.length_encrypt _ _ _ _ hk hn, List.length_map] at hl
  exact hl.symm

/-- VG's one-pass open returns whether RFC 8439's tag over the AAD and the
ciphertext is `tag`, leaving the plaintext in place if it is and zeros if
not. -/
theorem open_ifma_spec_of_runs (runs : AeadRuns) (t : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.open_ifma t key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0 ⦄ := by
  have hk : (bvs key.val).length = 32 := by simp
  have hn : (bvs nonce.val).length = 12 := by simp
  apply WP.spec_mono (vg_chacha20_poly1305_open_ifma_spec runs t key nonce aad inout tag had hl)
  rintro ⟨valid, pt⟩ hr
  rw [spec.vg.vgOpen_eq _ _ _ _ _ hk hn] at hr
  split at hr <;> simp_all

end rind.x86_64
