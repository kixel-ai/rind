module
public import Rind.X86_64.Generated.VgCurve25519
public import Rind.X86_64.VgCurve25519Audit
public import Rind.X86_64.Abi.VgCurve25519
public import Rind.VgCurve25519
public import VerifiedGarbage.Spec.X25519.Contract
public import VerifiedGarbage.Spec.Ed25519.KeyPair
public import VerifiedGarbage.Spec.Ed25519.ExpandedSign

-- quote: rind/src/low/x86_64/curve25519_ifma.rs|    pub(super) fn new(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|    pub(super) fn as_mut_ptr(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|    pub(crate) fn x25519(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|    pub(crate) fn x25519_base(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|    pub(crate) fn ed25519_key_pair(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|    pub(crate) fn ed25519_sign(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|    pub(crate) fn ed25519_verify(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|pub(super) fn as_bytes(
-- quote: rind/src/low/x86_64/curve25519_ifma.rs|pub(super) fn as_bytes_mut(

@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
    pub(super) fn new() -> Self {
        Self(MaybeUninit::uninit())
    }

    pub(super) fn as_mut_ptr(&mut self) -> *mut [u64; N] {
        self.0.as_mut_ptr()
    }

    pub(crate) fn x25519(self, res: &mut [u64; 4], scalar: &[u64; 4], point: &[u64; 4]) {
        let _mcdt = low::Mcdt::enter();
        let mut scratch = Scratch::<512>::new();
        // SAFETY: `res`, `scalar`, and `point` are 32 bytes and `scratch`
        // 4096, distinct objects, so none overlaps another, the return
        // address, or the stack below it, or wraps the address space. The
        // token proves the CPU features.
        unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_x25519_exchange_ifma::vg_x25519_exchange_ifma)(
                as_bytes_mut(res),
                as_bytes(scalar),
                as_bytes(point),
                scratch.as_mut_ptr()
            ))
        };
        // Its return value says whether `res` is zero, which the caller
        // checks itself, as on every other CPU.
    }

    pub(crate) fn x25519_base(self, res: &mut [u64; 4], scalar: &[u64; 4]) {
        let _mcdt = low::Mcdt::enter();
        let mut scratch = Scratch::<1024>::new();
        // SAFETY: `res` and `scalar` are 32 bytes and `scratch` 8192,
        // distinct objects, so none overlaps another, the return address, or
        // the stack below it, or wraps the address space. The token proves
        // the CPU features.
        unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_x25519_base_ifma::vg_x25519_base_ifma)(
                as_bytes_mut(res),
                as_bytes(scalar),
                scratch.as_mut_ptr()
            ))
        };
    }

    pub(crate) fn ed25519_key_pair(self, seed: &[u8; 32]) -> ([u8; 64], [u8; 32]) {
        let _mcdt = low::Mcdt::enter();
        let (mut expanded, mut public) = ([0u8; 64], [0u8; 32]);
        let mut scratch = Scratch::<1024>::new();
        // SAFETY: `public` and `seed` are 32 bytes, `expanded` 64, and
        // `scratch` 8192, distinct objects, so none overlaps another, the
        // return address, or the stack below it, or wraps the address space.
        // The token proves the CPU features. Its contract holds for any seed:
        // VG's note that the seed be random is about the key's security.
        unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_ed25519_key_pair_avx2_ifma::vg_ed25519_key_pair_avx2_ifma)(
                &mut public,
                &mut expanded,
                seed,
                scratch.as_mut_ptr()
            ))
        };
        (expanded, public)
    }

    pub(crate) fn ed25519_sign(
        self,
        expanded: &[u8; 64],
        public: &[u8; 32],
        msg: &[u8],
    ) -> [u8; 64] {
        let _mcdt = low::Mcdt::enter();
        let mut out = [0u8; 64];
        let mut scratch = Scratch::<1024>::new();
        // SAFETY: `out` and `expanded` are 64 bytes, `public` 32, `msg`
        // `msg.len()`, and `scratch` 8192, distinct objects, so none overlaps
        // another, the return address, or the stack below it, or wraps the
        // address space. The caller passes `expanded` and `public` from one
        // seed's key pair, as the contract requires, and the token proves the
        // CPU features.
        unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_ed25519_sign_expanded_avx2_ifma::vg_ed25519_sign_expanded_avx2_ifma)(
                &mut out,
                expanded,
                public,
                msg.as_ptr(),
                msg.len(),
                scratch.as_mut_ptr()
            ))
        };
        out
    }

    pub(crate) fn ed25519_verify(self, public: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
        let _mcdt = low::Mcdt::enter();
        let mut scratch = Scratch::<1024>::new();
        // SAFETY: `public` is 32 bytes, `msg` `msg.len()`, `sig` 64, and
        // `scratch` 8192, distinct objects, so none overlaps another, the
        // return address, or the stack below it, or wraps the address space.
        // The token proves the CPU features.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_ed25519_verify_avx2_ifma::vg_ed25519_verify_avx2_ifma)(
                public,
                msg.as_ptr(),
                msg.len(),
                sig,
                scratch.as_mut_ptr()
            ))
        };
        ok == 1
    }

pub(super) fn as_bytes(words: &[u64; 4]) -> *const [u8; 32] {
    core::ptr::from_ref(words).cast()
}

pub(super) fn as_bytes_mut(words: &mut [u64; 4]) -> *mut [u8; 32] {
    core::ptr::from_mut(words).cast()
}

```
-/

namespace rind.x86_64

open low.x86_64.curve25519_ifma (Curve25519Ifma)

/-- Four limbs in memory are RFC 7748's little-endian encoding of their number. -/
theorem bytes_limbs (a : Std.Array U64 4#usize) :
    abi.bytes a = VG.Spec.Ed25519.encodeLE 32 (wordsNat a.val) := by
  let limbs := a.val.map fun x => x.bv.toLEBytes.map (@UScalar.mk .U8)
  have each : ∀ c ∈ limbs, c.length = 8 := by simp [limbs, BitVec.toLEBytes_length]
  have number : leNat limbs.flatten = wordsNat a.val := by
    rw [leNat_flatten limbs each, wordsNat, List.map_map]
    exact congrArg _ (List.map_congr_left fun x _ => leNat_toLEBytes x)
  have len : limbs.flatten.length = 32 := by
    rw [List.length_flatten, List.map_congr_left each, List.map_const', List.length_map, a.property]
    rfl
  rw [← number, encodeLE_eq, ← len, leBytesOf_leNat, bvs, List.map_flatten, List.map_map]
  simp [abi.bytes, List.flatMap_def, Function.comp_def]

@[step]
theorem vg_x25519_exchange_spec (self : Curve25519Ifma) (res scalar point : Std.Array U64 4#usize) :
    Curve25519Ifma.x25519 self res scalar point ⦃ r =>
      VG.Spec.Ed25519.encodeLE 32 (wordsNat r.val) =
        VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 (wordsNat scalar.val))
          (VG.Spec.Ed25519.encodeLE 32 (wordsNat point.val)) ⦄ := by
  apply WP.spec_mono (vg_x25519_exchange_ffi vg_x25519_exchange_runs self res scalar point
    (sysv_x86_64_call.vgcurve25519 (.vg_x25519_exchange self res scalar point)))
  rintro r ⟨o, s, p, tmp, m, m', v, hs, hp, ho, post⟩
  unfold vg_x25519_exchange_post at post
  rw [hs, hp, ho] at post
  simp only [bytes_limbs] at post
  exact post.1

@[step]
theorem vg_x25519_base_spec (self : Curve25519Ifma) (res scalar : Std.Array U64 4#usize) :
    Curve25519Ifma.x25519_base self res scalar ⦃ r =>
      VG.Spec.Ed25519.encodeLE 32 (wordsNat r.val) =
        VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 (wordsNat scalar.val)) VG.Spec.X25519.basePoint ⦄ := by
  apply WP.spec_mono (vg_x25519_base_ffi vg_x25519_base_runs self res scalar
    (sysv_x86_64_call.vgcurve25519 (.vg_x25519_base self res scalar)))
  rintro r ⟨o, s, tmp, m, m', hs, ho, post⟩
  unfold vg_x25519_base_post at post
  rw [hs, ho] at post
  simp only [bytes_limbs] at post
  exact post

@[step]
theorem vg_ed25519_key_pair_spec (self : Curve25519Ifma) (seed : Std.Array U8 32#usize) :
    Curve25519Ifma.ed25519_key_pair self seed ⦃ r =>
      bvs r.1.val = VG.Spec.Sha512.sha512 (bvs seed.val) ∧
        bvs r.2.val = VG.Spec.Ed25519.publicKey (bvs seed.val) ⦄ := by
  apply WP.spec_mono (vg_ed25519_key_pair_ffi vg_ed25519_key_pair_runs self seed
    (sysv_x86_64_call.vgcurve25519 (.vg_ed25519_key_pair self seed)))
  rintro r ⟨p, d, s, tmp, m, m', hs, hd, hp, post⟩
  unfold vg_ed25519_key_pair_post at post
  rw [hs, hd, hp] at post
  exact post

@[step]
theorem vg_ed25519_sign_spec (self : Curve25519Ifma) (expanded : Std.Array U8 64#usize)
    (pk : Std.Array U8 32#usize) (msg : Slice U8) (hm : msg.length < 2 ^ 63)
    (hpre : ∃ seed : List VG.Byte, seed.length = 32 ∧ bvs expanded.val = VG.Spec.Sha512.sha512 seed ∧
      bvs pk.val = VG.Spec.Ed25519.publicKey seed) :
    Curve25519Ifma.ed25519_sign self expanded pk msg ⦃ sig =>
      ∀ seed : List VG.Byte, seed.length = 32 → bvs expanded.val = VG.Spec.Sha512.sha512 seed →
        bvs sig.val = VG.Spec.Ed25519.sign seed (bvs msg.val) ⦄ := by
  apply WP.spec_mono (vg_ed25519_sign_ffi vg_ed25519_sign_runs self expanded pk msg hm (by
    intro o d p a tmp n m hd hp
    unfold vg_ed25519_sign_pre
    rw [hd, hp]
    exact hpre) (sysv_x86_64_call.vgcurve25519 (.vg_ed25519_sign self expanded pk msg hm)))
  rintro r ⟨o, d, p, a, tmp, m, m', n, hn, hd, -, ha, ho, post⟩
  unfold vg_ed25519_sign_post at post
  rw [hn, hd, ha, ho] at post
  exact post

@[step]
theorem vg_ed25519_verify_spec (self : Curve25519Ifma) (pk : Std.Array U8 32#usize) (msg : Slice U8)
    (sig : Std.Array U8 64#usize) (hm : msg.length < 2 ^ 63) :
    Curve25519Ifma.ed25519_verify self pk msg sig ⦃ b =>
      b = VG.Spec.Ed25519.verify (bvs pk.val) (bvs msg.val) (bvs sig.val) ⦄ := by
  apply WP.spec_mono (vg_ed25519_verify_ffi vg_ed25519_verify_runs self pk msg sig hm
    (sysv_x86_64_call.vgcurve25519 (.vg_ed25519_verify self pk msg sig hm)))
  rintro r ⟨p, d, s, tmp, m, m', n, v, hn, hp, hd, hs, hr, post⟩
  unfold vg_ed25519_verify_post at post
  rw [hn, hp, hd, hs] at post
  rw [hr, post]
  exact (show ∀ b : Bool, decide ((if b then (1 : BitVec 32) else 0) = 1) = b from
    fun b => by cases b <;> rfl) (VG.Spec.Ed25519.verify (bvs pk.val) (bvs msg.val) (bvs sig.val))

end rind.x86_64
