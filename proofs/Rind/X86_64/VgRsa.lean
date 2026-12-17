module
public import Rind.X86_64.Generated.VgRsa
public import Rind.Spec
public import VerifiedGarbage.Spec.Rsa.PrivatePrecompute
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.rsa

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
unsafe extern "sysv64" fn public_vg(
    _out: *mut u8,
    _n_len: usize,
    _pre: *const u64,
    _pre_len: usize,
    _e: *const u8,
    _e_len: usize,
    _input: *const u8,
    _input_len: usize,
    _scratch: *mut u64,
    _scratch_len: usize,
) -> u32 {
    core::arch::naked_asm!(
        "jmp {f}",
        f = sym vg::vg_rsa_public_precomputed_checked_ifma::vg_rsa_public_precomputed_checked_ifma,
    );
}

unsafe extern "sysv64" fn crt_vg(
    _out: *mut u8,
    _out_len: usize,
    _n: *const u8,
    _n_len: usize,
    _input: *const u8,
    _input_len: usize,
    _p: *const u8,
    _p_len: usize,
    _q: *const u8,
    _q_len: usize,
    _dp: *const u8,
    _dp_len: usize,
    _dq: *const u8,
    _dq_len: usize,
    _qinv: *const u8,
    _qinv_len: usize,
    _scratch: *mut u64,
    _scratch_len: usize,
    _pre: *const u64,
    _pre_len: usize,
) -> u32 {
    core::arch::naked_asm!(
        "jmp {f}",
        f = sym vg::vg_rsa_private_crt_precomputed_ifma::vg_rsa_private_crt_precomputed_ifma,
    );
}

unsafe extern "sysv64" fn crt_vg512(
    _out: *mut u8,
    _out_len: usize,
    _n: *const u8,
    _n_len: usize,
    _input: *const u8,
    _input_len: usize,
    _p: *const u8,
    _p_len: usize,
    _q: *const u8,
    _q_len: usize,
    _dp: *const u8,
    _dp_len: usize,
    _dq: *const u8,
    _dq_len: usize,
    _qinv: *const u8,
    _qinv_len: usize,
    _scratch: *mut u64,
    _scratch_len: usize,
    _pre: *const u64,
    _pre_len: usize,
) -> u32 {
    core::arch::naked_asm!(
        "jmp {f}",
        f = sym vg::vg_rsa_private_crt_precomputed_ifma512::vg_rsa_private_crt_precomputed_ifma512,
    );
}

const MAX_WORDS: usize = 128;

const MAX_PRIME_WORDS: usize = 32;

    pub(crate) fn public(self, out: &mut [u8], pre: &[u64], e: &[u8], x: &[u8]) -> bool {
        // `vpmadd52luq` and `vpmadd52huq` multiply `x`, which may be secret.
        let _mcdt = low::Mcdt::enter();
        let k = out.len();
        let w = k.div_ceil(8);
        assert!((64..=MAX_WORDS * 8).contains(&k));
        assert!(pre.len() == 2 * w && x.len() == k && (1..=k).contains(&e.len()));
        let mut scratch = [Line([0; 8]); (8 * MAX_WORDS + 48) / 8];
        let scratch = &mut Line::words(&mut scratch)[..8 * w + 48];
        // SAFETY: `out` is `k` writable bytes, `pre` `2w` readable words,
        // `e` and `x` `e.len()` and `k` readable bytes, and `scratch`
        // `8w + 48` writable words, with `64 <= k <= 1024` and
        // `1 <= e.len() <= k`. They are distinct objects, so none overlaps
        // another, the return address, or the stack below it, or wraps the
        // address space. Its contract asks nothing of `pre`'s values, of
        // which only the result depends. The token proves the CPU features.
        let r = unsafe {
            asm_call!(unsafe extern "sysv64" public_vg(
                out.as_mut_ptr(),
                k,
                pre.as_ptr(),
                pre.len(),
                e.as_ptr(),
                e.len(),
                x.as_ptr(),
                k,
                scratch.as_mut_ptr(),
                scratch.len(),
            ))
        };
        r == 1
    }

    fn takes_512(&self, token: HaveAvx512ForRsa) -> bool {
        token.fp16() || (self.w == 16 && token.is_desktop_zen5())
    }

    pub(crate) fn crt(&self, out: &mut [u8], x: &[u8], dp: &[u8], dq: &[u8], qinv: &[u8]) -> bool {
        // `vpmadd52luq` and `vpmadd52huq` multiply the secrets.
        let _mcdt = low::Mcdt::enter();
        let w = self.w;
        // `new` checked the CPU wherever `w` is nonzero.
        let Some(token) = HaveAvx512ForRsa::check().filter(|_| w != 0) else {
            return false;
        };
        let (n, pre) = (&self.pre[..2 * w], &self.pre[..6 * w]);
        let k = low::bignum_bitsize(n).div_ceil(8);
        let p_len = 8 * w;
        assert!(out.len() == k && x.len() == k);
        assert!([dp.len(), dq.len(), qinv.len()] == [p_len; 3]);
        let mut n_bytes = [0u8; 16 * MAX_PRIME_WORDS];
        let mut p = [0u8; 8 * MAX_PRIME_WORDS];
        let mut q = [0u8; 8 * MAX_PRIME_WORDS];
        let (n_bytes, p, q) = (&mut n_bytes[..k], &mut p[..p_len], &mut q[..p_len]);
        be_bytes(n, n_bytes);
        be_bytes(&self.p[..w], p);
        be_bytes(&self.q[..w], q);
        // On the heap, at up to 64 KiB, and wiped, as it holds values of the
        // private key.
        let mut lines = alloc::vec![Line([0; 8]); (16 * k + 32).div_ceil(8)];
        let scratch = &mut Line::words(&mut lines)[..16 * k + 32];
        let f = match self.takes_512(token) {
            true => crt_vg512,
            false => crt_vg,
        };
        // SAFETY: `out` is `k` writable bytes, `n_bytes` and `x` `k` readable
        // bytes, `p`, `dp`, `qinv`, `q`, and `dq` `p_len`, `scratch` `16k + 32`
        // writable words, and `pre` `2 * ⌈k / 8⌉ + 2 * max(2, ⌈p_len / 8⌉)`
        // readable words, with `64 <= k <= 1024` and `p_len < k`. They are
        // distinct objects, so none overlaps another, the return address, or
        // the stack below it, or wraps the address space. `new` computed
        // `pre` as `vg_rsa_private_precompute` does for these `n`, `p`, and
        // `q`, having checked `n` valid and `p q = n`. The token proves the
        // CPU features.
        let r = unsafe {
            asm_call!(unsafe extern "sysv64" (f)(
                out.as_mut_ptr(),
                k,
                n_bytes.as_ptr(),
                k,
                x.as_ptr(),
                k,
                p.as_ptr(),
                p_len,
                q.as_ptr(),
                p_len,
                dp.as_ptr(),
                p_len,
                dq.as_ptr(),
                p_len,
                qinv.as_ptr(),
                p_len,
                scratch.as_mut_ptr(),
                scratch.len(),
                pre.as_ptr(),
                pre.len(),
            ))
        };
        low::zeroise(scratch);
        low::ct::into_public(r) == 1
    }

    fn words(lines: &mut [Self]) -> &mut [u64] {
        // SAFETY: `Line` is `repr(C)` of 8 `u64`s with no padding, so `lines`
        // is `8 * lines.len()` contiguous initialized words, which this
        // borrows exclusively for as long as `lines`.
        unsafe { core::slice::from_raw_parts_mut(lines.as_mut_ptr().cast(), 8 * lines.len()) }
    }

fn be_bytes(words: &[u64], out: &mut [u8]) {
    for (i, byte) in out.iter_mut().rev().enumerate() {
        *byte = (words.get(i / 8).copied().unwrap_or(0) >> (8 * (i % 8))) as u8;
    }
}

const MAX_WORDS: usize = 128;

    pub(crate) fn precompute(self, pre: &mut [u64], n: &[u8]) -> bool {
        let k = n.len();
        let w = k.div_ceil(8);
        if !(64..=MAX_WORDS * 8).contains(&k) || pre.len() != 2 * w {
            pre.fill(0);
            return false;
        }
        // The routine accepts any initial contents. It leaves `n`'s values
        // and the caller's saved registers there, stack temporaries, which
        // AGENTS.md leaves unwiped.
        let mut scratch = MaybeUninit::<[u64; 8 * MAX_WORDS + 48]>::uninit();
        // SAFETY: `pre` is `2w` writable words, `n` `k` readable bytes, and
        // `scratch` `8w + 48` writable words, with `64 <= k <= 1024`. They
        // are distinct objects, so none overlaps another, the return
        // address, or the stack below it, or wraps the address space. The
        // token proves the CPU has BMI2 and ADX.
        let r = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_rsa_public_precompute_adx::vg_rsa_public_precompute_adx)(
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

namespace rind.x86_64

/-- `VG.Spec.Rsa.written`, of a routine returning `r`, 1 or 0, and leaving
`out`: the result, or zeros. -/
def Written (k : Nat) (r : Bool) (out : List U8) : Option (List VG.Byte) → Prop
  | some y => r = true ∧ out.map (·.bv) = y
  | none => r = false ∧ out.map (·.bv) = List.replicate k 0

private theorem written_result (k : Nat) (b : Bool) (out : List U8) (m : VG.Mem)
    (p : VG.Addr) (v : BitVec 32) (y : Option (List VG.Byte))
    (ho : VG.Spec.Rsa.bytesAt m p k = out.map (·.bv)) (hb : b = decide (v = 1))
    (post : VG.Spec.Rsa.written m p k v y) : Written k b out y := by
  cases y <;> simp only [VG.Spec.Rsa.written, Written] at * <;>
    rw [hb, post.1, ← ho, post.2] <;> exact ⟨rfl, rfl⟩

open VG.Spec.Rsa in
private theorem pre_length (n p q : List VG.Byte) (ws : List (BitVec 64))
    (h : privatePrecompute n p q = some ws) :
    ws.length = privatePrecomputedWords n.length p.length q.length := by
  unfold privatePrecompute publicPrecompute at h
  simp only at h
  split at h <;> try contradiction
  split at h <;> simp only [Option.map_some, Option.map_none, Option.some.injEq] at h
  · rw [← h]
    simp [privatePrecomputedWords, precomputedWords, primeR2, toWords, two_mul, Nat.add_assoc]
  · contradiction

@[step]
theorem rsa_ifma_public_spec (self : low.x86_64.rsa_ifma.RsaIfma) (out : Slice U8) (pre : Slice U64)
    (e x : Slice U8) (hk : VG.Spec.Rsa.lenValid out.length)
    (hpre : pre.length = VG.Spec.Rsa.precomputedWords out.length) (hx : x.length = out.length)
    (he1 : 1 ≤ e.length) (hek : e.length ≤ out.length) :
    low.x86_64.rsa_ifma.RsaIfma.public self out pre e x ⦃ r =>
      ∀ nB : List VG.Byte, nB.length = out.length →
        VG.Spec.Rsa.publicPrecompute nB = some (pre.val.map (·.bv)) →
        Written out.length r.1 r.2.val
          (VG.Spec.Rsa.publicOpChecked nB (e.val.map (·.bv)) (x.val.map (·.bv))) ⦄ := by
  apply WP.spec_mono (rsa_ifma_public_ffi self out pre e x ⟨hk, hpre, hx, he1, hek, le_rfl⟩)
  rintro r ⟨dst, pr, ep, inp, m, m', v, hpr, he, hi, ho, hv, post⟩ nB hn hp
  rw [hpr, he, hi] at post
  exact written_result _ _ _ _ _ _ _ ho hv (post nB hn hp)

@[step]
theorem ifma_crt_spec (self : low.x86_64.rsa_ifma.IfmaCrt) (out x dp dq qinv : Slice U8)
    (t : low.x86_64.cpu.HaveAvx512ForRsa) (hcpu : low.x86_64.cpu.HaveAvx512ForRsa.check = ok (some t))
    (hw : 1 ≤ self.w.val ∧ self.w.val ≤ 32)
    (hk : VG.Spec.Rsa.lenValid (((wordsNat (self.pre.val.take (2 * self.w.val))).size + 7) / 8))
    (hout : out.length = ((wordsNat (self.pre.val.take (2 * self.w.val))).size + 7) / 8)
    (hx : x.length = out.length) (hp : 8 * self.w.val < out.length)
    (hdp : dp.length = 8 * self.w.val) (hdq : dq.length = 8 * self.w.val)
    (hqinv : qinv.length = 8 * self.w.val)
    (hpre : VG.Spec.Rsa.privatePrecompute
        (VG.Spec.Rsa.i2osp (wordsNat (self.pre.val.take (2 * self.w.val))) out.length)
        (VG.Spec.Rsa.i2osp (wordsNat (self.p.val.take self.w.val)) (8 * self.w.val))
        (VG.Spec.Rsa.i2osp (wordsNat (self.q.val.take self.w.val)) (8 * self.w.val)) =
      some ((self.pre.val.take (6 * self.w.val)).map (·.bv))) :
    low.x86_64.rsa_ifma.IfmaCrt.crt self out x dp dq qinv ⦃ r =>
      Written out.length r.1 r.2.val
        (VG.Spec.Rsa.privateCrt
          (VG.Spec.Rsa.i2osp (wordsNat (self.pre.val.take (2 * self.w.val))) out.length)
          (x.val.map (·.bv))
          (VG.Spec.Rsa.i2osp (wordsNat (self.p.val.take self.w.val)) (8 * self.w.val))
          (VG.Spec.Rsa.i2osp (wordsNat (self.q.val.take self.w.val)) (8 * self.w.val))
          (dp.val.map (·.bv)) (dq.val.map (·.bv)) (qinv.val.map (·.bv))) ⦄ := by
  have hw0 : self.w.val ≠ 0 := by omega
  simp only [low.x86_64.rsa_ifma.IfmaCrt.crt, hcpu, bind_ok, Option.isSome_some,
    Bool.true_and, bne_iff_ne]
  rw [ite_eq_left hw0]
  have size := pre_length _ _ _ _ hpre
  have hlen : self.pre.val.length = 192 := self.pre.property
  simp only [List.length_map, List.length_take, hlen, Nat.min_eq_left (show 6 * self.w.val ≤ 192 by omega),
    VG.Spec.Rsa.i2osp, List.length_range] at size
  apply WP.spec_mono (ifma_crt_ffi self out x dp dq qinv t hcpu hw hout (by
    intro np pp qp pr m
    dsimp only
    intro hn hp' hq hpr
    refine ⟨hout.symm ▸ hk, rfl, hx, by omega, hp, by omega, hp, hdp, hqinv, hdq, le_rfl, size, ?_⟩
    rw [hn, hp', hq, hpr]
    exact hpre))
  rintro r ⟨dst, np, inp, pp, qp, d, e, qi, m, m', v, hn, hi, hp', hq, hd, he, hqi, ho, hv, post⟩
  rw [hn, hi, hp', hq, hd, he, hqi] at post
  exact written_result _ _ _ _ _ _ _ ho hv post

@[step]
theorem rsa_vg_precompute_spec (self : low.x86_64.rsa_vg.Precompute) (pre : Slice U64) (n : Slice U8)
    (hk : VG.Spec.Rsa.lenValid n.length) (hpre : pre.length = VG.Spec.Rsa.precomputedWords n.length) :
    low.x86_64.rsa_vg.Precompute.precompute self pre n ⦃ r => r.2.length = pre.length ∧
      match VG.Spec.Rsa.publicPrecompute (n.val.map (·.bv)) with
      | some ws => r.1 = true ∧ r.2.val.map (·.bv) = ws
      | none => r.1 = false ∧ r.2.val.map (·.bv) = List.replicate pre.length 0 ⦄ := by
  unfold low.x86_64.rsa_vg.Precompute.precompute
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

end rind.x86_64
