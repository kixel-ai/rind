module
public import Rind.X86_64.VpaesCbc
public import Rind.X86_64.ValeAesGcm
public import Rind.X86_64.Abi.Vpaes
@[expose] public section

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.aes
open rind.x86_64.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes Rind.X86_64.Ssse3

theorem RawInput.valid {c : KeyCall} (h : RawInput c) (hc : c.Layout) : c.Valid := by
  have first : roundKey c.alg c.key 0 = raw c.key 0 := by
    cases c.alg <;> simp (disch := decide) only [roundKey, raw, keyWord_key]
  refine ⟨hc, ⟨first.symm ▸ h.first, ?_, ?_⟩⟩
  · intro e
    have eq : window192 c.key 0 = raw c.key 2 := by
      simp (disch := decide) only [window192, rind.vale.key192, raw, (lane32_mkfour _ _ _ _).2.2.1,
        (lane32_mkfour _ _ _ _).2.2.2, keyWord_key]
    rw [eq]
    exact h.extra192 e
  · intro e
    have eq : roundKey .AES_256 c.key 1 = raw c.key 4 := by
      simp (disch := decide) only [roundKey, raw, keyWord_key]
    rw [eq]
    exact h.extra256 e

private theorem setup {K : Type} {rust : Result (I32 × K)} {view : K → Schedule}
    {prog : VG.Prog isa} {a : Algorithm} {key : Slice U8}
    (link : VpaesLinked (keyCall rust view prog a key))
    (keys : Algorithm → List (BitVec 32) → Nat → Quad32)
    (spec : ∀ {c : KeyCall}, c.Valid → VG.WP isa prog c.start (c.Result (keys c.alg c.key))) :
    rust ⦃ r => r.1 = 0#i32 ∧ Holds (view r.2) a (keys a (seqNat8ToSeqNat32LE (bvs key.val))) ⦄ := by
  refine sysv_x86_64_call.vpaes link _ ?_
  rintro s ⟨p, hc, hi⟩
  obtain ⟨t, u, run, hu⟩ := spec (hi.valid hc)
  refine ⟨t, u, run, ⟨hu.keep, p, hc.stack, hu.stack, hu.frame⟩, ?_⟩
  rintro r ⟨ret, count, rows⟩
  refine ⟨?_, count.trans hu.count, fun i h => (rows i h).trans (hu.keysAt i h)⟩
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  exact ret.trans (by simp [hu.ret])

private theorem key_bits_eq (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    key_bits key = ok ⟨bits a⟩ := by
  simp only [key_bits, Slice.len_val, hk]
  cases a <;> rfl

theorem new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (cpu : low.x86_64.cpu.HaveSsse3) :
    VpaesKey.new key cpu ⦃ k => KeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  simp only [VpaesKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (setup (.set_encrypt a key hk) _ @set_encrypt_key_spec)
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  apply (WP.spec_ok k).mpr
  exact hs

theorem dec_new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (cpu : low.x86_64.cpu.HaveSsse3) :
    VpaesDecKey.new key cpu ⦃ k => DecKeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  simp only [VpaesDecKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (setup (.set_decrypt a key hk) _ @set_decrypt_key_spec)
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  apply (WP.spec_ok k).mpr
  exact hs

theorem KeyIs.encrypt {a kw k} (h : KeyIs a kw k) (b : Block) :
    VpaesKey.encrypt_block k b ⦃ r => r = storeBytes (aesEncrypt a kw (loadBytes b.val)) ⦄ := by
  refine sysv_x86_64_call.vpaes (.encrypt h b) _ ?_
  rintro s ⟨p, ptr, hc⟩
  obtain ⟨t, u, run, hu⟩ := encrypt_spec hc
  exact ⟨t, u, run, ⟨hu.keep, p, hc.stack.toAt, hu.stack, hu.frame⟩,
    fun _ hr => hr.trans (congrArg storeBytes hu.value)⟩

theorem DecKeyIs.decrypt {a kw k} (h : DecKeyIs a kw k) (b : Block) :
    VpaesDecKey.decrypt_block k b ⦃ r => r = storeBytes (aesDecrypt a kw (loadBytes b.val)) ⦄ := by
  refine sysv_x86_64_call.vpaes (.decrypt h b) _ ?_
  rintro s ⟨p, ptr, hc⟩
  obtain ⟨t, u, run, hu⟩ := decrypt_spec hc
  exact ⟨t, u, run, ⟨hu.keep, p, hc.stack.toAt, hu.stack, hu.frame⟩,
    fun _ hr => hr.trans (congrArg storeBytes hu.value)⟩

end rind.x86_64.vpaes
