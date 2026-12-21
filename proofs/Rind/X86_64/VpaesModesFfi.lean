module
public import Rind.X86_64.VpaesFfi
public import Rind.X86_64.VpaesCtr
public import Rind.X86_64.VpaesCbc
@[expose] public section

/-!
# From the in-place mode calls to their block equations

The call bindings use the slice length, equal input and output pointers
and a shared schedule. CBC's writable IV is the copy local to the Rust
wrapper. Its value after the call is unobservable by the caller.
-/

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.aes
open rind.x86_64.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes

theorem KeyIs.ctr32 {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length < 2 ^ 63) :
    VpaesKey.Insts.RindLowGenericCtrCtr32.ctr32 k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt a kw (aesCtr32Block (loadBytes iv.val) i) ⦄ := by
  refine sysv_x86_64_call.vpaes (.ctr h iv blocks hn) _ ?_
  rintro s ⟨p, ptr, hb, len⟩
  obtain ⟨t, u, run, hu⟩ := ctr_spec hb len
  exact ⟨t, u, run, ⟨hu.keep, p, hb.stack.toAt, hu.stack, hu.frame⟩,
    fun _ ⟨hl, hr⟩ => ⟨hl, fun i hi => (hr i hi).trans (hu.result i hi)⟩⟩

private theorem cbc_run {a kw K} {key : K} {dec} (h : CbcSchedule a kw key dec) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) (Q : Slice Block → Prop)
    (done : ∀ s p ptr, let b := batch a kw iv blocks s p ptr
      ∀ r : Slice Block, r.length = blocks.length →
        (∀ i < blocks.length, loadBytes r.val[i]!.val = b.cbc dec i) → Q r) :
    cbc blocks key iv (if dec then 0#i32 else 1#i32) ⦃ r => Q r ⦄ := by
  unfold cbc
  apply WP.spec_bind (UScalar.mul_spec (x := 16#usize) (y := blocks.len)
    (by simp only [Slice.len_val, UScalar.max_USize_eq]; scalar_tac))
  intro bytes hbytes
  have len : bytes.val = 16 * blocks.length := by simpa using hbytes
  have hu : Usize.max < 2 ^ 64 := by
    rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
  apply WP.spec_bind (sysv_x86_64_call.vpaes (.cbc h iv blocks bytes len (by omega))
    (fun r => Q r.1) ?_)
  · rintro ⟨r, _⟩ hr
    exact (WP.spec_ok r).mpr hr
  rintro s ⟨p, ptr, hb⟩
  obtain ⟨t, u, run, hu, _⟩ := cbc_spec hb
  exact ⟨t, u, run, ⟨hu.keep, p, hb.stack.toAt, hu.stack, hu.frame⟩,
    fun r ⟨hl, hr⟩ => done s p ptr r.1 hl fun i hi => (hr i hi).trans (hu.result i hi)⟩

theorem KeyIs.cbc_encrypt {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesKey.cbc_encrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt a kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i-1]!.val) ⦄ := by
  apply cbc_run (.enc h) iv blocks hn
  intro s p ptr b r hl hr
  refine ⟨hl, ?_⟩
  intro i hi
  rw [hr i hi]
  cases i with
  | zero => rfl
  | succ i =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, hr i (by omega)]
    rfl

theorem DecKeyIs.cbc_decrypt {a kw k} (h : DecKeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesDecKey.cbc_decrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesDecrypt a kw (loadBytes blocks.val[i]!.val) ^^^
          if i = 0 then loadBytes iv.val else loadBytes blocks.val[i-1]!.val ⦄ := by
  apply cbc_run (.dec h) iv blocks hn
  intro s p ptr b r hl hr
  refine ⟨hl, ?_⟩
  intro i hi
  rw [hr i hi]
  cases i <;> rfl

end rind.x86_64.vpaes
