module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.MlKemLayout
public import Rind.Aarch64.VgMlKemReleased
public import Rind.VgOutcome
public import VerifiedGarbage.Spec.MlKem.EncapsH
@[expose] public section

/-!
# pyca/verified-garbage's ML-KEM-768 behind `low::aarch64::mlkem768_vg`

`check_ek`, `call_encaps` and `call_encaps_h` each call one routine by the release build's words
(`Rind.Aarch64.Generated.VgLinked`). `Encaps::encaps` is translated: it picks a routine by whether the caller
has the key's hash and reads its return code. `RunsMlKemVg` holds VG's contracts of the three programs, which
`Rind.Aarch64.VgMlKemAudit` proves.
-/

open Aeneas Aeneas.Std Result ArmPilot.Routine VG.Spec.MlKem rind.aarch64.mlkem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.AArch64.Optimized (constants)
namespace rind.aarch64

/-- VG's calling convention with the tables that its encapsulation reads. -/
def mlkem768Abi : VG.Abi VG.AArch64.isa := VG.AArch64.abi.withConsts constants

/-- VG's ML-KEM-768 routines meet their contracts when they run. -/
structure RunsMlKemVg : Prop where
  check_ek : VgRuns VG.Impl.MlKem.AArch64.Fn.checkEk 0 (checkEkContract VG.AArch64.abi).pre
    (checkEkContract VG.AArch64.abi).post
  encaps : VgRuns (mlkem768EncapsCode false) 192 (encapsContract mlkem768Abi 192).pre (encapsContract mlkem768Abi 192).post
  encaps_h : VgRuns (mlkem768EncapsCode true) 192 (encapsHContract mlkem768Abi 192).pre
    (encapsHContract mlkem768Abi 192).post

@[step]
theorem vg_mlkem768_check_ek_spec (run : RunsMlKemVg) (self : low.aarch64.mlkem768_vg.Encaps)
    (ek : Std.Array U8 1184#usize) :
    low.aarch64.mlkem768_vg.Encaps.check_ek self ek ⦃ b => b = ekCheck mlKem768 (vgBytes ek) ⦄ := by
  refine WP.spec_mono (aapcs64.Released.spec (statics := []) (aapcs64_call.vgmlkem (.check_ek self ek)) run.check_ek
    mlkem768_check_ek_released mlkem768_check_ek_tables rfl fun a h _ => ?_) ?_
  · refine h.plain (sig := checkEkSig) (leak := none) ⟨by decide, rfl, ?_, trivial⟩
    simp [buffers, aapcs64.CallDesc.model, taint.regOf]
    rfl
  · rintro r ⟨a, b, out, h, post, -, rfl⟩
    have key := h.ref (r := .x0) (.head _)
    rw [abi.bytes_length, bytes_array] at key
    change (b.gpr .x0).setWidth 32 = if ekCheck mlKem768 (bytesAt a.mem (a.gpr .x0) 1184) then 1 else 0 at post
    rw [show bytesAt a.mem (a.gpr .x0) 1184 = vgBytes ek from key] at post
    cases valid : ekCheck mlKem768 (vgBytes ek) <;> rw [valid] at post
    · exact decide_eq_false (aapcs64.returned_u32.not.mpr (post ▸ by decide))
    · exact decide_eq_true (aapcs64.returned_u32.mpr post)

/-- What both encapsulation routines promise, over the values of Rust's arrays. -/
private theorem encaps_post {m m' : VG.Mem} {e b k c : VG.Addr} {x1 x0 : BitVec 64} {ek : Std.Array U8 1184#usize}
    {msg key₀ key : Std.Array U8 32#usize} {ct₀ ct : Std.Array U8 1088#usize}
    (he : memoryBytes m e (abi.bytes ek).length = abi.bytes ek)
    (hb : memoryBytes m b (abi.bytes msg).length = abi.bytes msg)
    (hk : abi.bytes key = memoryBytes m' k (abi.bytes key₀).length)
    (hc : abi.bytes ct = memoryBytes m' c (abi.bytes ct₀).length)
    (post : Outcome (fun iters => encapsInternal mlKem768 iters (bytesAt m e 1184) (bytesAt m b 32)) (x0.setWidth 32)
      (bytesAt m' k 32, bytesAt m' c 1088)) :
    Outcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes msg))
      (aapcs64.Returns.read (x1 ++ x0) : U32).bv (vgBytes key, vgBytes ct) := by
  rw [abi.bytes_length, bytes_array] at he hb hk hc
  rwa [show bytesAt m e 1184 = vgBytes ek from he, show bytesAt m b 32 = vgBytes msg from hb,
    show bytesAt m' k 32 = vgBytes key from hk.symm, show bytesAt m' c 1088 = vgBytes ct from hc.symm,
    aapcs64.returned_u32 (x1 := x1) |>.mp rfl] at post

theorem call_encaps_spec (run : RunsMlKemVg) (self : low.aarch64.mlkem768_vg.Encaps) (ek : Std.Array U8 1184#usize)
    (m key : Std.Array U8 32#usize) (ct : Std.Array U8 1088#usize) :
    low.aarch64.mlkem768_vg.Encaps.call_encaps self ek m key ct ⦃ r =>
      Outcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m)) r.1.bv
        (vgBytes r.2.1, vgBytes r.2.2) ⦄ := by
  refine WP.spec_mono (aapcs64.Released.spec (statics := constants) (aapcs64_call.vgmlkem (.encaps self ek m key ct))
    run.encaps mlkem768_encaps_released mlkem768_encaps_tables rfl fun a h _ => ?_) ?_
  · refine h.consts (sig := encapsSig)
      (leak := some fun ek _ _ _ _ m => leakRho (ekRho mlKem768 (bytesAt m ek 1184))) ⟨by decide, rfl, ?_, trivial⟩
    simp [buffers, aapcs64.CallDesc.model, taint.regOf]
    rfl
  · rintro r ⟨a, b, out, h, post, ret, rfl⟩
    obtain ⟨hk, ret⟩ := abi.contents_pair ret (.inl (by simp))
    exact encaps_post (h.ref (r := .x0) (.head _)) (h.ref (r := .x1) (.tail _ (.head _))) hk
      (abi.contents_pair ret (.inl (by simp))).1 post.1

theorem call_encaps_h_spec (run : RunsMlKemVg) (self : low.aarch64.mlkem768_vg.Encaps) (ek : Std.Array U8 1184#usize)
    (h m key : Std.Array U8 32#usize) (ct : Std.Array U8 1088#usize) (hash : vgBytes h = H (vgBytes ek)) :
    low.aarch64.mlkem768_vg.Encaps.call_encaps_h self ek h m key ct ⦃ r =>
      Outcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m)) r.1.bv
        (vgBytes r.2.1, vgBytes r.2.2) ⦄ := by
  refine WP.spec_mono (aapcs64.Released.spec (statics := constants) (aapcs64_call.vgmlkem (.encaps_h self ek h m key ct))
    run.encaps_h mlkem768_encaps_h_released mlkem768_encaps_h_tables rfl fun a e _ => ?_) ?_
  · have hek := e.ref (r := .x0) (.head _)
    have hh := e.ref (r := .x1) (.tail _ (.head _))
    rw [abi.bytes_length, bytes_array] at hek hh
    refine e.consts (sig := encapsHSig)
      (leak := some fun ek _ _ _ _ _ m => leakRho (ekRho mlKem768 (bytesAt m ek 1184))) ⟨by decide, rfl, ?_, ?_⟩
    · simp [buffers, aapcs64.CallDesc.model, taint.regOf]
      rfl
    · change bytesAt a.mem (a.gpr .x1) 32 = H (bytesAt a.mem (a.gpr .x0) 1184)
      exact hh.trans (hash.trans (congrArg H hek.symm))
  · rintro r ⟨a, b, out, e, post, ret, rfl⟩
    obtain ⟨hk, ret⟩ := abi.contents_pair ret (.inl (by simp))
    exact encaps_post (e.ref (r := .x0) (.head _)) (e.ref (r := .x2) (.tail _ (.tail _ (.head _)))) hk
      (abi.contents_pair ret (.inl (by simp))).1 post.1

@[step]
theorem vg_mlkem768_encaps_spec (run : RunsMlKemVg) (self : low.aarch64.mlkem768_vg.Encaps)
    (ek : Std.Array U8 1184#usize) (h : Option (Std.Array U8 32#usize)) (m : Std.Array U8 32#usize)
    (hh : ∀ h', h = some h' → vgBytes h' = H (vgBytes ek)) :
    low.aarch64.mlkem768_vg.Encaps.encaps self ek h m ⦃ r =>
      vgOutcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m))
        (fun kc => (vgBytes kc.1, vgBytes kc.2)) r ⦄ := by
  have read {r : U32} {key : Std.Array U8 32#usize} {ct : Std.Array U8 1088#usize}
      (post : Outcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m)) r.bv (vgBytes key, vgBytes ct)) :
      core.bool.Bool.then_some (r = 1#u32) (key, ct) ⦃ r =>
        vgOutcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m))
          (fun kc => (vgBytes kc.1, vgBytes kc.2)) r ⦄ := by
    rcases post with ⟨code, ok⟩ | ⟨code, fail⟩
    · obtain rfl : r = 1#u32 := UScalar.eq_equiv_bv_eq .. |>.mpr code
      simpa [core.bool.Bool.then_some, vgOutcome] using ok
    · obtain rfl : r = 0#u32 := UScalar.eq_equiv_bv_eq .. |>.mpr code
      simpa [core.bool.Bool.then_some, vgOutcome] using fail
  unfold low.aarch64.mlkem768_vg.Encaps.encaps
  cases h with
  | none =>
    step with call_encaps_spec run self ek m _ _ as ⟨r, post⟩
    obtain ⟨ok, key, ct⟩ := r
    simpa only [uncurry_apply_pair, bind_ok] using read post
  | some h =>
    step with call_encaps_h_spec run self ek h m _ _ (hh h rfl) as ⟨r, post⟩
    obtain ⟨ok, key, ct⟩ := r
    simpa only [uncurry_apply_pair, bind_ok] using read post

namespace MlKemLayout

/-- What rind asks of pyca/verified-garbage's encapsulation, for a rank-3 matrix alone: its CPU probe, the SHA3
instructions' own on Apple's cores, answers, and its routines meet their contracts (`rind.aarch64.runsMlKemVg`). -/
def EncapsProbe (k : ℕ) : Prop :=
  k = 3 → (∃ o, low.aarch64.cpu.HaveSha3.check_fast = ok o) ∧ RunsMlKemVg

theorem encaps_check (h : EncapsProbe 3) : ∃ o, low.aarch64.mlkem768_vg.Encaps.check = ok o :=
  encaps_check_eq ▸ (h rfl).1

theorem encaps_runs (h : EncapsProbe 3) : RunsMlKemVg := (h rfl).2

theorem encapsProbe_of_ne {k : ℕ} (h : k ≠ 3) : EncapsProbe k := fun h3 => absurd h3 h

end MlKemLayout
end rind.aarch64
