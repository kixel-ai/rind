module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Poly1305State
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::x86_64::poly1305::Unbounded` computes RFC 8439's tag

`unbounded_spec`: `new`, any list of `add_bytes` calls and `finish` return
`poly1305.mac` of the bytes in order, whether the CPU check picks the AVX2
path or the scalar one, given only that the check returns. The scalar path is
`Rind.X86_64.Poly1305Scalar`'s and the AVX2 path's state
`Rind.X86_64.Poly1305State`'s, over any kernel that meets `Kernel`.
`avx2_kernel` is `Rind.X86_64.Poly1305x4Kernel`'s proof that `run_avx2`'s model
does.

None of this is about time: the theorems say what is returned, not what a
branch or an address depends on.
-/

namespace rind.x86_64.poly_unbounded
open rind.x86_64.chacha20 rind.x86_64.poly1305
open rind.x86_64.poly_scalar
open low.generic.poly1305_simd

/-- `low::x86_64::poly1305::Unbounded`, whichever path the CPU picked. -/
def Taken (key msg : List (BitVec 8)) : low.x86_64.poly1305.Unbounded → Prop
  | .Scalar p => Streaming key msg p
  | .Avx2 p => Holds key msg p.state

/-- `run_avx2` meets what `State::add_bytes` asks. -/
theorem avx2_kernel : Kernel
    low.x86_64.poly1305.Avx2Poly1305.add_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleArrayArrayU3245Shared2ArrayU325Shared3ArrayU325Shared4SliceArrayU8128OptionShared5ArrayU864ArrayArrayU3245
    () :=
  fun st r4 r8 cs c hs h4 h8 hR => rind.x86_64.poly1305x4.run_spec st r4 r8 cs c hs h4 h8 hR

theorem unbounded_new_spec (key : Std.Array U8 32#usize) (hc : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) :
    low.x86_64.poly1305.Unbounded.new key ⦃ u => Taken (bvs key.val) [] u ⦄ := by
  obtain ⟨t, ht⟩ := hc
  unfold low.x86_64.poly1305.Unbounded.new
  rw [ht, bind_ok]
  cases t with
  | none =>
    apply WP.spec_bind (new_spec key)
    intro p hp
    exact (WP.spec_ok _).2 hp
  | some t =>
    simp only [low.x86_64.poly1305.Avx2Poly1305.new, State.new]
    simp only [Aeneas.Std.bind_assoc]
    apply WP.spec_bind (new_spec key)
    intro p hp
    simp only [bind_ok, WP.spec_ok]
    exact ⟨hp, fun h => absurd h (by simp)⟩

theorem unbounded_add_bytes_spec (u : low.x86_64.poly1305.Unbounded) (key msg : List (BitVec 8)) (bytes : Slice U8)
    (hu : Taken key msg u) :
    u.add_bytes bytes ⦃ out => Taken key (msg ++ bvs bytes.val) out ⦄ := by
  unfold low.x86_64.poly1305.Unbounded.add_bytes
  cases u with
  | Scalar p =>
    apply WP.spec_bind (update_spec p key msg bytes hu)
    intro p hp
    exact (WP.spec_ok _).2 hp
  | Avx2 p =>
    simp only [low.x86_64.poly1305.Avx2Poly1305.add_bytes]
    simp only [Aeneas.Std.bind_assoc]
    apply WP.spec_bind (state_add_bytes_spec _ _ avx2_kernel p.state key msg bytes hu)
    intro p hp
    simp only [bind_ok, WP.spec_ok]
    exact hp

theorem unbounded_finish_spec (u : low.x86_64.poly1305.Unbounded) (key msg : List (BitVec 8)) (hu : Taken key msg u) :
    u.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ := by
  unfold low.x86_64.poly1305.Unbounded.finish
  cases u with
  | Scalar p => exact finish_any_spec p key msg hu
  | Avx2 p => exact finish_any_spec p.state.scalar key msg hu.1

/-- `new`, one `add_bytes` for each of `chunks`, then `finish`, as callers
run it. -/
def tag (key : Std.Array U8 32#usize) (chunks : List (Slice U8)) : Result (Std.Array U8 16#usize) := do
  let u ← low.x86_64.poly1305.Unbounded.new key
  let u ← chunks.foldlM low.x86_64.poly1305.Unbounded.add_bytes u
  u.finish

/-- RFC 8439's tag of a message however it is split across `add_bytes`
calls, on either path and whichever calls reach the AVX2 kernel. -/
theorem unbounded_spec (key : Std.Array U8 32#usize) (chunks : List (Slice U8))
    (hc : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) :
    tag key chunks ⦃ t => bvs t.val = poly1305.mac (bvs key.val) (chunks.flatMap fun c => bvs c.val) ⦄ := by
  have go (chunks : List (Slice U8)) : ∀ u msg, Taken (bvs key.val) msg u →
      chunks.foldlM low.x86_64.poly1305.Unbounded.add_bytes u ⦃ out =>
        Taken (bvs key.val) (msg ++ chunks.flatMap fun c => bvs c.val) out ⦄ := by
    induction chunks with
    | nil => intro u msg hu; exact (WP.spec_ok _).2 (by simpa using hu)
    | cons c cs ih =>
      intro u msg hu
      rw [List.foldlM_cons]
      apply WP.spec_bind (unbounded_add_bytes_spec u _ _ c hu)
      intro v hv
      rw [List.flatMap_cons, ← List.append_assoc]
      exact ih v _ hv
  unfold tag
  apply WP.spec_bind (unbounded_new_spec key hc)
  intro u hu
  apply WP.spec_bind (go chunks u [] hu)
  intro v hv
  exact unbounded_finish_spec v _ _ hv

end rind.x86_64.poly_unbounded
