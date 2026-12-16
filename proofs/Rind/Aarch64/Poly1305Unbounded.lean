module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Poly1305State
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::aarch64::poly1305::Unbounded` computes RFC 8439's tag

`unbounded_spec`: `new`, any list of `add_bytes` calls and `finish` return
`poly1305.mac` of the bytes in order. Every aarch64 target has NEON, so no CPU
check picks the path and the theorem takes no hypothesis. The state is
`Rind.Aarch64.Poly1305State`'s, over any kernel that meets `Kernel`;
`neon_kernel` is `Rind.Aarch64.Poly1305x4Kernel`'s proof that `run_neon`'s
model does.

None of this is about time: the theorems say what is returned, not what a
branch or an address depends on.
-/

namespace rind.aarch64.poly_unbounded
open rind.aarch64.poly1305
open rind.aarch64.poly_scalar
open low.generic.poly1305_simd

/-- `run_neon` meets what `State::add_bytes` asks. -/
theorem neon_kernel : Kernel
    low.aarch64.poly1305.Unbounded.add_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleArrayArrayU3245Shared2ArrayU325Shared3ArrayU325Shared4SliceArrayU8128OptionShared5ArrayU864ArrayArrayU3245
    () :=
  fun st r4 r8 cs c hs h4 h8 hR => rind.aarch64.poly1305x4.run_spec st r4 r8 cs c hs h4 h8 hR

theorem unbounded_new_spec (key : Std.Array U8 32#usize) :
    low.aarch64.poly1305.Unbounded.new key ⦃ u => Holds (bvs key.val) [] u.state ⦄ := by
  simp only [low.aarch64.poly1305.Unbounded.new, State.new]
  simp only [Aeneas.Std.bind_assoc]
  apply WP.spec_bind (new_spec key)
  intro p hp
  simp only [bind_ok, WP.spec_ok]
  exact ⟨hp, fun h => absurd h (by simp)⟩

theorem unbounded_add_bytes_spec (u : low.aarch64.poly1305.Unbounded) (key msg : List (BitVec 8)) (bytes : Slice U8)
    (hu : Holds key msg u.state) :
    u.add_bytes bytes ⦃ out => Holds key (msg ++ bvs bytes.val) out.state ⦄ := by
  unfold low.aarch64.poly1305.Unbounded.add_bytes
  apply WP.spec_bind (state_add_bytes_spec _ _ neon_kernel u.state key msg bytes hu)
  intro s hs
  exact (WP.spec_ok _).2 hs

theorem unbounded_finish_spec (u : low.aarch64.poly1305.Unbounded) (key msg : List (BitVec 8))
    (hu : Holds key msg u.state) :
    u.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ :=
  finish_any_spec u.state.scalar key msg hu.1

/-- `new`, one `add_bytes` for each of `chunks`, then `finish`, as callers
run it. -/
def tag (key : Std.Array U8 32#usize) (chunks : List (Slice U8)) : Result (Std.Array U8 16#usize) := do
  let u ← low.aarch64.poly1305.Unbounded.new key
  let u ← chunks.foldlM low.aarch64.poly1305.Unbounded.add_bytes u
  u.finish

/-- RFC 8439's tag of a message however it is split across `add_bytes`
calls, whichever of them reach the NEON kernel. -/
theorem unbounded_spec (key : Std.Array U8 32#usize) (chunks : List (Slice U8)) :
    tag key chunks ⦃ t => bvs t.val = poly1305.mac (bvs key.val) (chunks.flatMap fun c => bvs c.val) ⦄ := by
  have go (chunks : List (Slice U8)) : ∀ (u : low.aarch64.poly1305.Unbounded) msg, Holds (bvs key.val) msg u.state →
      chunks.foldlM low.aarch64.poly1305.Unbounded.add_bytes u ⦃ out =>
        Holds (bvs key.val) (msg ++ chunks.flatMap fun c => bvs c.val) out.state ⦄ := by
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
  apply WP.spec_bind (unbounded_new_spec key)
  intro u hu
  apply WP.spec_bind (go chunks u [] hu)
  intro v hv
  exact unbounded_finish_spec v _ _ hv

end rind.aarch64.poly_unbounded
