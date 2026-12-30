module
public import Rind.Armv7.Poly1305Mac
public import Rind.Armv7.Poly26Stream
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::arm::poly1305::Unbounded`

Neither path counts a total length: with NEON, the code `Rind.Armv7.Poly1305Mac`
proves, and without it the 26-bit limbs `Rind.Armv7.Poly26Stream` proves.
-/

namespace rind.armv7.poly_simd
open rind.armv7.chacha20

abbrev Unbounded := low.arm.poly1305.Unbounded

/-- The NEON check returns. -/
def RunsPoly : Prop := ∃ o, low.arm.cpu.HaveNeon.check = ok o

namespace Unbounded

/-- `p` has absorbed `msg` under `key`. -/
def Tracks (key msg : List (BitVec 8)) : Unbounded → Prop
  | .Neon s => ∃ k m : List U8, bvs k = key ∧ bvs m = msg ∧ rind.armv7.poly1305.StateFor k m s
  | .Portable p => poly26.Streaming key msg p

theorem new_spec (polys : RunsPoly) (key : Std.Array U8 32#usize) :
    low.arm.poly1305.Unbounded.new key ⦃ p => Tracks (bvs key.val) [] p ⦄ := by
  obtain ⟨t, ht⟩ := polys
  unfold low.arm.poly1305.Unbounded.new
  simp only [ht, bind_ok]
  cases t with
  | none =>
    apply WP.spec_bind (poly26.new_spec key)
    intro p hp
    exact (WP.spec_ok _).2 hp
  | some t =>
    apply WP.spec_bind (rind.armv7.poly1305.new_state key t)
    intro s hs
    exact (WP.spec_ok _).2 ⟨key.val, [], rfl, rfl, hs⟩

theorem update_spec (_ : RunsPoly) {key msg : List (BitVec 8)} {p : Unbounded} (hp : Tracks key msg p)
    (bytes : Slice U8) :
    p.add_bytes bytes ⦃ q => Tracks key (msg ++ bvs bytes.val) q ⦄ := by
  cases p with
  | Portable p =>
    unfold low.arm.poly1305.Unbounded.add_bytes
    apply WP.spec_bind (poly26.update_spec p key msg bytes hp)
    intro p' hp'
    exact (WP.spec_ok _).2 hp'
  | Neon s =>
    obtain ⟨k, m, rfl, rfl, hs⟩ := hp
    unfold low.arm.poly1305.Unbounded.add_bytes
    apply WP.spec_bind (rind.armv7.poly1305.update_spec k m s bytes hs)
    intro s' hs'
    exact (WP.spec_ok _).2 ⟨k, m ++ bytes.val, rfl, by simp [bvs], hs'⟩

theorem finish_spec {key msg : List (BitVec 8)} {p : Unbounded} (hp : Tracks key msg p) :
    p.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ := by
  cases p with
  | Portable p => exact poly26.finish_spec p key msg hp
  | Neon s =>
    obtain ⟨k, m, rfl, rfl, hs⟩ := hp
    exact rind.armv7.poly1305.finish_spec k m s hs

end Unbounded
end rind.armv7.poly_simd
