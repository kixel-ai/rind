module
public import Rind.ReuseCache.Funs
import all Rind.ReuseCache.TypesExternal
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! `ReuseCache`'s translated methods, proven from `rind.reuseCache.Contract`:
each returns nothing but values satisfying the cache's invariant, if its
build does. The theorems hold for any invariant, so they are private: only a
module that defines a key type's one invariant may import them
(`Rind.ReuseCache.TypesExternal`). -/

namespace rind.reuseCache

open low.generic.reuse_cache

variable {T T1 : Type}

/-- `new` returns, when its default does, a cache that takes any invariant. -/
theorem new_exists (D : core.default.Default T) (v : T) (h : D.default = ok v) :
    ∃ c, ReuseCache.new D = ok c ∧ ∀ P, Owns c P := by
  unfold ReuseCache.new
  simp only [h, bind_ok]
  exact contract.empty_spec v

/-- A clone owns what its source does. -/
theorem clone_spec (C : core.marker.Copy T) (D : core.default.Default T) (v : T) (h : D.default = ok v)
    (c : ReuseCache T) (P : T → Prop) (hc : Owns c P) :
    ReuseCache.Insts.CoreCloneClone.clone C D c ⦃ c' => Owns c' P ⦄ := by
  unfold ReuseCache.Insts.CoreCloneClone.clone
  apply WP.spec_bind (contract.get_spec P c hc)
  rintro (_ | w) hw
  · obtain ⟨c', hc', hP⟩ := new_exists D v h
    simpa [hc'] using hP P
  · exact contract.full_spec P w (hw w rfl)

/-- `get_or_build` returns nothing or a value satisfying the cache's invariant. -/
theorem get_or_build_spec {D : core.default.Default T} (B : core.ops.function.FnOnce T1 Unit T)
    (c : ReuseCache T) (build : T1) (P : T → Prop) (hc : Owns c P) (hbuild : B.call_once build () ⦃ P ⦄) :
    ReuseCache.get_or_build D B c build ⦃ r => r = none ∨ ∃ m, r = some m ∧ P m ⦄ := by
  have some_or {r : Option T} (h : ∀ v, r = some v → P v) : r = none ∨ ∃ m, r = some m ∧ P m := by
    cases r with
    | none => exact .inl rfl
    | some m => exact .inr ⟨m, rfl, h m rfl⟩
  unfold ReuseCache.get_or_build
  apply WP.spec_bind (contract.get_spec P c hc)
  rintro (_ | w) hw
  · apply WP.spec_bind (contract.first_use_spec c)
    rintro (_ | _) -
    · apply WP.spec_bind (contract.claim_spec c)
      rintro (_ | _) -
      · simp
      · exact WP.spec_bind hbuild fun v hv => WP.spec_mono (contract.publish_spec P c v hc hv) fun _ => some_or
    · simp
  · simpa using hw w rfl

/-- `get_or_build_spec` for builds that may diverge. -/
theorem get_or_build_dspec {D : core.default.Default T} (B : core.ops.function.FnOnce T1 Unit T)
    (c : ReuseCache T) (build : T1) (P : T → Prop) (hc : Owns c P) (hbuild : B.call_once build () ⦃ P ⦄div) :
    ReuseCache.get_or_build D B c build ⦃ r => r = none ∨ ∃ m, r = some m ∧ P m ⦄div := by
  have some_or {r : Option T} (h : ∀ v, r = some v → P v) : r = none ∨ ∃ m, r = some m ∧ P m := by
    cases r with
    | none => exact .inl rfl
    | some m => exact .inr ⟨m, rfl, h m rfl⟩
  unfold ReuseCache.get_or_build
  apply WP.dspec_bind (WP.spec_dspec _ _ _ (contract.get_spec P c hc))
  rintro (_ | w) hw
  · apply WP.dspec_bind (WP.spec_dspec _ _ _ (contract.first_use_spec c))
    rintro (_ | _) -
    · apply WP.dspec_bind (WP.spec_dspec _ _ _ (contract.claim_spec c))
      rintro (_ | _) -
      · simp [WP.dspec_ok]
      · exact WP.dspec_bind hbuild fun v hv =>
          WP.dspec_mono (WP.spec_dspec _ _ _ (contract.publish_spec P c v hc hv)) fun _ => some_or
    · simp [WP.dspec_ok]
  · simpa [WP.dspec_ok] using hw w rfl

/-- `get_or_build`, of a cache keeping only what `build` returns, returns
nothing or a value satisfying whatever `build`'s does. -/
theorem get_or_build_same_spec {D : core.default.Default T} (B : core.ops.function.FnOnce T1 Unit T)
    (c : ReuseCache T) (build : T1) (Q : T → Prop) (hc : Owns c fun v => B.call_once build () = ok v)
    (hbuild : B.call_once build () ⦃ Q ⦄) :
    ReuseCache.get_or_build D B c build ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄ := by
  have hself : B.call_once build () ⦃ v => B.call_once build () = ok v ⦄ := by
    generalize B.call_once build () = m at hbuild
    cases m <;> simp_all
  refine WP.spec_mono (get_or_build_spec B c build _ hc hself) ?_
  rintro r (rfl | ⟨m, rfl, hm⟩)
  · exact .inl rfl
  · exact .inr ⟨m, rfl, by rwa [hm, WP.spec_ok] at hbuild⟩

/-- `get_or_build_same_spec` for builds that may diverge. -/
theorem get_or_build_same_dspec {D : core.default.Default T} (B : core.ops.function.FnOnce T1 Unit T)
    (c : ReuseCache T) (build : T1) (Q : T → Prop) (hc : Owns c fun v => B.call_once build () = ok v)
    (hbuild : B.call_once build () ⦃ Q ⦄div) :
    ReuseCache.get_or_build D B c build ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄div := by
  have hself : B.call_once build () ⦃ v => B.call_once build () = ok v ⦄div := by
    generalize B.call_once build () = m at hbuild
    cases m <;> simp_all
  refine WP.dspec_mono (get_or_build_dspec B c build _ hc hself) ?_
  rintro r (rfl | ⟨m, rfl, hm⟩)
  · exact .inl rfl
  · exact .inr ⟨m, rfl, by rwa [hm, WP.dspec_ok] at hbuild⟩

/-- `get_or_build_now` returns a value satisfying the cache's invariant. -/
theorem get_or_build_now_spec {C : core.marker.Copy T} {D : core.default.Default T}
    (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1) (P : T → Prop) (hc : Owns c P)
    (hbuild : B.call_once build () ⦃ P ⦄) : ReuseCache.get_or_build_now C D B c build ⦃ P ⦄ := by
  unfold ReuseCache.get_or_build_now
  apply WP.spec_bind (contract.get_spec P c hc)
  rintro (_ | w) hw
  · apply WP.spec_bind hbuild
    intro v hv
    apply WP.spec_bind (contract.claim_spec c)
    rintro (_ | _) -
    · simpa using hv
    · exact WP.spec_bind (contract.publish_spec P c v hc hv) fun _ _ => by simpa using hv
  · simpa using hw w rfl

end rind.reuseCache
