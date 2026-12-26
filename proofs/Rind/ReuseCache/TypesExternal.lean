module
public import Aeneas
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# What the proofs assume of `ReuseCache`

Aeneas translates `ReuseCache`'s `new`, `get_or_build`, `get_or_build_now` and
`clone` (`rind/src/low/generic/reuse_cache.rs`) into `Rind.ReuseCache.Funs`,
once for every target, whose translations find them in the namespace above
their own. It leaves opaque the type, whose `AtomicU32` and `UnsafeCell` it
cannot translate, and the six methods that touch them. `Contract` is all a
proof may use of those seven, and `Rind.ReuseCache` proves the translated
methods from it.

`Owns c P` is the invariant of a cache: every value its uses publish satisfies
`P`. So a value any use finds does too, whatever other threads do meanwhile.
The contract states both sides, and each use's theorem has to prove its own:
nothing is known of a `publish` whose value is not shown to satisfy the
cache's `P`, and no rule weakens `P`.

**Each key's cache must have one `P`, and the contract cannot say so.** The
translation passes `&self` by value and returns nothing for it, so one Lean
value stands for a cache before and after every use, and a new one takes any
`P`. If one use's theorem took `P₁` and another's `P₂`, both would follow from
the contract, yet the second use could find the first's value, which need not
satisfy `P₂`. A claim that a new cache takes every `P` also stops being true
at the first publish, while its Lean value lives on.

So `Owns`, the contract, and `Rind.ReuseCache`'s theorems are private. Only
the modules below import them, as `admin/lean-modules` checks, and each
defines the one invariant of a key type's cache, whose body it does not
expose:

| Key | Cache | What it keeps | Invariant |
| --- | --- | --- | --- |
| P-256's, P-384's and P-521's `VerifyingKey` | `slices` | the four slices of the key's point | `Caches`, `P384.Caches` and `P521.Caches`, in `P256Ecdsa`, `P384Ecdsa` and `P521Ecdsa` |
| ECDSA's `SigningKey` on P-256, P-384 and P-521 | `public_key` | X9.62's encoding of the key's scalar times G | `KeepsPublicKey`, `KeepsPublicKey384` and `KeepsPublicKey521`, in `P256Ecdsa`, `P384Signature` and `P521Signature` |
| ML-DSA's `PublicKey`, for each parameter set | `expanded` | what `expand_public` returns of the key's encoding | `MlDsaVerify.Owned`, in `MlDsaVerify` |

Every other module reaches a cache through those modules' theorems, which say
that a new key has its type's invariant and that a use of a key with it
returns such a value. A theorem that names another predicate does not
compile, as `Rind.ReuseCacheTest` checks.

`contract` is opaque and no axiom: Lean checks that something meets it, and
no proof can see what. That rind's six methods meet it is assumed.
`admin/loom` checks it of the Rust file itself, in every order the steps of
two threads can take under the C11 memory model, and of three within a
bound on preemptions.
-/

namespace rind.reuseCache

/-- `ReuseCache` and its opaque methods. -/
public structure Steps where
  /-- `ReuseCache`. -/
  Cache : Type → Type
  empty {T : Type} : T → Result (Cache T)
  full {T : Type} : T → Result (Cache T)
  get {T : Type} : Cache T → Result (Option T)
  first_use {T : Type} : Cache T → Result Bool
  claim {T : Type} : Cache T → Result Bool
  publish {T : Type} : Cache T → T → Result (Option T)

/-- What `ReuseCache`'s opaque methods promise each use, for any `P`. -/
structure Contract extends Steps where
  /-- Every value the cache's uses publish satisfies the predicate. -/
  Owns {T : Type} : Cache T → (T → Prop) → Prop
  /-- A cache nothing is published to takes any invariant. Its uses must then
  all be given the same one, which nothing here can require. -/
  empty_spec {T : Type} (placeholder : T) : ∃ c, empty placeholder = ok c ∧ ∀ P, Owns c P
  /-- A cache made with a value keeps that one. -/
  full_spec {T : Type} (P : T → Prop) (v : T) (hv : P v) : full v ⦃ c => Owns c P ⦄
  /-- A kept value is one a use published. -/
  get_spec {T : Type} (P : T → Prop) (c : Cache T) (hc : Owns c P) : get c ⦃ r => ∀ v, r = some v → P v ⦄
  /-- Which use is the first is never known. -/
  first_use_spec {T : Type} (c : Cache T) : first_use c ⦃ _ => True ⦄
  /-- Nor is which use publishes. -/
  claim_spec {T : Type} (c : Cache T) : claim c ⦃ _ => True ⦄
  /-- A use may publish only a value satisfying the invariant. -/
  publish_spec {T : Type} (P : T → Prop) (c : Cache T) (v : T) (hc : Owns c P) (hv : P v) :
    publish c v ⦃ r => ∀ w, r = some w → P w ⦄

/-- `ReuseCache`'s opaque methods. The value shows only that the contract can
be met, by a cache that keeps what it was made with. -/
opaque contract : Contract := {
  Cache := Option
  Owns := fun c P => ∀ v, c = some v → P v
  empty := fun _ => ok none
  full := fun v => ok (some v)
  get := fun c => ok c
  first_use := fun _ => ok true
  claim := fun _ => ok false
  publish := fun _ v => ok (some v)
  empty_spec := fun _ => ⟨none, rfl, fun _ _ h => nomatch h⟩
  full_spec := fun _ _ hv => (WP.spec_ok _).2 fun _ h => Option.some.inj h ▸ hv
  get_spec := fun _ _ hc => (WP.spec_ok _).2 hc
  first_use_spec := fun _ => (WP.spec_ok _).2 trivial
  claim_spec := fun _ => (WP.spec_ok _).2 trivial
  publish_spec := fun _ _ _ _ hv => (WP.spec_ok _).2 fun _ h => Option.some.inj h ▸ hv }

/-- `contract`'s methods, which its importers see without what it promises. -/
public def steps : Steps := contract.toSteps

/-- Every value `c`'s uses publish satisfies `P`. -/
abbrev Owns {T : Type} (c : steps.Cache T) (P : T → Prop) : Prop := contract.Owns c P

end rind.reuseCache

/-- `low::generic::reuse_cache::ReuseCache`. -/
public abbrev rind.low.generic.reuse_cache.ReuseCache : Type → Type := rind.reuseCache.steps.Cache
