module
public import Rind.ReuseCache.Types
@[expose] public section
set_option linter.dupNamespace false

/-! `ReuseCache`'s methods over its atomics and cell, which Aeneas leaves
opaque: `rind.reuseCache.steps`. -/

namespace rind.low.generic.reuse_cache.ReuseCache

abbrev empty {T : Type} := rind.reuseCache.steps.empty (T := T)
abbrev full {T : Type} := rind.reuseCache.steps.full (T := T)
abbrev get {T : Type} := rind.reuseCache.steps.get (T := T)
abbrev first_use {T : Type} := rind.reuseCache.steps.first_use (T := T)
abbrev claim {T : Type} := rind.reuseCache.steps.claim (T := T)
abbrev publish {T : Type} := rind.reuseCache.steps.publish (T := T)

end rind.low.generic.reuse_cache.ReuseCache
