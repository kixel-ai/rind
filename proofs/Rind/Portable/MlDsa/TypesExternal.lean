module
public import Rind.Portable.Types
public import Rind.ReuseCache
@[expose] public section

namespace rind.portable

/-- The expansion cache uses the same quoted Rust model on every target. -/
abbrev low.generic.reuse_cache.ReuseCache := rind.reuseCache.ReuseCache

end rind.portable
