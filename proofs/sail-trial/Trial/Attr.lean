module
public meta import Lean.Meta.Tactic.Simp.Attr
@[expose] public section
open Lean Meta Parser

/-- Rewrites Sail's bit operations into Lean's own, at widths Lean can compute. Written out, instead of
`register_simp_attr`, for a name that `admin/tcb-allowlist` can pin. -/
meta initialize Trial.sailRules : SimpExtension ← registerSimpAttr `sail "Sail's bit operations as Lean's own"
syntax (name := Parser.Attr.sail) "sail" (Tactic.simpPre <|> Tactic.simpPost)? unicode(" ←", " <-")? (prio)? : attr
