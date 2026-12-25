module
public import Lean
public meta import Lean

open Lean Meta Elab

public meta section

namespace rind.witness

private def requireOpaque (attr decl : Name) : AttrM Unit := do
  -- A module's exported view shows an opaque constant as an axiom.
  unless ((← getEnv).setExporting false).find? decl matches some (.opaqueInfo _) do
    throwError "@[{attr}] marks an opaque declaration, which {decl} is not"

/-- Marks an opaque stand-in for the CPU, the system or the allocator. A
hypothesis witness may assume a return of its. `admin/lean-modules` lists the
modules that may use it. -/
initialize externalAttr : TagAttribute ←
  registerTagAttribute `rind_external "a witness may assume what this external returns"
    fun decl => requireOpaque `rind_external decl

syntax (name := rindDispatchModel) "rind_dispatch_model " ident : attr

/-- Names the one model a witness may equate a whole opaque dispatch function
to, so neither a predicate on the dispatch nor another function can serve as a
fact. The model is defined later, so its name is taken as written, in full. -/
initialize dispatchModelAttr : ParametricAttribute Name ←
  registerParametricAttribute {
    name := `rindDispatchModel
    descr := "the model a witness may equate this dispatch function to"
    getParam := fun decl stx => do
      requireOpaque `rind_dispatch_model decl
      match stx with
      | `(attr| rind_dispatch_model $model:ident) => return model.getId
      | _ => throwUnsupportedSyntax }

end rind.witness
