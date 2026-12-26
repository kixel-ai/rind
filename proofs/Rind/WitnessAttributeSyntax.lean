module

/-- Declaration-local witness markers. These expand to compiler attributes so
marking an external does not import the proof-only witness checker. -/
syntax "rind_external" : attr
syntax "rind_dispatch_model " ident : attr

macro_rules
  | `(attr| rind_external) => `(attr| inline)
  | `(attr| rind_dispatch_model rind.x86_64.witness.sha1Model) => `(attr| noinline)
  | `(attr| rind_dispatch_model rind.x86_64.witness.sha1PaddedModel) => `(attr| macro_inline)
