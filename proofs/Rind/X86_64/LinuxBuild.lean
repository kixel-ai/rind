module
public import Rind.X86_64.FunsExternal
@[expose] public section

/-!
# rind's Linux build

`admin/prove` checks the objects of the `x86_64-unknown-linux-gnu` build, so
rind's proofs of aws-lc's routines are of those objects. Where
`admin/apple-bytes` cannot show that Apple's build holds the same bytes, the
axioms restating those proofs take `LinuxBuild`.
-/

namespace rind.x86_64

/-- rind's build is the `x86_64-unknown-linux-gnu` target's, whose objects
`admin/prove` checks. Apple's SSSE3 ChaCha20 copy lacks the Linux
entry alignment. The Lean proof of
`bn_mulx4x_mont` covers a shorter section than Apple's copy.
Callers and witnesses supply the positive build fact explicitly. -/
abbrev LinuxBuild : Prop := build.isLinuxGnu = Aeneas.Std.Result.ok true

end rind.x86_64
