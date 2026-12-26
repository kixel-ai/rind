module
public import RindIsa.Proven.AArch64
public import RindIsa.Proven.X86_64
public import RindIsa.Drop
meta import RindIsa.Proven.AArch64
meta import RindIsa.Proven.X86_64
@[expose] public section

/-! The release inventory printed by rind-asm, including the two graphs
and the separately checked loop. A Rust path must identify one entry. -/

open Rind in
#guard ([AArch64.BnMulMont.path, X86_64.ChaCha20Ssse3.path] ++
  AArch64.proven.map (·.path) ++ AArch64.provenBlocks.map Prod.fst ++
  X86_64.proven.map (·.path) ++ X86_64.provenBlocks.map Prod.fst ++
  X86_64.provenParts.map Prod.fst).Nodup
