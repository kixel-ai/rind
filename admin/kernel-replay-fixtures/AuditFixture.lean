import Lean
open Lean in
run_meta addDecl <| .axiomDecl {
  name := `unpinned, levelParams := [], type := mkConst ``True, isUnsafe := false }
