module
public import Rind.Sha3
public import Rind.Sha2
public import Rind.Rsa
public import Rind.Exec.SlhDsa
@[expose] public section

namespace rind.spec.slhdsa

/-- Table 2's signature lengths; its `m`, the bytes algorithm 19's lines 6
to 8 take from the digest, `ceil(k a / 8) + ceil((h - h / d) / 8) +
ceil(h / (8 d))`; its `h'`, with `h = d h'`; and `len = 2n + 3` for
`lg_w = 4`. -/
theorem table2 :
    all.map Params.sigLen = [7856, 17088, 16224, 35664, 29792, 49856,
      7856, 17088, 16224, 35664, 29792, 49856] ∧
    all.all (fun P => P.m == (P.k * P.a + 7) / 8 + (P.h - P.hp + 7) / 8 + (P.hp + 7) / 8) ∧
    all.all (fun P => P.len == 2 * P.n + 3 && P.hp * P.d == P.h) := by
  decide

end rind.spec.slhdsa
