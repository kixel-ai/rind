module
public import RindIsa.Proven.X86_64.AesGcm
public import RindIsa.Proven.X86_64.Affine
public import RindIsa.Proven.X86_64.Argon2
public import RindIsa.Proven.X86_64.ChaCha20
public import RindIsa.Proven.X86_64.ChaCha20Poly1305
public import RindIsa.Proven.X86_64.Compare
public import RindIsa.Proven.X86_64.CopyRow
public import RindIsa.Proven.X86_64.Ghash
public import RindIsa.Proven.X86_64.GhashClmul
public import RindIsa.Proven.X86_64.Keccak
public import RindIsa.Proven.X86_64.MixAdd
public import RindIsa.Proven.X86_64.MlDsa
public import RindIsa.Proven.X86_64.MlKem
public import RindIsa.Proven.X86_64.RsaMont
public import RindIsa.Proven.X86_64.Sha1
public import RindIsa.Proven.X86_64.Sha2
public import RindIsa.Proven.X86_64.Sha256x8
public import RindIsa.Proven.X86_64.VaesCbc
public import RindIsa.Proven.X86_64.Vpaes
public import RindIsa.Proven.X86_64.Zero
@[expose] public section

namespace Rind.X86_64

def proven : List Proven :=
  [functions.AesGcm,
   functions.Affine,
   functions.Argon2,
   functions.ChaCha20Poly1305,
   functions.CopyRow,
   functions.Ghash,
   functions.MlKem,
   functions.RsaMont,
   functions.Sha1,
   functions.Sha2,
   functions.VaesCbc,
   functions.Vpaes,
   functions.Zero].flatten

def provenBlocks : List (String × VG.Prog isa) :=
  [blocks.Compare,
   blocks.GhashClmul,
   blocks.Keccak,
   blocks.MixAdd,
   blocks.MlDsa,
   blocks.MlKem,
   blocks.Sha256x8].flatten

end Rind.X86_64
