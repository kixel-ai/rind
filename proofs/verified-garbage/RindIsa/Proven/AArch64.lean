module
public import RindIsa.Proven.AArch64.Aes
public import RindIsa.Proven.AArch64.AesGcm
public import RindIsa.Proven.AArch64.AesGcmShort
public import RindIsa.Proven.AArch64.Argon2
public import RindIsa.Proven.AArch64.Bignum
public import RindIsa.Proven.AArch64.ChaCha20Poly1305
public import RindIsa.Proven.AArch64.Compare
public import RindIsa.Proven.AArch64.GhashNeon
public import RindIsa.Proven.AArch64.GhashPmull
public import RindIsa.Proven.AArch64.MixAdd
public import RindIsa.Proven.AArch64.MlDsa
public import RindIsa.Proven.AArch64.MlKem
public import RindIsa.Proven.AArch64.PointSelect
public import RindIsa.Proven.AArch64.RsaMont
public import RindIsa.Proven.AArch64.Sha256
public import RindIsa.Proven.AArch64.Vpaes
public import RindIsa.Proven.AArch64.Zero
@[expose] public section

namespace Rind.AArch64

def proven : List Proven :=
  [functions.Aes,
   functions.AesGcm,
   functions.AesGcmShort,
   functions.Argon2,
   functions.ChaCha20Poly1305,
   functions.GhashNeon,
   functions.GhashPmull,
   functions.MlKem,
   functions.PointSelect,
   functions.Sha256,
   functions.Vpaes,
   functions.Zero].flatten

def provenBlocks : List (String × VG.Prog isa) :=
  [blocks.Bignum,
   blocks.Compare,
   blocks.MixAdd,
   blocks.MlDsa].flatten

end Rind.AArch64
