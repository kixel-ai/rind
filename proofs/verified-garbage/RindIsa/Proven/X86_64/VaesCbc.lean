module
public import RindIsa.X86_64.AesCbcVaes
public import RindIsa.X86_64.AesHwCbc
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

/-- Parts of functions whose whole body does not yet lay out in `layout`,
proven on their own: each function's Rust path, byte offset and program.
`vg-cosim --rind` cosimulates their instructions, and `admin/prove`
checks the encoded bytes at that offset in the release function. -/
def provenParts : List (String × Nat × VG.Prog isa) :=
  [("rind::low::x86_64::aes_cbc::aes_hw_cbc_encrypt", 0x30, AesHwCbc.encLoop)]

def functions.VaesCbc : List Proven :=
  [{ path := "rind::low::x86_64::aes_cbc::aes_cbc_decrypt_vaes", prog := AesCbcVaes.prog,
     ret := plainRet, statics := [] }]

end Rind.X86_64
