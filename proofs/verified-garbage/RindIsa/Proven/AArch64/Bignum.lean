module
public import RindIsa.AArch64.BignumCmpLt
public import RindIsa.AArch64.BignumDemont
public import RindIsa.AArch64.BignumEq
public import RindIsa.AArch64.BignumModAdd
public import RindIsa.AArch64.BignumModSub
public import RindIsa.AArch64.BignumModinv
public import RindIsa.AArch64.BignumMontmul
public import RindIsa.AArch64.BignumMux
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def blocks.Bignum : List (String × VG.Prog isa) :=
  [("rind::low::aarch64::bignum_eq::bignum_eq", BignumEq.prog),
   ("rind::low::aarch64::bignum_cmp_lt::bignum_cmp_lt", BignumCmpLt.prog),
   ("rind::low::aarch64::bignum_mux::bignum_mux_unchecked", BignumMux.prog),
   ("rind::low::aarch64::bignum_modadd::bignum_modadd_unchecked", BignumModAdd.prog),
   ("rind::low::aarch64::bignum_modsub::bignum_modsub_unchecked", BignumModSub.prog),
   ("rind::low::aarch64::bignum_demont::bignum_demont_unchecked", BignumDemont.prog),
   ("rind::low::aarch64::bignum_montmul::bignum_montmul_unchecked", BignumMontmul.prog),
   ("rind::low::aarch64::bignum_modinv::bignum_modinv_unchecked", BignumModinv.prog)]

end Rind.AArch64
