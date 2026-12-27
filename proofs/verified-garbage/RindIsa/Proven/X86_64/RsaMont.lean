module
public import RindIsa.X86_64.MontNohw
public import RindIsa.X86_64.Mul4x
public import RindIsa.X86_64.Mul4xInternal
public import RindIsa.X86_64.Mulx4x
public import RindIsa.X86_64.Mulx4xInternal
public import RindIsa.X86_64.Post4x
public import RindIsa.X86_64.Postx4x
public import RindIsa.X86_64.Power5
public import RindIsa.X86_64.Powerx5
public import RindIsa.X86_64.RsazGather5
public import RindIsa.X86_64.RsazMul
public import RindIsa.X86_64.RsazNorm2Red
public import RindIsa.X86_64.RsazRed2Norm
public import RindIsa.X86_64.RsazScatter5
public import RindIsa.X86_64.RsazSqr
public import RindIsa.X86_64.Sqr8x
public import RindIsa.X86_64.Sqr8xMont
public import RindIsa.X86_64.Sqrx8x
public import RindIsa.X86_64.Sqrx8xMont
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.RsaMont : List Proven :=
  [{ path := "rind::low::x86_64::mont::bn_mul_mont_nohw", prog := MontNohw.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_mul4x_mont", prog := Mul4x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_mulx4x_mont", prog := Mulx4x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_sqrx8x_internal", prog := Sqrx8x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_sqrx8x_mont", prog := Sqrx8xMont.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_sqr8x_internal", prog := Sqr8x.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont::bn_sqr8x_mont", prog := Sqr8xMont.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_postx4x_internal", prog := Postx4x.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_mulx4x_internal", prog := Mulx4xInternal.prog, ret := repRet,
     statics := [(Mulx4xInternal.incName, "rind::low::x86_64::mont_exp::INC", Mulx4xInternal.incWords)] },
   { path := "rind::low::x86_64::mont_exp::bn_powerx5", prog := Powerx5.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_post4x_internal", prog := Post4x.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::mont_exp::bn_mul4x_internal", prog := Mul4xInternal.prog, ret := repRet,
     statics := [(Mulx4xInternal.incName, "rind::low::x86_64::mont_exp::INC", Mulx4xInternal.incWords)] },
   { path := "rind::low::x86_64::mont_exp::bn_power5", prog := Power5.prog, ret := repRet, statics := [] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_mul_avx2", prog := RsazMul.prog, ret := repRet,
     statics := [(RsazMul.andMaskName, "rind::low::x86_64::rsaz::AND_MASK", RsazMul.andMask)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_sqr_avx2", prog := RsazSqr.prog, ret := repRet,
     statics := [(RsazSqr.andMaskName, "rind::low::x86_64::rsaz::AND_MASK", RsazSqr.andMask)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_scatter5_avx2", prog := RsazScatter5.prog, ret := repRet,
     statics := [(RsazScatter5.scatterPermdName, "rind::low::x86_64::rsaz::SCATTER_PERMD", RsazScatter5.scatterPermd)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_gather5_avx2", prog := RsazGather5.prog, ret := repRet,
     statics := [(RsazScatter5.scatterPermdName, "rind::low::x86_64::rsaz::SCATTER_PERMD", RsazScatter5.scatterPermd)] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_norm2red_avx2", prog := RsazNorm2Red.prog, ret := repRet,
     statics := [] },
   { path := "rind::low::x86_64::rsaz::rsaz_1024_red2norm_avx2", prog := RsazRed2Norm.prog, ret := repRet,
     statics := [] }]

end Rind.X86_64
