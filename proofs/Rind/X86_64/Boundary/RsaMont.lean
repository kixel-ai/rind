module
import all Rind.X86_64.Abi.Mont
import all Rind.X86_64.Abi.MontNohw
import all Rind.X86_64.Abi.RsaMont
import Rind.X86_64.Boundary
import Rind.X86_64.Kraken.Boundary
import all Rind.X86_64.MontNohwBridge
import all Rind.X86_64.MontNohwProof
import all Rind.X86_64.Mul4xProof
import all Rind.X86_64.Mulx4xProof
import all Rind.X86_64.Power5Proof
import all Rind.X86_64.Powerx5Proof
import all Rind.X86_64.Sqr8xInternal
import all Rind.X86_64.Sqrx8xInternal
import all Rind.X86_64.RsazGather5Proof
import all Rind.X86_64.RsazMulProof
import all Rind.X86_64.RsazNorm2RedProof
import all Rind.X86_64.RsazRed2NormProof
import all Rind.X86_64.RsazScatter5Proof
import all Rind.X86_64.RsazSqrProof
import Rind.X86_64.SysVProof

theorem rind.x86_64.mont_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.MontLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem rind.x86_64.montnohw_possible {α} [rind.abi.Layout α] {c : rind.x86_64.kraken.Call α} :
    rind.x86_64.MontNohwLinked c → rind.x86_64.kraken.Possible c := by
  -- The code names no symbol, so any name will do.
  have ok : Rind.X86_64.Ground.links "" rind.x86_64.kraken.MontNohw.code = true := by decide +kernel
  rintro ⟨⟩; exact Rind.X86_64.Ground.possible "" (by simp [rind.x86_64.montNohwCall]) ok

-- The Montgomery products' timing depends on their pointers, width and RSP, and the powers' on `INC`'s address too.
namespace rind.x86_64.montCall
open VG
theorem nohw_timed : kraken.Timed kraken.MontNohw.code montNohw.Pre mul4x.Pub :=
  ⟨_, _, montNohw.nohw_binds, Rind.X86_64.Ground.bn_mul_mont_nohw_oblivious⟩
theorem mul4x_constant_time : ConstantTime asm.I mul4x.Pre mul4x.Pub
    (registered_program% "rind::low::x86_64::mont::bn_mul4x_mont") := mul4x.bn_mul4x_mont_correct.2.1
theorem mulx4x_constant_time : ConstantTime asm.I mulx4x.Pre mulx4x.Pub
    (registered_program% "rind::low::x86_64::mont::bn_mulx4x_mont") := mulx4x.bn_mulx4x_mont_correct.2.1
theorem sqr8x_constant_time : ConstantTime asm.I sqr8xmont.Pre8 sqrx8xmont.Pub
    (registered_program% "rind::low::x86_64::mont::bn_sqr8x_mont") := sqr8xmont.bn_sqr8x_mont_correct.2.1
theorem sqrx8x_constant_time : ConstantTime asm.I sqrx8xmont.Pre sqrx8xmont.Pub
    (registered_program% "rind::low::x86_64::mont::bn_sqrx8x_mont") := sqrx8xmont.bn_sqrx8x_mont_correct.2.1
theorem power5_constant_time : ConstantTime asm.I power5.Pre powerx5.Pub
    (registered_program% "rind::low::x86_64::mont_exp::bn_power5") := power5.bn_power5_correct.2.1
theorem powerx5_constant_time : ConstantTime asm.I powerx5.Pre powerx5.Pub
    (registered_program% "rind::low::x86_64::mont_exp::bn_powerx5") := powerx5.bn_powerx5_correct.2.1
end rind.x86_64.montCall

#check_spec_boundary rind.x86_64.sysv_x86_64_call.mont using rind.x86_64.mont_possible
  timed [rind.x86_64.montCall.mul4x_constant_time, rind.x86_64.montCall.mulx4x_constant_time,
    rind.x86_64.montCall.sqr8x_constant_time, rind.x86_64.montCall.sqrx8x_constant_time,
    rind.x86_64.montCall.power5_constant_time, rind.x86_64.montCall.powerx5_constant_time]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.montnohw using rind.x86_64.montnohw_possible
  timed [rind.x86_64.montCall.nohw_timed]
#check_spec_boundary rind.x86_64.power5.bn_power5_correct
#check_spec_boundary rind.x86_64.powerx5.bn_powerx5_correct

theorem rind.x86_64.rsamont_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.RsaMontLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- RSAZ's timing depends on its pointers, its statics' addresses and RSP, the scatter's on its index and the
-- squares' on their count. The gather's index is secret.
namespace rind.x86_64.rsaz
open VG
theorem norm2red_constant_time : ConstantTime asm.I rsaz_norm2red.PreAny rsaz_norm2red.Pub
    (registered_program% "rind::low::x86_64::rsaz::rsaz_1024_norm2red_avx2") := rsaz_norm2red.constant_time
theorem red2norm_constant_time : ConstantTime asm.I rsaz_red2norm.PreAny rsaz_red2norm.Pub
    (registered_program% "rind::low::x86_64::rsaz::rsaz_1024_red2norm_avx2") := rsaz_red2norm.constant_time
theorem scatter_constant_time : ConstantTime asm.I rsaz_scatter5.PreAny rsaz_scatter5.Pub
    (registered_program% "rind::low::x86_64::rsaz::rsaz_1024_scatter5_avx2") := rsaz_scatter5.constant_time
theorem gather_constant_time : ConstantTime asm.I rsaz_gather5.PreAny rsaz_gather5.Pub
    (registered_program% "rind::low::x86_64::rsaz::rsaz_1024_gather5_avx2") := rsaz_gather5.constant_time
theorem mul_constant_time : ConstantTime asm.I rsaz_mul.PreAny rsaz_mul.Pub
    (registered_program% "rind::low::x86_64::rsaz::rsaz_1024_mul_avx2") := rsaz_mul.constant_time
theorem sqr_constant_time : ConstantTime asm.I rsaz_sqr.PreAny rsaz_sqr.PubCount
    (registered_program% "rind::low::x86_64::rsaz::rsaz_1024_sqr_avx2") := rsaz_sqr.constant_time_count
end rind.x86_64.rsaz

#check_spec_boundary rind.x86_64.sysv_x86_64_call.rsamont using rind.x86_64.rsamont_possible
  timed [rind.x86_64.rsaz.norm2red_constant_time, rind.x86_64.rsaz.red2norm_constant_time,
    rind.x86_64.rsaz.scatter_constant_time, rind.x86_64.rsaz.gather_constant_time,
    rind.x86_64.rsaz.mul_constant_time, rind.x86_64.rsaz.sqr_constant_time]
#check_spec_boundary rind.x86_64.montNohw.bn_mul_mont_nohw_correct
#check_spec_boundary rind.x86_64.mul4x.bn_mul4x_mont_correct
#check_spec_boundary rind.x86_64.mulx4x.bn_mulx4x_mont_correct
#check_spec_boundary rind.x86_64.sqr8x.bn_sqr8x_internal_correct
#check_spec_boundary rind.x86_64.sqr8xmont.bn_sqr8x_mont_correct
#check_spec_boundary rind.x86_64.sqrx8x.bn_sqrx8x_internal_correct
#check_spec_boundary rind.x86_64.sqrx8xmont.bn_sqrx8x_mont_correct
