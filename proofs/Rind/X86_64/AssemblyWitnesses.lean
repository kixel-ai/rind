module
public import Rind.ExecWitness
public import Rind.X86_64.MlDsaCt
public import Rind.X86_64.MlKemCompressCt
public import Rind.X86_64.S2nMlKemCt
public import Rind.X86_64.S2nKeccakCt
public import Rind.X86_64.MulP521
public import Rind.X86_64.ChaCha20Avx2
public import Rind.X86_64.P256Table
public section

open rind.witness
namespace rind.x86_64.witness.assembly

-- The input pointers address writable zero memory, separate from the stack.
private def start : Rind.X86_64.State where
  lo := 65536
  vg := { gpr := fun r => if r == .rsp then 131072 else 16384
          cf := none, zf := none, sf := none, of := none, mem := fun _ => 0,
          rd := [], wr := [⟨131072, 0⟩, ⟨0, 65536⟩] }

open Aeneas Aeneas.Std in
theorem kernel : hypotheses_of% avx2.kernel :=
  ⟨Array.repeat 8#usize 0#u32, Array.repeat 4#usize 0#u32,
   (Array.repeat 64#usize 0#u8).to_slice, by decide +kernel, trivial⟩

theorem bisim : hypotheses_of% bignum_mul_p521_bisim := ⟨start, [], start, trivial⟩

theorem tabulated : hypotheses_of% P256Base.tabulated :=
  ⟨0, by decide, 1, by decide, by decide, trivial⟩

private theorem stack : s2n.KeccakStack start := by
  intro x h
  change (x - 131016#64).toNat < 8 at h
  change ¬ (x - 16384#64).toNat < 200
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

private theorem agree {names a} : taint.Agree names a start start := by
  simp [taint.Agree, taint.AgreeV]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem d4_constant_time : hypotheses_of% MlKemCompress.d4_constant_time :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem d5_constant_time : hypotheses_of% MlKemCompress.d5_constant_time :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem d10_constant_time : hypotheses_of% MlKemCompress.d10_constant_time :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem d11_constant_time : hypotheses_of% MlKemCompress.d11_constant_time :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_ntt_ct : hypotheses_of% s2n.mlkem_ntt_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_intt_ct : hypotheses_of% s2n.mlkem_intt_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_basemul_k2_ct : hypotheses_of% s2n.mlkem_basemul_k2_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_basemul_k3_ct : hypotheses_of% s2n.mlkem_basemul_k3_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_basemul_k4_ct : hypotheses_of% s2n.mlkem_basemul_k4_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_mulcache_compute_ct : hypotheses_of% s2n.mlkem_mulcache_compute_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_tomont_ct : hypotheses_of% s2n.mlkem_tomont_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_frombytes_ct : hypotheses_of% s2n.mlkem_frombytes_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_tobytes_ct : hypotheses_of% s2n.mlkem_tobytes_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem mlkem_unpack_ct : hypotheses_of% s2n.mlkem_unpack_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem sha3_keccak4_f1600_alt_ct : hypotheses_of% s2n.sha3_keccak4_f1600_alt_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem sha3_keccak_f1600_ct : hypotheses_of% s2n.sha3_keccak_f1600_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 stack agree (by decide +kernel)

theorem ntt_ct : hypotheses_of% MlDsaCt.ntt_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem intt_ct : hypotheses_of% MlDsaCt.intt_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem reduce_ct : hypotheses_of% MlDsaCt.reduce_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem pointwise_ct : hypotheses_of% MlDsaCt.pointwise_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem pointwise_acc_l4_ct : hypotheses_of% MlDsaCt.pointwise_acc_l4_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem pointwise_acc_l5_ct : hypotheses_of% MlDsaCt.pointwise_acc_l5_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

theorem pointwise_acc_l7_ct : hypotheses_of% MlDsaCt.pointwise_acc_l7_ct :=
  pairedRun (M := Rind.X86_64.isa) start 40 trivial agree (by decide +kernel)

end rind.x86_64.witness.assembly
