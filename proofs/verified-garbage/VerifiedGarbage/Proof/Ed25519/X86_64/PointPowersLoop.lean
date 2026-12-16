module

public import VerifiedGarbage.Proof.Ed25519.X86_64.PointPowers
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! Termination and table contents for the checkpoint loop. -/

@[expose] public section

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64
open VG.Proof.X25519.X86_64 (Keeps)

variable {fld : Arith} [EdArith fld]

theorem powersInit_ok (s : State) :
    WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s fun t => t.gpr .rbx = 0 ∧ Keeps [.rbx] s t :=
  VG.Proof.X25519.X86_64.movZero_ok s .rbx

end VG.Proof.Ed25519.X86_64
