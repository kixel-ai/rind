module
public import Rind.Exec.Vale
public import Rind.Aarch64.CipherBytes
public import Rind.Aarch64.Aes.Funs
@[expose] public section

/-!
# What a VPAES key is

A published theorem says which AES key a `VpaesKey` holds by the Rust that made
it, not by the schedule it stores, whose layout is aws-lc's own.
`Rind.Aarch64.VpaesFfi` proves that `new` makes one of every AES key, holding
the schedule the routines read. That nothing else in rind makes one is not a
theorem: `admin/assembly-wrapper-bindings` checks each use of the types' names
in the Rust.
-/

open Aeneas Aeneas.Std Result rind.vale
namespace rind.aarch64.vpaes
open rind.aarch64.aes.low.aarch64.vpaes_armv8 (VpaesKey VpaesDecKey)

/-- `VpaesKey::new` makes `k` of a key of `a`'s length whose words are `kw`. -/
def KeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesKey) : Prop :=
  ∃ key : Slice U8, key.length = 4 * nk a ∧ seqNat8ToSeqNat32LE (bvs key.val) = kw ∧ VpaesKey.new key = ok k

/-- `VpaesDecKey::new` makes `k` of a key of `a`'s length whose words are `kw`. -/
def DecKeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesDecKey) : Prop :=
  ∃ key : Slice U8, key.length = 4 * nk a ∧ seqNat8ToSeqNat32LE (bvs key.val) = kw ∧ VpaesDecKey.new key = ok k

end rind.aarch64.vpaes
