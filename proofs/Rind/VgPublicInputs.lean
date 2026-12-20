module
public import Rind.Leakage

@[expose] public section
namespace rind.leakage
open VG

/-- The public-key routine exposes the buffer addresses only. -/
def ecPublicKeyInputs {M : ISA} (len : Nat) (A : Abi M) (stack : Nat := 0) : Inputs M :=
  inputs A stack { params := [("out", .array true .u8 (2 * len + 1)), ("d", .array false .u8 len),
    ("scratch", .array true .u64 1024)], ret := some .u32 }

/-- Verification permits observations of the public key, digest and signature. -/
def ecVerifyInputs {M : ISA} (len : Nat) (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack { params := [("public", .array false .u8 (2 * len + 1)),
    ("digest", .slice false .u8 "digest_len"), ("sig", .array false .u8 (2 * len)),
    ("scratch", .array true .u64 1024)], ret := some .u32 }
    (leak := some fun pk digest digestLen sig _ m =>
      (bytes m pk (2 * len + 1) ++ bytes m digest digestLen.toNat ++
        bytes m sig (2 * len)).map (·.toNat))

/-- RSA precomputation permits observations of the modulus and its length. -/
def rsaPublicPrecomputeInputs {M : ISA} (A : Abi M) (stack : Nat := 0) : Inputs M :=
  inputs A stack { params := [("pre", .slice true .u64 "pre_len"), ("n", .slice false .u8 "n_len"),
    ("scratch", .slice true .u64 "scratch_len")], ret := some .u32 }
    (fun _ preLen _ nLen _ scratchLen _ =>
      (64 ≤ nLen.toNat ∧ nLen.toNat ≤ 1024) ∧ preLen.toNat = 2 * ((nLen.toNat + 7) / 8) ∧
        8 * ((nLen.toNat + 7) / 8) + 48 ≤ scratchLen.toNat)
    (some fun _ _ n nLen _ _ m => (bytes m n nLen.toNat).map (·.toNat))

end rind.leakage
