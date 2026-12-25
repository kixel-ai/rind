module
public import Rind.Spec
public import Rind.MemoryBytes
public import VerifiedGarbage.TCB.Artifact
public import Rind.Sha3
@[expose] public section

/-! # Assembly leakage contracts

Only the input domain and the public observations belong to a constant-time
statement. Use the ISA's ABI rules for argument placement and separation
without importing functional postconditions from the routine registration.
-/

namespace rind.leakage
open VG

structure Inputs (M : ISA) where
  pre : M.State → Prop
  pub : M.State → M.State → Prop

def inputs {M : ISA} (A : Abi M) (stack : Nat) (sig : Sig)
    (pre : Curry (sig.words A.ptrBits) (Mem → Prop) := Curry.const (fun _ => True) _)
    (leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat)) := none)
    (writeArgs := true) : Inputs M :=
  let c := sig.contract A pre (Curry.const (fun _ _ _ => True) _) writeArgs stack leak
  ⟨c.pre, c.pub⟩

abbrev bytes := rind.memoryBytes

def aesContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack { params := [("schedule", .array false .u8 240), ("rounds", .int .usize true),
    ("ctr", .array true .u8 16), ("data", .slice true (.array .u8 16) "n"),
    ("scratch", .array true .u64 272)] }
    (fun _ r _ _ _ _ _ => r.toNat = 10 ∨ r.toNat = 12 ∨ r.toNat = 14)
    (some fun _ _ ctr _ _ _ m => ((bytes m ctr 16).drop 12).map (·.toNat)) false

def exchangeContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack { params := [("out", .array true .u8 32), ("d", .array false .u8 32),
    ("peer", .array false .u8 65), ("scratch", .array true .u64 1024)], ret := some .u32 }
    (leak := some fun _ _ peer _ m => (bytes m peer 65).map (·.toNat))

def checkEkContract {M : ISA} (A : Abi M) : Inputs M :=
  inputs A 0 { params := [("ek", .array false .u8 1184)], ret := some .u32 } (writeArgs := false)

def publicKeySig (len : Nat) : Sig where
  params := [("out", .array true .u8 (2 * len + 1)), ("d", .array false .u8 len),
    ("scratch", .array true .u64 1024)]
  ret := some .u32

/-- The private key leaks nothing. -/
def publicKeyContract {M : ISA} (len : Nat) (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack (publicKeySig len)

def verifyHashSig (len : Nat) : Sig where
  params := [("public", .array false .u8 (2 * len + 1)), ("digest", .slice false .u8 "digest_len"),
    ("sig", .array false .u8 (2 * len)), ("scratch", .array true .u64 1024)]
  ret := some .u32

/-- Every input of ECDSA verification is public. -/
def verifyHashContract {M : ISA} (len : Nat) (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack (verifyHashSig len)
    (leak := some fun pk digest digestLen sig _ m =>
      (bytes m pk (2 * len + 1) ++ bytes m digest digestLen.toNat ++ bytes m sig (2 * len)).map (·.toNat))

/-- RSA precomputation permits observations of the modulus and its length. -/
def rsaPublicPrecomputeInputs {M : ISA} (A : Abi M) (stack : Nat := 0) : Inputs M :=
  inputs A stack { params := [("pre", .slice true .u64 "pre_len"), ("n", .slice false .u8 "n_len"),
    ("scratch", .slice true .u64 "scratch_len")], ret := some .u32 }
    (fun _ preLen _ nLen _ scratchLen _ =>
      (64 ≤ nLen.toNat ∧ nLen.toNat ≤ 1024) ∧ preLen.toNat = 2 * ((nLen.toNat + 7) / 8) ∧
        8 * ((nLen.toNat + 7) / 8) + 48 ≤ scratchLen.toNat)
    (some fun _ _ n nLen _ _ m => (bytes m n nLen.toNat).map (·.toNat))

/-- FIPS 203 Algorithm 13 releases the first half of G(d ‖ k) as ρ. -/
def keyGenContract {M : ISA} (A : Abi M) (stack : Nat)
    (hash := spec.sha3_512) : Inputs M :=
  inputs A stack { params := [("seed", .array false .u8 64), ("ek", .array true .u8 1184),
    ("dk", .array true .u8 2400), ("scratch", .array true .u64 4096)], ret := some .u32 }
    (leak := some fun seed _ _ _ m => ((hash (bytes m seed 32 ++ [3])).take 32).map (·.toNat))

def encapsContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack { params := [("ek", .array false .u8 1184), ("m", .array false .u8 32),
    ("key", .array true .u8 32), ("ct", .array true .u8 1088),
    ("scratch", .array true .u64 4096)], ret := some .u32 }
    (leak := some fun ek _ _ _ _ m => (((bytes m ek 1184).drop 1152).take 32).map (·.toNat))

def encapsHContract {M : ISA} (A : Abi M) (stack : Nat)
    (hash := spec.sha3_256) : Inputs M :=
  inputs A stack { params := [("ek", .array false .u8 1184), ("h", .array false .u8 32),
    ("m", .array false .u8 32), ("key", .array true .u8 32), ("ct", .array true .u8 1088),
    ("scratch", .array true .u64 4096)], ret := some .u32 }
    (fun ek h _ _ _ _ m => bytes m h 32 = hash (bytes m ek 1184))
    (some fun ek _ _ _ _ _ m => (((bytes m ek 1184).drop 1152).take 32).map (·.toNat))

def decapsContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack { params := [("dk", .array false .u8 2400), ("ct", .array false .u8 1088),
    ("key", .array true .u8 32), ("scratch", .array true .u64 4096)], ret := some .u32 }
    (leak := some fun dk _ _ _ m => (((bytes m dk 2400).drop 2304).take 32).map (·.toNat))

def sealSig : Sig where
  params := [("key", .array false .u8 32), ("nonce", .array false .u8 12),
    ("aad", .slice false .u8 "aad_len"), ("data", .slice true .u8 "len"),
    ("tag", .array true .u8 16)]

def sealContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack sealSig

def openSig : Sig where
  params := [("key", .array false .u8 32), ("nonce", .array false .u8 12),
    ("aad", .slice false .u8 "aad_len"), ("data", .slice true .u8 "len"),
    ("tag", .array false .u8 16)]
  ret := some .u32

def openLeak (pb : Nat) : Curry (openSig.words pb) (Mem → List Nat) :=
  fun key nonce aad al data len tag m =>
    [if (spec.chacha20poly1305.open (bytes m key 32) (bytes m nonce 12) (bytes m aad al.toNat)
        (bytes m data len.toNat) (bytes m tag 16)).2 then 1 else 0]

def openZeroContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack openSig (leak := some (openLeak A.ptrBits))

def chacha20InitSig : Sig where
  params := [("state", .array true .u64 96), ("key", .array false .u8 32),
    ("nonce", .array false .u8 16)]

def chacha20InitContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack chacha20InitSig (writeArgs := false)

def chacha20ApplySig : Sig where
  params := [("state", .array true .u64 96), ("data", .slice true .u8 "len")]
  ret := some .u32

/-- The streaming state stores the count of keystream bytes left at offset 128;
`Rind.VgLeakage` checks this against VG's contract. -/
def chacha20ApplyContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack chacha20ApplySig
    (leak := some fun state _ _ m => [(m.readW (state + 128) 64).toNat]) (writeArgs := true)

def poly1305UpdateSig : Sig where
  params := [("state", .array true .u64 16), ("count", .int .u64 true),
    ("data", .slice false .u8 "len")]

def poly1305UpdateContract {M : ISA} (A : Abi M) (stack : Nat) : Inputs M :=
  inputs A stack poly1305UpdateSig (writeArgs := false)

def aesExpandKeySig : Sig where
  params := [("key", .slice false .u8 "key_len"), ("schedule", .array true .u8 240)]

/-- The key is secret, but not its length. -/
def aesExpandKeyContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Inputs M :=
  inputs A stack aesExpandKeySig (fun _ n _ _ => n.toNat = 16 ∨ n.toNat = 24 ∨ n.toNat = 32)
    (writeArgs := false)

end rind.leakage
