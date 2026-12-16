module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ed25519.X86_64.PublicKey
public import VerifiedGarbage.Impl.Sha512.X86_64.Stream
public import VerifiedGarbage.Spec.Sha512.Contract
public import VerifiedGarbage.Impl.Ed25519.X86_64.MulAdd
import VerifiedGarbage.Impl.Ed25519.X86_64.Field

/-!
# Complete Ed25519 signing with the seed's cached SHA-512 digest and public key

The nonce's and the challenge's SHA-512 computations, pruning, nonce reduction,
base-point multiplication and scalar multiply-add execute inside this operation.
The caller supplies the seed's digest and the key derived from the seed, as
`signExpandedContract` requires.

The 248-byte frame holds the scalar (0), nonce prefix (32), nonce (64),
challenge (96), hash digest (128), an unused alignment word (192), and six
saved arguments (200..248). SHA-512's state and working space are in
scratch. Every scalar and hash input to an Ed25519 primitive is outside
scratch, which those primitives overwrite. Secret frame buffers are wiped
before returning. Calls need another 16 bytes below the frame.
-/

@[expose] public section

namespace VG.Impl.Ed25519.X86_64.SignCached
open VG.X86_64
open VG.Impl.Sha512.X86_64.Stream (Callee)

def fScratch : Nat := 200
def fLength : Nat := 208
def fMessage : Nat := 216
def fPublicKey : Nat := 224
def fSeed : Nat := 232
def fOut : Nat := 240

def framePtr (r : Reg) (offset : Nat) : List Instr :=
  [.mov r (.reg .rsp), .alu .add r (.imm (BitVec.ofNat 32 offset))]

def scrPtr (r : Reg) (offset : Nat) : List Instr :=
  [.mov r (.mem (stk fScratch)), .alu .add r (.imm (BitVec.ofNat 32 offset))]

def initArgs : List Instr := [.mov .rdi (.mem (stk fScratch))]

def inputArgs (source count : Nat) : List Instr :=
  ([.mov .rdi (.mem (stk fScratch)), .mov32 .rsi (.imm (BitVec.ofNat 32 count)),
    .mov .rdx (.mem (stk source)), .mov32 .rcx (.imm 32)] : List Instr) ++ scrPtr .r8 shaScratch

def prefixArgs : List Instr :=
  ([.mov .rdi (.mem (stk fScratch)), .alu32 .xor .rsi (.reg .rsi)] : List Instr) ++
    framePtr .rdx 32 ++ ([.mov32 .rcx (.imm 32)] : List Instr) ++ scrPtr .r8 shaScratch

def messageArgs (count : Nat) : List Instr :=
  ([.mov .rdi (.mem (stk fScratch)), .mov32 .rsi (.imm (BitVec.ofNat 32 count)),
    .mov .rdx (.mem (stk fMessage)), .mov .rcx (.mem (stk fLength))] : List Instr) ++ scrPtr .r8 shaScratch

def finalizeArgs (prefixLen : Nat) (withMessage : Bool) : List Instr :=
  ([.mov .rdi (.mem (stk fScratch))] : List Instr) ++
    (if withMessage then [.mov .rsi (.mem (stk fLength)), .alu .add .rsi (.imm (BitVec.ofNat 32 prefixLen))]
     else [.mov32 .rsi (.imm (BitVec.ofNat 32 prefixLen))]) ++
    framePtr .rdx 128 ++ scrPtr .rcx shaScratch

/-- `vg_sha512_init`'s code, called as the internal `vg_sha512_init_core`:
the function exported as `vg_sha512_init` also clears what it leaves, which
this caller, which clears its own, does not need. -/
def init : Prog isa := callWith initArgs "vg_sha512_init_core"
  (Sha512.X86_64.Stream.init Spec.Sha512.H0_512)

def update (f : Callee) (suffix : String) (args : List Instr) : Prog isa :=
  callWith args ("vg_sha512_update_scratch" ++ suffix) (Sha512.X86_64.Stream.updateOwn f)

def finalize (f : Callee) (suffix : String) (prefixLen : Nat) (withMessage : Bool) : Prog isa :=
  callWith (finalizeArgs prefixLen withMessage) ("vg_sha512_finalize_scratch" ++ suffix)
    (Sha512.X86_64.Stream.finalizeOwn f)

def pruneRegs : List Instr :=
  [.mov .r8 (.mem (stk 128)), .mov .r9 (.mem (stk 136)),
    .mov .r10 (.mem (stk 144)), .mov .r11 (.mem (stk 152)),
    .alu .and .r8 (.imm (BitVec.ofInt 32 (-8))),
    .movImm64 .rcx (BitVec.ofNat 64 (2 ^ 62 - 1)), .alu .and .r11 (.reg .rcx),
    .movImm64 .rcx (BitVec.ofNat 64 (2 ^ 62)), .alu .or .r11 (.reg .rcx)]

def prefixRegs : List Instr :=
  [.mov .r8 (.mem (stk 160)), .mov .r9 (.mem (stk 168)),
    .mov .r10 (.mem (stk 176)), .mov .r11 (.mem (stk 184))]

def prefixStores : List Instr :=
  [.store (stk 32) .r8, .store (stk 40) .r9, .store (stk 48) .r10, .store (stk 56) .r11]

def saveSecret : List Instr := pruneRegs ++ pkPruneStores ++ prefixRegs ++ prefixStores

def hashNonce (f : Callee) (suffix : String) : Prog isa :=
  .seq init (.seq (update f suffix prefixArgs)
    (.seq (update f suffix (messageArgs 32)) (finalize f suffix 32 true)))

def reduceArgs (out : Nat) : List Instr :=
  framePtr .rdi out ++ framePtr .rsi 128 ++ [.mov .rdx (.mem (stk fScratch))]

def reduce (out : Nat) : Prog isa :=
  callWith (reduceArgs out) "vg_ed25519_scalar_reduce" scalarReduce

def baseArgs : List Instr :=
  ([.mov .rdi (.mem (stk fOut))] : List Instr) ++ framePtr .rsi 64 ++ [.mov .rdx (.mem (stk fScratch))]

def hashChallenge (f : Callee) (suffix : String) : Prog isa :=
  .seq init (.seq (update f suffix (inputArgs fOut 0))
    (.seq (update f suffix (inputArgs fPublicKey 32))
    (.seq (update f suffix (messageArgs 64)) (finalize f suffix 64 true))))

def mulAddArgs : List Instr :=
  ([.mov .rdi (.mem (stk fOut)), .alu .add .rdi (.imm 32)] : List Instr) ++
    framePtr .rsi 64 ++ framePtr .rdx 96 ++ framePtr .rcx 0 ++ [.mov .r8 (.mem (stk fScratch))]

def wipe : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ (List.range 24).map (fun i => .store (stk (8 * i)) .rax)

/-- Signing after `secret`, which leaves the seed's SHA-512 digest at `stk 128`. -/
def bodyFrom (secret : Prog isa) (bs : Prog isa) (fs : String) (f : Callee) (suffix : String) :
    Prog isa :=
  .seq secret (.seq (.block saveSecret)
    (.seq (hashNonce f suffix) (.seq (reduce 64)
    (.seq (callWith baseArgs (scalarBaseName fs) bs)
    (.seq (hashChallenge f suffix) (.seq (reduce 96)
    (.seq (callWith mulAddArgs "vg_ed25519_scalar_mul_add" scalarMulAdd) (.block wipe))))))))

/-- The eight words at `rax` copied to `stk 128`. -/
def copyWords : List Instr :=
  (List.range 8).flatMap fun i =>
    [.mov .rcx (.mem { base := .rax, disp := ((8 * i : Nat) : Int) }), .store (stk (128 + 8 * i)) .rcx]

/-- `vg_ed25519_sign_expanded`'s first step: the seed's cached SHA-512 digest (its second
argument, saved at `fSeed`) copied to `stk 128`, where `bodyFrom` reads it. -/
def copyExpanded : Prog isa := .seq (.block [.mov .rax (.mem (stk fSeed))]) (.block copyWords)

/-- `vg_ed25519_sign_expanded`: signing with the seed's cached SHA-512 digest
(`signExpandedContract`), calling the base-point multiplication `bs`, `vg_ed25519_scalar_base`
with the suffix `fs`. -/
def codeExpanded (bs : Prog isa) (fs : String) (f : Callee) (suffix : String) : Prog isa :=
  .frame (.push ([.rdi, .rsi, .rdx, .rcx, .r8, .r9] ++ List.replicate 25 .rax))
    (bodyFrom copyExpanded bs fs f suffix) (.pop .rax 31)

end VG.Impl.Ed25519.X86_64.SignCached

namespace VG.Impl.Ed25519.X86_64.SignCached.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ed25519_sign_expanded`, with the SHA-512 compression `f` and the base-point multiplication `bs`, its vector registers cleared at the level `lv`, as emitted: its code, then its cleanup. -/
def signExpanded (lv : VG.Impl.Scrub.X86_64.VecLevel) (bs : Prog isa) (fs : String) (f : Impl.Sha512.X86_64.Stream.Callee) (suffix : String) : Prog isa := scrubAll lv 0 264 (_root_.VG.Impl.Ed25519.X86_64.SignCached.codeExpanded bs fs f suffix)

end VG.Impl.Ed25519.X86_64.SignCached.Fn
