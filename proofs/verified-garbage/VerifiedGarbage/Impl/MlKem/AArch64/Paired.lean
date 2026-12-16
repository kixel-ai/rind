module

public import VerifiedGarbage.Impl.MlKem.AArch64.Rej8
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem
public import VerifiedGarbage.Impl.Sha3.AArch64.Neon.X2

/-! # Paired SHAKE128 matrix generation for ML-KEM

Each pair starts with three SHAKE128 blocks. If either rejection stream
needs more candidates, it continues for at most two additional blocks.
Only the public matrix seed controls these retries. A final singleton uses
the same paired permutation, retaining only its first stream.

Scratch occupies the existing 2048-byte sampler region. The paired Keccak
states occupy bytes 0..400, stream buffers 400..1408, permutation scratch
1536..1672, continuation counters 1680..1712, and saved registers 1800..1864.
All output coefficients are initialized on either success or bounded failure.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Rej8

def saved : List Reg := [.x19,.x20,.x21,.x22,.x23,.x30]
def initCore (sb a b k : Nat) : List Instr :=
 [.vop (.movi0 .v0)] ++
 ((List.range 25).map fun i => .strq .v0 .x19 (16*i)) ++
 ((List.range 4).flatMap fun i => [.ldr .x .x6 .x28 (sb+8*i), .vop (.dup .d2 .v0 .x6), .strq .v0 .x19 (16*i)]) ++
 [.movz .x .x6 (BitVec.ofNat 16 ((a%k)+256*(a/k))) 0,.movk .x .x6 31 1,
  .movz .x .x7 (BitVec.ofNat 16 ((b%k)+256*(b/k))) 0,.movk .x .x7 31 1,
  .vop (.dup .d2 .v0 .x6),.vop (.ins .d2 .v0 1 .x7),.strq .v0 .x19 64,
  .movz .x .x6 0x8000 3,.vop (.dup .d2 .v0 .x6),.strq .v0 .x19 320]

def init (sb ss a b k : Nat) : List Instr :=
 ptrTo .x2 .x28 ss ++ (saved.zipIdx.map fun (r,i) => .str .x r .x2 (1800+8*i)) ++
 [mov .x19 .x2] ++ initCore sb a b k ++
 [.addImm .x .x20 .x19 400,.addImm .x .x21 .x19 904,.movz .x .x22 3 0]

/-- A call of the leaf function `name` that keeps `x30` in the word after the
permutation's working space (`x19 + 1664`), as the permutations' calls do. -/
def linked (name : String) (c : Prog isa) : Prog isa :=
 .seq (.block [.str .x .x30 .x19 1664]) (.seq (.call name c) (.block [.ldr .x .x30 .x19 1664]))

/-- The states of two seeded streams in the pair at `x19`, whose seed is at
`x8` and whose indices are in `x9` and `x10`. -/
def pairStates : List Instr :=
 [.vop (.movi0 .v0)] ++
 ((List.range 25).map fun i => .strq .v0 .x19 (16*i)) ++
 ((List.range 4).flatMap fun i => [.ldr .x .x6 .x8 (0+8*i), .vop (.dup .d2 .v0 .x6), .strq .v0 .x19 (16*i)]) ++
 [.movk .x .x9 31 1,.movk .x .x10 31 1,
  .vop (.dup .d2 .v0 .x9),.vop (.ins .d2 .v0 1 .x10),.strq .v0 .x19 64,
  .movz .x .x6 0x8000 3,.vop (.dup .d2 .v0 .x6),.strq .v0 .x19 320]

/-- `pairStates`, and the streams' pointers. -/
def pairInit : List Instr :=
 pairStates ++ [.addImm .x .x20 .x19 400,.addImm .x .x21 .x19 904,.movz .x .x22 3 0]

/-- `init` by a call of `pairInit`, one function for all pairs. -/
def initCall (sb ss a b k : Nat) : Prog isa :=
 .seq (.block (ptrTo .x2 .x28 ss ++ ((saved.zipIdx.map fun (r,i) => .str .x r .x2 (1800+8*i)) ++
   (mov .x19 .x2 :: (ptrTo .x8 .x28 sb ++ [.movz .x .x9 (BitVec.ofNat 16 ((a%k)+256*(a/k))) 0,
     .movz .x .x10 (BitVec.ofNat 16 ((b%k)+256*(b/k))) 0])))))
 (linked "vg_mlkem_pair_init" (.block pairInit))

/-- The squeeze's tail: both states' first 21 words, and the next blocks. -/
def squeezeTail : List Instr :=
 VG.Impl.Sha3.AArch64.Neon.X2.squeeze 21 .x19 .x20 .x21 ++ [.addImm .x .x20 .x20 168,.addImm .x .x21 .x21 168]

/-- The call of `squeezeTail`, one function for all main squeezes. -/
def squeezeTailCall : Prog isa := linked "vg_mlkem_squeeze_pair" (.block squeezeTail)

/-- A main squeeze: the permutation and its tail. -/
def plainStep (sha3 : Bool) (via : Bool := false) : Prog isa :=
 .seq (VG.Impl.Sha3.AArch64.Neon.X2.call (via := via) sha3 .x19 .x19 1536) squeezeTailCall

def squeeze (sha3 : Bool) (via : Bool := false) : Prog isa :=
 .loop (.seq (plainStep (via := via) sha3) (.block [.subImm .x .x22 .x22 1])) (.nonzero .x .x22)
def reject (buf out : Nat) (flag : Reg) (w16 : Bool := false) : Prog isa :=
 .seq (.block (ptrTo .x3 .x28 out ++ [.addImm .x .x2 .x19 buf,.movz .x .x4 256 0,
 .movz .x .x5 168 0,.movz .x .x9 3329 0,.movz .x .x10 15 0]))
 (.seq (rejLoop w16) (.block [mov flag .x0]))
/-- The first three blocks' rejection of a pair's two streams, a loop over
them: buffers at `x20` (400) and 904, outputs at `x21` (the second waiting in
`x23`), cursors saved at `x1` (1680) and 1696, until `x1` reaches 1712; `x6`
is 1 when both streams are complete, as `x22` is at first. -/
def rejectLoop (w16 : Bool := false) : Prog isa :=
 .seq (.loop (seqs [.block [mov .x2 .x20,mov .x3 .x21,.movz .x .x4 256 0,.movz .x .x5 168 0,
     .movz .x .x9 3329 0,.movz .x .x10 15 0],
   rejLoop w16,
   .block [.str .x .x3 .x1 0,.str .x .x4 .x1 8,.logic .and .x .x22 .x22 .x0,.addImm .x .x20 .x20 504,
     mov .x21 .x23,.addImm .x .x1 .x1 16,.sub .x .x6 .x1 .x19,.subImm .x .x6 .x6 1712]])
  (.nonzero .x .x6)) (.block [mov .x6 .x22])

/-- The streams' and outputs' pointers of `rejectLoop`. -/
def rejectStart (a b : Nat) : List Instr :=
 ptrTo .x21 .x28 a ++ ptrTo .x23 .x28 b ++
   [.addImm .x .x20 .x19 400,.addImm .x .x1 .x19 1680,.movz .x .x22 1 0]

/-- `rejectLoop`, with outputs at `x28 + a` and `x28 + b`: one function for
all pairs, which sets the constants it needs. -/
def rejectBoth (a b : Nat) (w16 : Bool := false) : Prog isa :=
 .seq (.block (rejectStart a b)) (linked ("vg_mlkem_reject_both" ++ if w16 then "_w16" else "")
   (.seq (.block rejConsts) (rejectLoop w16)))
def fullInit (sb ss a k : Nat) : List Instr :=
 [.str .x .x22 .x19 1848,.str .x .x23 .x19 1856] ++
 (init sb ss a a k).take 1 ++ (init sb ss a a k).drop 7 ++ [.movz .x .x22 5 0]

def fullSample (sha3 : Bool) (L : KemLay) (kg : Bool) (a : Nat) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
 let sb := if kg then KG.SB else KEM.SB
 let ss := if kg then KG.SS else KEM.SS
 let off := if kg then KG.AH else KEM.AH
 seqs [.block (fullInit sb ss a L.k),
 .loop (.seq (VG.Impl.Sha3.AArch64.Neon.X2.call (via := via) sha3 .x19 .x19 1536)
  (.block ((List.range 21).flatMap (fun i => [.ldr .x .x6 .x19 (16*i),.str .x .x6 .x20 (8*i)]) ++
   [.addImm .x .x20 .x20 168,.subImm .x .x22 .x22 1]))) (.nonzero .x .x22),
 .block (rejConsts ++ [.movz .x .x9 0 0,.str .x .x9 .x19 1240] ++ ptrTo .x3 .x28 (off+1024*a) ++
 [.addImm .x .x2 .x19 400,.movz .x .x4 256 0,.movz .x .x5 280 0,.movz .x .x9 3329 0,.movz .x .x10 15 0]),
 rejLoop w16,
 .block [.logic .and .x .x24 .x24 .x0],
 .ite (.zero .x .x4) (.block [])
  (.loop (.block [.movz .x .x13 0 0,.str .w .x13 .x3 0,.addImm .x .x3 .x3 (if w16 then 2 else 4),.subImm .x .x4 .x4 1]) (.nonzero .x .x4)),
 .block [.ldr .x .x22 .x19 1848,.ldr .x .x23 .x19 1856]]

/-- Resume the stream whose buffer is at `x20` from the cursor saved at `x1`
(its output pointer and the coefficients it lacks); `x0` is 1 when it has
all 256. -/
def extraReject (w16 : Bool := false) : Prog isa :=
 seqs [.block [.ldr .x .x3 .x1 0,.ldr .x .x4 .x1 8],
 .ite (.zero .x .x4) (.block [.movz .x .x0 1 0])
  (seqs [.block [mov .x2 .x20,.movz .x .x5 56 0,.movz .x .x9 3329 0,.movz .x .x10 15 0],
   rejLoop w16,.block [.str .x .x3 .x1 0,.str .x .x4 .x1 8]])]
/-- `extraReject` for both streams (buffers at 400 and 904, cursors at 1680
and 1696), as a loop counted by `x23`; `x6` is 1 when both are complete. -/
def extraBoth (w16 : Bool := false) : Prog isa :=
 seqs [.block [.addImm .x .x20 .x19 400,.addImm .x .x1 .x19 1680,.movz .x .x22 1 0,.movz .x .x23 2 0],
 .loop (.seq (extraReject w16) (.block [.logic .and .x .x22 .x22 .x0,.addImm .x .x20 .x20 504,
   .addImm .x .x1 .x1 16,.subImm .x .x23 .x23 1])) (.nonzero .x .x23),
 .block [mov .x6 .x22]]
def extraStep (sha3 : Bool) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
 seqs [.block [.addImm .x .x20 .x19 400,.addImm .x .x21 .x19 904],
 VG.Impl.Sha3.AArch64.Neon.X2.call (via := via) sha3 .x19 .x19 1536,
 .block (VG.Impl.Sha3.AArch64.Neon.X2.squeeze 21 .x19 .x20 .x21 ++ rejConsts),
 extraBoth w16]
def zeroExtra (slot : Nat) (w16 : Bool := false) : Prog isa :=
 .seq (.block [.ldr .x .x3 .x19 slot,.ldr .x .x4 .x19 (slot+8)])
 (.ite (.zero .x .x4) (.block [])
  (.loop (.block [.movz .x .x13 0 0,.str .w .x13 .x3 0,.addImm .x .x3 .x3 (if w16 then 2 else 4),.subImm .x .x4 .x4 1]) (.nonzero .x .x4)))
/-- The fourth block, and the fifth when a stream still lacks candidates
(`x6 = 0`) after it. -/
def retry (sha3 : Bool) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
 .seq (extraStep (via := via) sha3 w16) (.ite (.zero .x .x6) (extraStep (via := via) sha3 w16) (.block []))
def extraPair (sha3 : Bool) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
 seqs [retry (via := via) sha3 w16,.block [.logic .and .x .x24 .x24 .x6],zeroExtra 1680 w16,zeroExtra 1696 w16]

/-- The call of `extraPair`, which few pairs need: one function for all of
them. `init` has saved `x30`, which the call changes, and the pair's end
restores it. -/
def extraPairCall (sha3 : Bool) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
 .call ("vg_mlkem_extra_pair" ++ (if w16 then "_w16" else "")) (extraPair (via := via) sha3 w16)

def pair (sha3 : Bool) (L : KemLay) (keygen : Bool) (a : Nat) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
 let sb := if keygen then KG.SB else KEM.SB
 let ss := if keygen then KG.SS else KEM.SS
 let off := if keygen then KG.AH else KEM.AH
 seqs [.block (init sb ss a (a+1) L.k), squeeze (via := via) sha3,
  rejectBoth (off+1024*a) (off+1024*(a+1)) w16,
  .ite (.zero .x .x6) (extraPairCall (via := via) sha3 w16) (.block []),
  .block ((saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i)))]
def lastSample (sha3 : Bool) (L : KemLay) (keygen : Bool) (w16 : Bool := false) (via : Bool := false) : Prog isa :=
 let sb := if keygen then KG.SB else KEM.SB
 let ss := if keygen then KG.SS else KEM.SS
 let off := if keygen then KG.AH else KEM.AH
 let a := L.k*L.k-1
 seqs [.block (init sb ss a a L.k),squeeze (via := via) sha3,.block rejConsts,
  reject 400 (off+1024*a) .x22 w16,
  .ite (.zero .x .x22) (fullSample (via := via) sha3 L keygen (L.k*L.k-1) w16) (.block []),
  .block (saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i))]
end VG.Impl.MlKem.AArch64.Paired
