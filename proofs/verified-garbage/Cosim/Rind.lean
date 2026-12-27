import Cosim.AArch64
import ArmPilot.Symbol
import RindIsa.Proven.AArch64
import RindIsa.Rust

/-!
# Cosimulating rind's extension of VG's AArch64 model

Each distinct instruction and branch of the functions and inline
blocks in `RindIsa/Proven.lean` and `RindIsa/Rust.lean`, as its machine code
(`Instr.encode`), the words `admin/prove lean` checks rind's build emits,
run in the model from
random states and on the CPU from the same ones, as `Cosim/AArch64.lean`
runs VG's: VG's own instructions through its cases, the others through
`extCase`, which also compares `x29`. An address load runs as each pair of
words a linker may leave for it (`ArmPilot.AddressWords`), against a target
in that pair's reach. `align`'s NOPs, which `layout` places, are checked by
the layout check. VG's cosimulation runs a representative NOP for alignment.
-/

namespace Cosim.Rind

open VG VG.AArch64 Cosim.AArch64 Rind.AArch64

/-- The straight-line instructions and branch conditions of `c`. -/
def parts : VG.Code Rind.AArch64.Instr Rind.AArch64.Cond →
    List Rind.AArch64.Instr × List Rind.AArch64.Cond
  | .block is => (is, [])
  | .seq a b | .icall _ _ a b =>
    let (i, c) := parts a
    let (j, d) := parts b
    (i ++ j, c ++ d)
  | .ite c a b =>
    let (i, d) := parts a
    let (j, e) := parts b
    (i ++ j, c :: d ++ e)
  | .loop b c => let (i, d) := parts b; (i, c :: d)
  | .call _ b => parts b
  | .frame i b j => let (is, c) := parts b; (i :: is ++ [j], c)

/-- All the functions and inline blocks whose bytes rind checks. -/
def programs : List (String × VG.Prog Rind.AArch64.isa) :=
  BnMulMont.pieces ++
  proven.map (fun p => (p.path, p.prog)) ++ provenBlocks ++
  [("ct_copy", Rind.Rust.armCopy), ("from_message_bits", Rind.Rust.armMessage)]

/-- The same concrete inputs for the inventory and the CPU cases. -/
def inputs : List Rind.AArch64.Instr × List Rind.AArch64.Cond :=
  let (is, cs) := programs.foldl (fun (is, cs) p => let (i, c) := parts p.2; (is ++ i, cs ++ c)) ([], [])
  (is.eraseDups, cs.eraseDups)

/-- A case of one of the instructions VG's model lacks: a start image and
the model's end image, with `x29`. A load or store through a register
accesses the window, as do the frame's through `sp`. Retries a state the
model faults in. -/
def extCase (i : Rind.AArch64.Instr) : Gen (Option (Img × Img)) := do
  for _ in [0:32] do
    let mut img ← randomImg
    match i with
    | .ld1S _ n _ | .ldrWPost _ n => img := img.setReg n (windowBase + (← below (windowLen - 3)))
    | .saveFp k =>
      img := { img with sp := BitVec.ofNat 64 (← spIn (windowBase + 16 * k.val) (windowBase + windowLen)) }
    | .loadFp _ =>
      img := { img with sp := BitVec.ofNat 64 (← spIn windowBase (windowBase + windowLen - 8)) }
    | .movSp (some n) | .subToSp n _ => img := img.setReg n (← spIn windowBase (windowBase + windowLen))
    | .movSp none =>
      let fp ← spIn windowBase (windowBase + windowLen)
      img := { img with gpr := img.gpr.set! 29 (BitVec.ofNat 64 fp) }
    | .ldrPost _ n _ | .strPost _ n _ => img := img.setReg n (windowBase + (← below (windowLen - 7)))
    | .ldrPre _ n k => img := img.setReg n (windowBase + (← below (windowLen - 7)) - k.val)
    | .ldur _ n k | .stur _ n k => img := img.setReg n (windowBase + (← below (windowLen - 7)) + k.val)
    | .strhW _ n k => img := img.setReg n (windowBase + (← below (windowLen - 1)) - 2 * k.val)
    | .sturhW _ n k => img := img.setReg n (windowBase + (← below (windowLen - 1)) + k.val)
    | .ldrReg _ b m =>
      let a := windowBase + (← below (windowLen - 7))
      let base := match b with
        | .sp => img.sp
        | .reg n => img.gpr[n.index]!
      img := img.setReg m (BitVec.ofNat 64 a - base).toNat
    | .strReg _ n m =>
      let a := windowBase + (← below (windowLen - 7))
      img := img.setReg m (BitVec.ofNat 64 a - img.gpr[n.index]!).toNat
    | .stpPost _ _ n _ => img := img.setReg n (windowBase + (← below (windowLen - 15)))
    | .stpBack _ _ n k => img := img.setReg n (windowBase + (← below (windowLen - 15)) + 8 * k.val)
    | .stpZeros (.reg n) k => img := img.setReg n (windowBase + (← below (windowLen - 15)) - 8 * k.val)
    | .stpZeros .sp k =>
      let off := 8 * k.val
      img := { img with sp := BitVec.ofNat 64 (← spIn (windowBase - off) (windowBase + windowLen - 16 - off)) }
    | .ldpWPost _ _ n => img := img.setReg n (windowBase + (← below (windowLen - 7)))
    | .ldpW _ _ n off | .stpW _ _ n off =>
      img := img.setReg n (windowBase + (← below (windowLen - 7)) - 4 * off.val)
    | .ldrFrame _ _ .fp _ | .strFrame _ _ .fp _ | .ldpFrame _ _ .fp _ | .stpFrameAt _ _ .fp _ =>
      let fp ← spIn windowBase (windowBase + windowLen - 128)
      img := { img with gpr := img.gpr.set! 29 (BitVec.ofNat 64 fp) }
    | .ld1 cnt _ _ n _ | .st1 cnt _ _ n _ =>
      img := img.setReg n (windowBase + (← below (windowLen - 16 * cnt + 1)))
    | .ldrQPost _ n _ | .strQPost _ n _ =>
      img := img.setReg n (windowBase + (← below (windowLen - 16 + 1)))
    | .ld1D _ n _ =>
      img := img.setReg n (windowBase + (← below (windowLen - 8 + 1)))
    | .stpFrame | .savePair .. =>
      img := { img with sp := BitVec.ofNat 64 (← spIn (windowBase + 16) (windowBase + windowLen)) }
    | .ldrFp =>
      img := { img with sp := BitVec.ofNat 64 (← spIn windowBase (windowBase + windowLen - 8)) }
    | .ld4r _ n _ | .ldpPost _ _ n _ =>
      img := img.setReg n (windowBase + (← below (windowLen - 16 + 1)))
    | .strbPostInc _ n => img := img.setReg n (windowBase + (← below windowLen))
    | .ldrbPreDec _ n => img := img.setReg n (windowBase + 1 + (← below windowLen))
    | .ldrbReg _ n m =>
      let a := windowBase + (← below windowLen)
      img := img.setReg n (((a : Int) - (img.gpr[m.index]!).toNat) % 2 ^ 64).toNat
    | .stpDPre _ _ imm =>
      img := { img with sp := BitVec.ofNat 64 (← spIn (windowBase + imm) (windowBase + windowLen)) }
    | .ldpSp _ _ k | .stpSp _ _ k =>
      let off := 8 * k.val
      img := { img with sp := BitVec.ofNat 64 (← spIn (windowBase - off) (windowBase + windowLen - 16 - off)) }
    | .stpZr _ off | .stpD _ _ off | .ldpD _ _ off =>
      img := { img with sp := BitVec.ofNat 64 (← spIn (windowBase - off) (windowBase + windowLen - 16 - off)) }
    | .ldpDPost .. | .restoreFrame16 | .restorePair .. =>
      img := { img with sp := BitVec.ofNat 64 (← spIn windowBase (windowBase + windowLen - 16)) }
    | .stpQ _ _ n k =>
      img := img.setReg n (windowBase + (← below (windowLen - 31)) - 16 * k.val)
    | .strQRegShl _ n m =>
      let a := windowBase + (← below (windowLen - 15))
      img := img.setReg n (((a : Int) - 16 * (img.gpr[m.index]!).toNat) % 2 ^ 64).toNat
    | .ldrRegShl _ n m | .strRegShl _ n m | .strZeroRegShl n m =>
      let a := windowBase + (← below (windowLen - 7))
      img := img.setReg n (((a : Int) - 8 * (img.gpr[m.index]!).toNat) % 2 ^ 64).toNat
    | .ldpQ _ _ n off =>
      let addr := windowBase + (← below (windowLen - 32 + 1))
      img := img.setReg n (((addr : Int) - off) % 2 ^ 64).toNat
    | .ld2Post _ _ n
    | .ldpQPost _ _ n _ | .stpQPost _ _ n _ => img := img.setReg n (windowBase + (← below (windowLen - 32 + 1)))
    | .ldrD _ n | .st1B8Post _ n => img := img.setReg n (windowBase + (← below (windowLen - 8 + 1)))
    | _ => pure ()
    if let some s' := Rind.AArch64.exec i ⟨img.state, img.gpr[29]!⟩ then
      let out := ofState img s'.vg
      return some (img, { out with gpr := out.gpr.set! 29 s'.x29 })
  return none

/-- The register and addend of an address load, whose words the linker
completes. -/
def addressLoad : Rind.AArch64.Instr → Option (VG.AArch64.Reg × Nat)
  | .adrOffset d _ off => some (d, off)
  | .vg (.adrSym d _) => some (d, 0)
  | _ => none

/-- `i` linked at `insnAddr` as ADRP and ADD, reaching a random target
within 4 GiB, and as the NOP and ADR lld relaxes a near pair to, within
1 MiB of the ADR, with the model's symbol at the target less the addend.
Each case draws its own targets, so is a block of its own. -/
def addressBlocks (i : Rind.AArch64.Instr) (d : VG.AArch64.Reg) (off n : Nat) :
    Gen (Except String (List Block)) := do
  let pc : Addr := BitVec.ofNat 64 insnAddr
  let mut out := #[]
  for _ in [0:n] do
    let far := pc + BitVec.ofInt 64 ((← below (2^33) : Nat) - 2^32 : Int)
    let near := pc + 4 + BitVec.ofInt 64 ((← below (2^21) : Nat) - 2^20 : Int)
    let page := ArmPilot.delta pc far
    let back := near - (pc + 4)
    unless (page.setWidth 21).signExtend 64 == page && (back.setWidth 21).signExtend 64 == back do
      return .error s!"{reprStr i}: a target is out of reach"
    for (form, target, w, w') in [
        ("ADRP; ADD", far, ArmPilot.adrpWord d (page.setWidth 21), ArmPilot.loWord d (far.setWidth 12)),
        ("NOP; ADR", near, 0xd503201f, ArmPilot.adrWord d (back.setWidth 21))] do
      let img ← randomImg
      let s : Rind.AArch64.State :=
        ⟨{ img.state with syms := fun _ => target - BitVec.ofNat 64 off }, img.gpr[29]!⟩
      let some s' := Rind.AArch64.exec i s | return .error s!"{reprStr i}: the model faults"
      let o := ofState img s'.vg
      let case := caseBytes img { o with gpr := o.gpr.set! 29 s'.x29 } false
      let code := word w.toNat ++ word w'.toNat
      out := out.push { text := s!"{reprStr i} as {form}", kind := .insn, code, cases := #[case] }
  return .ok out.toList

/-- A case of a branch on `c`, as `branchCase` makes VG's. -/
def condCase : Rind.AArch64.Cond → Gen (Option (Img × Bool))
  | .vg c => branchCase c
  | .flags c => do let img ← randomImg; return some (img, c.holds img.state)

/-- The machine code of `i`. -/
def code (i : Rind.AArch64.Instr) : Option ByteArray :=
  i.encode.map fun ws => ws.foldl pushU32 .empty

/-- The blocks of every proven function and inline block, `n` cases
each, with the CPU features each needs, or why there are none. -/
def blocks (n : Nat) : Gen (Except String (List (Block × List String))) := do
  let (is, cs) := inputs
  let mut out := []
  for i in is do
    if let some (d, off) := addressLoad i then
      match ← addressBlocks i d off n with
      | .error msg => return .error msg
      | .ok bs => out := out ++ bs.map (·, [])
      continue
    if let .vg (.align _) := i then continue
    let text := reprStr i
    let some bytes := code i | return .error s!"{text}: does not encode"
    let mut cases := #[]
    for _ in [0:n] do
      match i with
      | .vg j =>
        let some (_, img, o) ← insnCase j | return .error s!"{text}: the model faults in every state tried"
        cases := cases.push (caseBytes img o false)
      | _ =>
        let some (img, o) ← extCase i | return .error s!"{text}: the model faults in every state tried"
        cases := cases.push (caseBytes img o false)
    out := out ++ [({ text, kind := .insn, code := bytes, cases }, i.requires)]
  for c in cs do
    let some w := branchWord c ((targetAddr - insnAddr) / 4) | return .error s!"{reprStr c}: does not encode"
    if w ≥ 2^32 then return .error s!"{reprStr c}: branch word too large"
    let mut cases := #[]
    for _ in [0:n] do
      let some (img, taken) ← condCase c | return .error s!"{reprStr c}: the model's condition is undefined"
      cases := cases.push (caseBytes img img taken)
    out := out ++ [({ text := reprStr c, kind := .branch, code := word w, cases }, [])]
  -- The unconditional jump back to a shared loop header is emitted by
  -- layout, so it does not appear among the program's branch conditions.
  let some w := jumpWord ((targetAddr - insnAddr) / 4) | return .error "B does not encode"
  let img ← randomImg
  out := out ++ [({ text := "B", kind := .branch, code := word w, cases := #[caseBytes img img true] }, [])]
  return .ok out

end Cosim.Rind
