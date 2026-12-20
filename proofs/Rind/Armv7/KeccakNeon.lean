module
public import Rind.Sha3
meta import Armv7KeccakSource
meta import Lean
meta import Rind.Exec.Keccak
@[expose] public section

/-!
# OpenSSL's NEON Keccak-f[1600] on ARMv7

The round equations below come from the straight-line body of
`KeccakF1600_neon`. Each Q operation gives two D equations. The three
spills are the first three lanes of the caller's buffer, which the wrapper
has finished reading. This is a proof about lane values. Instruction
decoding, effective addresses and traces need the AArch32 proof.
-/

open rind.spec

namespace rind.armv7.keccakNeon

/-- D register for each successive lane loaded and stored by the wrapper. -/
def layout : List Nat :=
  [0, 2, 4, 6, 8, 1, 3, 5, 7, 9, 10, 12, 14, 16, 18, 11, 13, 15, 17, 19, 20, 21, 22, 23, 24]

/-- Contents of D0–D24 in register order after the loads. -/
def load (s : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i => s[layout.idxOf i]!

/-- Lanes written back in memory order. -/
def store (d : List (BitVec 64)) : List (BitVec 64) :=
  layout.map fun i => d[i]!

/-- VSRI keeps the high n bits of the destination. -/
def sri (dst src : BitVec 64) (n : Nat) :=
  ((BitVec.allOnes 64 <<< (64 - n)) &&& dst) ||| (src >>> n)

section
open Lean

-- Unroll the actual register assignments as shadowing lets. The only memory
-- operands here are the three spill slots and a single post-incrementing load.
local macro "neonRound% " rc:ident input:ident : term => do
  let [_, fn] := Armv7KeccakSource.assembly.splitOn "{KeccakF1600_neon}:\n"
    | Macro.throwError "missing NEON entry"
  let lines := (fn.splitOn "\n").filterMap fun line =>
    let code := (line.takeWhile (· != '@')).toString.trimAscii.toString
    if code.isEmpty then none else some (code.replace " " "")
  let "add\tr1,r0,#16" :: "adr\tr2,.Lkeccak_iotas64" :: "mov\tr3,#24" ::
      "b\t.Lkeccak_oop_neon" :: ".align\t4" :: ".Lkeccak_oop_neon:" :: body := lines
    | Macro.throwError "unexpected NEON entry"
  let ".size\t{KeccakF1600_neon},.-{KeccakF1600_neon}" :: "bx\tlr" ::
      "bne\t.Lkeccak_oop_neon" :: "subs\tr3,r3,#1" :: rev := body.reverse
    | Macro.throwError "unexpected NEON back edge"
  let iota := "vld1.64\td25,[r2,:64]!"
  unless rev.count iota == 1 do Macro.throwError "expected one iota load"
  let reg (i : Nat) := mkIdent (.mkSimple s!"d{i}")
  let regs := (List.range 25).toArray.map reg
  let mut eqs : Array (Ident × Term) := #[]
  for i in [:25] do
    eqs := eqs.push (reg i, ← `($input[$(quote i)]!))
  for code in rev.reverse do
    if code == iota then
      eqs := eqs.push (reg 25, rc)
      continue
    let bad := s!"unexpected NEON equation: {code}"
    let [op, args] := code.splitOn "\t" | Macro.throwError bad
    let number (s p : String) : MacroM Nat := do
      unless s.startsWith p do Macro.throwError bad
      let some i := (s.drop p.length).toString.toNat? | Macro.throwError bad
      return i
    match op, args with
    | "vst1.64", "{{q4}},[r0,:64]" | "vst1.64", "{{q13}},[r0,:64]" =>
      let i := if args.startsWith "{{q4}}" then 8 else 26
      eqs := eqs.push (mkIdent `spill0, reg i) |>.push (mkIdent `spill1, reg (i + 1))
    | "vst1.64", "{{d18}},[r1,:64]" => eqs := eqs.push (mkIdent `spill2, reg 18)
    | "vld1.64", "{{q4}},[r0,:64]" | "vld1.64", "{{q0}},[r0,:64]" =>
      let i := if args.startsWith "{{q4}}" then 8 else 0
      eqs := eqs.push (reg i, mkIdent `spill0) |>.push (reg (i + 1), mkIdent `spill1)
    | "vld1.64", "{{d18}},[r1,:64]" => eqs := eqs.push (reg 18, mkIdent `spill2)
    | _, _ =>
      let dst :: a :: rest := args.splitOn "," | Macro.throwError bad
      let pair := dst.startsWith "q"
      for j in [:(if pair then 2 else 1)] do
        let lane (s : String) : MacroM Ident := do
          let i ← number s (if pair then "q" else "d")
          let index := if pair then 2 * i + j else i
          unless index < 32 do Macro.throwError bad
          return reg index
        let x ← lane dst
        let y ← lane a
        let imm (s p : String) : MacroM Term := do return quote (← number s p)
        let rhs : Term ← match op, rest with
          | "vmov", [] => pure y
          | "veor", [b] => `($y ^^^ $(← lane b))
          | "vbic", [b] => `($y &&& ~~~$(← lane b))
          | "vadd.u64", [b] => `($y + $(← lane b))
          | "vshl.u64", [k] => `($y <<< $(← imm k "#"))
          | "vsri.u64", ["#63"] => `(sri $x $y (64 - 1))
          | "vsri.u64", [k] => `(sri $x $y (64 - $(← imm k "#64-")))
          | "vext.8", [b, k] => do
            -- A Q extract would cross the boundary between the D halves.
            if pair then Macro.throwError bad
            `(BitVec.extractLsb' (8 * (8 - $(← imm k "#8-"))) 64 ($(← lane b) ++ $y))
          | _, _ => Macro.throwError bad
        eqs := eqs.push (x, rhs)
  let mut out ← `([$regs,*])
  for (x, rhs) in eqs.reverse do
    out ← `(let $x := $rhs; $out)
  return out

/-- One pass from the loop label to SUBS, given the lane read from R2. -/
def round (rc : BitVec 64) (d : List (BitVec 64)) : List (BitVec 64) :=
  neonRound% rc d

end

private theorem shift_insert (x : BitVec 64) (n : Nat) (h : n < 64) :
    sri (x <<< n) x (64 - n) = x.rotateLeft n := by
  rw [sri, Nat.sub_sub_self h.le, BitVec.allOnes_shiftLeft_and_shiftLeft,
    BitVec.rotateLeft_def, Nat.mod_eq_of_lt h]

private theorem double (x : BitVec 64) : x + x = x <<< 1 := by
  rw [← BitVec.mul_two, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

private theorem extract (x : BitVec 64) (n : Nat) (h : n < 8) :
    BitVec.extractLsb' (8 * (8 - n)) 64 (x ++ x) = x.rotateLeft (8 * n) := by
  ext i
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, BitVec.getElem_rotateLeft,
    Nat.mod_eq_of_lt (show 8 * n < 64 by omega)]
  simp only [← BitVec.getLsbD_eq_getElem]
  split_ifs <;> first | omega | congr 1; omega

private theorem parity (a b c d e : BitVec 64) :
    ((a ^^^ c) ^^^ (b ^^^ d)) ^^^ e = a ^^^ (b ^^^ (c ^^^ (d ^^^ e))) := by ac_rfl

/-- In the wrapper's register layout one loop body computes the shared Keccak round. -/
theorem round_spec (rc : BitVec 64) (s : List (BitVec 64)) :
    round rc (load s) = load (keccakRound rc s) := by
  have bic (x y : BitVec 64) : y &&& ~~~x = ~~~x &&& y := BitVec.and_comm ..
  have chi (x y z : BitVec 64) : (~~~x &&& y) ^^^ z = z ^^^ (~~~x &&& y) := BitVec.xor_comm ..
  simp (disch := decide) only [round, parity, double, shift_insert, extract, bic, chi]
  have rot0 (x : BitVec 64) : x.rotateLeft 0 = x := by
    ext i
    simp [BitVec.getElem_rotateLeft]
  simp only [keccakRound, rot0]
  rfl

-- The table used below must be exactly the sequence of .quad directives.
#guard
  let lines := keccakRoundConstants.map fun w => s!".quad\t0x{w.toHex.toLower}\n"
  Armv7KeccakSource.assembly.contains (".Lkeccak_iotas64:\n" ++ String.join lines ++ ".size\t.Lkeccak_iotas64,")

/-- The little-endian lane at a byte offset in the table, frame or state. -/
def readLane (bytes : List Byte) (off : Nat) : BitVec 64 :=
  (BitVec.fromLEBytes ((bytes.drop off).take 8)).setWidth 64

/-- Reading the encoded lane at its eight-byte stride recovers its value. -/
theorem readLane_spec (s : List (BitVec 64)) (i : Nat) (hi : i < s.length) :
    readLane (stateBytes s) (8 * i) = s[i] := by
  have bytes : ((stateBytes s).drop (8 * i)).take 8 = s[i].toLEBytes := by
    induction s generalizing i with
    | nil => simp at hi
    | cons a s ih =>
      have ha : a.toLEBytes.length = 8 := by simp
      cases i with
      | zero =>
        simp only [stateBytes, Nat.mul_zero, List.drop_zero, List.flatMap_cons,
          List.take_left' ha, List.getElem_cons_zero]
      | succ i =>
        rw [stateBytes, List.flatMap_cons, Nat.mul_succ, Nat.add_comm (8 * i),
          ← List.drop_drop, List.drop_left' ha, List.getElem_cons_succ]
        exact ih i (by simpa using hi)
  rw [readLane, bytes, BitVec.fromLEBytes_toLEBytes (by decide : 64 % 8 = 0)]
  ext j
  simp

private theorem decrement (r3 : BitVec 32) (h : 0 < r3.toNat) :
    (r3 - 1).toNat = r3.toNat - 1 := BitVec.toNat_sub_of_le (x := r3) (y := 1) h

/-- R2 post-increments by eight bytes, then SUBS/BNE tests the decremented R3. -/
def rounds (off : Nat) (r3 : BitVec 32) (d : List (BitVec 64)) (_h : 0 < r3.toNat) :
    List (BitVec 64) :=
  let out := round (readLane (stateBytes keccakRoundConstants) off) d
  if more : 0 < (r3 - 1).toNat then rounds (off + 8) (r3 - 1) out more else out
termination_by r3.toNat
decreasing_by rw [decrement r3 _h]; omega

/-- At the loop label R2 has advanced past i constants and R3 counts the remaining rounds. -/
theorem rounds_spec (s : List (BitVec 64)) (i : Nat) (r3 : BitVec 32)
    (h : 0 < r3.toNat) (count : i + r3.toNat = 24) :
    rounds (8 * i) r3 (load (keccak i s)) h = load (keccak 24 s) := by
  have hi : i < keccakRoundConstants.length := by change i < 24; omega
  rw [rounds, readLane_spec _ _ hi, ← getElem!_pos _ i hi, round_spec, ← keccak]
  split
  · rename_i more
    rw [← Nat.mul_succ]
    exact rounds_spec s (i + 1) (r3 - 1) more (by rw [decrement r3 h]; omega)
  · rename_i done
    rw [decrement r3 h] at done
    rw [show i.succ = 24 by omega]
termination_by r3.toNat
decreasing_by rw [decrement r3 h]; omega

/-- The state stores invert the load layout, including the four-register transfer. -/
theorem store_load (s : List (BitVec 64)) (h : s.length = 25) : store (load s) = s := by
  have e : store (load s) = (List.range 25).map (fun i => s[i]!) := by rfl
  rw [e]
  apply List.ext_getElem (by simp [h])
  intro i _ hi
  simp only [List.getElem_map, List.getElem_range, getElem!_pos s i hi]

-- Check the two transfer lists and the position of the save and restore
-- relative to the loads, call and stores in rind's global_asm! wrapper.
#guard
  let transfer (op rs : String) :=
    op ++ "1.32 {{" ++ rs ++ "}}, [r0,:64]"
  let moves := fun op =>
    (layout.take 20).map (fun i => transfer op s!"d{i}" ++ "!") ++
      [transfer op "d20-d23" ++ "!", transfer op "d24"]
  let lines := ["{keccak_f1600_neon}:", "stmdb sp!, {{r4, lr}}", "vstmdb sp!, {{d8-d15}}", "mov r4, r0"] ++
    moves "vld" ++ ["mov r0, r4", "bl {KeccakF1600_neon}", "mov r0, r4"] ++ moves "vst" ++
    ["vldmia sp!, {{d8-d15}}", "ldmia sp!, {{r4, pc}}"]
  layout.drop 20 == [20, 21, 22, 23, 24] &&
    Armv7KeccakSource.wrapper.contains (String.join (lines.map fun l => "    \"" ++ l ++ "\",\n"))

/-- The callee-saved portion of the D register file. -/
def saved (d : List (BitVec 64)) := (d.drop 8).take 8

private theorem reload (s : List (BitVec 64)) (n : Nat) (h : s.length = n) :
    (List.range n).map (fun i => readLane (stateBytes s) (8 * i)) = s := by
  apply List.ext_getElem (by simp [h])
  intro i _ hi
  simp only [List.getElem_map, List.getElem_range, readLane_spec _ i hi]

/-- The wrapper's state buffer and D0–D24 after reloading the 64-byte save area. -/
def wrapper (bytes : List Byte) (d : List (BitVec 64)) : List Byte × List (BitVec 64) :=
  let frame := stateBytes (saved d)
  let out := rounds 0 24 (load (stateLanes bytes)) (by decide)
  let restored := (List.range 8).map fun i => readLane frame (8 * i)
  (stateBytes (store out), out.take 8 ++ restored ++ out.drop 16)

/-- The wrapper writes FIPS 202's permutation before restoring the caller's D8–D15. -/
theorem wrapper_spec (s : List (BitVec 64)) (hs : s.length = 25)
    (d : List (BitVec 64)) (hd : 16 ≤ d.length) :
    (wrapper (stateBytes s) d).1 = stateBytes (keccak 24 s) ∧
    bitsOf (wrapper (stateBytes s) d).1 = Spec.SHA3.KECCAK_f (lanesToString s) ∧
    saved (wrapper (stateBytes s) d).2 = saved d := by
  have entry : stateLanes (stateBytes s) = s := reload s 25 hs
  have len : (saved d).length = 8 := by simp [saved]; omega
  have loop : rounds 0 24 (load s) (by decide) = load (keccak 24 s) :=
    rounds_spec s 0 24 (by decide) rfl
  simp only [wrapper, entry, loop, reload _ _ len, store_load _ (by rfl : (keccak 24 s).length = 25),
    bitsOf_stateBytes, keccak_eq_KECCAK_f, true_and]
  have lo : ((load (keccak 24 s)).take 8).length = 8 := by simp [load]
  rw [saved, List.append_assoc, List.drop_left' lo, List.take_left' len]

end rind.armv7.keccakNeon
