module
public import Rind.Aarch64.Machine
import Lean
meta import Lean

/-!
Check ArmPilot's observer where the current machine records data addresses
and the run records PCs. The dependency check below protects the boundary of
these hook proofs. The timing classification is conditional on DIT or equivalent
hardware behaviour. ArmPilot itself has no latency semantics.
-/

@[expose] public section
namespace rind.aarch64.observer
open ArmPilot

abbrev Addr := BitVec 64

/-- Check the complete hook results, including which addresses are accessed,
not just a nonempty trace. -/
theorem read (s : Machine) (p : Addr) (n : Nat) :
    Mem_read p n s = some (readLE s.mem p n, { s with trace := s.trace ++ [p] }) := rfl

def stored (s : Machine) (p : Addr) (n : Nat) (v : BitVec (8*n)) (xs : List Addr) : Machine :=
  { s with trace := s.trace ++ xs, mem := fun q =>
      if (q - p).toNat < n then v.extractLsb' (8 * (q - p).toNat) 8 else s.mem q }

theorem write (s : Machine) (p : Addr) (n : Nat) (v : BitVec (8*n)) :
    Mem_set p n v s = some ((), stored s p n v [p]) := rfl

/-- The multiple-structure helpers group consecutive elements into one
transfer. Every element still contributes its own address, in order. -/
theorem groups (s : Machine) (p : Addr) (n bytes count : Nat) (v : BitVec (8*n)) :
    let xs := (List.range count).map fun i => p + BitVec.ofNat 64 (bytes * i)
    readGroup p n bytes count s = some (readLE s.mem p n, { s with trace := s.trace ++ xs }) ∧
    writeGroup p n bytes count v s = some ((), stored s p n v xs) := ⟨rfl, rfl⟩

theorem group_size : ∀ (size : BitVec 2) (q : BitVec 1),
    let bits := if q == 1 then 128 else 64
    let width := 8 <<< size.toNat
    0 < bits / width ∧ width / 8 * (bits / width) = bits / 8 := by decide +kernel

/-- Register-major order for LD1 and ST1. LD2 reads one interleaved
stream, so its trace contains twice as many consecutive elements. -/
def blocks (p : Addr) (n bytes count : Nat) : Nat → List Addr
  | 0 => []
  | r+1 => starts p bytes count ++ blocks (p + .ofNat 64 n) n bytes count r

private theorem vectorTrace (op : MemOp) (n bytes count r : Nat) (p : Addr) (t : Nat) (s : Machine) :
    ∃ b, vectorBlocks op p n bytes count t r s = some ((), b) ∧
      b.trace = s.trace ++ blocks p n bytes count r := by
  induction r generalizing p t s with
  | zero => exact ⟨s, rfl, by simp [blocks]⟩
  | succ r ih =>
    let a := { s with trace := s.trace ++ starts p bytes count }
    let b := match op with
      | .MemOp_LOAD => a.writeZ t ((readLE s.mem p n).setWidth 2048)
      | .MemOp_STORE => stored s p n ((s.z t).setWidth _) (starts p bytes count)
    obtain ⟨out, run, log⟩ := ih (p + .ofNat 64 n) ((t + 1) % 32) b
    have hb : b.trace = a.trace := by cases op <;> rfl
    refine ⟨out, ?_, ?_⟩
    · cases op <;> exact run
    · rw [log, hb, blocks, ← List.append_assoc]

def base (s : Machine) (n : Nat) := if n == 31 then s.sp else s.x n

def Logs (f : SailM Unit) (s : Machine) (xs : List Addr) :=
  ∀ b, f.run s = some ((), b) → b.trace = s.trace ++ xs

private theorem writeback (m n off : Nat) (p : Addr) (wb : Bool) (s : Machine) :
    Logs (do
      if wb then
        let v ← (do if m != 31 then X_read m 64 else pure (BitVec.ofNat 64 off) : SailM Addr)
        if n == 31 then SP_set (p + v) else X_set n 64 (p + v)
      else pure ()) s [] := by
  intro b h
  by_cases hn : n = 31 <;> by_cases hm : m = 31 <;> cases wb <;>
    simp only [hn, hm, X_read, X_set, bne_iff_ne, beq_iff_eq, ne_eq, not_true_eq_false,
      not_false_eq_true, ↓reduceIte] at h
  all_goals
    obtain rfl : b = _ := (Prod.mk.inj (Option.some.inj h)).2.symm
    rw [List.append_nil] <;> rfl

private theorem multiple (bits width m n t r lanes : Nat) (op : MemOp) (nt tag wb : Bool) (s : Machine) :
    let p := base s n
    let count := bits / width
    Logs (execute_aarch64_instrs_memory_vector_multiple_no_wb bits count width m op n nt r lanes t tag wb)
      s (if lanes == 1 then blocks p (bits / 8) (width / 8) count r else starts p (width / 8) (count * 2)) := by
  intro p count
  have start : (do
      if n == 31 then CheckSPAlignment (); SP_read () else X_read n 64 : SailM Addr).run s =
      if n == 31 && !(s.sp.toNat % 16 == 0) then none else some (p, s) := by
    by_cases hn : n = 31 <;> by_cases align : s.sp.toNat % 16 = 0 <;>
      simp only [StateT.run_bind, hn, X_read, beq_iff_eq, ↓reduceIte] <;>
      simp [StateT.run, CheckSPAlignment, SP_read, hn, align, p, base]
  intro b h
  unfold execute_aarch64_instrs_memory_vector_multiple_no_wb at h
  rw [StateT.run_bind, start] at h
  split at h
  · contradiction
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · rename_i one
    obtain ⟨a, ha, log⟩ := vectorTrace op (bits / 8) (width / 8) count r p t s
    change (vectorBlocks op p (bits / 8) (width / 8) count t r).run s = _ at ha
    rw [StateT.run_bind, ha] at h
    simpa only [one, ↓reduceIte, List.append_nil, log] using
      writeback m n (r * lanes * (bits / 8)) p wb a b h
  · rename_i more
    split at h
    · simp only [StateT.run] at h
      have result := writeback m n (r * lanes * (bits / 8)) p wb _ b h
      simp only [List.append_nil] at result
      rw [ite_eq_right more]
      exact result
    · contradiction

/-- LD2 interleaves two registers. The count here is independent of the
argument passed to readGroup. In particular a single register is too short. -/
theorem ld2 (t n m : BitVec 5) (size : BitVec 2) (q : BitVec 1) (s : Machine) :
    let bits := if q == 1 then 128 else 64
    let width := 8 <<< size.toNat
    Logs (run (.ld2Post t n size 8 m 1 q)) s
      (starts (base s n.toNat) (width / 8) (bits / width * 2)) := by
  intro bits width
  simp only [run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc]
  by_cases h : size ++ q == 6#3
  · simp [h, Logs]; intro b e; contradiction
  · simp [h]
    simpa [bits, width] using multiple bits width m.toNat n.toNat t.toNat 1 2 .MemOp_LOAD false true true s

-- An observer that logs only one of the two registers fails on every
-- successful LD2, regardless of prior trace or address wraparound.
example (t n m : BitVec 5) (size : BitVec 2) (q : BitVec 1) (s b : Machine)
    (ok : (run (.ld2Post t n size 8 m 1 q)).run s = some ((), b)) :
    let bits := if q == 1 then 128 else 64
    let width := 8 <<< size.toNat
    b.trace ≠ s.trace ++ starts (base s n.toNat) (width / 8) (bits / width) := by
  intro bits width h
  have eq : bits / width = bits / width * 2 := by
    simpa only [starts, List.length_append, List.length_map, List.length_range, Nat.add_left_cancel_iff] using
      congrArg List.length (h.symm.trans (ld2 t n m size q s b ok))
  have positive : 0 < bits / width := (group_size size q).1
  omega

/-- The four register counts in the multiple-register LD1/ST1 encodings. -/
inductive Registers : BitVec 4 → Nat → Prop where
  | one : Registers 7 1
  | two : Registers 10 2
  | three : Registers 6 3
  | four : Registers 2 4

theorem ld1_st1 (t n m : BitVec 5) (size : BitVec 2) (q : BitVec 1) (s : Machine)
    {opcode r} (form : Registers opcode r) :
    let bits := if q == 1 then 128 else 64
    let width := 8 <<< size.toNat
    let xs := blocks (base s n.toNat) (bits / 8) (width / 8) (bits / width) r
    Logs (run (.ld1 t n size opcode 1 q)) s xs ∧
    Logs (run (.ld1Post t n size opcode m 1 q)) s xs ∧
    Logs (run (.st1 t n size opcode 0 q)) s xs ∧
    Logs (run (.st1Post t n size opcode m 0 q)) s xs := by
  intro bits width xs
  have check (op : MemOp) (offset : Nat) (wb : Bool) :=
    multiple bits width offset n.toNat t.toNat r 1 op false (wb || (n.toNat != 31)) wb s
  have all := And.intro (check .MemOp_LOAD 31 false) (And.intro (check .MemOp_LOAD m.toNat true)
    (And.intro (check .MemOp_STORE 31 false) (check .MemOp_STORE m.toNat true)))
  cases form <;>
    simpa [bits, width, xs, run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
      decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc] using all

theorem branches (s : Machine) (p : Addr) (kind : BranchType) (cond : Bool) :
    BranchTo p kind cond s = some ((), { s with pc := p }) ∧
    BranchNotTaken kind cond s = some ((), { s with pc := s.pc + 4 }) := ⟨rfl, rfl⟩

-- The only other raw machine updates reachable by the decoder.
theorem registers (s : Machine) (d : Nat) (p : Addr) (z : BitVec 2048) (f : BitVec 4) :
    s.writeX d p = { s with x := fun i => if i = d then p else s.x i } ∧
    s.writeZ d z = { s with z := fun i => if i = d then z else s.z i } ∧
    SP_set p s = some ((), { s with sp := p }) ∧
    setFlags f s = some ((), { s with nzcv := f }) := ⟨rfl, rfl, rfl, rfl⟩

/-- Check the wiring from the decoder through the machine step. A branch
keeps the PC chosen by the hook, all other forms advance it by four. -/
def control : Fields → Bool
  | .b .. | .bl .. | .br .. | .blr .. | .ret .. | .bcond .. | .cbz .. | .cbnz .. | .tbz .. | .tbnz .. => true
  | _ => false

theorem step_result {s : Machine} {w : BitVec 32} {f : Fields} (h : dispatch w = some f) :
    step execute w s = ((run f).run s).map (fun (_, b) =>
      if control f then b else { b with pc := b.pc + 4 }) := by
  have hc : f.branch = control f := by cases f <;> rfl
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, execute, hc]
  cases (run f).run s <;> rfl

/-- A trace of actual control-flow edges, including the last transfer.
The boundary supplies the final PC (public x30 for a returning call). -/
inductive Edges (im : Image) : Machine → List Addr → Machine → Prop where
  | stop (a) : Edges im a [a.pc] a
  | next {a b z w rest} : im.fetch a.pc = some w → step execute w a = some b →
      Edges im b rest z → Edges im a (a.pc :: rest) z

theorem edges {im : Image} {a z : Machine} {pcs} (h : im.Runs a pcs z) :
    Edges im a (pcs ++ [z.pc]) z := by
  induction pcs generalizing a with
  | nil => obtain rfl : z = a := h; exact .stop _
  | cons pc pcs ih =>
    obtain ⟨rfl, w, b, fetch, ok, rest⟩ := h
    exact .next fetch ok (ih rest)

/-- The two executions of an existing timing theorem agree even on the
successor of the last instruction when the code's exit is public. -/
theorem paired {c : Code} {Pre : Running → Prop} {Pub : Machine → Machine → Prop}
    (ct : c.ConstantTime Pre Pub) (im : Image) (a b : Machine)
    (loaded : c.Loaded im a.pc) (pc : b.pc = a.pc) (pa : Pre ⟨im, a⟩) (pb : Pre ⟨im, b⟩)
    (pub : Pub a b) (exit : c.exit a = c.exit b) :
    ∃ pcs data x y, Edges im a pcs x ∧ Edges im b pcs y ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨pcs, data, x, y, ⟨rx, ex⟩, ⟨ry, ey⟩, tx, ty⟩ := ct im a b loaded pc pa pb pub
  have eq : x.pc = y.pc := ex.trans (exit.trans ey.symm)
  exact ⟨_, _, x, y, edges rx, by rw [eq]; exact edges ry, tx, ty⟩

theorem head {im : Image} {a z : Machine} {pcs} (h : Edges im a pcs z) :
    pcs.head? = some a.pc := by cases h <;> rfl

-- A dropped access or a skipped PC cannot satisfy the checked relations.
example (s : Machine) (p : Addr) (n : Nat) :
    Mem_read p n s ≠ some (readLE s.mem p n, s) := by
  intro h
  have eq := congrArg Machine.trace (Prod.mk.inj (Option.some.inj ((read s p n).symm.trans h))).2
  have := congrArg List.length eq
  simp at this

example (im : Image) (a b : Machine) (h : b.pc ≠ a.pc) : ¬ Edges im a [b.pc] b := by
  intro run
  exact h (Option.some.inj (head run))

end rind.aarch64.observer

-- Inspect each compiled execution equation, not the opcode spelling or the
-- encoder's inventory. Stop only at the state updates checked above. This is
-- a structural guard in addition to the kernel proofs, not an ISA axiom.
open Lean Meta ArmPilot in
run_meta do
  let some eqns ← getEqnsFor? ``ArmPilot.run | throwError "no ArmPilot execution equations"
  let env := (← getEnv).setExporting false
  let .inductInfo fields ← getConstInfo ``Fields | throwError "missing Fields"
  let mut seen : NameSet := {}
  for eqn in eqns do
    let some (_, lhs, rhs) := (← getConstInfo eqn).type.getForallBody.eq? | throwError "invalid equation {eqn}"
    let some op := lhs.appArg!.getAppFn.constName? | throwError "invalid opcode in {eqn}"
    if seen.contains op then throwError "duplicate opcode {op}"
    seen := seen.insert op
    let mut pending := rhs.getUsedConstantsAsSet.toList
    let mut visited : NameSet := {}
    while let name :: rest := pending do
      pending := rest
      if visited.contains name then continue
      visited := visited.insert name
      if [``Mem_read, ``Mem_set, ``readGroup, ``writeGroup, ``BranchTo, ``BranchNotTaken,
          ``Machine.writeX, ``Machine.writeZ, ``SP_set, ``setFlags].contains name then continue
      if [``Machine.mem, ``Machine.trace, ``Machine.mk, ``Machine.rec].contains name then
        throwError "{op} bypasses the observer through {name}"
      let some decl := env.find? name | throwError "missing {name}"
      let some body := decl.value? | continue
      if body.find? (fun e => match e with
          | .proj ``Machine i _ => i >= 7
          | _ => false) |>.isSome then throwError "raw memory or trace projection in {name}"
      pending := body.getUsedConstantsAsSet.toList ++ pending
    let mem := [``Mem_read, ``Mem_set, ``readGroup, ``writeGroup].any visited.contains
    let branch := visited.contains ``BranchTo
    let cond := visited.contains ``BranchNotTaken
    let .str _ tag := op | throwError "unnamed opcode {op}"
    let expected ← match tag with
      | "b" | "bl" | "br" | "blr" | "ret" => pure (false, true, false)
      | "bcond" | "cbz" | "cbnz" | "tbz" | "tbnz" => pure (false, true, true)
      | "ld1S" | "ld4r" | "ld4rPost" | "st1S" | "ld1" | "ld1Post" | "ld2Post" | "st1"
      | "st1Post" | "ldpVPost" | "ldpV" | "stpVPost" | "stpVPre" | "stpV" | "ldpPost" | "ldp"
      | "stpPost" | "stpPre" | "stp" | "ldrVPost" | "ldrV" | "strVPost" | "strV" | "ldrPost"
      | "ldrPre" | "ldr" | "ldrbPost" | "ldrbPre" | "ldrb" | "strPost" | "strPre" | "str"
      | "strbPost" | "strb" | "strh" | "ldrReg" | "ldrbReg" | "strReg" | "ldur" | "stur"
      | "sturh" => pure (true, false, false)
      | "adc" | "adcs" | "sbc" | "sbcs" | "vadd" | "vsub" | "addReg" | "adds"
      | "sub" | "subs" | "add" | "addsImm" | "subImm" | "subsImm" | "addFromSp" | "subFromSp"
      | "addv" | "adr" | "adrp" | "aesd" | "aese" | "aesimc" | "aesmc" | "andI"
      | "andsI" | "eorI" | "orrI" | "vand" | "vbic" | "vorn" | "vorr" | "andR"
      | "andsR" | "bicR" | "eorR" | "ornR" | "orrR" | "lslv" | "lsrv" | "bcax"
      | "ubfm" | "movi" | "vbif" | "vbit" | "vbsl" | "veor" | "nop" | "ccmpReg"
      | "ccmp" | "clz" | "cmeq" | "hi" | "hs" | "csel" | "csinc" | "csinv"
      | "csneg" | "dupS" | "dupE" | "dup" | "eor3" | "ext" | "extr" | "insE"
      | "ins" | "madd" | "vmla" | "vmls" | "mlaE" | "mlsE" | "movk" | "movn"
      | "movz" | "vmul" | "mulE" | "vnot" | "pmull" | "rax1" | "rev" | "rev32V"
      | "rev64V" | "uaddlv" | "sha1c" | "sha1h" | "sha1m" | "sha1p" | "sha1su0" | "sha1su1"
      | "sha256h" | "sha256h2" | "sha256su0" | "sha256su1" | "sha512h" | "sha512h2" | "sha512su0" | "sha512su1"
      | "shl" | "sli" | "umaddl" | "umin" | "smlal" | "smlsl" | "umlal" | "umulh"
      | "smull" | "umull" | "sqdm" | "sqrdm" | "sqdmE" | "sqrdmE" | "sri" | "sshr"
      | "ushr" | "tbl" | "tbx" | "trn1" | "trn2" | "umov" | "uzp1" | "uzp2"
      | "xarD" | "zip1" | "zip2" | "xar" => pure (false, false, false)
      | _ => throwError "unclassified ArmPilot timing for {op}"
    if (mem, branch, cond) != expected then throwError "unexpected observation hooks for {op}"
  for ctor in fields.ctors do
    unless seen.contains ctor do throwError "missing timing check for {ctor}"
