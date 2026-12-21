module
public import Cosim.VgLayout
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.VgContracts

/-! # VG assembly and direct-image placement

Carry the word offset, printer lines and link obligations together. The
constructor of each fragment proves placement from its own obligations.
The registry checks each placement against both Printer.function and
the release listing, including local branches, padding and cold code.
Calls check their attached bodies separately.
-/

@[expose] public section
namespace ArmPilot.Routine.Linked.Emission
open VG VG.AArch64

abbrev Facts := Image → Tables → Prop

structure Part (goal : Nat → Facts) where
  stop : Nat
  hot : List Line
  cold : List Line
  tail : Nat
  next : Nat
  verify : Listing → Bool
  load : Facts
  sound : ∀ {im tables}, load im tables → goal stop im tables

/-- A fixed word cannot be a relocation site. -/
def Listing.fixed (l : Listing) (i w : Nat) :=
  l.words[i]? == some w && !l.relocs.any (·.off == 4*i)

/-- Match the opcode and zero-addend relocation at this exact site. -/
def Listing.relocated (l : Listing) (i w : Nat) (kind name : String) :=
  l.words[i]? == some w && l.relocs.contains ⟨4*i, kind, name, 0⟩

/-- Check each word of an alignment run. -/
def Listing.nops (l : Listing) (i n : Nat) :=
  (List.range n).all fun j => l.fixed (i+j) Rind.AArch64.nopWord

/-- Check CBZ or CBNZ at the placement displacement. -/
def Listing.test (l : Listing) (i j : Nat) (c : Cond) :=
  (Rind.AArch64.branchWord (.vg c) ((j : Int) - i)).any (l.fixed i)

/-- Check B at the placement displacement. -/
def Listing.edge (l : Listing) (i j : Nat) :=
  (Rind.AArch64.jumpWord ((j : Int) - i)).any (l.fixed i)

def pc (fn : String) (i : Nat) (im : Image) := wordPc (im.symbols fn) i

def Body (fn : String) (i : Nat) (c : Prog isa) (j : Nat) : Facts :=
  fun im tables => Placed im tables c (pc fn i im) (pc fn j im)

structure Single (fn : String) (i : Nat) (ins : Instr) where
  lines : List Line
  word : BitVec 32
  enc : ins.encode = some [word.toNat]

def single (fn : String) (i : Nat) (ins : Instr) : Option (Single fn i ins) := do
  match h : ins.encode with
  | some [w] =>
    if fits : w < 2^32 then
      let [asm] := ins.asm | none
      return ⟨[.text s!"// {asm}", .text (instLine w)], .ofNat 32 w,
        by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]⟩
    else none
  | _ => none

def Single.load {fn i ins} (a : Single fn i ins) (im : Image) :=
  im.fetch (pc fn i im) = some a.word

theorem Single.atPC {fn i ins im} (a : Single fn i ins) (h : a.load im) :
    At im (pc fn i im) ins := ⟨_, a.enc, h⟩

def nops (fn : String) (i n : Nat) (im : Image) :=
  ∀ j < n, im.fetch (pc fn (i+j) im) = some (.ofNat 32 Rind.AArch64.nopWord)

theorem pad {fn i n im} (h : nops fn i n im) :
    ∃ pcs, Padding im (pc fn i im) n (pc fn (i+n) im) pcs := by
  induction n generalizing i with
  | zero => exact ⟨_, .nil _⟩
  | succ n ih =>
    obtain ⟨_, rest⟩ := ih (i := i+1) (by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact h _ (by omega))
    rw [show i+1+n = i+(n+1) by omega] at rest
    exact ⟨_, .cons (h 0 (by omega)) rest⟩

/-- The two symbol lines request PAGE_HI21 and ADD_LO12_NC at consecutive
words, with zero addend. The link may relax the pair to NOP and ADR. -/
def address (fn : String) (i : Nat) (d : Reg) (name : String) (im : Image) :=
  ∃ w w', AddressWords d (pc fn i im) (im.symbols name) w w' ∧
    im.fetch (pc fn i im) = some w ∧ im.fetch (pc fn (i+1) im) = some w'

def BlockAt (fn : String) (i : Nat) (is : List Instr) (j : Nat) : Facts :=
  fun im tables => Words im tables is (pc fn i im) (pc fn j im)

def ordinary (fn : String) (k n i : Nat) {rest : List Instr}
    (b : Part (BlockAt fn (i+1) rest)) (ins : Instr) (need : Tables → Prop)
    (go : ∀ {im t}, At im (pc fn i im) ins → need t → BlockAt fn (i+1) rest b.stop im t →
      BlockAt fn i (ins :: rest) b.stop im t) : Option (Part (BlockAt fn i (ins :: rest))) := do
  let a ← single fn i ins
  return ⟨b.stop, a.lines ++ b.hot, [], k, n,
    fun l => l.fixed i a.word.toNat && b.verify l, fun im t => a.load im ∧ need t ∧ b.load im t,
    fun h => go (a.atPC h.1) h.2.1 (b.sound h.2.2)⟩

def block (fn : String) (k n i : Nat) (is : List Instr) :
    Option (Part (BlockAt fn i is)) :=
  match is with
  | [] => some ⟨i, [], [], k, n, fun _ => true, fun _ _ => True, fun _ => .nil _⟩
  | .align a :: rest => do
    if legal : Legal (.align a) then
      let b ← block fn k n (i + padding i a) rest
      return ⟨b.stop, .text s!".p2align {a}" :: b.hot, [], k, n,
        fun l => l.nops i (padding i a) && b.verify l,
        fun im t => nops fn i (padding i a) im ∧ b.load im t, fun h => by
          obtain ⟨_, p⟩ := pad h.1
          exact .align legal p (b.sound h.2)⟩
    else none
  | .adrSym d name :: rest => do
    let b ← block fn k n (i+2) rest
    return ⟨b.stop, .sym s!"adrp {d.name .x}, " .page name ::
      .sym s!"add {d.name .x}, {d.name .x}, " .pageOff name :: b.hot, [], k, n,
      fun l => l.relocated i (0x90000000 ||| d.index) "R_AARCH64_ADR_PREL_PG_HI21" name &&
        l.relocated (i+1) (0x91000000 ||| d.index <<< 5 ||| d.index) "R_AARCH64_ADD_ABS_LO12_NC" name &&
        b.verify l,
      fun im t => address fn i d name im ∧ b.load im t, fun h => by
        obtain ⟨_, _, pair, hi, lo⟩ := h.1
        refine .address pair hi lo ?_
        have r := b.sound h.2
        simp only [BlockAt, pc, wordPc, BitVec.add_assoc] at r
        exact r⟩
  | ins :: rest => do
    let b ← block fn k n (i+1) rest
    match (dependent := true) ins with
    | .ldrTbl sz d r o name ws =>
      if h : Legal (.ldrTbl sz d r o name ws) then
        ordinary fn k n i b (.ldrTbl sz d r o name ws) (· name ws) fun f t r =>
          .scalar h t f r
      else none
    | .ldrqTbl d r o name ws =>
      if h : Legal (.ldrqTbl d r o name ws) then
        ordinary fn k n i b (.ldrqTbl d r o name ws) (· name ws) fun f t r =>
          .quad h t f r
      else none
    | x => if h : covered x ∧ Legal x then
             ordinary fn k n i b x (fun _ => True) fun f _ r => .word h.1 h.2 f r
           else none
termination_by structural is

def test (fn : String) (i j : Nat) (c : Cond) (im : Image) :=
  im.fetch (pc fn i im) =
    (Rind.AArch64.branchWord (.vg c) ((j : Int) - i)).map (BitVec.ofNat 32)

def edge (fn : String) (i j : Nat) (im : Image) :=
  im.fetch (pc fn i im) = (Rind.AArch64.jumpWord ((j : Int) - i)).map (BitVec.ofNat 32)

abbrev reach (bits i j : Nat) := -(2:Int)^bits ≤ (j:Int) - i ∧ (j:Int) - i < 2^bits

def branchAt {fn i j c im} (r : reach 18 i j) (h : test fn i j c im) :
    Test im (.vg c) (pc fn i im) (pc fn j im) :=
  ⟨_, r, h, wordPc_dest _ i j⟩

def jumpAt {fn i j im} (r : reach 25 i j) (h : edge fn i j im) :
    Edge im (pc fn i im) (pc fn j im) :=
  ⟨_, r, h, wordPc_dest _ i j⟩

def label (n : Nat) := Line.text (labelNum n ++ ":")
def jump (n : Nat) (dir : String) := Line.text (printer.jump (labelNum n ++ dir))
def branch (c : Cond) (n : Nat) (dir : String) := printer.branch c (labelNum n ++ dir)

/-- A zero-addend CALL26 at this BL, resolved directly to the named entry. -/
def call (fn : String) (i : Nat) (name : String) (im : Image) :=
  ∃ off : Int, (-2^25 ≤ off ∧ off < 2^25) ∧
    im.fetch (pc fn i im) = (callWord off).map (BitVec.ofNat 32) ∧
    pc fn i im + BitVec.ofInt 64 (4 * off) = im.symbols name

def lines {fn c} (a : Part (Body fn 0 c)) :=
  a.hot ++ [.text "// ret", .text (instLine retWord)] ++ a.cold

/-- Only the first arm is printed, so check the omitted BLRs explicitly. -/
def alternative (reg : Reg) : Prog isa → Bool
  | .icall (.blr other) .. => reg == other
  | _ => false

structure Returned {fn c} (a : Part (Body fn 0 c)) (im : Image) (t : Tables) : Prop where
  printed : lines a = printer.function c
  loaded : a.load im t
  ret : im.fetch (pc fn a.stop im) = some (.ofNat 32 retWord)

def framePart {fn i c} (x y : Instr) (b : Part (Body fn (i+1) c))
    (go : ∀ {im t}, At im (pc fn i im) x → Body fn (i+1) c b.stop im t →
      At im (pc fn b.stop im) y → Body fn i (.frame x c y) (b.stop+1) im t) :
    Option (Part (Body fn i (.frame x c y))) := do
  let a ← single fn i x
  let d ← single fn b.stop y
  return ⟨b.stop+1, a.lines ++ b.hot ++ d.lines, b.cold, b.tail, b.next,
    fun l => l.fixed i a.word.toNat && b.verify l && l.fixed b.stop d.word.toNat,
    fun im t => a.load im ∧ b.load im t ∧ d.load im,
    fun h => go (a.atPC h.1) (b.sound h.2.1) (d.atPC h.2.2)⟩

/-- Place hot words at i, cold arms at k, and allocate printer labels from n.
The printer puts nested cold arms after their parent's jump back. -/
def assemble (fn : String) (i k n : Nat) (c : Prog isa) :
    Option (Part (Body fn i c)) :=
  match c with
  | .block is => do
    let b ← block fn k n i is
    return ⟨b.stop, b.hot, [], k, n, b.verify, b.load, fun h => .block (b.sound h)⟩
  | .seq x y => do
    let a ← assemble fn i k n x
    let b ← assemble fn a.stop a.tail a.next y
    return ⟨b.stop, a.hot ++ b.hot, a.cold ++ b.cold, b.tail, b.next,
      fun l => a.verify l && b.verify l,
      fun im t => a.load im t ∧ b.load im t, fun h => .seq (a.sound h.1) (b.sound h.2)⟩
  | .loop x cond => do
    let a ← assemble fn i k (n+1) x
    if r : reach 18 a.stop i then
      return ⟨a.stop+1, label n :: (a.hot ++ branch cond n "b"), a.cold, a.tail, a.next,
        fun l => a.verify l && l.test a.stop i cond,
        fun im t => a.load im t ∧ test fn a.stop i cond im,
        fun h => .loop (a.sound h.1) (branchAt r h.2)⟩
    else none
  | .ite cond (.seq (.seq (.block []) (.block [])) x) y => do
    let b ← assemble fn (i+1) k (n+2) y
    let a ← assemble fn b.tail (hotEnd b.tail x + 1) b.next x
    guard (a.stop == hotEnd b.tail x)
    if r : reach 18 i b.tail ∧ reach 25 a.stop b.stop then
      return ⟨b.stop, branch cond n "f" ++ b.hot ++ [label (n+1)],
        b.cold ++ [label n] ++ a.hot ++ [jump (n+1) "b"] ++ a.cold, a.tail, a.next,
        fun l => l.test i b.tail cond && a.verify l && l.edge a.stop b.stop && b.verify l,
        fun im t => test fn i b.tail cond im ∧ a.load im t ∧ edge fn a.stop b.stop im ∧ b.load im t,
        fun h => .branch (branchAt r.1 h.1)
          (.exit (.seq (.seq (.block (.nil _)) (.block (.nil _))) (a.sound h.2.1))
            (jumpAt r.2 h.2.2.1)) (b.sound h.2.2.2)⟩
    else none
  | .ite cond (.block []) y => do
    let b ← assemble fn (i+1) k (n+1) y
    if r : reach 18 i b.stop then
      return ⟨b.stop, branch cond n "f" ++ b.hot ++ [label n], b.cold, b.tail, b.next,
        fun l => l.test i b.stop cond && b.verify l,
        fun im t => test fn i b.stop cond im ∧ b.load im t,
        fun h => .branch (branchAt r h.1) (.block (.nil _)) (b.sound h.2)⟩
    else none
  | .ite cond x y => do
    let b ← assemble fn (i+1) k (n+2) y
    let a ← assemble fn (b.stop+1) b.tail b.next x
    if r : reach 18 i (b.stop+1) ∧ reach 25 b.stop a.stop then
      return ⟨a.stop, branch cond n "f" ++ b.hot ++ [jump (n+1) "f", label n] ++ a.hot ++
        [label (n+1)], b.cold ++ a.cold, a.tail, a.next,
        fun l => l.test i (b.stop+1) cond && a.verify l && b.verify l && l.edge b.stop a.stop,
        fun im t => test fn i (b.stop+1) cond im ∧ a.load im t ∧ b.load im t ∧ edge fn b.stop a.stop im,
        fun h => .branch (branchAt r.1 h.1) (a.sound h.2.1)
          (.exit (b.sound h.2.2.1) (jumpAt r.2 h.2.2.2))⟩
    else none
  | .frame (.push x) body (.pop y) => do
    let b ← assemble fn (i+1) k n body
    framePart (.push x) (.pop y) b fun a body d => .save a body d
  | .frame (.alloc x) body (.free y) => do
    let b ← assemble fn (i+1) k n body
    if h : x = y ∧ x < 4096 then
      framePart (.alloc x) (.free y) b fun a body d => by
        obtain ⟨rfl, lt⟩ := h
        exact .alloc lt a body d
    else none
  | .call name body => do
    let a ← assemble name 0 (hotEnd 0 body + 1) 0 body
    guard (a.stop == hotEnd 0 body)
    return ⟨i+1, [.call name], [], k, n,
      fun l => l.relocated i 0x94000000 "R_AARCH64_CALL26" name,
      fun im t => call fn i name im ∧ Returned a im t,
      fun h => by
        obtain ⟨_, r, f, d⟩ := h.1
        exact .call r f d (a.sound h.2.loaded) h.2.ret⟩
  | .icall (.blr reg) name body rest => do
    let a ← assemble name 0 (hotEnd 0 body + 1) 0 body
    guard (a.stop == hotEnd 0 body)
    let w ← single fn i (.blr reg)
    match (dependent := true) rest with
    | .block [] =>
      return ⟨i+1, w.lines, [], k, n, fun l => l.fixed i w.word.toNat,
        fun im t => w.load im ∧ Returned a im t,
        fun h => .last (w.atPC h.1) (a.sound h.2.loaded) h.2.ret⟩
    | d => do
      let b ← assemble fn i k n d
      guard (alternative reg d)
      if eq : b.stop = i+1 then
        return ⟨i+1, w.lines, [], k, n,
          fun l => l.fixed i w.word.toNat && b.verify l,
          fun im t => w.load im ∧ Returned a im t ∧ b.load im t, fun h => by
            have alt := b.sound h.2.2
            rw [eq] at alt
            exact .dispatch (w.atPC h.1) (a.sound h.2.1.loaded) h.2.1.ret alt⟩
      else none
  | _ => none
termination_by structural c

def function (name : String) (c : Prog isa) : Option (Part (Body name 0 c)) := do
  let a ← assemble name 0 (hotEnd 0 c + 1) 0 c
  guard (a.stop == hotEnd 0 c)
  return a

/-- Match both the printer and the standalone release listing to this
placement. The registry checks attached bodies at their own entries. -/
def checked (entry : String × Prog isa) : Bool :=
  match function entry.1 entry.2, listing entry.2 with
  | some a, some l =>
    lines a == printer.function entry.2 && a.verify l && l.fixed a.stop retWord &&
    l.words.size == a.tail + padding a.tail 6 && l.nops a.tail (padding a.tail 6)
  | _, _ => false

/-- Only printer words, relocations, and read-only tables are image inputs.
The registration inventory checks assembly succeeds independently of them. -/
def Loaded (im : Image) (tables : Tables) (name : String) (c : Prog isa) : Prop :=
  match function name c with
  | none => False
  | some a => Returned a im tables

theorem Loaded.placed {im tables name c} (h : Loaded im tables name c) :
    ∃ r, Placed im tables c (im.symbols name) r ∧ im.fetch r = some (.ofNat 32 retWord) := by
  unfold Loaded at h
  split at h
  · contradiction
  · next a _ => exact ⟨_, a.sound h.loaded, h.ret⟩

-- A cold direct call jumps back to RET. Both hot alternatives must use
-- the same BLR word and their own symbol's return.
private def sample (reg : Reg) : Prog isa :=
  .iteCold (.zero .x .x1) (.call "first" (.block []))
    (.icall (.blr .x0) "first" (.block []) (.icall (.blr reg) "second" (.block []) (.block [])))

private def image : Image where
  symbols name := if name = "first" then 24 else if name = "second" then 20 else 0
  fetch p := match p.toNat with
    | 0 => some 0xb4000061
    | 4 => some 0xd63f0000
    | 8 | 20 | 24 => some 0xd65f03c0
    | 12 => some 0x94000003
    | 16 => some 0x17fffffe
    | _ => none
  veneerAt _ := none
  ip0 a := a.x 16
  ip1 a := a.x 17
  nzcv a := a.nzcv

set_option maxRecDepth 4096 in
example : Loaded image (fun _ _ => False) "root" (sample .x0) :=
  ⟨rfl, ⟨rfl, ⟨⟨3, by decide, rfl, rfl⟩, ⟨rfl, trivial, rfl⟩⟩, rfl,
    rfl, ⟨rfl, trivial, rfl⟩, rfl, ⟨rfl, trivial, rfl⟩⟩, rfl⟩

example : (function "root" (sample .x1)).isNone := by decide +kernel

end Emission

open VG VG.AArch64

def Emitted {name : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name) :=
  ∀ {im tables}, Emission.Loaded im tables name src.code →
    CorrectDirect im tables src.code src.contract (im.symbols name) ∧
    ConstantDirect im tables src.code src.contract (im.symbols name)

theorem Registered.emitted {name : String}
    {src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name}
    (h : Registered src) : Emitted src := by
  intro im tables load
  obtain ⟨_, placement, stop⟩ := load.placed
  exact Registered.direct src h placement.liftsDirect stop

end ArmPilot.Routine.Linked
