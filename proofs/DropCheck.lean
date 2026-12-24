import Rind.Drop.Aarch64Tagged
import Rind.Drop.X86_64Tagged
import Kraken.X64.Parser

/-! Check that the release drop theorems are about the release build,
`lean --run DropCheck.lean <llvm tools> <aarch64> <x86_64>` from the two files
`admin/drop-glue`'s `code` mode wrote: that every drop it exports has a proven
certificate for its size, and that the machine code is the proven one. Then
check what `Fun.encode` says each x86_64 instruction's bytes are: LLVM disassembles them
and Kraken's parser reads the text back. Sail decodes AArch64's words itself. -/

open Rind.Drop

/-- A function as `admin/drop-glue` prints it: its name, bytes and relocations. -/
def listing (name : String) (bytes : List Nat) (relocs : List (Nat × String × Int × String)) : String × List String :=
  let hex := bytes.map fun b => String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)]
  (name, (List.range ((hex.length + 15) / 16)).map (fun i => "text " ++ String.join ((hex.drop (16 * i)).take 16)) ++
    relocs.map fun (off, kind, addend, sym) => s!"reloc {off} {kind} {addend} {sym}")

/-- What the certificates say each drop and accessor is of, in no order. -/
def certified (more : List String) (glues : List Glue) (enums : List Enum) : String × List String :=
  ("header", (more ++ glues.map (fun g => s!"drop {g.name} {g.size} {g.wipes.str}") ++ enums.flatMap fun e =>
    s!"drop {e.name} {e.size} whole" :: e.variants.map fun v => s!"variant {e.name} {v.name} {v.size} {v.wipes.str}").mergeSort)

def armProven : List (String × List String) := certified [] aarch64 aarch64Enums :: AArch64.all.flatMap fun f =>
  listing f.name (f.words.flatMap fun w => (List.range 4).map fun i => w / 256 ^ i % 256)
    (f.relocs.map fun r => (r.off, r.type, r.addend, r.sym)) ::
  if f.table.isEmpty then [] else [listing f.data f.table []]

/-- `avx` is the mask of the feature bits the AVX2 wipe needs. -/
def x86Proven : List (String × List String) :=
  certified [s!"avx {X86_64.avxBits.toNat}"] x86_64 x86_64Enums :: X86_64.all.flatMap fun f =>
    let relocs := List.map fun r : X86_64.Reloc => (r.off, r.kind, r.addend, r.sym)
    match f.encode, f.entries with
    | some (bytes, rels), some entries => listing f.name bytes (relocs rels) ::
      if entries.isEmpty then [] else [listing (X86_64.data f.name) (.replicate (4 * entries.length) 0) (relocs entries)]
    | _, _ => [(f.name, ["no encoding"])]

/-- The functions of a file, and as `header` what comes before the first, in no order. -/
def functions (lines : List String) : List (String × List String) :=
  let (last, done) := lines.foldl (init := (("header", []), [])) fun ((name, body), done) line =>
    if line.startsWith "function " then (((line.drop 9).toString, []), (name, body) :: done) else ((name, body ++ [line]), done)
  (last :: done).reverse.map fun (name, body) => (name, if name = "header" then body.mergeSort else body)

/-- What is wrong with the release build's functions, which must hold each proven one once. -/
def mismatches (proven release : List (String × List String)) : List String :=
  proven.flatMap fun (name, body) =>
    match release.filter (·.1 = name) with
    | [(_, found)] => if found = body then [] else [s!"{name} is\n{"\n".intercalate found}\nnot\n{"\n".intercalate body}"]
    | found => [s!"{found.length} functions named {name}"]

/-! ## Broken variants it refuses -/

def altered (n : Nat) (f : String → String) : List (String × List String) → List (String × List String) :=
  List.map fun (name, body) => (name, body.modify n f)

-- Every certificate is one of `drops`, `drops_hpke` and `drops_enum`.
#guard aarch64.all fun g => g.name == "hpke_private_key" || AArch64.entries.any (·.glue == g.name)
#guard x86_64.all fun g => g.name == "hpke_private_key" || X86_64.entries.any (·.glue == g.name)
#guard [aarch64, x86_64].all fun gs => gs.length = 75 ∧ (gs.map (·.name)).Nodup
#guard (AArch64.all.map (·.name)).Nodup ∧ (X86_64.all.map (·.name)).Nodup
#guard mismatches armProven armProven = [] ∧ mismatches x86Proven x86Proven = []
#guard functions (["drop b", "avx 768", "function a", "text 00", "function b"]) = [("header", ["avx 768", "drop b"]), ("a", ["text 00"]), ("b", [])]
-- A drop of another size, one with no certificate, and one that is not whole.
#guard mismatches armProven (altered 0 (·.replace "drop aead_key 512" "drop aead_key 520") armProven) ≠ [] ∧
  mismatches armProven (armProven.map fun (name, body) => (name, if name = "header" then body ++ ["drop other 8 whole"] else body)) ≠ [] ∧
  mismatches armProven (altered 0 (·.replace "whole" "block") armProven) ≠ []
-- A jump table's entry.
#guard (armProven.find? (·.1 = ".rodata.drop_key_pair")).map (·.2) = some ["text 1b1b1b3c385c1f430000090912120000", "text 090912"]
#guard mismatches armProven (altered 0 (·.replace "1b1b1b3c" "1b1b1b3d") armProven) ≠ []
#guard mismatches x86Proven (altered 11 (·.replace "PC32 303 drop_key_pair" "PC32 304 drop_key_pair") x86Proven) = [] ∧
  mismatches x86Proven (altered 8 (·.replace "PC32 303 drop_key_pair" "PC32 304 drop_key_pair") x86Proven) ≠ []
-- Another byte, another relocation, a missing function, a second one of its name, and an empty file.
#guard mismatches armProven (altered 0 (·.replace "14" "17") armProven) ≠ []
#guard mismatches armProven (altered 1 (·.replace "JUMP26 0" "JUMP26 4") armProven) ≠ []
#guard mismatches x86Proven (altered 0 (·.replace "avx 768" "avx 256") x86Proven) ≠ []
#guard mismatches x86Proven x86Proven.tail ≠ []
#guard mismatches x86Proven (x86Proven ++ x86Proven.drop 1) ≠ []
#guard mismatches armProven [] ≠ []

/-- Whether an entry's paths are still its certificate's in other code, at
another size or with another room for its stack. -/
def armAgrees (code : List AArch64.Fun) (size : Nat → Nat := id) (e : String := "kem_message") (room : Nat → Nat := id) : Bool :=
  (AArch64.entries.find? (·.glue == e)).any fun e => (AArch64.certified e).any fun (_, g) => (code.find? (·.name == e.symbol)).any fun f =>
    (explore (AArch64.step code (AArch64.shape e.glue g.size) (room e.room)) 1000 { fn := f }).any
      (found (g.paths.map (·.map fun
        | .wipe b o (.const n) => .wipe b o (.const (size n))
        | other => other)))

/-- Every function that sets the length, rewritten. -/
def armWith (f : AArch64.Fun → AArch64.Fun) : List AArch64.Fun := AArch64.code.map fun g => if g.words.length = 2 then f g else g

#guard armAgrees AArch64.code
#guard !armAgrees AArch64.code (· + 1)
-- mov w1, #31; mov w19, #32 before the branch; nop; bl; no relocation; an addend; another symbol.
#guard !armAgrees (armWith fun f => { f with words := [0x528003e1, 0x14000000] })
#guard !armAgrees (armWith fun f => { f with words := [0x52800413, 0x14000000] })
#guard !armAgrees (armWith fun f => { f with
  words := [0x52800401, 0x52800413, 0x14000000], relocs := [AArch64.tail 8 AArch64.zeroName] })
#guard !armAgrees (armWith fun f => { f with
  words := [0x52800401, 0xd503201f, 0x14000000], relocs := [AArch64.tail 8 AArch64.zeroName] })
#guard !armAgrees (armWith fun f => { f with words := [0x52800401, 0x94000000] })
#guard !armAgrees (armWith fun f => { f with relocs := [] })
#guard !armAgrees (armWith fun f => { f with relocs := [{ AArch64.tail 4 AArch64.zeroName with addend := 4 }] })
#guard !armAgrees (armWith fun f => { f with relocs := [AArch64.tail 4 "rind::low::aarch64::cpu::other"] })

/-! ### AArch64 frames -/

/-- The symbol of a type's own drop. -/
def dropName (ty : String) : String := "<" ++ ty ++ " as core::ops::drop::Drop>::drop"

/-- `f` with `now` for the word `was` at each `i`, and for each relocation `was` its replacement, if any.
It is `none` where one is not there, so that a test fails once the code it breaks has moved. -/
def armPatch (words : List (Nat × Nat × Nat)) (relocs : List (Rind.AArch64.Reloc × Option Rind.AArch64.Reloc) := [])
    (f : AArch64.Fun) : Option AArch64.Fun :=
  if words.all (fun (i, was, _) => f.words[i]? == some was) && relocs.all (fun (was, _) => f.relocs.contains was) then
    some { f with
      words := words.foldl (fun ws (i, _, now) => ws.set i now) f.words
      relocs := f.relocs.filterMap fun r => ((relocs.find? (·.1 == r)).map (·.2)).getD (some r) }
  else none

/-- Whether an entry no longer agrees once its own function, or `fn`, is patched, and there was one to patch. -/
def armRefuses (e : String) (words : List (Nat × Nat × Nat)) (relocs : List (Rind.AArch64.Reloc × Option Rind.AArch64.Reloc) := [])
    (fn : Option String := none) : Bool :=
  (AArch64.entries.find? (·.glue == e)).any fun entry =>
    ((AArch64.code.find? (·.name == fn.getD entry.symbol)).bind (armPatch words relocs)).any fun g =>
      !armAgrees (AArch64.code.map fun f => if f.name = g.name then g else f) (e := e)

-- Every word and relocation is replaced, or none: not where one is another, elsewhere, past the end or not there.
#guard armPatch [(0, 1, 5), (2, 3, 6)] [(AArch64.call 4 "a", some (AArch64.call 4 "b")), (AArch64.tail 8 "a", none)]
  { name := "", words := [1, 2, 3], relocs := [AArch64.call 4 "a", AArch64.tail 8 "a"] } =
  some ({ name := "", words := [5, 2, 6], relocs := [AArch64.call 4 "b"] } : AArch64.Fun)
#guard [[(0, 2, 5)], [(1, 1, 5)], [(3, 1, 5)], [(0, 1, 5), (2, 2, 6)]].all fun ws =>
  armPatch ws [] { name := "", words := [1, 2, 3] } = none
#guard [AArch64.call 0 "b", AArch64.call 4 "a", AArch64.tail 0 "a"].all fun r =>
  armPatch [(0, 1, 5)] [(r, none)] { name := "", words := [1], relocs := [AArch64.call 0 "a"] } = none
-- So a test of a word that is not there fails, as does one of no function, of no entry, and of code that still agrees.
#guard armRefuses "aes" [(6, 0x340000a8, 0x350000a8)]
#guard !armRefuses "aes" [(6, 0x340000c8, 0x350000a8)]
#guard !armRefuses "aes" [(6, 0x340000a8, 0x350000a8)] (fn := "drop_other")
#guard !armRefuses "other" [(6, 0x340000a8, 0x350000a8)] (fn := "drop_aes")
#guard !armRefuses "aes" [(6, 0x340000a8, 0x340000a8)]

#guard (AArch64.framed ++ AArch64.nested).all fun e => armAgrees AArch64.code (e := e)
-- Less stack than the frame, and none.
#guard !armAgrees AArch64.code (e := "slh_dsa_sha2_128f") (room := fun _ => 24)
#guard !armAgrees AArch64.code (e := "slh_dsa_sha2_128f") (room := fun _ => 0)
-- stp x29, x30, [sp, #-16]!; stp without writeback, and of w29 and w30; x30 not saved.
#guard armRefuses "slh_dsa_sha2_128f" [(0, 0xa9be7bfd, 0xa9bf7bfd)]
#guard armRefuses "slh_dsa_sha2_128f" [(0, 0xa9be7bfd, 0xa93e7bfd)]
#guard armRefuses "slh_dsa_sha2_128f" [(0, 0xa9be7bfd, 0x29be7bfd)]
#guard armRefuses "slh_dsa_sha2_128f" [(0, 0xa9be7bfd, 0xa9be77fd)]
-- str x19 over x30's slot, over the caller's stack, and nowhere.
#guard armRefuses "slh_dsa_sha2_128f" [(1, 0xf9000bf3, 0xf90007f3)]
#guard armRefuses "slh_dsa_sha2_128f" [(1, 0xf9000bf3, 0xf90013f3)]
#guard armRefuses "slh_dsa_sha2_128f" [(1, 0xf9000bf3, 0x910003fd)]
-- The value's address in x8 across the call, and from x20.
#guard armRefuses "slh_dsa_sha2_128f" [(3, 0xaa0003f3, 0xaa0003e8), (7, 0xaa1303e0, 0xaa0803e0)]
#guard armRefuses "slh_dsa_sha2_128f" [(7, 0xaa1303e0, 0xaa1403e0)]
-- add x0, x0, #63; mov w1, #33, which leaves a gap or passes the value; add x0, x0, #64, lsl #12.
#guard armRefuses "slh_dsa_sha2_128f" [(4, 0x91010000, 0x9100fc00)]
#guard armRefuses "slh_dsa_sha2_128f" [(5, 0x52800401, 0x52800421)]
#guard armRefuses "slh_dsa_sha2_128f" [(4, 0x91010000, 0x91410000)]
-- The second wipe short, and gone.
#guard armRefuses "slh_dsa_sha2_128f" [(8, 0x52800801, 0x528007e1)]
#guard armRefuses "slh_dsa_sha2_128f" [(11, 0x14000000, 0xd65f03c0)] [(AArch64.tail 44 AArch64.zeroName, none)]
-- The first call as a branch, with a branch's relocation, to another symbol, and gone.
#guard armRefuses "slh_dsa_sha2_128f" [(6, 0x94000000, 0x14000000)]
#guard armRefuses "slh_dsa_sha2_128f" [] [(AArch64.call 24 AArch64.zeroName, some (AArch64.tail 24 AArch64.zeroName))]
#guard armRefuses "slh_dsa_sha2_128f" [] [(AArch64.call 24 AArch64.zeroName, some (AArch64.call 24 "rind::low::aarch64::cpu::other"))]
#guard armRefuses "slh_dsa_sha2_128f" [(6, 0x94000000, 0x910003fd)] [(AArch64.call 24 AArch64.zeroName, none)]
-- ldr x20, and x19 from a slot never written and from x30's; ldp of 16, and with x29 and x30 swapped.
#guard armRefuses "slh_dsa_sha2_128f" [(9, 0xf9400bf3, 0xf9400bf4)]
#guard armRefuses "slh_dsa_sha2_128f" [(9, 0xf9400bf3, 0xf9400ff3)]
#guard armRefuses "slh_dsa_sha2_128f" [(9, 0xf9400bf3, 0xf94007f3)]
#guard armRefuses "slh_dsa_sha2_128f" [(10, 0xa8c27bfd, 0xa8c17bfd)]
#guard armRefuses "slh_dsa_sha2_128f" [(10, 0xa8c27bfd, 0xa8c277fe)]
-- The outer drop, which wipes the end of the key pair, called twice, or not at all.
def edOuter : String := dropName "rind::high::signature::ed25519::KeyPair"
#guard armRefuses "ed25519" [] [(AArch64.tail 32 (dropName "rind::mid::ed25519::SigningKey"), some (AArch64.tail 32 edOuter))]
#guard armRefuses "ed25519" [(4, 0x94000000, 0x910003fd)] [(AArch64.call 16 edOuter, none)]
-- The tag tested where no wipe reached it, cbnz for cbz, and cbz past x19's reload.
#guard armRefuses "aes" [(4, 0x94000000, 0x910003fd)] [(AArch64.call 16 (dropName "rind::low::aarch64::aes::AesKey"), none)]
#guard armRefuses "aes" [(6, 0x340000a8, 0x350000a8)]
#guard armRefuses "aes" [(6, 0x340000a8, 0x340000c8)]
-- The same of tbz: no wipe before it, tbnz, one past x19's reload, one backwards, and of another register.
#guard armRefuses "pbkdf2_secret" [(4, 0x94000000, 0x910003fd)] [(AArch64.call 16 (dropName "rind::high::pbkdf2::Secret"), none)]
#guard armRefuses "pbkdf2_secret" [(6, 0x36000088, 0x37000088)]
#guard armRefuses "pbkdf2_secret" [(6, 0x36000088, 0x360000a8)]
#guard armRefuses "pbkdf2_secret" [(6, 0x36000088, 0x3607ffe8)]
#guard armRefuses "pbkdf2_secret" [(6, 0x36000088, 0x36000089)]
-- Bit 0 of a tag that is 1, which leaves the inner key.
#guard armRefuses "pbkdf2_secret" [(5, 0x39400268, 0x52800028)]
-- The inner key's drop a byte late, and a tag read past the value.
#guard armRefuses "pbkdf2_secret" [(10, 0x91002260, 0x91002660)]
#guard armRefuses "quic_header_protection_key" [(13, 0x39404268, 0x3944c268)]
-- The stack of one frame, where a call pushes another.
#guard !armAgrees AArch64.code (e := "rsa_key_pair") (room := fun _ => 32)
#guard !armAgrees AArch64.code (e := "rsa_key_pair") (room := fun _ => 48)
-- add x0, x19, x8, lsl #1; sub; of 32 bits; from x20; and of an x8 one byte further.
#guard armRefuses "rsa_key_pair" [(18, 0x8b080260, 0x8b080660)]
#guard armRefuses "rsa_key_pair" [(18, 0x8b080260, 0xcb080260)]
#guard armRefuses "rsa_key_pair" [(18, 0x8b080260, 0x0b080260)]
#guard armRefuses "rsa_key_pair" [(18, 0x8b080260, 0x8b080280)]
#guard armRefuses "rsa_key_pair" [(16, 0x52820608, 0x52820628)]
/-- The private key's own drop, whose x19 is its caller's too. -/
def rsaDrop : String := dropName "rind::mid::rsa_priv::RsaPrivateKey"
-- A wipe short, the last one gone, and the private key's own drop not called.
#guard armRefuses "rsa_key_pair" [(17, 0x52804101, 0x528040e1)]
#guard armRefuses "rsa_key_pair" [(41, 0x14000000, 0xd65f03c0)] [(AArch64.tail 164 AArch64.zeroName, none)]
#guard armRefuses "rsa_key_pair" [(6, 0x94000000, 0x910003fd)] [(AArch64.call 24 rsaDrop, none)]
-- In it: x19 from x1, x20 for x19 on return, and the caller's return address lost.
#guard armRefuses "rsa_key_pair" [(4, 0xaa0003f3, 0xaa0103f3)] (fn := rsaDrop)
#guard armRefuses "rsa_key_pair" [(22, 0xf9400bf3, 0xf9400bf4)] (fn := rsaDrop)
#guard armRefuses "rsa_key_pair" [(23, 0xa8c27bfd, 0x910083ff)] (fn := rsaDrop)

/-! ### AArch64 heap blocks

A value of eight bytes that points to a block of 64, and the code that wipes and frees it. -/

def block : Block := { base := [0], size := .const 64, align := 8 }

/-- A value with those blocks. -/
def owns (size : Nat) (blocks : List Block := []) : Shape := { size, blocks }

section
open AArch64

/-- Whether every path of a frame around `body`, with the block's address in
`x19`, may do what it does and leaves no block. -/
def armFrees (body : List Item) (sh : Shape := owns 8 [block]) (null : Bool := true) : Bool :=
  let f := Fun.of "free" [save2, [ldr 19 0 0], if null then [cbz 19 (body.length + 1)] else [], body, restore2, [ret]]
  (explore (AArch64.step [] sh 32) 100 { fn := f }).isSome

def armWipe (n : Nat) : List Item := join [[mov 0 19, len n], [.call zeroName]]
def armFree (n al : Nat) : List Item := join [[mov 0 19], dealloc n al]

#guard armFrees (armWipe 64 ++ armFree 64 8)
-- Not wiped, wiped short, wiped after, freed twice, not freed, and wiped by its address and not its bytes.
#guard !armFrees (armFree 64 8)
#guard !armFrees (armWipe 63 ++ armFree 64 8)
#guard !armFrees (armFree 64 8 ++ armWipe 64)
#guard !armFrees (armWipe 64 ++ armFree 64 8 ++ armFree 64 8)
#guard !armFrees (armWipe 64)
#guard !armFrees (join [[mov 0 0, len 8], [.call zeroName]] ++ armFree 64 8)
-- Wiped past its end, and freed with another size and another alignment, by the code and by the block.
#guard !armFrees (armWipe 65 ++ armFree 64 8)
#guard !armFrees (armWipe 64 ++ armFree 63 8)
#guard !armFrees (armWipe 64 ++ armFree 64 16)
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [{ block with size := .const 65 }])
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [{ block with align := 16 }])
-- Freed at a byte past its start, and the value itself freed.
#guard !armFrees (armWipe 64 ++ join [[0x91000660], dealloc 64 8])
#guard !armFrees (armWipe 64 ++ join [[mov 0 0], dealloc 64 8])
-- Without the test of a pointer that may be null, and with one that leaves a block that cannot be.
#guard !armFrees (armWipe 64 ++ armFree 64 8) (null := false)
#guard armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [{ block with null := false }]) (null := false)
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [{ block with null := false }])
-- A block no table lists, one of the two that one does, and a public one, which alone needs no wipe.
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [])
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 16 [block, { block with base := [8] }])
#guard armFrees (armFree 64 8) (owns 8 [{ block with «public» := true }])
-- A block some values lack by their first byte, which the code does not test.
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [{ block with tags := [{ off := 0, k := 1, is := true }] }])
end

#guard ["aead_key", "gcm_key", "hpke_sender", "argon2_secret", "ml_dsa_key_pair_44", "kem_decapsulation_key_512", "boxed_ml_dsa_44",
  "boxed_rsa_key_pair", "box_encapsulation_key_xwing", "box_decapsulation_key_xwing"].all fun e => armAgrees AArch64.code (e := e)
#guard !armAgrees AArch64.code (e := "aead_key") (room := fun _ => 16)
/-- The drop of an AEAD key, whose first byte's low bit is clear for AES-GCM. -/
def aeadDrop : String := dropName "rind::aead::Inner"
-- tbz for tbnz, of bit 1, of w9, to one word past its target, and backwards.
#guard armRefuses "aead_key" [(1, 0x370002a8, 0x360002a8)] (fn := aeadDrop)
#guard armRefuses "aead_key" [(1, 0x370002a8, 0x370802a8)] (fn := aeadDrop)
#guard armRefuses "aead_key" [(1, 0x370002a8, 0x370002a9)] (fn := aeadDrop)
#guard armRefuses "aead_key" [(1, 0x370002a8, 0x370002c8)] (fn := aeadDrop)
#guard armRefuses "aead_key" [(1, 0x370002a8, 0x3707ffe8)] (fn := aeadDrop)
-- b.ne for b.eq, cmp w8, #3, and the tag's next byte.
#guard armRefuses "aead_key" [(4, 0x54000240, 0x54000241)] (fn := aeadDrop)
#guard armRefuses "aead_key" [(3, 0x7100091f, 0x71000d1f)] (fn := aeadDrop)
#guard armRefuses "aead_key" [(2, 0x39478008, 0x39478408)] (fn := aeadDrop)
-- The table's wipe and its `__rust_dealloc` each gone, and the two in the other order.
#guard armRefuses "aead_key" [(14, 0x94000000, 0x910003fd)] [(AArch64.call 56 AArch64.zeroName, none)] (fn := aeadDrop)
#guard armRefuses "aead_key" [(18, 0x94000000, 0x910003fd)] [(AArch64.call 72 AArch64.deallocName, none)] (fn := aeadDrop)
#guard armRefuses "aead_key" [] (fn := aeadDrop) [(AArch64.call 56 AArch64.zeroName, some (AArch64.call 56 AArch64.deallocName)),
  (AArch64.call 72 AArch64.deallocName, some (AArch64.call 72 AArch64.zeroName))]
-- ML-DSA's polynomials: a count shifted by 11, the pointer for it, and no test that it is not zero.
def polysDrop : String := "<rind::mid::mldsa::Polys>::free"
#guard armRefuses "ml_dsa_key_pair_44" [(7, 0xd376d6b4, 0xd375d2b4)] (fn := polysDrop)
#guard armRefuses "ml_dsa_key_pair_44" [(7, 0xd376d6b4, 0xd376d674)] (fn := polysDrop)
#guard armRefuses "ml_dsa_key_pair_44" [(11, 0xb4000115, 0x910003fd)] (fn := polysDrop)
-- The box of an X-Wing key leaked where its pointer is set, and freed with its key's block still live.
#guard armRefuses "box_decapsulation_key_xwing" [(5, 0xb4000133, 0xb5000133)]
#guard armRefuses "box_decapsulation_key_xwing" [(7, 0x94000000, 0x910003fd)]
  [(AArch64.call 28 "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::high::kem::XWing>>", none)]

/-! ### x86_64 -/

def x86Agrees (code : List X86_64.Fun) (fuel : Nat := 2000) (e : String := "kem_message") : Bool :=
  (X86_64.entries.find? (·.glue == e)).any fun e => (X86_64.certified e).any fun (_, g) => (code.find? (·.name == e.symbol)).any fun f =>
    (explore (X86_64.step code (X86_64.shape e.glue g.size)) fuel { loc := .fn f 0 }).any (found g.paths)

/-- `body` with `b` for every `a`, for each `(a, b)`. Where an `a` is not there it is all as it was, which
agrees, so that a test fails once the code it breaks has changed. -/
def x86Replace (ops : List (X86_64.Op × List X86_64.Op)) (body : List X86_64.Op) : List X86_64.Op :=
  if ops.all (·.1 ∈ body) then body.flatMap fun op => ((ops.find? (·.1 = op)).map (·.2)).getD [op] else body

#guard x86Replace [(.free, []), (.pop .rbx, [.pop .rbx, .free])] [.free, .pop .rbx, .ret] = [.pop .rbx, .free, .ret]
#guard x86Replace [(.free, []), (.pop .rbx, [])] [.free, .ret] = [.free, .ret]

/-- Every function's body but the ones that only tail-call, rewritten. -/
def x86With (f : List X86_64.Op → List X86_64.Op) : List X86_64.Fun :=
  X86_64.code.map fun g => if g.body.length ≤ 2 then g else { g with body := f g.body }

def x86Swap (a b : X86_64.Op) : List X86_64.Fun := x86With (x86Replace [(a, [b])])

#guard x86Agrees X86_64.code
#guard !x86Agrees X86_64.code (fuel := 8)
-- A short length, and one past the value.
#guard !x86Agrees (x86Swap (.imm .rsi 32) (.imm .rsi 31))
#guard !x86Agrees (x86Swap (.imm .rsi 32) (.imm .rsi 33))
-- The AVX2 wipe without AVX2 tested, without the test, and with it backwards.
#guard !x86Agrees (x86Swap (.mask 0x1003d0) (.mask 0x1001d0))
#guard !x86Agrees (x86Swap (.jne (.sym X86_64.sse2)) (.mask 0x1003d0))
#guard !x86Agrees (x86Swap (.jne (.sym X86_64.sse2)) (.je (.sym X86_64.sse2)))
#guard !x86Agrees (x86Swap .not .test)
-- `detect_once` called off the ABI's stack alignment.
#guard !x86Agrees (x86With (x86Replace [(.push .rbx, []), (.pop .rbx, [])]))
-- The value's pointer lost across the call, and the caller's register left changed.
#guard !x86Agrees (x86Swap (.mov .rdi .rbx) .test)
#guard !x86Agrees (x86Swap (.pop .rbx) .free)
#guard !x86Agrees (x86Swap (.pop .rbx) (.pop .r12))
-- A branch to a label or a function that is not there.
#guard !x86Agrees (x86Swap (.je (.here 1)) (.je (.here 2)))
#guard !x86Agrees (x86Swap (.jmp (.sym X86_64.avx2)) (.jmp (.sym "rind::other")))

/-- Whether an entry still agrees with its body, or that of the function `fn`, rewritten. -/
def x86Edit (e : String) (f : List X86_64.Op → List X86_64.Op)
    (fn : String := ((X86_64.entries.find? (·.glue == e)).map (·.symbol)).getD "") : Bool :=
  x86Agrees (e := e) <| X86_64.code.map fun g => if g.name = fn then { g with body := f g.body } else g

/-- The same with the instructions `a` replaced by `b`. -/
def x86Set (e : String) (a : X86_64.Op) (b : List X86_64.Op)
    (fn : String := ((X86_64.entries.find? (·.glue == e)).map (·.symbol)).getD "") : Bool :=
  x86Edit e (fn := fn) (x86Replace [(a, b)])

#guard ["aes_ctr", "ed25519", "slh_dsa_sha2_128f", "pbkdf2_secret", "quic_header_protection_key"].all fun e => x86Edit e id
#guard !x86Agrees X86_64.code (e := "slh_dsa_sha2_128f") (fuel := 20)
-- The first wipe a byte early, short, and past the value.
#guard !x86Set "slh_dsa_sha2_128f" (.add .rdi 64) [.add .rdi 63]
#guard !x86Set "slh_dsa_sha2_128f" (.imm .rsi 32) [.imm .rsi 31]
#guard !x86Set "slh_dsa_sha2_128f" (.imm .rsi 32) [.imm .rsi 33]
-- The second wipe short, and gone.
#guard !x86Set "slh_dsa_sha2_128f" (.imm .rsi 64) [.imm .rsi 63]
#guard !x86Set "slh_dsa_sha2_128f" (.jmpReg .rax) [.ret]
-- A call through another symbol's entry, through a register without one, and gone.
#guard !x86Set "slh_dsa_sha2_128f" (.loadGot .r14 X86_64.zeroName) [.loadGot .r14 "rind::other"]
#guard !x86Set "slh_dsa_sha2_128f" (.callReg .r14) [.callReg .r15]
#guard !x86Set "slh_dsa_sha2_128f" (.callReg .r14) []
-- The value's address in `rcx` across the call, and lost.
#guard !x86Edit "slh_dsa_sha2_128f" (x86Replace [(.mov .rbx .rdi, [.mov .rcx .rdi]), (.mov .rdi .rbx, [.mov .rdi .rcx])])
#guard !x86Set "slh_dsa_sha2_128f" (.mov .rdi .rbx) []
-- `detect_once` called off the ABI's stack alignment, and with more stack than `Env.stack` allows.
#guard !x86Edit "slh_dsa_sha2_128f" (x86Replace [(.push .rax, []), (.free, [])])
#guard !x86Edit "slh_dsa_sha2_128f" (x86Replace [(.push .rax, .replicate 19 (.push .rax)), (.free, .replicate 19 .free)])
-- The caller's registers restored in the wrong order, and one not.
#guard !x86Edit "slh_dsa_sha2_128f" (x86Replace [(.pop .rbx, [.pop .r14]), (.pop .r14, [.pop .rbx])])
#guard !x86Set "ed25519" (.pop .rbx) [.free]
-- A return address popped as the caller's register, and a quadword left above one.
#guard !x86Set "ed25519" (.pop .rbx) []
#guard !x86Set "ed25519" (.pop .rbx) [.pop .rbx, .push .rbx]
-- The tag tested where no wipe reached it, and the branch on it backwards.
#guard !x86Set "aes" (.callGot (X86_64.dropOf "rind::low::x86_64::aes::AesKey" 0).name) []
#guard !x86Set "aes" (.je (.here 0)) [.jne (.here 0)]
-- The same in memory, compared with 1, and through a pointer that is not the value's.
#guard !x86Set "pbkdf2_secret" (.callGot (X86_64.dropOf "rind::high::pbkdf2::Secret" 0).name) []
#guard !x86Set "pbkdf2_secret" (.je (.here 0)) [.jne (.here 0)]
#guard !x86Set "pbkdf2_secret" (.cmp .rbx 0 0) [.cmp .rbx 0 1]
#guard !x86Set "pbkdf2_secret" (.cmp .rbx 0 0) [.cmp .rcx 0 0]
-- The inner key a byte late and from another register, and a tag read past the value.
#guard !x86Set "quic_header_protection_key" (.lea .rdi .rbx 16) [.lea .rdi .rbx 17]
#guard !x86Set "quic_header_protection_key" (.lea .rdi .rbx 16) [.lea .rdi .rcx 16]
#guard !x86Set "quic_header_protection_key" (.tag 16) [.tag 320]

/-! ### Paths that meet

RSA's private key has 1,024 paths through its own drop's five wipes. -/

/-- Whether RSA's glue agrees with its private key's own drop changed. -/
def x86Rsa (f : List X86_64.Op → List X86_64.Op) : Bool := x86Edit "rsa_key_pair" f (fn := X86_64.rsaPrivate.name)

/-- The same with only the first `a` replaced by `b`. -/
def x86First (a : X86_64.Op) (b : List X86_64.Op) : Bool :=
  x86Rsa fun body => body.takeWhile (· ≠ a) ++ b ++ (body.dropWhile (· ≠ a)).drop 1

#guard x86Rsa id
#guard x86First (.imm .rsi 8) [.imm .rsi 8]
#guard !x86Agrees X86_64.code (e := "rsa_key_pair") (fuel := 600)
-- One arm of the first wipe without it, of another length, or with the other arm's routine.
#guard !x86First (.call X86_64.sse2) []
#guard !x86First (.call X86_64.avx2) []
#guard !x86First (.call X86_64.sse2) [.imm .rsi 7, .call X86_64.sse2]
#guard !x86First (.call X86_64.sse2) [.call X86_64.avx2]
#guard !x86First (.jne (.here 2)) [.je (.here 2)]
-- After its `detect_once`, back past the first wipe.
#guard !x86First (.jmp (.far 1)) [.jmp (.far 5)]
-- Every AVX2 wipe but the first without a test of the feature word it loaded.
#guard !x86Rsa fun body => let (first, rest) := body.span (· ≠ .label 3)
  first ++ x86Replace ((.mask 0x1003d0, []) :: [6, 10, 14, 18].map fun k : Nat => (.jne (.here k), [])) rest
-- The first wipe a byte late, the last short, and the caller's `rbx` in `r12` on one arm.
#guard !x86First (.lea .rdi .rbx 7264) [.lea .rdi .rbx 7265]
#guard !x86First (.imm .rsi 2072) [.imm .rsi 2071]
#guard !x86First (.pop .rbx) [.pop .r12]
-- `detect_once` off the ABI's stack alignment two calls deep, and more stack than `Env.stack` allows.
#guard !x86Edit "rsa_key_pair" (fn := X86_64.rsaGlue.name) (x86Replace [(.push .rax, []), (.free, [])])
#guard !x86Edit "rsa_key_pair" (fn := X86_64.rsaGlue.name)
  (x86Replace [(.push .rax, .replicate 19 (.push .rax)), (.free, .replicate 19 .free)])

/-! ### x86_64 heap blocks -/

section
open X86_64

/-- Whether every path of code that puts the block's address in `%rbx` and runs
`body` may do what it does and leaves no block. -/
def x86Frees (body : List Op) (sh : Shape := owns 8 [block]) (null : Bool := true) : Bool :=
  let f : Fun := { name := "free", body := [.push .rbx, .get .rbx .rdi 0] ++ (if null then [.testq .rbx, .je (.here 9)] else []) ++ body ++
    [.label 9, .pop .rbx, .ret] }
  (explore (X86_64.step [zeroBytes] sh) 100 { loc := .fn f 0 }).isSome

def x86Free (n al : Nat) : List Op := layout n al ++ [.mov .rdi .rbx, .callGot dealloc]

#guard x86Frees (wipeAt .rbx 64 ++ x86Free 64 8)
-- Not wiped, wiped short, wiped after, freed twice, not freed, and wiped by its address and not its bytes.
#guard !x86Frees (x86Free 64 8)
#guard !x86Frees (wipeAt .rbx 63 ++ x86Free 64 8)
#guard !x86Frees (x86Free 64 8 ++ wipeAt .rbx 64)
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8 ++ x86Free 64 8)
#guard !x86Frees (wipeAt .rbx 64)
#guard !x86Frees ([.imm .rsi 8, .callGot zeroName] ++ x86Free 64 8)
-- Wiped past its end, and freed with another size and another alignment, by the code and by the block.
#guard !x86Frees (wipeAt .rbx 65 ++ x86Free 64 8)
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 63 8)
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 16)
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (owns 8 [{ block with size := .const 65 }])
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (owns 8 [{ block with align := 16 }])
-- Freed at a byte past its start, and off the ABI's stack alignment.
#guard !x86Frees (wipeAt .rbx 64 ++ layout 64 8 ++ [.lea .rdi .rbx 1, .callGot dealloc])
#guard !x86Frees (wipeAt .rbx 64 ++ [.push .rax] ++ x86Free 64 8 ++ [.free])
-- Without the test of a pointer that may be null, and with one that leaves a block that cannot be.
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (null := false)
#guard x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (owns 8 [{ block with null := false }]) (null := false)
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (owns 8 [{ block with null := false }])
-- A block no table lists, one of the two that one does, and a public one, which alone needs no wipe.
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (owns 8 [])
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (owns 16 [block, { block with base := [8] }])
#guard x86Frees (x86Free 64 8) (owns 8 [{ block with «public» := true }])
-- A block some values lack by their first byte, which the code does not test.
#guard !x86Frees (wipeAt .rbx 64 ++ x86Free 64 8) (owns 8 [{ block with tags := [{ off := 0, k := 1, is := true }] }])
end

#guard ["aead_key", "hpke_sender", "argon2_secret", "ml_dsa_key_pair_44", "kem_decapsulation_key_512", "boxed_ml_dsa_44",
  "boxed_rsa_key_pair", "box_encapsulation_key_xwing", "box_decapsulation_key_xwing"].all fun e => x86Edit e id
/-- An AEAD key's drop with the instructions `a` replaced by `b`. -/
def x86Aead (a : X86_64.Op) (b : List X86_64.Op) : Bool := x86Set "aead_key" a b (fn := (X86_64.dropOf "rind::aead::Inner" 0).name)
-- An AEAD key's table freed where its first byte says it is not AES-GCM's.
#guard !x86Aead (.cmp .rdi 0 0) [.cmp .rdi 0 1]
-- The table's tags compared with others and tested backwards, and one arm's wipe, its test for null and its `__rust_dealloc` gone.
#guard !x86Aead (.cmp .rdi 448 5) [.cmp .rdi 448 4]
#guard !x86Aead (.cmp .rdi 384 0) [.cmp .rdi 385 0]
#guard !x86Aead (.jne (.here 3)) [.je (.here 3)]
#guard !x86Aead (.je (.here 3)) [.jne (.here 3)]
#guard !x86Aead (.call X86_64.sse2) []
#guard !x86Aead (.testq .rbx) []
#guard !x86Aead (.callGot X86_64.dealloc) []
-- ML-DSA's polynomials: a count not shifted, the pointer for it, and no test that it is not zero.
#guard !x86Set "ml_dsa_key_pair_44" (.shl .r14) [] (fn := X86_64.polysFree)
#guard !x86Set "ml_dsa_key_pair_44" (.mov .r14 .r15) [.mov .r14 .rbx] (fn := X86_64.polysFree)
#guard !x86Set "ml_dsa_key_pair_44" (.testq .r15) [.testq .rbx] (fn := X86_64.polysFree)
-- The box of an X-Wing key leaked where its pointer is set, and freed with its key's block still live.
#guard !x86Set "box_decapsulation_key_xwing" (.je (.here 0)) [.jne (.here 0)]
#guard !x86Edit "box_decapsulation_key_xwing" (·.filter fun op => !(op matches .call _))

/-! ### Accessors -/

#guard [aarch64Enums, x86_64Enums].all fun es => es.map (fun e => (e.name, e.variants.length)) = [("key_pair", 20)]

/-- Whether the Ed25519 accessor's paths find its variant, changed as `f` says, in other code. -/
def armFinds (words : List Nat) (f : Enum → Variant → Enum × Variant := .mk) : Bool :=
  aarch64Enums.any fun e => (e.variants.find? (·.name == "ed25519")).any fun v => let (e, v) := f e v
    (explore (AArch64.step [] (owns e.size) 0) 8 { fn := { name := "", words } }).any (v.found e)

#guard armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0]
-- cmp w8, #4, and cmp w8, #259, whose low byte is 3.
#guard !armFinds [0x38408408, 0x7100111f, 0x9a9f0000, 0xd65f03c0]
#guard !armFinds [0x38408408, 0x71040d1f, 0x9a9f0000, 0xd65f03c0]
-- ldrb from x0 + 1, x0 - 248, x1, and pre-indexed.
#guard !armFinds [0x38401408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0]
#guard !armFinds [0x38508408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0]
#guard !armFinds [0x38408428, 0x71000d1f, 0x9a9f0000, 0xd65f03c0]
#guard !armFinds [0x38408c08, 0x71000d1f, 0x9a9f0000, 0xd65f03c0]
-- csel on ne, with x1 for null, and of 32 bits.
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f1000, 0xd65f03c0]
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a810000, 0xd65f03c0]
#guard !armFinds [0x38408408, 0x71000d1f, 0x1a9f0000, 0xd65f03c0]
-- The caller's x19 changed, no cmp, no csel, no ret, and ret x1.
#guard !armFinds [0x38408413, 0x71000e7f, 0x9a9f0000, 0xd65f03c0]
#guard !armFinds [0x38408408, 0x9a9f0000, 0xd65f03c0]
#guard !armFinds [0x38408408, 0x71000d1f, 0xd65f03c0]
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000]
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f0020]
-- A certificate with another range of tags, payload, tag offset or tag width.
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] fun e v => (e, { v with hi := 4 })
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] fun e v => (e, { v with off := 16 })
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] fun e v => ({ e with tagOff := 1 }, v)
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] fun e v => ({ e with tagWidth := 2 }, v)

def x86Finds (body : List X86_64.Op) (size : Nat → Nat := id) : Bool :=
  x86_64Enums.any fun e => (e.variants.find? (·.name == "ed25519")).any fun v =>
    (explore (X86_64.step [] (owns (size e.size))) 10 { loc := .fn { name := "", body } 0 }).any (v.found e)

#guard x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret]
-- Another tag, another payload, one not of the value, and a tag past the value.
#guard !x86Finds [.zero, .cmp .rdi 0 4, .lea .rcx .rdi 8, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 1, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rsi 8, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret] fun _ => 0
-- No null, flags lost to `xor`, no payload, and each other instruction gone.
#guard !x86Finds [.cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret]
#guard !x86Finds [.cmp .rdi 0 3, .zero, .lea .rcx .rdi 8, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .cmove, .ret]
#guard !x86Finds [.zero, .lea .rcx .rdi 8, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove]
-- The value's pointer lost, the caller's register changed, and a push left behind.
#guard !x86Finds [.imm .rdi 0, .zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret]
#guard !x86Finds [.imm .rbx 0, .zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret]
#guard !x86Finds [.push .rbx, .zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret]

/-! ### Tags, static tables and jump tables -/

/-- Whether an HPKE private key's paths under two tags are still the
certificate's, in the code changed by `f` where its name is `fn`, with other
static tables or less stack. -/
def armHpke (fn : String := "") (f : AArch64.Fun → AArch64.Fun := id) (d := 1) (e := 4)
    (tables : List (Base × String) → List (Base × String) := id) (room := 128) : Bool :=
  let code := AArch64.hpkeCode.map fun g => if g.name = fn then f g else g
  let sh := AArch64.hpkeKeyShape d e
  code.head?.any fun g => (explore (AArch64.step code { sh with tables := tables sh.tables } room) 4000 { fn := g }).any (found (hpkePaths aarch64 d e))

/-- Whether they no longer are once `fn` is patched, and there was one to patch. -/
def armHpkeRefuses (fn : String) (words : List (Nat × Nat × Nat)) (relocs : List (Rind.AArch64.Reloc × Option Rind.AArch64.Reloc) := [])
    (d := 1) : Bool :=
  ((AArch64.hpkeCode.find? (·.name == fn)).bind (armPatch words relocs)).any fun g => !armHpke fn (fun _ => g) (d := d)

/-- The `free` of a box that neither half's table below is for. -/
def otherBox : String := "box_decapsulation_key_ml_kem768"
#guard AArch64.hpkeCode.any (·.name = otherBox) ∧ X86_64.hpkeCode.any (·.name = otherBox)

#guard armHpke ∧ armHpke (d := 0) (e := 0) ∧ armHpke (d := 4) (e := 2)
#guard !armHpke (room := 112)
-- Another box's `free` in a half's table, the two halves' the other way around, no table, and one 8 bytes on.
#guard !armHpke (tables := (·.modify 0 fun (b, _) => (b, otherBox)))
#guard !armHpke (tables := fun | [(a, f), (b, g)] => [(a, g), (b, f)] | t => t)
#guard !armHpke (tables := fun _ => [])
#guard !armHpke (tables := (·.modify 0 fun (b, f) => (b.map (· + 8), f)))
-- In the `free` of a half: the table's second word, the box 16 bytes on, br x8 and x0, blr x1, ret and ret x1.
-- The key's own drop calls X-Wing's for every KEM, as LLVM merged them.
def armFreeFn : String := private' "rind::high::kem::XWing"
#guard armHpkeRefuses armFreeFn [(1, 0xf9400101, 0xf9400501)]
#guard armHpkeRefuses armFreeFn [(0, 0xf8408408, 0xf8410408)]
#guard armHpkeRefuses armFreeFn [(2, 0xd61f0020, 0xd61f0100)]
#guard armHpkeRefuses armFreeFn [(2, 0xd61f0020, 0xd61f0000)]
#guard armHpkeRefuses armFreeFn [(2, 0xd61f0020, 0xd63f0020)]
#guard armHpkeRefuses armFreeFn [(2, 0xd61f0020, 0xd65f03c0)]
#guard armHpkeRefuses armFreeFn [(2, 0xd61f0020, 0xd65f0020)]
-- In the key's own drop: each tag's next byte and cbnz for cbz, a branch that skips the other tag, each box a byte
-- or 8 off, and a wipe that is short.
#guard [(3, 0x39400008, 0x39400408), (5, 0x34000068, 0x35000068), (6, 0x91002260, 0x91002660), (8, 0x39440268, 0x39440668),
  (9, 0x34000068, 0x35000068), (10, 0x91042260, 0x91040260), (13, 0x52803601, 0x528035e1)].all fun w => armHpkeRefuses hpkePrivate [w]
#guard armHpkeRefuses hpkePrivate [(5, 0x34000068, 0x34000088)] (d := 0)
-- In the glue, which finds both tags wiped: the first half a byte on, b.le for b.gt, cbnz for cbz, and no call of the key's own drop.
def armKey : String := "drop_hpke_private_key"
#guard [(6, 0x38408408, 0x38409408), (8, 0x5400012c, 0x5400012d), (9, 0x340002c8, 0x350002c8)].all fun w => armHpkeRefuses armKey [w]
#guard armHpkeRefuses armKey [(4, 0x94000000, 0xd503201f)] [(AArch64.call 16 hpkePrivate, none)]

/-- Whether a `rind::KeyPair`'s paths under a tag are the certificate's, in changed code. -/
def armPair (t : Nat) (f : AArch64.Fun → AArch64.Fun := id) (room := 80) : Bool :=
  aarch64Enums.any fun e => (e.variants.find? fun v => v.lo ≤ t ∧ t ≤ v.hi).any fun v =>
    let g := f AArch64.keyPairDrop
    (explore (AArch64.step (g :: AArch64.code) (e.shape AArch64.table v t) room) 1000 { fn := g }).any (found (e.on t))

/-- Whether they no longer are once its words are patched. -/
def armPairRefuses (t : Nat) (words : List (Nat × Nat × Nat)) : Bool :=
  (armPatch words [] AArch64.keyPairDrop).any fun g => !armPair t fun _ => g

#guard (List.range 20).all (armPair ·)
#guard !armPair 7 (room := 64)
-- Each entry of the table as its neighbour's, where the two differ, one word on, and one short.
#guard [2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17].all fun t =>
  !armPair t fun f => { f with table := f.table.modify t fun k => (f.table[t + 1]?.filter (· ≠ k)).getD 0 }
#guard (List.range 19).all fun t => !armPair t fun f => { f with table := f.table.modify t (· + 1) }
#guard !armPair 18 fun f => { f with table := f.table.take 18 }
-- The switch: cmp w8, #16 and #19, b.ls, and b.hi past the last case.
#guard armPairRefuses 17 [(4, 0x7100491f, 0x7100411f)]
#guard armPairRefuses 19 [(4, 0x7100491f, 0x71004d1f)]
#guard armPairRefuses 0 [(5, 0x54000328, 0x54000329)]
#guard armPairRefuses 19 [(5, 0x54000328, 0x54000348)]
-- adr x10, #20; ldrb w11, [x9, w8, uxtw] and w12; add of lsl #3 and of x9; br x9; and blr x10.
#guard [(8, 0x1000008a, 0x100000aa), (9, 0x3868692b, 0x3868492b), (9, 0x3868692b, 0x3868692c), (10, 0x8b0b094a, 0x8b0b0d4a),
  (10, 0x8b0b094a, 0x8b0b092a), (11, 0xd61f0140, 0xd61f0120), (11, 0xd61f0140, 0xd63f0140)].all fun w => armPairRefuses 0 [w]
-- Another function's table, one of it past the first, and one not relocated.
#guard !armPair 0 fun f => { f with relocs := f.relocs.map fun r => if r.sym = f.data then { r with sym := ".rodata.other" } else r }
#guard !armPair 0 fun f => { f with relocs := f.relocs.map fun r => if r.sym = f.data then { r with addend := 1 } else r }
#guard !armPair 0 fun f => { f with relocs := f.relocs.filter (·.sym ≠ f.data) }

def x86Hpke (fn : String := "") (f : X86_64.Fun → X86_64.Fun := id) (d := 1) (e := 4)
    (tables : List (Base × String) → List (Base × String) := id) : Bool :=
  let code := X86_64.hpkeCode.map fun g => if g.name = fn then f g else g
  let sh := X86_64.hpkeKeyShape d e
  code.head?.any fun g =>
    (explore (X86_64.step code { sh with tables := tables sh.tables }) 20000 { loc := .fn g 0 }).any (found (hpkePaths x86_64 d e))

/-- The same with every `a` replaced by `b`. -/
def x86Ops (a : X86_64.Op) (b : List X86_64.Op) (f : X86_64.Fun) : X86_64.Fun :=
  { f with body := x86Replace [(a, b)] f.body }

#guard x86Hpke ∧ x86Hpke (d := 0) (e := 0) ∧ x86Hpke (d := 4) (e := 2)
-- Another box's `free` in a half's table, the two halves' the other way around, no table, and one 8 bytes on.
#guard !x86Hpke (tables := (·.modify 0 fun (b, _) => (b, otherBox)))
#guard !x86Hpke (tables := fun | [(a, f), (b, g)] => [(a, g), (b, f)] | t => t)
#guard !x86Hpke (tables := fun _ => [])
#guard !x86Hpke (tables := (·.modify 0 fun (b, f) => (b.map (· + 8), f)))
-- In the `free` of a half: the box itself and one 16 bytes on, a jump to the table, a call, and no jump.
def x86FreeFn : String := private' "rind::high::kem::XWing"
#guard x86Hpke x86FreeFn (x86Ops .ret [])
#guard !x86Hpke x86FreeFn (x86Ops (.add .rdi 8) [])
#guard !x86Hpke x86FreeFn (x86Ops (.add .rdi 8) [.add .rdi 16])
#guard !x86Hpke x86FreeFn (x86Ops (.get .rax .rdi 0) [.get .rax .rdi 8])
#guard !x86Hpke x86FreeFn (x86Ops (.jmpMem .rax) [.jmpReg .rax])
#guard !x86Hpke x86FreeFn (x86Ops (.jmpMem .rax) [.jmpMem .rdi])
#guard !x86Hpke x86FreeFn (x86Ops (.jmpMem .rax) [.ret])
-- In the key's own drop: each tag's next byte, each box 8 bytes off, a wipe that is short, and an entry of either
-- table for a half with no box.
#guard [(.tag 0 .rdi, .tag 1 .rdi), (.tag 256, .tag 257), (.lea .rdi .rbx 8, .lea .rdi .rbx 0), (.lea .rdi .rbx 264, .lea .rdi .rbx 256),
  (.imm .rsi 432, .imm .rsi 431)].all fun (a, b) => a ∈ X86_64.hpkeDrop.body ∧ !x86Hpke hpkePrivate (x86Ops a [b])
#guard [(1, 0), (6, 5)].all fun (a, b) => !x86Hpke hpkePrivate fun f =>
  { f with tables := f.tables.map fun (off, ls) => (off, ls.map fun l => if l = a then b else l) }
-- In the glue, which finds both tags wiped: no comparison, the branches backwards, and no call of the key's own drop.
def x86Key : String := "drop_hpke_private_key"
#guard !x86Hpke x86Key (x86Ops (.cmpq 3) [])
#guard !x86Hpke x86Key (x86Ops (.ja (.far 4)) [.jbe (.far 4)])
#guard !x86Hpke x86Key (x86Ops (.jbe (.here 5)) [.ja (.here 5)])
#guard !x86Hpke x86Key (x86Ops (.callGot hpkePrivate) [])
-- The first table for the second, and an entry for another key's drop.
#guard !x86Hpke x86Key (x86Ops (.table 16) [.table 0])
#guard !x86Hpke x86Key fun f => { f with tables := f.tables.map fun (off, ls) => (off, ls.map fun l => if l = 0 then 1 else l) }
-- Two more quadwords of stack, which keep it aligned, and more than `Env.stack` allows.
def x86Deeper (n : Nat) : Bool := x86Hpke x86Key (d := 4) fun f => { f with body := .replicate n (.push .rax) ++ f.body.flatMap fun
  | .pop .rbx => .pop .rbx :: .replicate n .free | op => [op] }
#guard x86Deeper 2 ∧ !x86Deeper 20

def x86Pair (t : Nat) (f : X86_64.Fun → X86_64.Fun := id) : Bool :=
  x86_64Enums.any fun e => (e.variants.find? fun v => v.lo ≤ t ∧ t ≤ v.hi).any fun v =>
    let g := f X86_64.keyPairDrop
    (explore (X86_64.step (g :: X86_64.code) (e.shape X86_64.table v t)) 4000 { loc := .fn g 0 }).any (found (e.on t))

#guard (List.range 20).all (x86Pair ·)
-- Each entry of the table as its neighbour's, where the two differ, and one short.
#guard [2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17].all fun t => !x86Pair t fun f =>
  { f with tables := f.tables.map fun (off, ls) => (off, ls.modify t fun k => (ls[t + 1]?.filter (· ≠ k)).getD 99) }
#guard !x86Pair 18 fun f => { f with tables := f.tables.map fun (off, ls) => (off, ls.take 18) }
-- The switch: another range, the branch backwards and gone, a table 4 bytes on, and each other instruction gone.
#guard !x86Pair 17 (x86Ops (.cmpq 18) [.cmpq 16])
#guard !x86Pair 19 (x86Ops (.cmpq 18) [.cmpq 19])
#guard !x86Pair 0 (x86Ops (.ja (.here 8)) [.jbe (.here 8)])
#guard !x86Pair 19 (x86Ops (.ja (.here 8)) [])
#guard [.table 0, .entry, .based].all fun op => !x86Pair 0 (x86Ops op [])
#guard !x86Pair 0 (x86Ops (.table 0) [.table 4])
#guard !x86Pair 0 fun f => { f with body := f.body.flatMap fun | .based => [.based, .imm .rcx 0] | op => [op] }

/-! ## The x86_64 encoder -/

/-- An instruction with the names LLVM's text gets below: `sym` for the symbol
a relocation reaches or whose jump tables it does, and `at_<offset>` for a label. -/
def named (labels : Nat → Option Nat) : X86_64.Op → X86_64.Op
  | .load _ => .load "sym" | .jmpGot _ => .jmpGot "sym" | .call _ => .call "sym"
  | .callGot _ => .callGot "sym" | .loadGot d _ => .loadGot d "sym"
  | .je t => .je (target t) | .jne t => .jne (target t) | .jmp t => .jmp (target t)
  | .ja t => .ja (target t) | .jbe t => .jbe (target t)
  | op => op
where
  target : X86_64.Target → X86_64.Target
    | .sym _ => .sym "sym"
    | .here n | .far n => .sym s!"at_{(labels n).getD 0}"

/-- One instruction of LLVM's listing: its offset and its text without comments. -/
def instruction (line : String) : Option (Nat × String) := do
  let [at', text] := line.splitOn ":" | none
  let digits := at'.trimAscii.toString
  if digits.isEmpty then none
  let off ← digits.toList.foldlM (init := 0) fun n c =>
    ("0123456789abcdef".toList.idxOf? c).map (16 * n + ·)
  return (off, (((text.splitOn "#").headD "").replace "\t" " ").trimAscii.toString)

/-- The text with its symbol in: a relocated field is an instruction's last
four bytes, zero here, so LLVM prints a memory operand with no displacement or
a branch to the instruction's own end. -/
def symbolic (base stop : Nat) (rel : Option X86_64.Reloc) (text : String) : Except String String :=
  let mnemonic := (text.splitOn " ").headD ""
  let hex (n : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 n)
  match rel with
  | some r =>
    if (text.splitOn "(%rip)").length = 2 ∧ (text.splitOn "0x").length = 1 then
      -- `after`: how far past its symbol a jump table is.
      let after := r.addend + 4
      let name := if r.kind = "R_X86_64_GOTPCREL" then "GOT.sym" else if r.sym.startsWith ".rodata." then ".rodata.sym" else "sym"
      .ok (text.replace "(%rip)" s!"{name}{if after = 0 then "" else s!"+{after}"}(%rip)")
    else if text.startsWith s!"{mnemonic} {hex stop} <" then .ok s!"{mnemonic} sym"
    else .error s!"{text}: relocated at its end, {hex stop}"
  | none =>
    if mnemonic ∈ ["je", "jne", "jmp", "ja", "jbe"] then
      -- A branch within the function: `je 0x1f <...>`.
      match instruction (((text.drop (mnemonic.length + 3)).toString.splitOn " ").headD "" ++ ":") with
      | some (dest, _) => .ok s!"{mnemonic} at_{dest - base}"
      | none => .error s!"{text}: no target"
    else .ok text

/-- Every instruction of `code`, its bytes from `base` on, and Kraken's directive for it. -/
def expected (code : List X86_64.Fun) : Except String (List Nat × List (Nat × Nat × Nat × Option X86_64.Reloc × Directive)) := do
  let mut bytes := []
  let mut rows := []
  for f in code do
    let labels := X86_64.offsets f.body
    let base := bytes.length
    for op in f.body do
      let some (bs, rels) := op.encode f.name (bytes.length - base) f.jump | throw s!"no encoding in {f.name}"
      let stop := bytes.length + bs.length
      match op, bs, rels with
      | .label n, [], [] => unless labels n = some (stop - base) do throw s!"label {n} of {f.name} is elsewhere"
      | _, [], _ => throw s!"an instruction of {f.name} has no bytes"
      | _, _, [] => rows := (base, bytes.length, stop, none, (named labels op).directive "sym") :: rows
      | _, _, [r] =>
        unless r.off + 4 = stop - base ∧ bs.drop (bs.length - 4) = [0, 0, 0, 0] do throw s!"a relocation of {f.name} is not at an instruction's end"
        rows := (base, bytes.length, stop, some r, (named labels op).directive "sym") :: rows
      | _, _, _ => throw s!"two relocations in one instruction of {f.name}"
      bytes := bytes ++ bs
  return (bytes, rows.reverse)

/-- Whether an instruction jumps or calls through a register or memory. -/
def indirect : Directive → Bool
  | .instr (.regular _ _ (.jmp t)) | .instr (.regular _ _ (.call t)) => !(t matches .rel _)
  | _ => false

/-- The text as Kraken's parser reads it, which marks no indirect jump or call:
LLVM's `*` goes, from exactly the instructions that should have one. -/
def readable (text : String) (want : Directive) : Except String String :=
  if (text.splitOn " *").length = (if indirect want then 2 else 1) then .ok (text.replace " *" " ")
  else .error s!"{text} is not {repr want}"

#guard (readable "callq *%r14" ((X86_64.Op.callReg .r14).directive "")).toOption = some "callq %r14"
-- A direct call for an indirect one, and the reverse.
#guard (readable "callq sym" ((X86_64.Op.callGot "sym").directive "")).toOption = none
#guard (readable "callq *GOT.sym(%rip)" ((X86_64.Op.call "sym").directive "")).toOption = none

def disassemble (tools : System.FilePath) (bytes : List Nat) : IO (List (Nat × String)) :=
  IO.FS.withTempDir fun dir => do
    let run (tool : String) (args : Array String) := IO.Process.run { cmd := (tools / tool).toString, args }
    IO.FS.writeBinFile (dir / "code.bin") (ByteArray.mk (bytes.map Nat.toUInt8).toArray)
    discard <| run "llvm-objcopy" #["-I", "binary", "-O", "elf64-x86-64", "--rename-section", ".data=.text,code",
      (dir / "code.bin").toString, (dir / "code.o").toString]
    let out ← run "llvm-objdump" #["-d", "--no-show-raw-insn", (dir / "code.o").toString]
    return (out.splitOn "\n").filterMap instruction

/-- Read every instruction's bytes back and require Kraken's directive for it. -/
def readBack (tools : System.FilePath) (code : List X86_64.Fun) : IO Nat := do
  let (bytes, rows) ← IO.ofExcept (expected code)
  let found ← disassemble tools bytes
  unless found.map (·.1) = rows.map (·.2.1) do throw <| IO.userError "LLVM finds other instructions in the drop glue"
  let pairs ← IO.ofExcept <| (rows.zip found).mapM fun ((base, _, stop, rel, want), (_, text)) => do
    return (← readable (← symbolic base stop rel text) want, want)
  let directives ← Kraken.X64.Parser.parse ("\n".intercalate (pairs.map (·.1)) ++ "\n")
  unless directives.length = pairs.length do throw <| IO.userError "Kraken reads another number of instructions"
  for (text, want) in pairs, got in directives do
    unless got = want do throw <| IO.userError s!"{text} is not {repr want}"
  return rows.length

def main (args : List String) : IO Unit := do
  let [tools, arm, x86] := args | throw <| IO.userError "usage: DropCheck.lean <llvm tools> <aarch64> <x86_64>"
  let read (path : String) := return functions (← IO.FS.lines path).toList
  let wrong := mismatches armProven (← read arm) ++ mismatches x86Proven (← read x86)
  unless wrong = [] do
    throw <| IO.userError ("the release build's drop glue is not the proven one:\n" ++ "\n".intercalate wrong)
  let n ← readBack tools X86_64.all
  IO.println s!"the release build holds the {AArch64.all.length} AArch64 and {X86_64.all.length} x86_64 functions of the drop and accessor theorems and their jump tables, and LLVM and Kraken read {n} x86_64 instructions back"
