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

def armListed (glues : List Glue) (enums : List Enum) (funs : List AArch64.Fun) : List (String × List String) :=
  certified [] glues enums :: funs.flatMap fun f =>
    listing f.name (f.words.flatMap fun w => (List.range 4).map fun i => w / 256 ^ i % 256)
      (f.relocs.map fun r => (r.off, r.type, r.addend, r.sym)) ::
    if f.table.isEmpty then [] else [listing f.data f.table []]

/-- `avx` is the mask of the feature bits the AVX2 wipe needs. -/
def x86Listed (glues : List Glue) (enums : List Enum) (funs : List X86_64.Fun) : List (String × List String) :=
  certified [s!"avx {X86_64.avxBits.toNat}"] glues enums :: funs.flatMap fun f =>
    let relocs := List.map fun r : X86_64.Reloc => (r.off, r.kind, r.addend, r.sym)
    match f.encode, f.entries with
    | some (bytes, rels), some entries => listing f.name bytes (relocs rels) ::
      if entries.isEmpty then [] else [listing (X86_64.data f.name) (.replicate (4 * entries.length) 0) (relocs entries)]
    | _, _ => [(f.name, ["no encoding"])]

def armProven : List (String × List String) := armListed aarch64 aarch64Enums AArch64.all
def x86Proven : List (String × List String) := x86Listed x86_64 x86_64Enums X86_64.all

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

-- Every certificate is one of `drops`, `drops_hpke` and `drops_enum`.
#guard aarch64.all fun g => g.name == "hpke_private_key" || AArch64.entries.any (·.glue == g.name)
#guard x86_64.all fun g => g.name == "hpke_private_key" || X86_64.entries.any (·.glue == g.name)
#guard [aarch64, x86_64].all fun gs => gs.length = 68 ∧ (gs.map (·.name)).Nodup
#guard [aarch64Enums, x86_64Enums].all fun es => es.map (fun e => (e.name, e.variants.length)) = [("key_pair", 8)]
#guard (AArch64.all.map (·.name)).Nodup ∧ (X86_64.all.map (·.name)).Nodup

/-! ## Samples

Drops that a release build has held, under names of their own, for the
controls below to break. The listings change with the release build, and these
don't: they are about `explore` and its steps, and no theorem uses them. -/

/-- The sizes and blocks of the samples' values, where `gcm` are an AES-GCM key's. An HPKE private key has a shape per tags
and a `rind::KeyPair` one per tag. -/
def sampleShapes (gcm : Block) (aes aead quic rsa : Nat) : List (String × Shape) :=
  [("kem_message", { size := 32 }), ("two_wipes", { size := 96 }), ("ed25519", { size := 304 }), ("aes", { size := aes }),
   ("pbkdf2_secret", { size := 168 }), ("quic_header_protection_key", { size := quic }), ("rsa_key_pair", { size := rsa }),
   ("aead_key", { size := aead, blocks := [gcm] }), ("ml_dsa_key_pair_44", { size := 4016, blocks := mlDsa 1376 3960 [] }),
   ("box_decapsulation_key_xwing", { size := 8, blocks := boxed 5000 (copies 2504 4984 6144) })]

/-- An HPKE private key whose tables point to a function per box that wipes another number of its bytes. -/
def hpkeSample (d e : Nat) : Shape where
  size := 432
  tags := [(0, .ofNat 8 d), (256, .ofNat 8 e)]
  tables := (if d = 0 then [] else [([8], s!"box_{d}")]) ++ if e = 0 then [] else [([264], s!"box_{4 + e}")]

/-- A `rind::KeyPair` under the tag `t`, of one byte, or of eight if `wide`. -/
def pairSample (rsa t : Nat) (wide : Bool := false) : Shape where
  size := 2872
  tags := (0, .ofNat 8 t) :: if wide then (List.range 7).map (· + 1, 0) else []
  blocks := (([(4, boxed rsa (fun _ => []) false), (5, boxed 4016 (mlDsa 1376 3960) false),
    (6, boxed 6128 (mlDsa 2016 6072) false), (7, boxed 7632 (mlDsa 2656 7576) false)].lookup t).getD []).map (Block.at 8)

/-- Whether the paths of changed code do exactly what a sample's do. -/
def same (sample changed : Option (List End)) : Bool := sample.any fun ends => changed.any (found (ends.map (·.effects)))

namespace Rind.Drop.AArch64

def wiper (name : String) (n : Nat) : Fun := { name, words := [0x52800001 + 0x20 * n, 0x14000000], relocs := [tail 4 zeroName] }
/-- The `free` of an HPKE key's half, which jumps to the one in its table. -/
def half (name : String) : Fun := { name, words := [0xf8408408, 0xf9400101, 0xd61f0020] }

def samples : List Fun :=
  [{ name := "kem_message",
     words := [0x14000000],
     relocs := [tail 0 "message"] },
   { name := "two_wipes",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x91010000, 0x52800401, 0x94000000, 0xaa1303e0, 0x52800801,
       0xf9400bf3, 0xa8c27bfd, 0x14000000],
     relocs := [call 24 zeroName, tail 44 zeroName] },
   { name := "ed25519",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0xaa1303e0, 0xf9400bf3, 0xa8c27bfd, 0x14000000],
     relocs := [call 16 "ed25519_outer", tail 32 "ed25519_inner"] },
   { name := "ed25519_outer",
     words := [0x91032000, 0x52800d01, 0x14000000],
     relocs := [tail 8 zeroName] },
   { name := "aes",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0x39400268, 0x340000a8, 0x91004260, 0xf9400bf3,
       0xa8c27bfd, 0x14000000, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 16 "aes_key", tail 40 "vpaes_key"] },
   { name := "pbkdf2_secret",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0x39400268, 0x36000088, 0xf9400bf3, 0xa8c27bfd,
       0xd65f03c0, 0x91002260, 0xf9400bf3, 0xa8c27bfd, 0x14000000],
     relocs := [call 16 "pbkdf2_outer", tail 52 "hmac_keyed"] },
   { name := "quic_header_protection_key",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0x39400268, 0x360000a8, 0x91002260, 0xf9400bf3,
       0xa8c27bfd, 0x14000000, 0x91004260, 0x94000000, 0x39404268, 0x340000a8, 0x91008260, 0xf9400bf3, 0xa8c27bfd,
       0x14000000, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 16 "quic_outer", tail 40 "chacha20", call 48 "aes_key", tail 72 "vpaes_key"] },
   { name := "rsa_key_pair",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0xaa1303e0, 0x94000000, 0x91206260, 0x52804101,
       0x94000000, 0x91288260, 0x52804101, 0x94000000, 0x9130a260, 0x52808101, 0x94000000, 0x52820608, 0x52804101,
       0x8b080260, 0x94000000, 0x52824708, 0x52804101, 0x8b080260, 0x94000000, 0x52828808, 0x52804101, 0x8b080260,
       0x94000000, 0x5282c908, 0x52804101, 0x8b080260, 0x94000000, 0x52830a08, 0x52804101, 0x8b080260, 0x94000000,
       0x52834b08, 0x8b080260, 0x52804101, 0xf9400bf3, 0xa8c27bfd, 0x14000000],
     relocs := [call 16 "rsa_outer", call 24 "rsa_private", call 36 zeroName, call 48 zeroName, call 60 zeroName,
       call 76 zeroName, call 92 zeroName, call 108 zeroName, call 124 zeroName, call 140 zeroName, tail 164 zeroName] },
   { name := "rsa_outer",
     words := [0x52839008, 0x52818d01, 0x8b080000, 0x14000000],
     relocs := [tail 12 zeroName] },
   { name := "rsa_private",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0x52838c08, 0xaa0003f3, 0x52800101, 0x8b080000, 0x94000000, 0x52838d08,
       0x52800101, 0x8b080260, 0x94000000, 0x52838e08, 0x52800101, 0x8b080260, 0x94000000, 0x52838f08, 0x52800101,
       0x8b080260, 0x94000000, 0xaa1303e0, 0x52810301, 0xf9400bf3, 0xa8c27bfd, 0x14000000],
     relocs := [call 28 zeroName, call 44 zeroName, call 60 zeroName, call 76 zeroName, tail 96 zeroName] },
   { name := "aead_key",
     words := [0x14000000],
     relocs := [tail 0 "aead_inner"] },
   { name := "aead_inner",
     words := [0x39400008, 0x370002a8, 0x39478008, 0x7100091f, 0x54000240, 0xa9be7bfd, 0xa9014ff4, 0x910003fd, 0xf940f413,
       0xf900f41f, 0xb4000153, 0xaa0003f4, 0xaa1303e0, 0x52803801, 0x94000000, 0xaa1303e0, 0x52803801, 0x52800802,
       0x94000000, 0xaa1403e0, 0xa9414ff4, 0xa8c27bfd, 0x52804001, 0x14000000],
     relocs := [call 56 zeroName, call 72 deallocName, tail 92 zeroName] },
   { name := "ml_dsa_key_pair_44",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0xaa1303e0, 0x5280af01, 0x94000000, 0x913de260,
       0x94000000, 0x9115e260, 0x52814701, 0x94000000, 0xf942b260, 0xb4000100, 0xf942b668, 0xb40000c8, 0xd376d501,
       0x52800402, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 16 "expansion_44", call 28 zeroName, call 36 "polys_free", call 48 zeroName, tail 84 deallocName] },
   { name := "expansion_44",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0xf942b000, 0xb40000c0, 0xf942b668, 0xb4000088, 0xd376d501,
       0x52800402, 0x94000000, 0xf902b27f, 0xb905727f, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 40 deallocName] },
   { name := "polys_free",
     words := [0xa9bd7bfd, 0xf9000bf5, 0xa9024ff4, 0x910003fd, 0xa9405413, 0xf900001f, 0xb40001b3, 0xd376d6b4, 0xaa1303e0,
       0xaa1403e1, 0x94000000, 0xb4000115, 0xaa1303e0, 0xaa1403e1, 0x52800402, 0xa9424ff4, 0xf9400bf5, 0xa8c37bfd,
       0x14000000, 0xa9424ff4, 0xf9400bf5, 0xa8c37bfd, 0xd65f03c0],
     relocs := [call 40 zeroName, tail 72 deallocName] },
   { name := "box_decapsulation_key_xwing",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xf9400013, 0xf900001f, 0xb4000133, 0xaa1303e0, 0x94000000, 0xaa1303e0,
       0x52827101, 0x52800102, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 28 "xwing_glue", tail 52 deallocName] },
   { name := "xwing_glue",
     words := [0xa9be7bfd, 0xa9014ff4, 0x910003fd, 0x52800501, 0xaa0003f3, 0x94000000, 0xf944e674, 0xf904e67f, 0xb4000174,
       0xaa1403e0, 0x5280c001, 0x94000000, 0x91180280, 0x52824001, 0x94000000, 0xaa1403e0, 0x52830001, 0x52800402,
       0x94000000, 0x9100a260, 0x52813601, 0x94000000, 0xf944e674, 0xf904e67f, 0xb4000174, 0xaa1403e0, 0x5280c001,
       0x94000000, 0x91180280, 0x52824001, 0x94000000, 0xaa1403e0, 0x52830001, 0x52800402, 0x94000000, 0x9101a260,
       0x52812e01, 0x94000000, 0xf944e660, 0xb4000080, 0x52830001, 0x52800402, 0x94000000, 0xf949be74, 0xf909be7f,
       0xb4000174, 0xaa1403e0, 0x5280c001, 0x94000000, 0x91180280, 0x52824001, 0x94000000, 0xaa1403e0, 0x52830001,
       0x52800402, 0x94000000, 0x91276260, 0x52813601, 0x94000000, 0xf949be60, 0xb40000c0, 0x52830001, 0x52800402,
       0xa9414ff4, 0xa8c27bfd, 0x14000000, 0xa9414ff4, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 20 zeroName, call 44 zeroName, call 56 zeroName, call 72 deallocName, call 84 zeroName, call 108 zeroName,
       call 120 zeroName, call 136 deallocName, call 148 zeroName, call 168 deallocName, call 192 zeroName,
       call 204 zeroName, call 220 deallocName, call 232 zeroName, tail 260 deallocName] },
   { name := "hpke_private_key",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0xaa1303e0, 0x38408408, 0x7100051f, 0x5400012c,
       0x340002c8, 0x7100051f, 0x540001e1, 0x94000000, 0x39440268, 0x7100051f, 0x5400028c, 0x1400001f, 0x7100091f,
       0x54000320, 0x71000d1f, 0x540000c1, 0x94000000, 0x39440268, 0x7100051f, 0x5400016c, 0x14000016, 0x94000000,
       0x39440268, 0x7100051f, 0x540000cc, 0x14000011, 0x94000000, 0x39440268, 0x7100051f, 0x540001ad, 0x7100091f,
       0x540002c0, 0x71000d1f, 0x54000201, 0x91042260, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0x94000000, 0x39440268,
       0x7100051f, 0x54fffeac, 0x340001e8, 0x7100051f, 0x540000a1, 0x91042260, 0xf9400bf3, 0xa8c27bfd, 0x14000000,
       0x91042260, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0x91042260, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400bf3,
       0xa8c27bfd, 0xd65f03c0],
     relocs := [call 16 "hpke_outer", call 48 "decap_512", call 84 "decap_1024", call 104 "decap_xwing", call 124 "agreement",
       tail 168 "encap_1024", call 172 "decap_768", tail 212 "encap_512", tail 228 "encap_xwing", tail 244 "encap_768"] },
   { name := "hpke_outer",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0x39400008, 0xaa0003f3, 0x34000068, 0x91002260, 0x94000000, 0x39440268,
       0x34000068, 0x91042260, 0x94000000, 0xaa1303e0, 0x52803601, 0xf9400bf3, 0xa8c27bfd, 0x14000000],
     relocs := [call 28 "decap_xwing", call 44 "decap_xwing", tail 64 zeroName] },
   { name := "key_pair",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0x39400008, 0x7100491f, 0x54000328, 0x90000009, 0x91000129, 0x1000008a,
       0x3868692b, 0x8b0b094a, 0xd61f0140, 0xaa0003f3, 0x91010400, 0x52800401, 0x94000000, 0x91000660, 0x52800801,
       0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xaa0003f3, 0x91018400, 0x52800601, 0x94000000, 0x91000660, 0x52800c01,
       0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xaa0003f3, 0x91020400, 0x52800801, 0x94000000, 0x91000660, 0x52801001,
       0xf9400bf3, 0xa8c27bfd, 0x14000000, 0x91002000, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400413, 0xaa1303e0,
       0x94000000, 0xaa1303e0, 0x5280ff01, 0x94000000, 0x5282f708, 0x8b080260, 0x94000000, 0x911fe260, 0x5281ff01,
       0x94000000, 0xf943f260, 0xb40000c0, 0xf943f668, 0xb4000088, 0xd376d501, 0x52800402, 0x94000000, 0xaa1303e0,
       0x5282fe01, 0x52800102, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400400, 0xf9400bf3, 0xa8c27bfd, 0x14000000,
       0xaa0003f3, 0x91002000, 0x94000000, 0x91002260, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400413, 0xaa1303e0,
       0x94000000, 0xaa1303e0, 0x52814f01, 0x94000000, 0x5283b308, 0x8b080260, 0x94000000, 0x9129e260, 0x52826b01,
       0x94000000, 0xf9453260, 0xb40000c0, 0xf9453668, 0xb4000088, 0xd376d501, 0x52800402, 0x94000000, 0xaa1303e0,
       0x5283ba01, 0x52800102, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400413, 0xaa1303e0, 0x94000000, 0xaa1303e0,
       0x5280af01, 0x94000000, 0x913de260, 0x94000000, 0x9115e260, 0x52814701, 0x94000000, 0xf942b260, 0xb40000c0,
       0xf942b668, 0xb4000088, 0xd376d501, 0x52800402, 0x94000000, 0xaa1303e0, 0x5281f601, 0x52800102, 0xf9400bf3,
       0xa8c27bfd, 0x14000000],
     relocs := [⟨24, "R_AARCH64_ADR_PREL_PG_HI21", ".rodata.key_pair", 0⟩,
       ⟨28, "R_AARCH64_ADD_ABS_LO12_NC", ".rodata.key_pair", 0⟩, call 60 zeroName, tail 80 zeroName, call 96 zeroName,
       tail 116 zeroName, call 132 zeroName, tail 152 zeroName, tail 168 "ecdsa", call 180 "expansion_65",
       call 192 zeroName, call 204 "polys_free", call 216 zeroName, call 244 deallocName, tail 268 deallocName,
       tail 284 "rsa_box", call 296 "ed25519_outer", tail 312 "ed25519_inner", call 324 "expansion_87",
       call 336 zeroName, call 348 "polys_free", call 360 zeroName, call 388 deallocName, tail 412 deallocName,
       call 424 "expansion_44", call 436 zeroName, call 444 "polys_free", call 456 zeroName, call 484 deallocName,
       tail 508 deallocName],
     table := [27, 27, 27, 60, 56, 92, 31, 67, 0, 0, 9, 9, 18, 18, 0, 0, 9, 9, 18] },
   { name := "wide_pair",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xf8408408, 0xf1000d1f, 0x540000ec, 0xf100051f, 0x540001ac, 0xb5000588,
       0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf100151f, 0x5400018c, 0xf100111f, 0x54000501, 0xf9400000, 0xf9400bf3,
       0xa8c27bfd, 0x14000000, 0xf100091f, 0x54000741, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf100191f, 0x54000761,
       0xf9400013, 0xaa1303e0, 0x94000000, 0xaa1303e0, 0x5280ff01, 0x94000000, 0x5282f708, 0x8b080260, 0x94000000,
       0x911fe260, 0x5281ff01, 0x94000000, 0xf943f260, 0xb40000c0, 0xf943f668, 0xb4000088, 0xd376d501, 0x52800402,
       0x94000000, 0xaa1303e0, 0x5282fe01, 0x52800102, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400bf3, 0xa8c27bfd,
       0x14000000, 0xf9400013, 0xaa1303e0, 0x94000000, 0xaa1303e0, 0x5280af01, 0x94000000, 0x913de260, 0x94000000,
       0x9115e260, 0x52814701, 0x94000000, 0xf942b260, 0xb40000c0, 0xf942b668, 0xb4000088, 0xd376d501, 0x52800402,
       0x94000000, 0xaa1303e0, 0x5281f601, 0x52800102, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xaa0003f3, 0x94000000,
       0xaa1303e0, 0xf9400bf3, 0xa8c27bfd, 0x14000000, 0xf9400013, 0xaa1303e0, 0x94000000, 0xaa1303e0, 0x52814f01,
       0x94000000, 0x5283b308, 0x8b080260, 0x94000000, 0x9129e260, 0x52826b01, 0x94000000, 0xf9453260, 0xb40000c0,
       0xf9453668, 0xb4000088, 0xd376d501, 0x52800402, 0x94000000, 0xaa1303e0, 0x5283ba01, 0x52800102, 0xf9400bf3,
       0xa8c27bfd, 0x14000000],
     relocs := [tail 44 "ecdsa", tail 76 "rsa_box", tail 96 "ecdsa", call 116 "expansion_65", call 128 zeroName,
       call 140 "polys_free", call 152 zeroName, call 180 deallocName, tail 204 deallocName, tail 216 "ecdsa",
       call 228 "expansion_44", call 240 zeroName, call 248 "polys_free", call 260 zeroName, call 288 deallocName,
       tail 312 deallocName, call 320 "ed25519_outer", tail 336 "ed25519_inner", call 348 "expansion_87",
       call 360 zeroName, call 372 "polys_free", call 384 zeroName, call 412 deallocName, tail 436 deallocName] },
   { name := "expansion_65",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0xf943f000, 0xb40000c0, 0xf943f668, 0xb4000088, 0xd376d501,
       0x52800402, 0x94000000, 0xf903f27f, 0xb907f27f, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 40 deallocName] },
   { name := "rsa_box",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0x94000000, 0xaa1303e0, 0x94000000, 0x91206260, 0x52804101,
       0x94000000, 0x91288260, 0x52804101, 0x94000000, 0x9130a260, 0x52808101, 0x94000000, 0x52820608, 0x52804101,
       0x8b080260, 0x94000000, 0x52824708, 0x52804101, 0x8b080260, 0x94000000, 0x52828808, 0x52804101, 0x8b080260,
       0x94000000, 0x5282c908, 0x52804101, 0x8b080260, 0x94000000, 0x52830a08, 0x52804101, 0x8b080260, 0x94000000,
       0x52834b08, 0x52804101, 0x8b080260, 0x94000000, 0xaa1303e0, 0x52851d01, 0x52800102, 0xf9400bf3, 0xa8c27bfd,
       0x14000000],
     relocs := [call 16 "rsa_outer", call 24 "rsa_private", call 36 zeroName, call 48 zeroName, call 60 zeroName,
       call 76 zeroName, call 92 zeroName, call 108 zeroName, call 124 zeroName, call 140 zeroName, call 156 zeroName,
       tail 180 deallocName] },
   { name := "expansion_87",
     words := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3, 0xf9453000, 0xb40000c0, 0xf9453668, 0xb4000088, 0xd376d501,
       0x52800402, 0x94000000, 0xf905327f, 0xb90a727f, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0],
     relocs := [call 40 deallocName] }] ++
  [("message", 32), ("ed25519_inner", 200), ("aes_key", 272), ("vpaes_key", 256), ("pbkdf2_outer", 168),
   ("hmac_keyed", 160), ("quic_outer", 304), ("chacha20", 32), ("agreement", 240), ("ecdsa", 2864)].map (fun (name, n) => wiper name n) ++
  ["decap_512", "decap_1024", "decap_xwing", "encap_1024", "decap_768", "encap_512", "encap_xwing", "encap_768"].map half ++
  (List.range 8).map fun k => wiper s!"box_{k + 1}" (k + 1)

end Rind.Drop.AArch64

namespace Rind.Drop.X86_64

def wiper (name : String) (n : Nat) : Fun where
  name := name
  body := [.load features, .test, .je (.here 1), .label 0, .not, .imm .rsi (.ofNat 32 n), .mask 0x1003d0, .jne (.sym sse2),
    .jmp (.sym avx2), .label 1, .push .rbx, .mov .rbx .rdi, .call detect, .mov .rdi .rbx, .pop .rbx, .jmp (.here 0)]
/-- The `free` of an HPKE key's half, which jumps to the one in its table. -/
def half (name : String) : Fun := { name, body := [.get .rax .rdi 0, .add .rdi 8, .jmpMem .rax] }

def samples : List Fun :=
  [{ name := "kem_message",
     body := [.jmpGot "message"] },
   { name := "two_wipes",
     body := [.push .r14, .push .rbx, .push .rax, .mov .rbx .rdi, .add .rdi 64, .loadGot .r14 "zero_bytes", .imm .rsi 32,
       .callReg .r14, .imm .rsi 64, .mov .rdi .rbx, .mov .rax .r14, .free, .pop .rbx, .pop .r14, .jmpReg .rax] },
   { name := "ed25519",
     body := [.push .rbx, .mov .rbx .rdi, .callGot "ed25519_outer", .mov .rdi .rbx, .pop .rbx, .jmpGot "ed25519_inner"] },
   { name := "ed25519_outer",
     body := [.load features, .test, .je (.here 1), .label 0, .add .rdi 200, .not, .imm .rsi 104, .mask 0x1003d0,
       .jne (.sym sse2), .jmp (.sym avx2), .label 1, .push .rbx, .mov .rbx .rdi, .call detect, .mov .rdi .rbx,
       .pop .rbx, .jmp (.here 0)] },
   { name := "aes",
     body := [.push .rbx, .mov .rbx .rdi, .callGot "aes_key", .tag 0, .test, .je (.here 0), .cmpTag 1, .jne (.here 1),
       .add .rbx 16, .mov .rdi .rbx, .pop .rbx, .jmpGot "vpaes_key", .label 0, .pop .rbx, .ret, .label 1, .add .rbx 8,
       .mov .rdi .rbx, .pop .rbx, .jmpGot "nohw_key"] },
   { name := "pbkdf2_secret",
     body := [.push .rbx, .mov .rbx .rdi, .callGot "pbkdf2_outer", .cmp .rbx 0 0, .je (.here 0), .pop .rbx, .ret, .label 0,
       .add .rbx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot "hmac_keyed"] },
   { name := "quic_header_protection_key",
     body := [.push .rbx, .mov .rbx .rdi, .callGot "quic_outer", .cmp .rbx 0 0, .je (.here 0), .add .rbx 8, .mov .rdi .rbx,
       .pop .rbx, .jmpGot "chacha20", .label 0, .lea .rdi .rbx 16, .callGot "aes_key", .tag 16, .test, .je (.here 1),
       .cmpTag 1, .jne (.here 2), .add .rbx 32, .mov .rdi .rbx, .pop .rbx, .jmpGot "vpaes_key", .label 1, .pop .rbx,
       .ret, .label 2, .add .rbx 24, .mov .rdi .rbx, .pop .rbx, .jmpGot "nohw_key"] },
   { name := "rsa_key_pair",
     body := [.push .rbx, .mov .rbx .rdi, .callGot "rsa_outer", .mov .rdi .rbx, .pop .rbx, .jmp (.sym "rsa_glue")] },
   { name := "rsa_outer",
     body := [.load features, .test, .je (.here 1), .label 0, .add .rdi 9352, .not, .imm .rsi 3176, .mask 0x1003d0,
       .jne (.sym sse2), .jmp (.sym avx2), .label 1, .push .rbx, .mov .rbx .rdi, .call detect, .mov .rdi .rbx,
       .pop .rbx, .jmp (.here 0)] },
   { name := "rsa_glue",
     body := [.push .r14, .push .rbx, .push .rax, .mov .rbx .rdi, .callGot "rsa_private", .lea .rdi .rbx 2072,
       .loadGot .r14 "zero_bytes", .imm .rsi 520, .callReg .r14, .lea .rdi .rbx 2592, .imm .rsi 520, .callReg .r14,
       .lea .rdi .rbx 3112, .imm .rsi 1032, .callReg .r14, .lea .rdi .rbx 4144, .imm .rsi 520, .callReg .r14,
       .lea .rdi .rbx 4664, .imm .rsi 520, .callReg .r14, .lea .rdi .rbx 5184, .imm .rsi 520, .callReg .r14,
       .lea .rdi .rbx 5704, .imm .rsi 520, .callReg .r14, .lea .rdi .rbx 6224, .imm .rsi 520, .callReg .r14,
       .lea .rdi .rbx 6744, .imm .rsi 520, .callReg .r14, .add .rbx 7296, .mov .rdi .rbx, .free, .pop .rbx, .pop .r14,
       .jmpGot "rsa_ifma"] },
   { name := "rsa_private",
     body := [.push .rbx, .mov .rbx .rdi, .load features, .test, .je (.far 14), .label 0, .lea .rdi .rbx 7264, .not,
       .imm .rsi 8, .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2,
       .load features, .test, .je (.far 15), .label 3, .lea .rdi .rbx 7272, .not, .imm .rsi 8, .mask 0x1003d0,
       .jne (.here 4), .call avx2, .jmp (.here 5), .label 4, .call sse2, .label 5, .load features, .test,
       .je (.far 16), .label 6, .lea .rdi .rbx 7280, .not, .imm .rsi 8, .mask 0x1003d0, .jne (.here 7), .call avx2,
       .jmp (.here 8), .label 7, .call sse2, .label 8, .load features, .test, .je (.here 17), .label 9,
       .lea .rdi .rbx 7288, .not, .imm .rsi 8, .mask 0x1003d0, .jne (.here 10), .call avx2, .jmp (.here 11),
       .label 10, .call sse2, .label 11, .load features, .test, .je (.here 18), .label 12, .not, .imm .rsi 2072,
       .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 13), .pop .rbx, .jmp (.sym avx2), .label 13, .pop .rbx,
       .jmp (.sym sse2), .label 14, .call detect, .jmp (.far 0), .label 15, .call detect, .jmp (.far 3), .label 16,
       .call detect, .jmp (.far 6), .label 17, .call detect, .jmp (.here 9), .label 18, .call detect, .jmp (.here 12)] },
   { name := "aead_key",
     body := [.jmpGot "aead_inner"] },
   { name := "aead_inner",
     body := [.push .r14, .push .rbx, .push .rax, .cmp .rdi 0 0, .jne (.here 3), .cmp .rdi 448 5, .jne (.here 3),
       .cmp .rdi 384 0, .je (.here 3), .get .rbx .rdi 392, .clear .rdi 392, .testq .rbx, .je (.here 3),
       .load features, .test, .je (.here 7), .label 0, .mov .r14 .rdi, .not, .imm .rsi 1088, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .imm .rsi 1088,
       .imm .rdx 64, .mov .rdi .rbx, .callGot dealloc, .mov .rdi .r14, .label 3, .load features, .test, .je (.here 6),
       .label 4, .not, .imm .rsi 896, .free, .mask 0x1003d0, .jne (.here 5), .pop .rbx, .pop .r14, .jmp (.sym avx2),
       .label 5, .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 6, .mov .rbx .rdi, .call detect, .mov .rdi .rbx,
       .jmp (.here 4), .label 7, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.here 0)] },
   { name := "ml_dsa_key_pair_44",
     body := [.push .r15, .push .r14, .push .rbx, .mov .rbx .rdi, .callGot "expansion_44", .loadGot .r15 "zero_bytes",
       .imm .rsi 1400, .mov .rdi .rbx, .callReg .r15, .lea .r14 .rbx 1400, .lea .rdi .rbx 3960, .callGot "polys_free",
       .imm .rsi 2616, .mov .rdi .r14, .callReg .r15, .get .rdi .rbx 1376, .testq .rdi, .je (.here 0),
       .get .rsi .rbx 1384, .testq .rsi, .je (.here 0), .shl .rsi, .imm .rdx 32, .pop .rbx, .pop .r14, .pop .r15,
       .jmpGot dealloc, .label 0, .pop .rbx, .pop .r14, .pop .r15, .ret] },
   { name := "expansion_44",
     body := [.push .rbx, .mov .rbx .rdi, .get .rdi .rdi 1376, .testq .rdi, .je (.here 0), .get .rsi .rbx 1384, .testq .rsi,
       .je (.here 0), .shl .rsi, .imm .rdx 32, .callGot dealloc, .label 0, .clear .rbx 1376, .clear32 .rbx 1392,
       .pop .rbx, .ret] },
   { name := "polys_free",
     body := [.push .r15, .push .r14, .push .rbx, .get .rbx .rdi 0, .get .r15 .rdi 8, .clear .rdi 0, .testq .rbx,
       .je (.here 3), .load features, .test, .je (.here 4), .label 0, .mov .r14 .r15, .shl .r14, .not, .mov .rdi .rbx,
       .mov .rsi .r14, .mask 0x1003d0, .jne (.here 2), .call avx2, .testq .r15, .je (.here 3), .label 1, .imm .rdx 32,
       .mov .rdi .rbx, .mov .rsi .r14, .pop .rbx, .pop .r14, .pop .r15, .jmpGot dealloc, .label 2, .call sse2,
       .testq .r15, .jne (.here 1), .label 3, .pop .rbx, .pop .r14, .pop .r15, .ret, .label 4, .call detect,
       .jmp (.here 0)] },
   { name := "box_decapsulation_key_xwing",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 0), .mov .rdi .rbx, .call "xwing_glue",
       .imm .rsi 5000, .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 0, .pop .rbx, .ret] },
   { name := "xwing_glue",
     body := [.push .rbx, .mov .rbx .rdi, .load features, .test, .je (.far 11), .label 0, .not, .imm .rsi 40, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2,
       .lea .rdi .rbx 1288, .call "encap_decoded", .load features, .test, .je (.far 12), .label 3, .lea .rdi .rbx 40,
       .not, .imm .rsi 2480, .mask 0x1003d0, .jne (.here 4), .call avx2, .jmp (.here 5), .label 4, .call sse2,
       .label 5, .lea .rdi .rbx 104, .call "decap_768_inner", .get .rdi .rbx 2504, .testq .rdi, .je (.here 6),
       .imm .rsi 6144, .imm .rdx 32, .callGot dealloc, .label 6, .lea .rdi .rbx 3768, .call "encap_decoded",
       .load features, .test, .je (.here 13), .label 7, .lea .rdi .rbx 2520, .not, .imm .rsi 2480, .mask 0x1003d0,
       .jne (.here 9), .call avx2, .get .rdi .rbx 4984, .testq .rdi, .je (.here 10), .label 8, .imm .rsi 6144,
       .imm .rdx 32, .pop .rbx, .jmpGot dealloc, .label 9, .call sse2, .get .rdi .rbx 4984, .testq .rdi,
       .jne (.here 8), .label 10, .pop .rbx, .ret, .label 11, .call detect, .jmp (.far 0), .label 12, .call detect,
       .jmp (.far 3), .label 13, .call detect, .jmp (.here 7)] },
   { name := "encap_decoded",
     body := [.push .rbx, .get .rbx .rdi 1216, .clear .rdi 1216, .testq .rbx, .je (.here 1), .load features, .test,
       .je (.here 7), .label 0, .not, .imm .rsi 1536, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .jmp (.here 3), .label 1, .pop .rbx, .ret, .label 2, .call sse2, .label 3, .load features, .test,
       .je (.here 8), .label 4, .lea .rdi .rbx 1536, .not, .imm .rsi 4608, .mask 0x1003d0, .jne (.here 5), .call avx2,
       .jmp (.here 6), .label 5, .call sse2, .label 6, .imm .rsi 6144, .imm .rdx 32, .mov .rdi .rbx, .pop .rbx,
       .jmpGot dealloc, .label 7, .call detect, .jmp (.here 0), .label 8, .call detect, .jmp (.here 4)] },
   { name := "decap_768_inner",
     body := [.push .r14, .push .rbx, .push .rax, .get .rbx .rdi 2400, .clear .rdi 2400, .testq .rbx, .je (.here 6),
       .load features, .test, .je (.far 10), .label 0, .mov .r14 .rdi, .not, .imm .rsi 1536, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .load features,
       .test, .je (.far 11), .label 3, .lea .rdi .rbx 1536, .not, .imm .rsi 4608, .mask 0x1003d0, .jne (.here 4),
       .call avx2, .jmp (.here 5), .label 4, .call sse2, .label 5, .imm .rsi 6144, .imm .rdx 32, .mov .rdi .rbx,
       .callGot dealloc, .mov .rdi .r14, .label 6, .load features, .test, .je (.here 9), .label 7, .not,
       .imm .rsi 2416, .free, .mask 0x1003d0, .jne (.here 8), .pop .rbx, .pop .r14, .jmp (.sym avx2), .label 8,
       .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 9, .mov .rbx .rdi, .call detect, .mov .rdi .rbx, .jmp (.here 7),
       .label 10, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.far 0), .label 11, .call detect, .jmp (.far 3)] },
   { name := "hpke_private_key",
     body := [.push .rbx, .mov .rbx .rdi, .callGot "hpke_outer", .tag 0, .lea .rdi .rbx 8, .cmpq 3, .ja (.far 9), .table 0,
       .entry, .based, .jmpReg .rax, .label 0, .callGot "agreement", .tag 256, .cmpq 3, .jbe (.here 4),
       .jmp (.far 10), .label 1, .callGot "decap_768", .tag 256, .cmpq 3, .jbe (.here 4), .jmp (.far 10), .label 2,
       .callGot "decap_1024", .tag 256, .cmpq 3, .jbe (.here 4), .jmp (.here 10), .label 3, .callGot "decap_512",
       .tag 256, .cmpq 3, .ja (.here 10), .label 4, .table 16, .entry, .based, .jmpReg .rax, .label 5, .pop .rbx,
       .ret, .label 6, .add .rbx 264, .mov .rdi .rbx, .pop .rbx, .jmpGot "encap_768", .label 7, .add .rbx 264,
       .mov .rdi .rbx, .pop .rbx, .jmpGot "encap_1024", .label 8, .add .rbx 264, .mov .rdi .rbx, .pop .rbx,
       .jmpGot "encap_512", .label 9, .callGot "decap_xwing", .tag 256, .cmpq 3, .jbe (.here 4), .label 10,
       .add .rbx 264, .mov .rdi .rbx, .pop .rbx, .jmpGot "encap_xwing"],
     tables := [(0, [0, 3, 1, 2]), (16, [5, 8, 6, 7])] },
   { name := "hpke_outer",
     body := [.push .rbx, .mov .rbx .rdi, .tag 0 .rdi, .table 0, .entry, .based, .jmpReg .rax, .label 0, .lea .rdi .rbx 8,
       .callGot "decap_xwing", .tag 256, .table 20, .entry, .based, .jmpReg .rax, .label 1, .lea .rdi .rbx 8,
       .callGot "decap_xwing", .label 2, .tag 256, .table 20, .entry, .based, .jmpReg .rax, .label 3,
       .lea .rdi .rbx 264, .callGot "decap_xwing", .label 4, .load features, .test, .je (.here 9), .label 5, .not,
       .imm .rsi 432, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 6), .pop .rbx, .jmp (.sym avx2), .label 6,
       .pop .rbx, .jmp (.sym sse2), .label 7, .lea .rdi .rbx 8, .callGot "decap_xwing", .tag 256, .table 20, .entry,
       .based, .jmpReg .rax, .label 8, .lea .rdi .rbx 8, .callGot "decap_xwing", .tag 256, .table 20, .entry, .based,
       .jmpReg .rax, .label 9, .call detect, .jmp (.here 5)],
     tables := [(0, [2, 0, 7, 8, 1]), (20, [4, 3, 3, 3, 3])] },
   { name := "key_pair",
     body := [.push .r15, .push .r14, .push .rbx, .tag 0 .rdi, .cmpq 18, .ja (.here 2), .table 0, .entry, .based,
       .jmpReg .rax, .label 0, .lea .rbx .rdi 1, .add .rdi 65, .loadGot .r14 "zero_bytes", .imm .rsi 32, .callReg .r14,
       .imm .rsi 64, .jmp (.here 3), .label 1, .lea .rbx .rdi 1, .add .rdi 97, .loadGot .r14 "zero_bytes", .imm .rsi 48,
       .callReg .r14, .imm .rsi 96, .jmp (.here 3), .label 2, .lea .rbx .rdi 1, .add .rdi 129, .loadGot .r14 "zero_bytes",
       .imm .rsi 64, .callReg .r14, .imm .rsi 128, .label 3, .mov .rdi .rbx, .mov .rax .r14, .pop .rbx, .pop .r14,
       .pop .r15, .jmpReg .rax, .label 4, .add .rdi 8, .pop .rbx, .pop .r14, .pop .r15, .jmpGot "ecdsa", .label 5,
       .get .rbx .rdi 8, .mov .rdi .rbx, .callGot "expansion_65", .loadGot .r15 "zero_bytes", .imm .rsi 2040,
       .mov .rdi .rbx, .callReg .r15, .lea .r14 .rbx 2040, .lea .rdi .rbx 6072, .callGot "polys_free", .imm .rsi 4088,
       .mov .rdi .r14, .callReg .r15, .get .rdi .rbx 2016, .testq .rdi, .je (.here 6), .get .rsi .rbx 2024,
       .testq .rsi, .je (.here 6), .shl .rsi, .imm .rdx 32, .callGot dealloc, .label 6, .imm .rsi 6128,
       .jmp (.far 13), .label 7, .get .rbx .rdi 8, .mov .rdi .rbx, .callGot "rsa_outer", .mov .rdi .rbx,
       .call "rsa_glue", .imm .rsi 12528, .jmp (.far 13), .label 8, .add .rdi 8, .mov .rbx .rdi,
       .callGot "ed25519_outer", .mov .rdi .rbx, .pop .rbx, .pop .r14, .pop .r15, .jmpGot "ed25519_inner", .label 9,
       .get .rbx .rdi 8, .mov .rdi .rbx, .callGot "expansion_87", .loadGot .r15 "zero_bytes", .imm .rsi 2680,
       .mov .rdi .rbx, .callReg .r15, .lea .r14 .rbx 2680, .lea .rdi .rbx 7576, .callGot "polys_free", .imm .rsi 4952,
       .mov .rdi .r14, .callReg .r15, .get .rdi .rbx 2656, .testq .rdi, .je (.here 10), .get .rsi .rbx 2664,
       .testq .rsi, .je (.here 10), .shl .rsi, .imm .rdx 32, .callGot dealloc, .label 10, .imm .rsi 7632,
       .jmp (.here 13), .label 11, .get .rbx .rdi 8, .mov .rdi .rbx, .callGot "expansion_44", .loadGot .r15 "zero_bytes",
       .imm .rsi 1400, .mov .rdi .rbx, .callReg .r15, .lea .r14 .rbx 1400, .lea .rdi .rbx 3960, .callGot "polys_free",
       .imm .rsi 2616, .mov .rdi .r14, .callReg .r15, .get .rdi .rbx 1376, .testq .rdi, .je (.here 12),
       .get .rsi .rbx 1384, .testq .rsi, .je (.here 12), .shl .rsi, .imm .rdx 32, .callGot dealloc, .label 12,
       .imm .rsi 4016, .label 13, .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .pop .r14, .pop .r15, .jmpGot dealloc],
     tables := [(0, [4, 4, 4, 8, 7, 11, 5, 9, 0, 0, 1, 1, 2, 2, 0, 0, 1, 1, 2])] },
   { name := "expansion_65",
     body := [.push .rbx, .mov .rbx .rdi, .get .rdi .rdi 2016, .testq .rdi, .je (.here 0), .get .rsi .rbx 2024, .testq .rsi,
       .je (.here 0), .shl .rsi, .imm .rdx 32, .callGot dealloc, .label 0, .clear .rbx 2016, .clear32 .rbx 2032,
       .pop .rbx, .ret] },
   { name := "expansion_87",
     body := [.push .rbx, .mov .rbx .rdi, .get .rdi .rdi 2656, .testq .rdi, .je (.here 0), .get .rsi .rbx 2664, .testq .rsi,
       .je (.here 0), .shl .rsi, .imm .rdx 32, .callGot dealloc, .label 0, .clear .rbx 2656, .clear32 .rbx 2672,
       .pop .rbx, .ret] },
   { name := "zero_bytes",
     body := [.load features, .test, .je (.here 1), .label 0, .not, .mask 0x1003d0, .jne (.sym sse2), .jmp (.sym avx2),
       .label 1, .push .r14, .push .rbx, .push .rax, .mov .rbx .rsi, .mov .r14 .rdi, .call detect, .mov .rdi .r14,
       .mov .rsi .rbx, .free, .pop .rbx, .pop .r14, .jmp (.here 0)] }] ++
  [("message", 32), ("ed25519_inner", 200), ("aes_key", 288), ("vpaes_key", 256), ("nohw_key", 248),
   ("pbkdf2_outer", 168), ("hmac_keyed", 160), ("quic_outer", 320), ("chacha20", 32), ("rsa_ifma", 2056),
   ("agreement", 240), ("ecdsa", 2864)].map (fun (name, n) => wiper name n) ++
  ["decap_768", "decap_1024", "decap_512", "encap_768", "encap_1024", "encap_512", "decap_xwing", "encap_xwing"].map half ++
  (List.range 8).map fun k => { name := s!"box_{k + 1}", body := [.imm .rsi (.ofNat 32 (k + 1)), .jmpGot "zero_bytes"] }

end Rind.Drop.X86_64

/-! ## Broken variants it refuses -/

def altered (n : Nat) (f : String → String) : List (String × List String) → List (String × List String) :=
  List.map fun (name, body) => (name, body.modify n f)

/-- What the samples would be proven to be. -/
def armSample : List (String × List String) :=
  armListed [⟨"aead_key", 512, .whole, []⟩] [⟨"key_pair", 16, 0, 1, [⟨"rsa", 4, 4, 8, 8, .block⟩], []⟩] AArch64.samples
def x86Sample : List (String × List String) := x86Listed [] [] X86_64.samples

#guard mismatches armSample armSample = [] ∧ mismatches x86Sample x86Sample = []
#guard functions (["drop b", "avx 768", "function a", "text 00", "function b"]) = [("header", ["avx 768", "drop b"]), ("a", ["text 00"]), ("b", [])]
-- A drop of another size, one with no certificate, and one that is not whole.
#guard mismatches armSample (altered 0 (·.replace "drop aead_key 512" "drop aead_key 520") armSample) ≠ [] ∧
  mismatches armSample (armSample.map fun (name, body) => (name, if name = "header" then body ++ ["drop other 8 whole"] else body)) ≠ [] ∧
  mismatches armSample (altered 0 (·.replace "whole" "block") armSample) ≠ []
-- A jump table's entry.
#guard (armSample.find? (·.1 = ".rodata.key_pair")).map (·.2) = some ["text 1b1b1b3c385c1f430000090912120000", "text 090912"]
#guard mismatches armSample (altered 0 (·.replace "1b1b1b3c" "1b1b1b3d") armSample) ≠ []
#guard mismatches x86Sample (altered 11 (·.replace "PC32 303 key_pair" "PC32 304 key_pair") x86Sample) = [] ∧
  mismatches x86Sample (altered 8 (·.replace "PC32 303 key_pair" "PC32 304 key_pair") x86Sample) ≠ []
-- Another byte, another relocation, a missing function, a second one of its name, and an empty file.
#guard mismatches armSample (altered 0 (·.replace "14" "17") armSample) ≠ []
#guard mismatches armSample (altered 1 (·.replace "JUMP26 0" "JUMP26 4") armSample) ≠ []
#guard mismatches x86Sample (altered 0 (·.replace "avx 768" "avx 256") x86Sample) ≠ []
#guard mismatches x86Sample x86Sample.tail ≠ []
#guard mismatches x86Sample (x86Sample ++ x86Sample.drop 1) ≠ []
#guard mismatches armSample [] ≠ []

def armShapes : List (String × Shape) :=
  sampleShapes { base := [488], size := .const 448, align := 64,
                 tags := [{ off := 0, k := 0, is := true, mask := 1 }, { off := 480, k := 2, is := false }] } 272 512 304 10472

/-- The end of every path of a sample's function, in other code or with other room for its stack. -/
def armEnds (code : List AArch64.Fun) (e : String) (room : Nat) : Option (List End) := do
  explore (AArch64.step code (← armShapes.lookup e) room) 1000 { fn := ← code.find? (·.name == e) }

/-- Whether a sample's paths are still its own there. -/
def armAgrees (code : List AArch64.Fun) (e : String := "kem_message") (room : Nat := 80) : Bool :=
  same (armEnds AArch64.samples e 80) (armEnds code e room)

/-- Every function that sets the length, rewritten. -/
def armWith (f : AArch64.Fun → AArch64.Fun) : List AArch64.Fun := AArch64.samples.map fun g => if g.words.length = 2 then f g else g

#guard (armEnds AArch64.samples "kem_message" 0).any (found [[.wipe [] 0 (.const 32)]])
#guard !(armEnds AArch64.samples "kem_message" 0).any (found [[.wipe [] 0 (.const 33)]])
#guard armAgrees AArch64.samples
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

/-- Whether a sample still agrees with its word at `i`, or that of the function `fn`, replaced by `w`. -/
def armSet (e : String) (words : List (Nat × Nat)) (relocs : List Rind.AArch64.Reloc → List Rind.AArch64.Reloc := id)
    (fn : String := e) : Bool :=
  armAgrees (e := e) <| AArch64.samples.map fun g => if g.name ≠ fn then g else
    { g with words := words.foldl (fun ws (i, w) => ws.set i w) g.words, relocs := relocs g.relocs }

#guard armShapes.all fun (e, _) => armSet e []
-- Less stack than the frame, and none.
#guard armAgrees AArch64.samples (e := "two_wipes") (room := 32)
#guard !armAgrees AArch64.samples (e := "two_wipes") (room := 24)
#guard !armAgrees AArch64.samples (e := "two_wipes") (room := 0)
-- stp x29, x30, [sp, #-16]!; stp without writeback, and of w29 and w30; x30 not saved.
#guard !armSet "two_wipes" [(0, 0xa9bf7bfd)]
#guard !armSet "two_wipes" [(0, 0xa93e7bfd)]
#guard !armSet "two_wipes" [(0, 0x29be7bfd)]
#guard !armSet "two_wipes" [(0, 0xa9be77fd)]
-- str x19 over x30's slot, over the caller's stack, and nowhere.
#guard !armSet "two_wipes" [(1, 0xf90007f3)]
#guard !armSet "two_wipes" [(1, 0xf90013f3)]
#guard !armSet "two_wipes" [(1, 0x910003fd)]
-- The value's address in x8 across the call, and from x20.
#guard !armSet "two_wipes" [(3, 0xaa0003e8), (7, 0xaa0803e0)]
#guard !armSet "two_wipes" [(7, 0xaa1403e0)]
-- add x0, x0, #63; mov w1, #33, which leaves a gap or passes the value; add x0, x0, #64, lsl #12.
#guard !armSet "two_wipes" [(4, 0x9100fc00)]
#guard !armSet "two_wipes" [(5, 0x52800421)]
#guard !armSet "two_wipes" [(4, 0x91410000)]
-- The second wipe short, and gone.
#guard !armSet "two_wipes" [(8, 0x528007e1)]
#guard !armSet "two_wipes" [(11, 0xd65f03c0)] (·.take 1)
-- The first call as a branch, with a branch's relocation, to another symbol, and gone.
#guard !armSet "two_wipes" [(6, 0x14000000)]
#guard !armSet "two_wipes" [] fun rs => AArch64.tail 24 AArch64.zeroName :: rs.drop 1
#guard !armSet "two_wipes" [] fun rs => AArch64.call 24 "rind::low::aarch64::cpu::other" :: rs.drop 1
#guard !armSet "two_wipes" [(6, 0x910003fd)] (·.drop 1)
-- ldr x20, and x19 from a slot never written and from x30's; ldp of 16, and with x29 and x30 swapped.
#guard !armSet "two_wipes" [(9, 0xf9400bf4)]
#guard !armSet "two_wipes" [(9, 0xf9400ff3)]
#guard !armSet "two_wipes" [(9, 0xf94007f3)]
#guard !armSet "two_wipes" [(10, 0xa8c17bfd)]
#guard !armSet "two_wipes" [(10, 0xa8c277fe)]
-- The outer drop, which wipes the end of the key pair, called twice, or not at all.
#guard !armSet "ed25519" [] fun rs => rs.map ({ · with sym := (rs.headD (AArch64.tail 0 "")).sym })
#guard !armSet "ed25519" [(4, 0x910003fd)] (·.drop 1)
-- The tag tested where no wipe reached it, cbnz for cbz, and cbz past x19's reload.
#guard !armSet "aes" [(4, 0x910003fd)] (·.drop 1)
#guard !armSet "aes" [(6, 0x350000a8)]
#guard !armSet "aes" [(6, 0x340000c8)]
-- The same of tbz: no wipe before it, tbnz, one past x19's reload, one backwards, and of another register.
#guard !armSet "pbkdf2_secret" [(4, 0x910003fd)] (·.drop 1)
#guard !armSet "pbkdf2_secret" [(6, 0x37000088)]
#guard !armSet "pbkdf2_secret" [(6, 0x360000a8)]
#guard !armSet "pbkdf2_secret" [(6, 0x3607ffe8)]
#guard !armSet "pbkdf2_secret" [(6, 0x36000089)]
-- Bit 0 of a tag that is 1, which leaves the inner key.
#guard !armSet "pbkdf2_secret" [(5, 0x52800028)]
-- The inner key's drop a byte late, and a tag read past the value.
#guard !armSet "pbkdf2_secret" [(10, 0x91002660)]
#guard !armSet "quic_header_protection_key" [(13, 0x3944c268)]
-- The stack of one frame, where a call pushes another.
#guard !armAgrees AArch64.samples (e := "rsa_key_pair") (room := 32)
#guard !armAgrees AArch64.samples (e := "rsa_key_pair") (room := 48)
-- add x0, x19, x8, lsl #1; sub; of 32 bits; from x20; and of an x8 one byte further.
#guard !armSet "rsa_key_pair" [(18, 0x8b080660)]
#guard !armSet "rsa_key_pair" [(18, 0xcb080260)]
#guard !armSet "rsa_key_pair" [(18, 0x0b080260)]
#guard !armSet "rsa_key_pair" [(18, 0x8b080280)]
#guard !armSet "rsa_key_pair" [(16, 0x52820628)]
-- A wipe short, the last one gone, and the private key's own drop not called.
#guard !armSet "rsa_key_pair" [(17, 0x528040e1)]
#guard !armSet "rsa_key_pair" [(41, 0xd65f03c0)] (·.dropLast)
#guard !armSet "rsa_key_pair" [(6, 0x910003fd)] fun rs => rs.take 1 ++ rs.drop 2
-- In the private key's own drop, whose x19 is its caller's too: x19 from x1, x20 for x19 on return, and the caller's
-- return address lost.
#guard !armSet "rsa_key_pair" [(4, 0xaa0103f3)] (fn := "rsa_private")
#guard !armSet "rsa_key_pair" [(22, 0xf9400bf4)] (fn := "rsa_private")
#guard !armSet "rsa_key_pair" [(23, 0x910083ff)] (fn := "rsa_private")

/-! ### AArch64 heap blocks

A value of eight bytes that points to a block of 64, and the code that wipes and frees it. -/

def block : Block := { base := [0], size := .const 64, align := 8 }

/-- A value with those blocks. -/
def owns (size : Nat) (blocks : List Block := []) : Shape := { size, blocks }

/-- Words, and the function that each one that calls goes to. -/
abbrev Words := List (Nat × Option String)
def word (w : Nat) : Words := [(w, none)]
def armCall (sym : String) : Words := [(0x94000000, some sym)]
/-- `mov x0, x19`; `mov x0, x19`, `mov w1, #n` and the wipe; and `mov w1, #n`, `mov w2, #al` and `__rust_dealloc`. -/
def self : Words := word 0xaa1303e0
def armWipe (n : Nat) (value : Words := self) : Words := value ++ word (0x52800001 + 0x20 * n) ++ armCall AArch64.zeroName
def armFree (n al : Nat) (value : Words := self) : Words :=
  value ++ word (0x52800001 + 0x20 * n) ++ word (0x52800002 + 0x20 * al) ++ armCall AArch64.deallocName

/-- Whether every path of a frame around `body`, with the block's address in
`x19`, may do what it does and leaves no block. -/
def armFrees (body : Words) (sh : Shape := owns 8 [block]) (null : Bool := true) : Bool :=
  let test := if null then word (0xb4000013 + 0x20 * (body.length + 1)) else []
  let code := word 0xa9be7bfd ++ word 0xa9014ff4 ++ word 0x910003fd ++ word 0xf9400013 ++ test ++ body ++
    word 0xa9414ff4 ++ word 0xa8c27bfd ++ word 0xd65f03c0
  let f : AArch64.Fun := { name := "free", words := code.map (·.1), relocs := code.zipIdx.filterMap fun ((_, sym), i) => sym.map (AArch64.call (4 * i)) }
  (explore (AArch64.step [] sh 32) 100 { fn := f }).isSome

#guard armFrees (armWipe 64 ++ armFree 64 8)
-- Not wiped, wiped short, wiped after, freed twice, not freed, and wiped by its address and not its bytes.
#guard !armFrees (armFree 64 8)
#guard !armFrees (armWipe 63 ++ armFree 64 8)
#guard !armFrees (armFree 64 8 ++ armWipe 64)
#guard !armFrees (armWipe 64 ++ armFree 64 8 ++ armFree 64 8)
#guard !armFrees (armWipe 64)
#guard !armFrees (armWipe 8 (value := word 0xaa0003e0) ++ armFree 64 8)
-- Wiped past its end, and freed with another size and another alignment, by the code and by the block.
#guard !armFrees (armWipe 65 ++ armFree 64 8)
#guard !armFrees (armWipe 64 ++ armFree 63 8)
#guard !armFrees (armWipe 64 ++ armFree 64 16)
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [{ block with size := .const 65 }])
#guard !armFrees (armWipe 64 ++ armFree 64 8) (owns 8 [{ block with align := 16 }])
-- Freed at a byte past its start, and the value itself freed.
#guard !armFrees (armWipe 64 ++ armFree 64 8 (value := word 0x91000660))
#guard !armFrees (armWipe 64 ++ armFree 64 8 (value := word 0xaa0003e0))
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

#guard !armAgrees AArch64.samples (e := "aead_key") (room := 16)
-- In the drop of an AEAD key, whose first byte's low bit is clear for AES-GCM:
-- tbz for tbnz, of bit 1, of w9, to one word past its target, and backwards.
#guard !armSet "aead_key" [(1, 0x360002a8)] (fn := "aead_inner")
#guard !armSet "aead_key" [(1, 0x370802a8)] (fn := "aead_inner")
#guard !armSet "aead_key" [(1, 0x370002a9)] (fn := "aead_inner")
#guard !armSet "aead_key" [(1, 0x370002c8)] (fn := "aead_inner")
#guard !armSet "aead_key" [(1, 0x3707ffe8)] (fn := "aead_inner")
-- b.ne for b.eq, cmp w8, #3, and the tag's next byte.
#guard !armSet "aead_key" [(4, 0x54000241)] (fn := "aead_inner")
#guard !armSet "aead_key" [(3, 0x71000d1f)] (fn := "aead_inner")
#guard !armSet "aead_key" [(2, 0x39478408)] (fn := "aead_inner")
-- The table's wipe and its `__rust_dealloc` each gone, and the two in the other order.
#guard !armSet "aead_key" [(14, 0x910003fd)] (·.drop 1) (fn := "aead_inner")
#guard !armSet "aead_key" [(18, 0x910003fd)] (fun rs => rs.take 1 ++ rs.drop 2) (fn := "aead_inner")
#guard !armSet "aead_key" [] (fn := "aead_inner") fun rs =>
  [AArch64.call 56 AArch64.deallocName, AArch64.call 72 AArch64.zeroName] ++ rs.drop 2
-- ML-DSA's polynomials: a count shifted by 11, the pointer for it, and no test that it is not zero.
#guard !armSet "ml_dsa_key_pair_44" [(7, 0xd375d2b4)] (fn := "polys_free")
#guard !armSet "ml_dsa_key_pair_44" [(7, 0xd376d674)] (fn := "polys_free")
#guard !armSet "ml_dsa_key_pair_44" [(11, 0x910003fd)] (fn := "polys_free")
-- The box of an X-Wing key leaked where its pointer is set, and freed with its key's block still live.
#guard !armSet "box_decapsulation_key_xwing" [(5, 0xb5000133)]
#guard !armSet "box_decapsulation_key_xwing" [(7, 0x910003fd)] (·.drop 1)

/-! ### x86_64 -/

def x86Shapes : List (String × Shape) :=
  sampleShapes { base := [392], size := .const 1088, align := 64,
                 tags := [{ off := 0, k := 0, is := true }, { off := 448, k := 5, is := true }, { off := 384, k := 0, is := false }] }
    288 896 320 12528

/-- The end of every path of a sample's function, in other code. -/
def x86Ends (code : List X86_64.Fun) (e : String) (fuel : Nat) : Option (List End) := do
  explore (X86_64.step code (← x86Shapes.lookup e)) fuel { loc := .fn (← code.find? (·.name == e)) 0 }

/-- Whether a sample's paths are still its own there. -/
def x86Agrees (code : List X86_64.Fun) (fuel : Nat := 2000) (e : String := "kem_message") : Bool :=
  same (x86Ends X86_64.samples e 2000) (x86Ends code e fuel)

/-- Every function's body but the ones that only tail-call, rewritten. -/
def x86With (f : List X86_64.Op → List X86_64.Op) : List X86_64.Fun :=
  X86_64.samples.map fun g => if g.body.length ≤ 2 then g else { g with body := f g.body }

def x86Swap (a b : X86_64.Op) : List X86_64.Fun := x86With (·.map fun op => if op = a then b else op)

#guard (x86Ends X86_64.samples "kem_message" 2000).any (found [[.wipe [] 0 (.const 32)]])
#guard !(x86Ends X86_64.samples "kem_message" 2000).any (found [[.wipe [] 0 (.const 33)]])
#guard x86Agrees X86_64.samples
#guard !x86Agrees X86_64.samples (fuel := 8)
-- A short length, and one past the value.
#guard !x86Agrees (x86Swap (.imm .rsi 32) (.imm .rsi 31))
#guard !x86Agrees (x86Swap (.imm .rsi 32) (.imm .rsi 33))
-- The AVX2 wipe without AVX2 tested, without the test, and with it backwards.
#guard !x86Agrees (x86Swap (.mask 0x1003d0) (.mask 0x1001d0))
#guard !x86Agrees (x86Swap (.jne (.sym X86_64.sse2)) (.mask 0x1003d0))
#guard !x86Agrees (x86Swap (.jne (.sym X86_64.sse2)) (.je (.sym X86_64.sse2)))
#guard !x86Agrees (x86Swap .not .test)
-- `detect_once` called off the ABI's stack alignment.
#guard !x86Agrees (x86With (·.filter fun op => op ≠ .push .rbx ∧ op ≠ .pop .rbx))
-- The value's pointer lost across the call, and the caller's register left changed.
#guard !x86Agrees (x86Swap (.mov .rdi .rbx) .test)
#guard !x86Agrees (x86Swap (.pop .rbx) .free)
#guard !x86Agrees (x86Swap (.pop .rbx) (.pop .r12))
-- A branch to a label or a function that is not there.
#guard !x86Agrees (x86Swap (.je (.here 1)) (.je (.here 2)))
#guard !x86Agrees (x86Swap (.jmp (.sym X86_64.avx2)) (.jmp (.sym "rind::other")))

/-- Whether a sample still agrees with its body, or that of the function `fn`, rewritten. -/
def x86Edit (e : String) (f : List X86_64.Op → List X86_64.Op)
    (fn : String := e) : Bool :=
  x86Agrees (e := e) <| X86_64.samples.map fun g => if g.name = fn then { g with body := f g.body } else g

/-- The same with the instructions `a` replaced by `b`. -/
def x86Set (e : String) (a : X86_64.Op) (b : List X86_64.Op)
    (fn : String := e) : Bool :=
  x86Edit e (fn := fn) fun body => body.flatMap fun op => if op = a then b else [op]

#guard x86Shapes.all fun (e, _) => x86Edit e id
#guard !x86Agrees X86_64.samples (e := "two_wipes") (fuel := 20)
-- The first wipe a byte early, short, and past the value.
#guard !x86Set "two_wipes" (.add .rdi 64) [.add .rdi 63]
#guard !x86Set "two_wipes" (.imm .rsi 32) [.imm .rsi 31]
#guard !x86Set "two_wipes" (.imm .rsi 32) [.imm .rsi 33]
-- The second wipe short, and gone.
#guard !x86Set "two_wipes" (.imm .rsi 64) [.imm .rsi 63]
#guard !x86Set "two_wipes" (.jmpReg .rax) [.ret]
-- A call through another symbol's entry, through a register without one, and gone.
#guard !x86Set "two_wipes" (.loadGot .r14 "zero_bytes") [.loadGot .r14 "rind::other"]
#guard !x86Set "two_wipes" (.callReg .r14) [.callReg .r15]
#guard !x86Set "two_wipes" (.callReg .r14) []
-- The value's address in `rcx` across the call, and lost.
#guard !x86Edit "two_wipes" (·.map fun | .mov .rbx .rdi => .mov .rcx .rdi | .mov .rdi .rbx => .mov .rdi .rcx | op => op)
#guard !x86Set "two_wipes" (.mov .rdi .rbx) []
-- `detect_once` called off the ABI's stack alignment, and with more stack than `Env.stack` allows.
#guard !x86Edit "two_wipes" (·.filter fun op => op ≠ .push .rax ∧ op ≠ .free)
#guard !x86Edit "two_wipes" (·.flatMap fun | .push .rax => .replicate 19 (.push .rax) | .free => .replicate 19 .free | op => [op])
-- The caller's registers restored in the wrong order, and one not.
#guard !x86Edit "two_wipes" (·.map fun | .pop .rbx => .pop .r14 | .pop .r14 => .pop .rbx | op => op)
#guard !x86Set "ed25519" (.pop .rbx) [.free]
-- A return address popped as the caller's register, and a quadword left above one.
#guard !x86Set "ed25519" (.pop .rbx) []
#guard !x86Set "ed25519" (.pop .rbx) [.pop .rbx, .push .rbx]
-- The tag tested where no wipe reached it, and the branch on it backwards.
#guard !x86Set "aes" (.callGot "aes_key") []
#guard !x86Set "aes" (.je (.here 0)) [.jne (.here 0)]
-- The same in memory, compared with 1, and through a pointer that is not the value's.
#guard !x86Set "pbkdf2_secret" (.callGot "pbkdf2_outer") []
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
def x86Rsa (f : List X86_64.Op → List X86_64.Op) : Bool := x86Edit "rsa_key_pair" f (fn := "rsa_private")

/-- The same with only the first `a` replaced by `b`. -/
def x86First (a : X86_64.Op) (b : List X86_64.Op) : Bool :=
  x86Rsa fun body => body.takeWhile (· ≠ a) ++ b ++ (body.dropWhile (· ≠ a)).drop 1

#guard x86Rsa id
#guard x86First (.imm .rsi 8) [.imm .rsi 8]
#guard !x86Agrees X86_64.samples (e := "rsa_key_pair") (fuel := 600)
-- One arm of the first wipe without it, of another length, or with the other arm's routine.
#guard !x86First (.call X86_64.sse2) []
#guard !x86First (.call X86_64.avx2) []
#guard !x86First (.call X86_64.sse2) [.imm .rsi 7, .call X86_64.sse2]
#guard !x86First (.call X86_64.sse2) [.call X86_64.avx2]
#guard !x86First (.jne (.here 1)) [.je (.here 1)]
-- After its `detect_once`, back past the first wipe.
#guard !x86First (.jmp (.far 0)) [.jmp (.far 3)]
-- Every AVX2 wipe but the first without a test of the feature word it loaded.
#guard !x86Rsa fun body => body.take 16 ++ (body.drop 16).filter fun op => op ≠ .mask 0x1003d0 ∧ !(op matches .jne _)
-- The first wipe a byte late, the last short, and the caller's `rbx` in `r12` on one arm.
#guard !x86First (.lea .rdi .rbx 7264) [.lea .rdi .rbx 7265]
#guard !x86First (.imm .rsi 2072) [.imm .rsi 2071]
#guard !x86First (.pop .rbx) [.pop .r12]
-- `detect_once` off the ABI's stack alignment two calls deep, and more stack than `Env.stack` allows.
#guard !x86Edit "rsa_key_pair" (fn := "rsa_glue") (·.filter fun op => op ≠ .push .rax ∧ op ≠ .free)
#guard !x86Edit "rsa_key_pair" (fn := "rsa_glue")
  (·.flatMap fun | .push .rax => .replicate 19 (.push .rax) | .free => .replicate 19 .free | op => [op])

/-! ### x86_64 heap blocks -/

/-- Whether every path of code that puts the block's address in `%rbx` and runs
`body` may do what it does and leaves no block. -/
def x86Frees (body : List X86_64.Op) (sh : Shape := owns 8 [block]) (null : Bool := true) : Bool :=
  let f : X86_64.Fun := { name := "free", body := [.push .rbx, .get .rbx .rdi 0] ++ (if null then [.testq .rbx, .je (.here 9)] else []) ++ body ++
    [.label 9, .pop .rbx, .ret] }
  (explore (X86_64.step X86_64.samples sh) 100 { loc := .fn f 0 }).isSome

def x86Wipe (n : Nat) : List X86_64.Op := [.imm .rsi (.ofNat 32 n), .mov .rdi .rbx, .callGot "zero_bytes"]
def x86Free (n al : Nat) (value : X86_64.Op := .mov .rdi .rbx) : List X86_64.Op :=
  [.imm .rsi (.ofNat 32 n), .imm .rdx (.ofNat 32 al), value, .callGot X86_64.dealloc]

#guard x86Frees (x86Wipe 64 ++ x86Free 64 8)
-- Not wiped, wiped short, wiped after, freed twice, not freed, and wiped by its address and not its bytes.
#guard !x86Frees (x86Free 64 8)
#guard !x86Frees (x86Wipe 63 ++ x86Free 64 8)
#guard !x86Frees (x86Free 64 8 ++ x86Wipe 64)
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8 ++ x86Free 64 8)
#guard !x86Frees (x86Wipe 64)
#guard !x86Frees ([.imm .rsi 8, .callGot "zero_bytes"] ++ x86Free 64 8)
-- Wiped past its end, and freed with another size and another alignment, by the code and by the block.
#guard !x86Frees (x86Wipe 65 ++ x86Free 64 8)
#guard !x86Frees (x86Wipe 64 ++ x86Free 63 8)
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 16)
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8) (owns 8 [{ block with size := .const 65 }])
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8) (owns 8 [{ block with align := 16 }])
-- Freed at a byte past its start, and off the ABI's stack alignment.
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8 (.lea .rdi .rbx 1))
#guard !x86Frees (x86Wipe 64 ++ [.push .rax] ++ x86Free 64 8 ++ [.free])
-- Without the test of a pointer that may be null, and with one that leaves a block that cannot be.
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8) (null := false)
#guard x86Frees (x86Wipe 64 ++ x86Free 64 8) (owns 8 [{ block with null := false }]) (null := false)
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8) (owns 8 [{ block with null := false }])
-- A block no table lists, one of the two that one does, and a public one, which alone needs no wipe.
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8) (owns 8 [])
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8) (owns 16 [block, { block with base := [8] }])
#guard x86Frees (x86Free 64 8) (owns 8 [{ block with «public» := true }])
-- A block some values lack by their first byte, which the code does not test.
#guard !x86Frees (x86Wipe 64 ++ x86Free 64 8) (owns 8 [{ block with tags := [{ off := 0, k := 1, is := true }] }])

/-- An AEAD key's drop with the instructions `a` replaced by `b`. -/
def x86Aead (a : X86_64.Op) (b : List X86_64.Op) : Bool := x86Set "aead_key" a b (fn := "aead_inner")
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
#guard !x86Set "ml_dsa_key_pair_44" (.shl .r14) [] (fn := "polys_free")
#guard !x86Set "ml_dsa_key_pair_44" (.mov .r14 .r15) [.mov .r14 .rbx] (fn := "polys_free")
#guard !x86Set "ml_dsa_key_pair_44" (.testq .r15) [.testq .rbx] (fn := "polys_free")
-- The box of an X-Wing key leaked where its pointer is set, and freed with its key's block still live.
#guard !x86Set "box_decapsulation_key_xwing" (.je (.here 0)) [.jne (.here 0)]
#guard !x86Edit "box_decapsulation_key_xwing" (·.filter fun op => !(op matches .call _))

/-! ### Accessors -/

/-- An enum of 2,872 bytes with an Ed25519 key 8 bytes in under the tag 3 of its first byte. -/
def pairEnum : Enum := ⟨"key_pair", 2872, 0, 1, [], []⟩
/-- The same with a tag of that many bytes. -/
def wide (n : Nat) (e : Enum) (v : Variant) : Enum × Variant := ({ e with tagWidth := n }, v)
def pairEd25519 : Variant := ⟨"ed25519", 3, 3, 8, 304, .whole⟩

/-- Whether the paths of the accessor's code find the variant, or as `f` changes them. -/
def armFinds (words : List Nat) (f : Enum → Variant → Enum × Variant := .mk) : Bool :=
  let (e, v) := f pairEnum pairEd25519
  (explore (AArch64.step [] e.any 0) 8 { fn := { name := "", words } }).any (v.found e)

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
-- A certificate with another range of tags, payload or tag offset, or no tag.
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] fun e v => (e, { v with hi := 4 })
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] fun e v => (e, { v with off := 16 })
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] fun e v => ({ e with tagOff := 1 }, v)
#guard !armFinds [0x38408408, 0x71000d1f, 0x9a9f0000, 0xd65f03c0] (wide 0)
-- ldr x8 and cmp x8, #3 of an eight-byte tag, and of one of one or four bytes, which the rest of x8 is not.
#guard armFinds [0xf8408408, 0xf1000d1f, 0x9a9f0000, 0xd65f03c0] (wide 8)
#guard [1, 4].all fun n => !armFinds [0xf8408408, 0xf1000d1f, 0x9a9f0000, 0xd65f03c0] (wide n)
-- ldrb of the eight-byte tag, as a valid one fits its first byte.
#guard armFinds [0x38408408, 0xf1000d1f, 0x9a9f0000, 0xd65f03c0] (wide 8)
-- cmp x8, #4, and cmp x8, #259, whose low byte is 3; and ldr x8 of [x0], #1, [x0], #-248, [x1], #8 and [x0, #8]!.
#guard [0xf100111f, 0xf1040d1f].all fun w => !armFinds [0xf8408408, w, 0x9a9f0000, 0xd65f03c0] (wide 8)
#guard [0xf8401408, 0xf8508408, 0xf8408428, 0xf8408c08].all fun w => !armFinds [w, 0xf1000d1f, 0x9a9f0000, 0xd65f03c0] (wide 8)

def x86Finds (body : List X86_64.Op) (size : Nat := pairEnum.size) (tag : Nat := 1) : Bool :=
  let e := { pairEnum with tagWidth := tag }
  (explore (X86_64.step [] { e.any with size }) 10 { loc := .fn { name := "", body } 0 }).any (pairEd25519.found e)

#guard x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret]
-- Another tag, another payload, one not of the value, and a tag past the value.
#guard !x86Finds [.zero, .cmp .rdi 0 4, .lea .rcx .rdi 8, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 1, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rsi 8, .cmove, .ret]
#guard !x86Finds [.zero, .cmp .rdi 0 3, .lea .rcx .rdi 8, .cmove, .ret] 0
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
-- An eight-byte tag, its low word, and its first byte alone, which a valid one fits.
#guard [.cmpd .rdi 0 3 true, .cmpd .rdi 0 3, .cmp .rdi 0 3].all fun op => x86Finds [.zero, op, .lea .rcx .rdi 8, .cmove, .ret] (tag := 8)
-- Its neighbours' bytes with a shorter tag, another tag, and eight bytes from the tag's fifth.
#guard [(1, .cmpd .rdi 0 3), (4, .cmpd .rdi 0 3 true), (8, .cmpd .rdi 0 4), (8, .cmpd .rdi 4 3 true)].all fun (tag, op) =>
  !x86Finds [.zero, op, .lea .rcx .rdi 8, .cmove, .ret] (tag := tag)

/-! ### Tags, static tables and jump tables -/

/-- Whether an HPKE private key's paths under two tags are still its own, in the
code changed by `f` where its name is `fn`, with other static tables or less stack. -/
def armHpke (fn : String := "") (f : AArch64.Fun → AArch64.Fun := id) (d := 1) (e := 4)
    (tables : List (Base × String) → List (Base × String) := id) (room := 128) : Bool :=
  let ends code sh room := (code.find? (·.name == "hpke_private_key")).bind fun g => explore (AArch64.step code sh room) 4000 { fn := g }
  let sh := hpkeSample d e
  same (ends AArch64.samples sh 128) (ends (AArch64.samples.map fun g => if g.name = fn then f g else g) { sh with tables := tables sh.tables } room)

/-- The same with the words at some places replaced. -/
def armWords (words : List (Nat × Nat)) (f : AArch64.Fun) : AArch64.Fun := { f with words := words.foldl (fun ws (i, w) => ws.set i w) f.words }

#guard (List.range 5).all fun d => (List.range 5).all fun e => armHpke (d := d) (e := e)
#guard armHpke (room := 64) ∧ !armHpke (room := 48)
-- Another box's `free` in a half's table, the two halves' the other way around, no table, and one 8 bytes on.
#guard !armHpke (tables := (·.modify 0 fun (b, _) => (b, "box_2")))
#guard !armHpke (tables := fun | [(a, f), (b, g)] => [(a, g), (b, f)] | t => t)
#guard !armHpke (tables := fun _ => [])
#guard !armHpke (tables := (·.modify 0 fun (b, f) => (b.map (· + 8), f)))
-- In the `free` of a half: the table's second word, the box 16 bytes on, br x8 and x0, blr x1, ret and ret x1.
-- The key's own drop calls X-Wing's for every KEM, as LLVM merged them.
#guard !armHpke "decap_xwing" (armWords [(1, 0xf9400501)])
#guard !armHpke "decap_xwing" (armWords [(0, 0xf8410408)])
#guard !armHpke "decap_xwing" (armWords [(2, 0xd61f0100)])
#guard !armHpke "decap_xwing" (armWords [(2, 0xd61f0000)])
#guard !armHpke "decap_xwing" (armWords [(2, 0xd63f0020)])
#guard !armHpke "decap_xwing" (armWords [(2, 0xd65f03c0)])
#guard !armHpke "decap_xwing" (armWords [(2, 0xd65f0020)])
-- In the key's own drop: each tag's next byte and cbnz for cbz, a branch that skips the other tag, each box a byte
-- or 8 off, and a wipe that is short.
#guard [(3, 0x39400408), (5, 0x35000068), (6, 0x91002660), (8, 0x39440668), (9, 0x35000068), (10, 0x91040260), (13, 0x528035e1)].all
  fun w => !armHpke "hpke_outer" (armWords [w])
#guard !armHpke "hpke_outer" (armWords [(5, 0x34000088)]) (d := 0)
-- In the glue, which finds both tags wiped: the first half a byte on, b.le for b.gt, cbnz for cbz, and no call of the key's own drop.
#guard [(6, 0x38409408), (8, 0x5400012d), (9, 0x350002c8)].all fun w => !armHpke "hpke_private_key" (armWords [w])
#guard !armHpke "hpke_private_key" fun f => { armWords [(4, 0xd503201f)] f with relocs := f.relocs.drop 1 }

/-- Whether a `rind::KeyPair`'s paths under a tag are still its own, in changed code. -/
def armPair (t : Nat) (f : AArch64.Fun → AArch64.Fun := id) (room := 80) (wide := false) : Bool :=
  let ends f room := (AArch64.samples.find? (·.name == if wide then "wide_pair" else "key_pair")).bind fun g =>
    explore (AArch64.step (f g :: AArch64.samples) (pairSample 10472 t wide) room) 1000 { fn := f g }
  same (ends id 80) (ends f room)

#guard (List.range 20).all (armPair ·)
#guard !armPair 7 (room := 64)
-- Each entry of the table as its neighbour's, where the two differ, one word on, and one short.
#guard [2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17].all fun t =>
  !armPair t fun f => { f with table := f.table.modify t fun k => (f.table[t + 1]?.filter (· ≠ k)).getD 0 }
#guard (List.range 19).all fun t => !armPair t fun f => { f with table := f.table.modify t (· + 1) }
#guard !armPair 18 fun f => { f with table := f.table.take 18 }
-- The switch: cmp w8, #16 and #19, b.ls, and b.hi past the last case.
#guard !armPair 17 (armWords [(4, 0x7100411f)])
#guard !armPair 19 (armWords [(4, 0x71004d1f)])
#guard !armPair 0 (armWords [(5, 0x54000329)])
#guard !armPair 19 (armWords [(5, 0x54000348)])
-- adr x10, #20; ldrb w11, [x9, w8, uxtw] and w12; add of lsl #3 and of x9; br x9; and blr x10.
#guard [(8, 0x100000aa), (9, 0x3868492b), (9, 0x3868692c), (10, 0x8b0b0d4a), (10, 0x8b0b092a), (11, 0xd61f0120), (11, 0xd63f0140)].all
  fun w => !armPair 0 (armWords [w])
-- Another function's table, one of it past the first, and one not relocated.
#guard !armPair 0 fun f => { f with relocs := f.relocs.map fun r => if r.sym = f.data then { r with sym := ".rodata.other" } else r }
#guard !armPair 0 fun f => { f with relocs := f.relocs.map fun r => if r.sym = f.data then { r with addend := 1 } else r }
#guard !armPair 0 fun f => { f with relocs := f.relocs.filter (·.sym ≠ f.data) }
-- An eight-byte tag, which the drop searches for: each comparison with one less or more, each branch on the opposite but
-- the cbnz, which goes past the frame's pop, and the payload 16 bytes on.
#guard (List.range 8).all (armPair · (wide := true))
#guard !armPair 5 (wide := true) (room := 64)
#guard [(3, 4, 0xf100091f), (1, 6, 0xf100011f), (5, 12, 0xf100111f), (4, 14, 0xf100151f), (2, 20, 0xf1000d1f), (6, 25, 0xf1001d1f),
  (0, 5, 0x540000ed), (0, 7, 0x540001ad), (4, 13, 0x5400018d), (4, 15, 0x54000500), (3, 21, 0x54000740), (7, 26, 0x54000760),
  (1, 8, 0xb50005c8), (0, 3, 0xf8410408)].all fun (t, w) => !armPair t (armWords [w]) (wide := true)

def x86Hpke (fn : String := "") (f : X86_64.Fun → X86_64.Fun := id) (d := 1) (e := 4)
    (tables : List (Base × String) → List (Base × String) := id) : Bool :=
  let ends code sh := (code.find? (·.name == "hpke_private_key")).bind fun g => explore (X86_64.step code sh) 20000 { loc := .fn g 0 }
  let sh := hpkeSample d e
  same (ends X86_64.samples sh) (ends (X86_64.samples.map fun g => if g.name = fn then f g else g) { sh with tables := tables sh.tables })

/-- The same with every `a` replaced by `b`. -/
def x86Ops (a : X86_64.Op) (b : List X86_64.Op) (f : X86_64.Fun) : X86_64.Fun :=
  { f with body := f.body.flatMap fun op => if op = a then b else [op] }

#guard (List.range 5).all fun d => (List.range 5).all fun e => x86Hpke (d := d) (e := e)
-- Another box's `free` in a half's table, the two halves' the other way around, no table, and one 8 bytes on.
#guard !x86Hpke (tables := (·.modify 0 fun (b, _) => (b, "box_2")))
#guard !x86Hpke (tables := fun | [(a, f), (b, g)] => [(a, g), (b, f)] | t => t)
#guard !x86Hpke (tables := fun _ => [])
#guard !x86Hpke (tables := (·.modify 0 fun (b, f) => (b.map (· + 8), f)))
-- In the `free` of a half: the box itself and one 16 bytes on, a jump to the table, a call, and no jump.
#guard !x86Hpke "decap_xwing" (x86Ops (.add .rdi 8) [])
#guard !x86Hpke "decap_xwing" (x86Ops (.add .rdi 8) [.add .rdi 16])
#guard !x86Hpke "decap_xwing" (x86Ops (.get .rax .rdi 0) [.get .rax .rdi 8])
#guard !x86Hpke "decap_xwing" (x86Ops (.jmpMem .rax) [.jmpReg .rax])
#guard !x86Hpke "decap_xwing" (x86Ops (.jmpMem .rax) [.jmpMem .rdi])
#guard !x86Hpke "decap_xwing" (x86Ops (.jmpMem .rax) [.ret])
-- In the key's own drop: each tag's next byte, each box 8 bytes off, a wipe that is short, and an entry of either
-- table for a half with no box.
#guard [(.tag 0 .rdi, .tag 1 .rdi), (.tag 256, .tag 257), (.lea .rdi .rbx 8, .lea .rdi .rbx 0), (.lea .rdi .rbx 264, .lea .rdi .rbx 256),
  (.imm .rsi 432, .imm .rsi 431)].all fun (a, b) => !x86Hpke "hpke_outer" (x86Ops a [b])
#guard [(0, 2), (3, 4)].all fun (a, b) => !x86Hpke "hpke_outer" fun f =>
  { f with tables := f.tables.map fun (off, ls) => (off, ls.map fun l => if l = a then b else l) }
-- In the glue, which finds both tags wiped: no comparison, the branches backwards, and no call of the key's own drop.
#guard !x86Hpke "hpke_private_key" (x86Ops (.cmpq 3) [])
#guard !x86Hpke "hpke_private_key" (x86Ops (.ja (.far 9)) [.jbe (.far 9)])
#guard !x86Hpke "hpke_private_key" (x86Ops (.jbe (.here 4)) [.ja (.here 4)])
#guard !x86Hpke "hpke_private_key" (x86Ops (.callGot "hpke_outer") [])
-- The first table for the second, and an entry for another key's drop.
#guard !x86Hpke "hpke_private_key" (x86Ops (.table 16) [.table 0])
#guard !x86Hpke "hpke_private_key" fun f => { f with tables := f.tables.map fun (off, ls) => (off, ls.map fun l => if l = 0 then 1 else l) }
-- Two more quadwords of stack, which keep it aligned, and more than `Env.stack` allows.
def x86Deeper (n : Nat) : Bool := x86Hpke "hpke_private_key" (d := 4) fun f => { f with body := .replicate n (.push .rax) ++ f.body.flatMap fun
  | .pop .rbx => .pop .rbx :: .replicate n .free | op => [op] }
#guard x86Deeper 2 ∧ !x86Deeper 20

def x86Pair (t : Nat) (f : X86_64.Fun → X86_64.Fun := id) : Bool :=
  let ends f := (X86_64.samples.find? (·.name == "key_pair")).bind fun g =>
    explore (X86_64.step (f g :: X86_64.samples) (pairSample 12528 t)) 4000 { loc := .fn (f g) 0 }
  same (ends id) (ends f)

#guard (List.range 20).all (x86Pair ·)
-- Each entry of the table as its neighbour's, where the two differ, and one short.
#guard [2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17].all fun t => !x86Pair t fun f =>
  { f with tables := f.tables.map fun (off, ls) => (off, ls.modify t fun k => (ls[t + 1]?.filter (· ≠ k)).getD 99) }
#guard !x86Pair 18 fun f => { f with tables := f.tables.map fun (off, ls) => (off, ls.take 18) }
-- The switch: another range, the branch backwards and gone, a table 4 bytes on, and each other instruction gone.
#guard !x86Pair 17 (x86Ops (.cmpq 18) [.cmpq 16])
#guard !x86Pair 19 (x86Ops (.cmpq 18) [.cmpq 19])
#guard !x86Pair 0 (x86Ops (.ja (.here 2)) [.jbe (.here 2)])
#guard !x86Pair 19 (x86Ops (.ja (.here 2)) [])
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
    throw <| IO.userError ("the release build's drop glue is not the proven one, which `just prove drop-listings` updates:\n" ++ "\n".intercalate wrong)
  let n ← readBack tools X86_64.all
  IO.println s!"the release build holds the {AArch64.all.length} AArch64 and {X86_64.all.length} x86_64 functions of the drop and accessor theorems and their jump tables, and LLVM and Kraken read {n} x86_64 instructions back"
