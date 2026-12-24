module
public import Rind.Drop.Blocks
public import Rind.Drop.X86_64Zero
@[expose] public section

/-!
# The x86_64 release drops proven on Kraken

`code` is the release build's glue as `Op`s, and `Fun.encode` its bytes and
relocations. `proofs/DropCheck.lean` requires the release ELF to hold them, as
`admin/drop-glue`'s `code` mode prints it without decoding, and reads the
bytes back through LLVM's disassembler and Kraken's parser, so `Fun.encode`
is not trusted. `Rind.Drop.X86_64Witness` has a program and a machine that
meet every premise.
-/

namespace Rind.Drop.X86_64
open VG

/-! ## Machine code -/

/-- A register's number in an encoding. -/
def num : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- A relocation. Each field but a jump table's entry is the last four bytes of its instruction. -/
structure Reloc where
  off : Nat
  kind : String
  sym : String
  addend : Int := -4

def imm32 (n : BitVec 32) : List Nat := (List.range 4).map fun i => n.toNat / 256 ^ i % 256

/-- An instruction's bytes at the offset `at'`, where `jump` says how far each
label of its function `f` is from an offset. -/
def Op.encode (f : String) (at' : Nat) (jump : Nat → Nat → Option Int) : Op → Option (List Nat × List Reloc)
  | .label _ => some ([], [])
  | .load name => linked [0x8b, 0x05] "R_X86_64_PC32" name
  | .imm d n => some (low d ++ [0xb8 + num d % 8] ++ imm32 n, [])
  | .mov d s => some ([0x48 + 4 * (num s / 8) + num d / 8, 0x89, 0xc0 + 8 * (num s % 8) + num d % 8], [])
  | .get d r off => do return ([0x48 + 4 * (num d / 8) + num r / 8, 0x8b] ++ (← mem (num d % 8) r off), [])
  | .clear r off => do return ([0x48 + num r / 8, 0xc7] ++ (← mem 0 r off) ++ [0, 0, 0, 0], [])
  | .clear32 r off => do return (low r ++ [0xc7] ++ (← mem 0 r off) ++ [0, 0, 0, 0], [])
  | .test => some ([0x85, 0xc0], [])
  | .testq r => some ([0x48 + 5 * (num r / 8), 0x85, 0xc0 + 9 * (num r % 8)], [])
  | .mask k => some (0xa9 :: imm32 k, [])
  | .not => some ([0xf7, 0xd0], [])
  | .push r => some (low r ++ [0x50 + num r % 8], [])
  | .pop r => some (low r ++ [0x58 + num r % 8], [])
  | .free => some ([0x48, 0x83, 0xc4, 0x08], [])
  | .add r n =>
    if n < 128 then some ([0x48 + num r / 8, 0x83, 0xc0 + num r % 8, n], [])
    else if n < 2 ^ 31 then some ([0x48 + num r / 8, 0x81, 0xc0 + num r % 8] ++ imm32 (.ofNat 32 n), [])
    else none
  | .shl r => some ([0x48 + num r / 8, 0xc1, 0xe0 + num r % 8, 10], [])
  | .je (.here n) => short 0x74 n
  | .jne (.here n) => short 0x75 n
  | .jmp (.here n) => short 0xeb n
  | .je (.far n) => near [0x0f, 0x84] n
  | .jne (.far n) => near [0x0f, 0x85] n
  | .jmp (.far n) => near [0xe9] n
  | .je (.sym name) => linked [0x0f, 0x84] "R_X86_64_PLT32" name
  | .jne (.sym name) => linked [0x0f, 0x85] "R_X86_64_PLT32" name
  | .jmp (.sym name) => linked [0xe9] "R_X86_64_PLT32" name
  | .jmpGot name => linked [0xff, 0x25] "R_X86_64_GOTPCREL" name
  | .jmpReg r => some (low r ++ [0xff, 0xe0 + num r % 8], [])
  | .call name => linked [0xe8] "R_X86_64_PLT32" name
  | .callGot name => linked [0xff, 0x15] "R_X86_64_GOTPCREL" name
  | .callReg r => some (low r ++ [0xff, 0xd0 + num r % 8], [])
  | .loadGot d name => linked [0x48 + 4 * (num d / 8), 0x8b, 0x05 + 8 * (num d % 8)] "R_X86_64_GOTPCREL" name
  | .zero => some ([0x31, 0xc0], [])
  | .cmp r off k => do return (low r ++ [0x80] ++ (← mem 7 r off) ++ [k.toNat], [])
  | .tag off r => if num r < 8 then do return ([0x0f, 0xb6] ++ (← mem 0 r off), []) else none
  | .cmpTag k => if k.toNat < 128 then some ([0x83, 0xf8, k.toNat], []) else none
  | .cmpq k => if k < 128 then some ([0x48, 0x83, 0xf8, k], []) else none
  | .ja (.here n) => short 0x77 n
  | .jbe (.here n) => short 0x76 n
  | .ja (.far n) => near [0x0f, 0x87] n
  | .jbe (.far n) => near [0x0f, 0x86] n
  | .ja (.sym _) | .jbe (.sym _) => none
  | .table off => some ([0x48, 0x8d, 0x0d, 0, 0, 0, 0], [⟨at' + 3, "R_X86_64_PC32", data f, off - 4⟩])
  | .entry => some ([0x48, 0x63, 0x04, 0x81], [])
  | .based => some ([0x48, 0x01, 0xc8], [])
  | .jmpMem r => if num r < 8 then do return (0xff :: (← mem 4 r 0), []) else none
  | .lea d r off => do return ([0x48 + 4 * (num d / 8) + num r / 8, 0x8d] ++ (← mem (num d % 8) r off), [])
  | .cmove => some ([0x48, 0x0f, 0x44, 0xc1], [])
  | .ret => some ([0xc3], [])
where
  low (r : Reg64) : List Nat := if num r < 8 then [] else [0x41]
  linked (code : List Nat) (kind sym : String) : Option (List Nat × List Reloc) :=
    some (code ++ [0, 0, 0, 0], [{ off := at' + code.length, kind, sym }])
  short (code n : Nat) : Option (List Nat × List Reloc) := do
    let d ← jump (at' + 2) n
    if -128 ≤ d ∧ d < 128 then some ([code, (d % 256).toNat], []) else none
  near (code : List Nat) (n : Nat) : Option (List Nat × List Reloc) := do
    let d ← jump (at' + code.length + 4) n
    if -2 ^ 31 ≤ d ∧ d < 2 ^ 31 then some (code ++ imm32 (.ofInt 32 d), []) else none
  /-- The operands `reg` and `off(%r)`, but for `rsp` and `r12`, which take one more byte. -/
  mem (reg : Nat) (r : Reg64) (off : Nat) : Option (List Nat) :=
    let b := 8 * reg + num r % 8
    if num r % 8 = 4 then none
    else if off = 0 ∧ num r % 8 ≠ 5 then some [b]
    else if off < 128 then some [0x40 + b, off]
    else if off < 2 ^ 31 then some ((0x80 + b) :: imm32 (.ofNat 32 off))
    else none

/-- Instructions' bytes from the offset `at'`. A branch is as long wherever it goes. -/
def encodeAll (f : String) (jump : Nat → Nat → Option Int) : Nat → List Op → Option (List Nat × List Reloc)
  | _, [] => some ([], [])
  | at', op :: ops => do
    let (bytes, rels) ← op.encode f at' jump
    let (rest, more) ← encodeAll f jump (at' + bytes.length) ops
    return (bytes ++ rest, rels ++ more)

/-- Each label's offset, taking every branch to go nowhere. -/
def offsets (ops : List Op) (n : Nat) : Option Nat := do
  let i ← ops.findIdx? (· = .label n)
  let (before, _) ← encodeAll "" (fun _ _ => some 0) 0 (ops.take i)
  return before.length

def Fun.jump (f : Fun) (at' n : Nat) : Option Int := (offsets f.body n).map fun l => l - at'

def Fun.encode (f : Fun) : Option (List Nat × List Reloc) := encodeAll f.name f.jump 0 f.body

/-- The relocations of its jump tables, whose bytes are zero before the link.
The linker adds an entry's own offset to its distance from the label, which the
addend makes up for. -/
def Fun.entries (f : Fun) : Option (List Reloc) :=
  (f.tables.flatMap fun (off, labels) => labels.zipIdx.map fun (l, i) => (off + 4 * i, 4 * i, l)).mapM fun (at', i, l) => do
    return ⟨at', "R_X86_64_PC32", f.name, (← offsets f.body l) + i⟩

/-! ## The release build's functions -/

def zeroName : String := "rind::low::x86_64::cpu::zero_bytes"

/-- LLVM's inlined test of `FEATURES`, with what the caller saves around
`detect_once` where it has yet to be written. -/
def dispatch (len before after : List Op) (at' : List Op := []) : List Op :=
  [.load features, .test, .je (.here 1), .label 0] ++ at' ++ [.not] ++ len ++
  [.mask 0x1003d0, .jne (.sym sse2), .jmp (.sym avx2), .label 1] ++ before ++ [.call detect] ++ after ++ [.jmp (.here 0)]

/-- A type's `Drop::drop`, with `zero_bytes` inlined. -/
def dropOf (ty : String) (size : BitVec 32) : Fun where
  name := "<" ++ ty ++ " as core::ops::drop::Drop>::drop"
  body := dispatch [.imm .rsi size] [.push .rbx, .mov .rbx .rdi] [.mov .rdi .rbx, .pop .rbx]

/-- One that wipes only the `size` bytes at `off`. -/
def dropAt (ty : String) (off : Nat) (size : BitVec 32) : Fun where
  name := "<" ++ ty ++ " as core::ops::drop::Drop>::drop"
  body := dispatch [.imm .rsi size] [.push .rbx, .mov .rbx .rdi] [.mov .rdi .rbx, .pop .rbx] [.add .rdi off]

def zeroBytes : Fun where
  name := zeroName
  body := dispatch [] [.push .r14, .push .rbx, .push .rax, .mov .rbx .rsi, .mov .r14 .rdi]
    [.mov .rdi .r14, .mov .rsi .rbx, .free, .pop .rbx, .pop .r14]

/-- An exported entry that tail-calls its type's drop, or the wipe where that drop is inlined. -/
def viaDrop (name ty : String) : Fun := { name, body := [.jmpGot (dropOf ty 0).name] }
def viaWipe (name : String) (size : BitVec 32) : Fun := { name, body := [.imm .rsi size, .jmpGot zeroName] }

/-- The glue of a type whose drops of itself and of a field each wipe: it
calls `outer`'s with the value's address, which it keeps, and tail-calls `inner`'s. -/
def twice (entry outer inner : String) : Fun where
  name := "drop_" ++ entry
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf outer 0).name, .mov .rdi .rbx, .pop .rbx, .jmpGot (dropOf inner 0).name]

/-- An SLH-DSA `f` key's glue: a wipe of the `n` bytes at `2 * n`, and one of
the `2 * n` before them. -/
def slh (set : String) (n : Nat) : Fun where
  name := "drop_slh_dsa_" ++ set
  body := [.push .r14, .push .rbx, .push .rax, .mov .rbx .rdi, .add .rdi (2 * n), .loadGot .r14 zeroName,
    .imm .rsi (.ofNat 32 n), .callReg .r14, .imm .rsi (.ofNat 32 (2 * n)), .mov .rdi .rbx, .mov .rax .r14,
    .free, .pop .rbx, .pop .r14, .jmpReg .rax]

/-- The end of an AES key's glue: it drops the implementation that the byte at
`off` says the key is. The drops before it wiped that byte to the one with none. -/
def fallback (vpaes : String) (off : Nat := 0) : List Op :=
  [.tag off, .test, .je (.here 0), .cmpTag 1, .jne (.here 1),
   .add .rbx (off + 16), .mov .rdi .rbx, .pop .rbx, .jmpGot (dropOf vpaes 0).name,
   .label 0, .pop .rbx, .ret,
   .label 1, .add .rbx (off + 8), .mov .rdi .rbx, .pop .rbx, .jmpGot (dropOf "rind::low::x86_64::aes_nohw::NohwKey" 0).name]

def aes (outer vpaes : String) : Fun where
  name := "drop_aes"
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf outer 0).name] ++ fallback vpaes

/-- The glue of an AES mode's key, which calls the mode's own drop first. -/
def aesMode (mode outer inner vpaes : String) : Fun where
  name := "drop_aes_" ++ mode
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf outer 0).name, .mov .rdi .rbx, .callGot (dropOf inner 0).name] ++
    fallback vpaes

/-- The glue rustc shares between RSA's key types: the key's own drop, a wipe of
each of its nine other numbers, and the drop of its values for `vpmadd52`. -/
def rsaGlue : Fun where
  name := "_RINvNtC4core3ptr9drop_glueNtNtNtC4rind4high3rsa10SigningKeyEC9drop_glue"
  body := [.push .r14, .push .rbx, .push .rax, .mov .rbx .rdi, .callGot (dropOf "rind::mid::rsa_priv::RsaPrivateKey" 0).name,
      .lea .rdi .rbx 2072, .loadGot .r14 zeroName, .imm .rsi 520, .callReg .r14] ++
    ([(2592, 520), (3112, 1032), (4144, 520), (4664, 520), (5184, 520), (5704, 520), (6224, 520), (6744, 520)].flatMap
      fun (off, n) => [.lea .rdi .rbx off, .imm .rsi n, .callReg .r14]) ++
    [.add .rbx 7296, .mov .rdi .rbx, .free, .pop .rbx, .pop .r14, .jmpGot (dropOf "rind::low::x86_64::rsa_ifma::IfmaCrt" 0).name]

/-- An RSA key type's glue, which calls `outer`'s drop first. -/
def rsa (entry outer : String) : Fun where
  name := "drop_rsa_" ++ entry
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf outer 0).name, .mov .rdi .rbx, .pop .rbx, .jmp (.sym rsaGlue.name)]

/-- An RSA private key's own drop: wipes of `p0`, `q0` and the primes' bit
lengths, then of its public key, each with `zero_bytes` inlined. The branches from the first
three wipes to their calls of `detect_once` are too long for eight bits. -/
def rsaPrivate : Fun where
  name := (dropOf "rind::mid::rsa_priv::RsaPrivateKey" 0).name
  body :=
    let away (k : Nat) : Target := if k < 3 then .far (4 * k) else .here (4 * k)
    let back (k : Nat) : Target := if k < 3 then .far (4 * k + 1) else .here (4 * k + 1)
    [.push .rbx, .mov .rbx .rdi] ++
    ([0, 1, 2, 3].flatMap fun k =>
      [.load features, .test, .je (away k), .label (4 * k + 1), .lea .rdi .rbx (7264 + 8 * k), .not, .imm .rsi 8,
       .mask 0x1003d0, .jne (.here (4 * k + 2)), .call avx2, .jmp (.here (4 * k + 3)), .label (4 * k + 2), .call sse2,
       .label (4 * k + 3)]) ++
    [.load features, .test, .je (away 4), .label 17, .not, .imm .rsi 2072, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 18),
     .pop .rbx, .jmp (.sym avx2), .label 18, .pop .rbx, .jmp (.sym sse2)] ++
    ([0, 1, 2, 3, 4].flatMap fun k => [.label (4 * k), .call detect, .jmp (back k)])

/-- The accessor of a `rind::KeyPair` variant: the address of the payload at
`off` where the first byte is `k`, or null. -/
def accessor (variant : String) (k : BitVec 8) (off : Nat) : Fun where
  name := "variant_key_pair_" ++ variant
  body := [.zero, .cmp .rdi 0 k, .lea .rcx .rdi off, .cmove, .ret]

/-! ## Drops that free -/

/-- Pops the registers a function keeps, latest first, past the quadword it pushed to align the stack. -/
def pops (regs : List Reg64) (pad : Bool := true) : List Op := (if pad then [.free] else []) ++ regs.map .pop

/-- `%rsi` and `%rdx` as the `size` and alignment of the block to free. -/
def layout (size al : Nat) : List Op := [.imm .rsi (.ofNat 32 size), .imm .rdx (.ofNat 32 al)]

/-- Goes to `out` if the quadword `off` past `%rbx`, which it loads, is zero. -/
def loads (r : Reg64) (off : Nat) (out : Op) : List Op := [.get r .rbx off, .testq r, out]

/-- The drop of an Argon2 secret or a PKCS#8 document: what its own drop left,
which is nothing, is freed again. -/
def boxedBytes (entry ty : String) : Fun where
  name := "drop_" ++ entry
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf ty 0).name] ++ loads .rdi 0 (.je (.here 0)) ++
    loads .rsi 8 (.je (.here 0)) ++ [.imm .rdx 1, .pop .rbx, .jmpGot dealloc, .label 0, .pop .rbx, .ret]

/-- An HPKE context's glue: its own drop, its key's and its exporter's two. -/
def hpke (entry ty : String) : Fun where
  name := "drop_hpke_" ++ entry
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf ("rind::high::hpke::" ++ ty) 0).name, .mov .rdi .rbx,
    .callGot (dropOf "rind::aead::Inner" 0).name, .add .rbx 960, .mov .rdi .rbx,
    .callGot (dropOf "rind::high::hpke::Exporter" 0).name, .mov .rdi .rbx, .pop .rbx,
    .jmpGot (dropOf "rind::high::hmac::Keyed" 0).name]

def expansion (set : String) : String := "<rind::mid::mldsa::PublicKey<rind::mid::mldsa::MlDsa" ++ set ++ ">>::free_expansion"
def polysFree : String := "<rind::mid::mldsa::Polys>::free"

/-- Goes to `out` if an ML-DSA key pair has no polynomials at `off`, and else readies them to be freed. -/
def matrix (off out : Nat) : List Op :=
  loads .rdi off (.je (.here out)) ++ loads .rsi (off + 8) (.je (.here out)) ++ [.shl .rsi, .imm .rdx 32]

/-- `free_expansion`, which also resets the pointer and the flag after it. -/
def freeExpansion (set : String) (off : Nat) : Fun where
  name := expansion set
  body := [.push .rbx, .mov .rbx .rdi, .get .rdi .rdi off, .testq .rdi, .je (.here 0)] ++ loads .rsi (off + 8) (.je (.here 0)) ++
    [.shl .rsi, .imm .rdx 32, .callGot dealloc, .label 0, .clear .rbx off, .clear32 .rbx (off + 16), .pop .rbx, .ret]

/-- An ML-DSA key pair's drop of itself at `%rbx`, `pub` and `priv` bytes, but for the block of its public matrix. -/
def mlDsaDrop (set : String) (pub priv : Nat) (out : Nat := 0) : List Op :=
  [.callGot (expansion set), .loadGot .r15 zeroName, .imm .rsi (.ofNat 32 pub), .mov .rdi .rbx, .callReg .r15,
   .lea .r14 .rbx pub, .lea .rdi .rbx (pub + priv - 56), .callGot polysFree, .imm .rsi (.ofNat 32 priv), .mov .rdi .r14,
   .callReg .r15] ++ matrix (pub - 24) out

def mlDsaPair (set : String) (pub priv : Nat) : Fun where
  name := "drop_ml_dsa_key_pair_" ++ set
  body := [.push .r15, .push .r14, .push .rbx, .mov .rbx .rdi] ++ mlDsaDrop set pub priv ++ pops [.rbx, .r14, .r15] (pad := false) ++
    [.jmpGot dealloc, .label 0] ++ pops [.rbx, .r14, .r15] (pad := false) ++ [.ret]

/-- The same of one in a block, which it frees. -/
def mlDsaBoxed (set : String) (pub priv : Nat) : Fun where
  name := "drop_boxed_ml_dsa_" ++ set
  body := [.push .r15, .push .r14, .push .rbx, .get .rbx .rdi 0, .mov .rdi .rbx] ++ mlDsaDrop set pub priv ++
    [.callGot dealloc, .label 0] ++ layout (pub + priv) 8 ++ [.mov .rdi .rbx] ++ pops [.rbx, .r14, .r15] (pad := false) ++
    [.jmpGot dealloc]

/-- The decoded polynomials of an ML-KEM key: the two parts wiped, in order, and the block's size. -/
structure Kem where
  first : Nat × Nat
  second : Nat × Nat
  size : Nat

def kem512 : Kem := ⟨(2048, 1024), (0, 2048), 3072⟩
def kem768 : Kem := ⟨(0, 1536), (1536, 4608), 6144⟩
def kem1024 : Kem := ⟨(8192, 2048), (0, 8192), 10240⟩

/-- Wipes and frees the block at `%r`, with the wipe's address in `%f`. -/
def Kem.clear (k : Kem) (r f : Reg64) : List Op :=
  let part (off n : Nat) (load : List Op) : List Op :=
    (if off = 0 then [] else [.lea .rdi r off]) ++ load ++ [.imm .rsi (.ofNat 32 n)] ++ (if off = 0 then [.mov .rdi r] else []) ++
      [.callReg f]
  part k.first.1 k.first.2 [.loadGot f zeroName] ++ part k.second.1 k.second.2 [] ++ layout k.size 32 ++
    [.mov .rdi r, .callGot dealloc]

/-- The same of the block at `off` past `%rbx`, if there is one. -/
def Kem.lose (k : Kem) (off out : Nat) : List Op :=
  [.get .r15 .rbx off, .clear .rbx off, .testq .r15, .je (.here out)] ++ k.clear .r15 .r12 ++ [.label out]

/-- Frees what `lose` left there, which is nothing. -/
def Kem.again (k : Kem) (off out : Nat) : List Op :=
  loads .rdi off (.je (.here out)) ++ layout k.size 32 ++ [.callGot dealloc, .label out]
def Kem.last (k : Kem) (off out : Nat) (pops : List Op) : List Op :=
  loads .rdi off (.je (.here out)) ++ layout k.size 32 ++ pops ++ [.jmpGot dealloc, .label out] ++ pops ++ [.ret]

/-- A call of the wipe of the `n` bytes at `%r`. -/
def wipeAt (r : Reg64) (n : Nat) : List Op := [.imm .rsi (.ofNat 32 n), .mov .rdi r, .callGot zeroName]

/-- An ML-KEM decapsulation key's glue: its seed, its own polynomials and
bytes, and its encapsulation key's, `ek` bytes at `off`. -/
def Kem.decaps (k : Kem) (set : String) (off ek : Nat) : Fun where
  name := "drop_kem_decapsulation_key_" ++ set
  body := [.push .r15, .push .r14, .push .r12, .push .rbx, .push .rax, .mov .rbx .rdi, .imm .rsi 72, .callGot zeroName,
      .lea .r14 .rbx 72] ++ k.lose (off - 16) 0 ++ wipeAt .r14 (off - 72) ++ k.again (off - 16) 1 ++ [.lea .r14 .rbx off] ++
    k.lose (off + ek - 16) 2 ++ wipeAt .r14 ek ++ k.last (off + ek - 16) 3 (pops [.rbx, .r12, .r14, .r15])

def Kem.encaps (k : Kem) (set : String) (ek : Nat) : Fun where
  name := "drop_kem_encapsulation_key_" ++ set
  body := [.push .r15, .push .r14, .push .rbx, .mov .rbx .rdi, .get .r14 .rdi (ek - 16), .clear .rdi (ek - 16), .testq .r14,
      .je (.here 0)] ++ k.clear .r14 .r15 ++ [.label 0] ++ wipeAt .rbx ek ++
    k.last (ek - 16) 1 (pops [.rbx, .r14, .r15] (pad := false))

def mlKem (set : String) : String := "rind::mid::mlkem::MlKem" ++ set
def xwing : String := "rind::high::kem::XWing"
def xwingDecoded : String := "<" ++ xwing ++ " as rind::high::kem::Algorithm>::free_decoded"

/-- X-Wing's keys, whose ML-KEM-768 encapsulation key is 1,248 bytes into each. -/
def xwingKeys : List Fun :=
  [{ name := "<rind::mid::xwing::DecapKey as core::ops::drop::Drop>::drop",
     body := [.push .rbx, .mov .rbx .rdi, .add .rdi 1248,
       .call "<rind::mid::mlkem::EncapKey<rind::mid::mlkem::MlKem768>>::free_decoded", .load features, .test,
       .je (.here 2), .label 0, .not, .imm .rsi 2480, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 1), .pop .rbx,
       .jmp (.sym avx2), .label 1, .pop .rbx, .jmp (.sym sse2), .label 2, .call detect, .jmp (.here 0)] },
   { name := xwingDecoded,
     body := [.add .rdi 1248, .jmp (.sym "<rind::mid::mlkem::EncapKey<rind::mid::mlkem::MlKem768>>::free_decoded")] },
   { name := "drop_kem_encapsulation_key_xwing",
     body := [.push .rbx, .mov .rbx .rdi, .callGot xwingDecoded] ++ wipeAt .rbx 2480 ++
       kem768.last 2464 0 [.pop .rbx] },
   { name := "drop_kem_decapsulation_key_xwing",
     body := [.push .r15, .push .r14, .push .r12, .push .rbx, .push .rax, .mov .rbx .rdi, .imm .rsi 40, .callGot zeroName,
         .lea .rdi .rbx 40, .callGot (dropOf "rind::mid::xwing::DecapKey" 0).name, .lea .r14 .rbx 104] ++ kem768.lose 2504 0 ++
       wipeAt .r14 2416 ++ kem768.again 2504 1 ++ [.lea .r14 .rbx 2520, .mov .rdi .r14, .callGot xwingDecoded] ++
       wipeAt .r14 2480 ++ kem768.last 4984 2 (pops [.rbx, .r12, .r14, .r15]) }]

/-- Every function that the boxes' `free`s reach but the wipes, `detect_once` and `__rust_dealloc`. -/
def boxCode : List Fun :=
  [{ name := "box_decapsulation_key_ml_kem1024",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 0), .mov .rdi .rbx,
       .call "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem1024>>", .imm .rsi 4872,
       .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 0, .pop .rbx, .ret] },
   { name := "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem1024>>",
     body := [.push .r14, .push .rbx, .push .rax, .mov .rbx .rdi, .load features, .test, .je (.far 8), .label 0, .not,
       .imm .rsi 72, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2,
       .label 2, .lea .rdi .rbx 72,
       .call "<rind::mid::mlkem::DecapKey<rind::mid::mlkem::MlKem1024> as core::ops::drop::Drop>::drop",
       .get .rdi .rbx 3240, .testq .rdi, .je (.here 3), .imm .rsi 10240, .imm .rdx 32, .callGot dealloc, .label 3,
       .lea .r14 .rbx 3256, .mov .rdi .r14,
       .call "<rind::mid::mlkem::MlKem1024 as rind::high::kem::Algorithm>::free_decoded", .load features, .test,
       .je (.here 9), .label 4, .not, .imm .rsi 1616, .mov .rdi .r14, .mask 0x1003d0, .jne (.here 6), .call avx2,
       .get .rdi .rbx 4856, .testq .rdi, .je (.here 7), .label 5, .imm .rsi 10240, .imm .rdx 32, .free, .pop .rbx,
       .pop .r14, .jmpGot dealloc, .label 6, .call sse2, .get .rdi .rbx 4856, .testq .rdi, .jne (.here 5), .label 7,
       .free, .pop .rbx, .pop .r14, .ret, .label 8, .call detect, .jmp (.far 0), .label 9, .call detect,
       .jmp (.here 4)] },
   { name := "<rind::mid::mlkem::DecapKey<rind::mid::mlkem::MlKem1024> as core::ops::drop::Drop>::drop",
     body := [.push .r14, .push .rbx, .push .rax, .get .rbx .rdi 3168, .clear .rdi 3168, .testq .rbx, .je (.here 6),
       .load features, .test, .je (.far 10), .label 0, .mov .r14 .rdi, .lea .rdi .rbx 8192, .not, .imm .rsi 2048,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .load features,
       .test, .je (.here 11), .label 3, .not, .imm .rsi 8192, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 4),
       .call avx2, .jmp (.here 5), .label 4, .call sse2, .label 5, .imm .rsi 10240, .imm .rdx 32, .mov .rdi .rbx,
       .callGot dealloc, .mov .rdi .r14, .label 6, .load features, .test, .je (.here 9), .label 7, .not,
       .imm .rsi 3184, .free, .mask 0x1003d0, .jne (.here 8), .pop .rbx, .pop .r14, .jmp (.sym avx2), .label 8,
       .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 9, .mov .rbx .rdi, .call detect, .mov .rdi .rbx, .jmp (.here 7),
       .label 10, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.far 0), .label 11, .call detect, .jmp (.far 3)] },
   { name := "<rind::mid::mlkem::MlKem1024 as rind::high::kem::Algorithm>::free_decoded",
     body := [.push .rbx, .get .rbx .rdi 1600, .clear .rdi 1600, .testq .rbx, .je (.here 1), .load features, .test,
       .je (.here 7), .label 0, .lea .rdi .rbx 8192, .not, .imm .rsi 2048, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .jmp (.here 3), .label 1, .pop .rbx, .ret, .label 2, .call sse2, .label 3, .load features, .test,
       .je (.here 8), .label 4, .not, .imm .rsi 8192, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 5), .call avx2,
       .jmp (.here 6), .label 5, .call sse2, .label 6, .imm .rsi 10240, .imm .rdx 32, .mov .rdi .rbx, .pop .rbx,
       .jmpGot dealloc, .label 7, .call detect, .jmp (.here 0), .label 8, .call detect, .jmp (.here 4)] },
   { name := "box_decapsulation_key_ml_kem512",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 0), .mov .rdi .rbx,
       .call "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem512>>", .imm .rsi 2568,
       .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 0, .pop .rbx, .ret] },
   { name := "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem512>>",
     body := [.push .r14, .push .rbx, .push .rax, .mov .rbx .rdi, .load features, .test, .je (.far 8), .label 0, .not,
       .imm .rsi 72, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2,
       .label 2, .lea .rdi .rbx 72,
       .call "<rind::mid::mlkem::DecapKey<rind::mid::mlkem::MlKem512> as core::ops::drop::Drop>::drop",
       .get .rdi .rbx 1704, .testq .rdi, .je (.here 3), .imm .rsi 3072, .imm .rdx 32, .callGot dealloc, .label 3,
       .lea .r14 .rbx 1720, .mov .rdi .r14,
       .call "<rind::mid::mlkem::MlKem512 as rind::high::kem::Algorithm>::free_decoded", .load features, .test,
       .je (.here 9), .label 4, .not, .imm .rsi 848, .mov .rdi .r14, .mask 0x1003d0, .jne (.here 6), .call avx2,
       .get .rdi .rbx 2552, .testq .rdi, .je (.here 7), .label 5, .imm .rsi 3072, .imm .rdx 32, .free, .pop .rbx,
       .pop .r14, .jmpGot dealloc, .label 6, .call sse2, .get .rdi .rbx 2552, .testq .rdi, .jne (.here 5), .label 7,
       .free, .pop .rbx, .pop .r14, .ret, .label 8, .call detect, .jmp (.far 0), .label 9, .call detect,
       .jmp (.here 4)] },
   { name := "<rind::mid::mlkem::DecapKey<rind::mid::mlkem::MlKem512> as core::ops::drop::Drop>::drop",
     body := [.push .r14, .push .rbx, .push .rax, .get .rbx .rdi 1632, .clear .rdi 1632, .testq .rbx, .je (.here 6),
       .load features, .test, .je (.far 10), .label 0, .mov .r14 .rdi, .lea .rdi .rbx 2048, .not, .imm .rsi 1024,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .load features,
       .test, .je (.here 11), .label 3, .not, .imm .rsi 2048, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 4),
       .call avx2, .jmp (.here 5), .label 4, .call sse2, .label 5, .imm .rsi 3072, .imm .rdx 32, .mov .rdi .rbx,
       .callGot dealloc, .mov .rdi .r14, .label 6, .load features, .test, .je (.here 9), .label 7, .not,
       .imm .rsi 1648, .free, .mask 0x1003d0, .jne (.here 8), .pop .rbx, .pop .r14, .jmp (.sym avx2), .label 8,
       .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 9, .mov .rbx .rdi, .call detect, .mov .rdi .rbx, .jmp (.here 7),
       .label 10, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.far 0), .label 11, .call detect, .jmp (.far 3)] },
   { name := "<rind::mid::mlkem::MlKem512 as rind::high::kem::Algorithm>::free_decoded",
     body := [.push .rbx, .get .rbx .rdi 832, .clear .rdi 832, .testq .rbx, .je (.here 1), .load features, .test,
       .je (.here 7), .label 0, .lea .rdi .rbx 2048, .not, .imm .rsi 1024, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .jmp (.here 3), .label 1, .pop .rbx, .ret, .label 2, .call sse2, .label 3, .load features, .test,
       .je (.here 8), .label 4, .not, .imm .rsi 2048, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 5), .call avx2,
       .jmp (.here 6), .label 5, .call sse2, .label 6, .imm .rsi 3072, .imm .rdx 32, .mov .rdi .rbx, .pop .rbx,
       .jmpGot dealloc, .label 7, .call detect, .jmp (.here 0), .label 8, .call detect, .jmp (.here 4)] },
   { name := "box_decapsulation_key_ml_kem768",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 0), .mov .rdi .rbx,
       .call "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem768>>", .imm .rsi 3720,
       .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 0, .pop .rbx, .ret] },
   { name := "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem768>>",
     body := [.push .r14, .push .rbx, .push .rax, .mov .rbx .rdi, .load features, .test, .je (.far 8), .label 0, .not,
       .imm .rsi 72, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2,
       .label 2, .lea .rdi .rbx 72,
       .call "<rind::mid::mlkem::DecapKey<rind::mid::mlkem::MlKem768> as core::ops::drop::Drop>::drop",
       .get .rdi .rbx 2472, .testq .rdi, .je (.here 3), .imm .rsi 6144, .imm .rdx 32, .callGot dealloc, .label 3,
       .lea .r14 .rbx 2488, .mov .rdi .r14,
       .call "<rind::mid::mlkem::MlKem768 as rind::high::kem::Algorithm>::free_decoded", .load features, .test,
       .je (.here 9), .label 4, .not, .imm .rsi 1232, .mov .rdi .r14, .mask 0x1003d0, .jne (.here 6), .call avx2,
       .get .rdi .rbx 3704, .testq .rdi, .je (.here 7), .label 5, .imm .rsi 6144, .imm .rdx 32, .free, .pop .rbx,
       .pop .r14, .jmpGot dealloc, .label 6, .call sse2, .get .rdi .rbx 3704, .testq .rdi, .jne (.here 5), .label 7,
       .free, .pop .rbx, .pop .r14, .ret, .label 8, .call detect, .jmp (.far 0), .label 9, .call detect,
       .jmp (.here 4)] },
   { name := "<rind::mid::mlkem::DecapKey<rind::mid::mlkem::MlKem768> as core::ops::drop::Drop>::drop",
     body := [.push .r14, .push .rbx, .push .rax, .get .rbx .rdi 2400, .clear .rdi 2400, .testq .rbx, .je (.here 6),
       .load features, .test, .je (.far 10), .label 0, .mov .r14 .rdi, .not, .imm .rsi 1536, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .load features,
       .test, .je (.far 11), .label 3, .lea .rdi .rbx 1536, .not, .imm .rsi 4608, .mask 0x1003d0, .jne (.here 4),
       .call avx2, .jmp (.here 5), .label 4, .call sse2, .label 5, .imm .rsi 6144, .imm .rdx 32, .mov .rdi .rbx,
       .callGot dealloc, .mov .rdi .r14, .label 6, .load features, .test, .je (.here 9), .label 7, .not,
       .imm .rsi 2416, .free, .mask 0x1003d0, .jne (.here 8), .pop .rbx, .pop .r14, .jmp (.sym avx2), .label 8,
       .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 9, .mov .rbx .rdi, .call detect, .mov .rdi .rbx, .jmp (.here 7),
       .label 10, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.far 0), .label 11, .call detect, .jmp (.far 3)] },
   { name := "<rind::mid::mlkem::MlKem768 as rind::high::kem::Algorithm>::free_decoded",
     body := [.push .rbx, .get .rbx .rdi 1216, .clear .rdi 1216, .testq .rbx, .je (.here 1), .load features, .test,
       .je (.here 7), .label 0, .not, .imm .rsi 1536, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .jmp (.here 3), .label 1, .pop .rbx, .ret, .label 2, .call sse2, .label 3, .load features, .test,
       .je (.here 8), .label 4, .lea .rdi .rbx 1536, .not, .imm .rsi 4608, .mask 0x1003d0, .jne (.here 5), .call avx2,
       .jmp (.here 6), .label 5, .call sse2, .label 6, .imm .rsi 6144, .imm .rdx 32, .mov .rdi .rbx, .pop .rbx,
       .jmpGot dealloc, .label 7, .call detect, .jmp (.here 0), .label 8, .call detect, .jmp (.here 4)] },
   { name := "box_decapsulation_key_xwing",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 0), .mov .rdi .rbx,
       .call "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::high::kem::XWing>>", .imm .rsi 5000,
       .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 0, .pop .rbx, .ret] },
   { name := "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::high::kem::XWing>>",
     body := [.push .rbx, .mov .rbx .rdi, .load features, .test, .je (.far 11), .label 0, .not, .imm .rsi 40, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2,
       .lea .rdi .rbx 1288, .call "<rind::mid::mlkem::EncapKey<rind::mid::mlkem::MlKem768>>::free_decoded",
       .load features, .test, .je (.far 12), .label 3, .lea .rdi .rbx 40, .not, .imm .rsi 2480, .mask 0x1003d0,
       .jne (.here 4), .call avx2, .jmp (.here 5), .label 4, .call sse2, .label 5, .lea .rdi .rbx 104,
       .call "<rind::mid::mlkem::DecapKey<rind::mid::mlkem::MlKem768> as core::ops::drop::Drop>::drop",
       .get .rdi .rbx 2504, .testq .rdi, .je (.here 6), .imm .rsi 6144, .imm .rdx 32, .callGot dealloc, .label 6,
       .lea .rdi .rbx 3768, .call "<rind::mid::mlkem::EncapKey<rind::mid::mlkem::MlKem768>>::free_decoded",
       .load features, .test, .je (.here 13), .label 7, .lea .rdi .rbx 2520, .not, .imm .rsi 2480, .mask 0x1003d0,
       .jne (.here 9), .call avx2, .get .rdi .rbx 4984, .testq .rdi, .je (.here 10), .label 8, .imm .rsi 6144,
       .imm .rdx 32, .pop .rbx, .jmpGot dealloc, .label 9, .call sse2, .get .rdi .rbx 4984, .testq .rdi,
       .jne (.here 8), .label 10, .pop .rbx, .ret, .label 11, .call detect, .jmp (.far 0), .label 12, .call detect,
       .jmp (.far 3), .label 13, .call detect, .jmp (.here 7)] },
   { name := "<rind::mid::mlkem::EncapKey<rind::mid::mlkem::MlKem768>>::free_decoded",
     body := [.push .rbx, .get .rbx .rdi 1216, .clear .rdi 1216, .testq .rbx, .je (.here 1), .load features, .test,
       .je (.here 7), .label 0, .not, .imm .rsi 1536, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .jmp (.here 3), .label 1, .pop .rbx, .ret, .label 2, .call sse2, .label 3, .load features, .test,
       .je (.here 8), .label 4, .lea .rdi .rbx 1536, .not, .imm .rsi 4608, .mask 0x1003d0, .jne (.here 5), .call avx2,
       .jmp (.here 6), .label 5, .call sse2, .label 6, .imm .rsi 6144, .imm .rdx 32, .mov .rdi .rbx, .pop .rbx,
       .jmpGot dealloc, .label 7, .call detect, .jmp (.here 0), .label 8, .call detect, .jmp (.here 4)] },
   { name := "box_encapsulation_key_ml_kem1024",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 1), .mov .rdi .rbx,
       .call "<rind::mid::mlkem::MlKem1024 as rind::high::kem::Algorithm>::free_decoded", .load features, .test,
       .je (.here 5), .label 0, .not, .imm .rsi 1616, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .get .rdi .rbx 1600, .testq .rdi, .jne (.here 3), .jmp (.here 4), .label 1, .pop .rbx, .ret, .label 2,
       .call sse2, .get .rdi .rbx 1600, .testq .rdi, .je (.here 4), .label 3, .imm .rsi 10240, .imm .rdx 32,
       .callGot dealloc, .label 4, .imm .rsi 1616, .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 5,
       .call detect, .jmp (.here 0)] },
   { name := "box_encapsulation_key_ml_kem512",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 1), .mov .rdi .rbx,
       .call "<rind::mid::mlkem::MlKem512 as rind::high::kem::Algorithm>::free_decoded", .load features, .test,
       .je (.here 5), .label 0, .not, .imm .rsi 848, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .get .rdi .rbx 832, .testq .rdi, .jne (.here 3), .jmp (.here 4), .label 1, .pop .rbx, .ret, .label 2,
       .call sse2, .get .rdi .rbx 832, .testq .rdi, .je (.here 4), .label 3, .imm .rsi 3072, .imm .rdx 32,
       .callGot dealloc, .label 4, .imm .rsi 848, .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 5,
       .call detect, .jmp (.here 0)] },
   { name := "box_encapsulation_key_ml_kem768",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 1), .mov .rdi .rbx,
       .call "<rind::mid::mlkem::MlKem768 as rind::high::kem::Algorithm>::free_decoded", .load features, .test,
       .je (.here 5), .label 0, .not, .imm .rsi 1232, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .get .rdi .rbx 1216, .testq .rdi, .jne (.here 3), .jmp (.here 4), .label 1, .pop .rbx, .ret, .label 2,
       .call sse2, .get .rdi .rbx 1216, .testq .rdi, .je (.here 4), .label 3, .imm .rsi 6144, .imm .rdx 32,
       .callGot dealloc, .label 4, .imm .rsi 1232, .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 5,
       .call detect, .jmp (.here 0)] },
   { name := "box_encapsulation_key_xwing",
     body := [.push .rbx, .get .rbx .rdi 0, .clear .rdi 0, .testq .rbx, .je (.here 1), .lea .rdi .rbx 1248,
       .call "<rind::mid::mlkem::EncapKey<rind::mid::mlkem::MlKem768>>::free_decoded", .load features, .test,
       .je (.here 5), .label 0, .not, .imm .rsi 2480, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 2), .call avx2,
       .get .rdi .rbx 2464, .testq .rdi, .jne (.here 3), .jmp (.here 4), .label 1, .pop .rbx, .ret, .label 2,
       .call sse2, .get .rdi .rbx 2464, .testq .rdi, .je (.here 4), .label 3, .imm .rsi 6144, .imm .rdx 32,
       .callGot dealloc, .label 4, .imm .rsi 2480, .imm .rdx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot dealloc, .label 5,
       .call detect, .jmp (.here 0)] }]

/-- A certificate, and the symbol it is of. -/
structure Entry where
  glue : String
  symbol : String

/-- The exported entries of `admin/drop-glue.rs` proven here, and the `free`s
that HPKE's key tables point to, of an 8-byte box of a key. -/
def entries : List Entry :=
  (["aes", "aes_cbc_decrypting_key", "aes_cbc_encrypting_key", "aes_ctr", "ed25519", "hpke_exporter",
    "pbkdf2_secret", "quic_header_protection_key", "rsa_decrypting_key", "rsa_key_pair",
    "slh_dsa_sha2_128f", "slh_dsa_sha2_192f", "slh_dsa_sha2_256f",
    "slh_dsa_shake128f", "slh_dsa_shake192f", "slh_dsa_shake256f",
    "aead_randomized_nonce_key", "aead_sealer", "aes_kek", "agreement_scalar", "chacha20",
    "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "hkdf_prk", "hkdf_salt", "hmac",
    "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
    "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024", "kem_message",
    "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
    "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
    "private", "sec1", "secret",
    "aead_key", "gcm_key", "hpke_recipient", "hpke_sender", "argon2_secret", "pkcs8",
    "ml_dsa_key_pair_44", "ml_dsa_key_pair_65", "ml_dsa_key_pair_87",
    "boxed_ml_dsa_44", "boxed_ml_dsa_65", "boxed_ml_dsa_87", "boxed_rsa_key_pair",
    "kem_encapsulation_key_512", "kem_encapsulation_key_768", "kem_encapsulation_key_1024", "kem_encapsulation_key_xwing",
    "kem_decapsulation_key_512", "kem_decapsulation_key_768", "kem_decapsulation_key_1024",
    "kem_decapsulation_key_xwing"].map fun e => ⟨e, "drop_" ++ e⟩) ++
  ["box_encapsulation_key_ml_kem512", "box_encapsulation_key_ml_kem768", "box_encapsulation_key_ml_kem1024",
   "box_encapsulation_key_xwing", "box_decapsulation_key_ml_kem512", "box_decapsulation_key_ml_kem768",
   "box_decapsulation_key_ml_kem1024", "box_decapsulation_key_xwing"].map fun e => ⟨e, e⟩

/-- What the value of an entry is. An AES-GCM key has a block of powers where
its first byte is zero, byte 448 is 5 and byte 384 is not zero. -/
def shape (e : String) (size : Nat) : Shape :=
  { size
    blocks := blocks [{ base := [392], size := .const 1088, align := 64
                        tags := [{ off := 0, k := 0, is := true }, { off := 448, k := 5, is := true },
                          { off := 384, k := 0, is := false }] }] 12528 e }

/-- Those entries, every function they reach but the wipes, `detect_once` and
`__rust_dealloc`, and the enums' accessors. -/
def code : List Fun :=
  [aes "rind::low::x86_64::aes::AesKey" "rind::low::x86_64::vpaes_x86_64::VpaesKey",
   aesMode "cbc_decrypting_key" "rind::mid::aes_cbc::AesCbcDecryptingKey" "rind::low::x86_64::aes::AesDecKey"
     "rind::low::x86_64::vpaes_x86_64::VpaesDecKey",
   aesMode "cbc_encrypting_key" "rind::mid::aes_cbc::AesCbcEncryptingKey" "rind::low::x86_64::aes::AesKey"
     "rind::low::x86_64::vpaes_x86_64::VpaesKey",
   aesMode "ctr" "rind::mid::aes::AesCtr" "rind::low::x86_64::aes::AesKey" "rind::low::x86_64::vpaes_x86_64::VpaesKey",
   twice "ed25519" "rind::high::signature::ed25519::KeyPair" "rind::mid::ed25519::SigningKey",
   twice "hpke_exporter" "rind::high::hpke::Exporter" "rind::high::hmac::Keyed",
   { name := "drop_pbkdf2_secret",
     body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf "rind::high::pbkdf2::Secret" 0).name, .cmp .rbx 0 0, .je (.here 0),
       .pop .rbx, .ret,
       .label 0, .add .rbx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot (dropOf "rind::high::hmac::Keyed" 0).name] },
   { name := "drop_quic_header_protection_key",
     body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf "rind::aead::quic::Key" 0).name, .cmp .rbx 0 0, .je (.here 2),
       .add .rbx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot (dropOf "rind::mid::chacha20::ChaCha20" 0).name,
       .label 2, .lea .rdi .rbx 16, .callGot (dropOf "rind::low::x86_64::aes::AesKey" 0).name] ++
       fallback "rind::low::x86_64::vpaes_x86_64::VpaesKey" 16 },
   rsa "decrypting_key" "rind::high::oaep::DecryptingKey",
   rsa "key_pair" "rind::high::signature::rsa::KeyPair",
   rsaGlue,
   rsaPrivate,
   slh "sha2_128f" 32,
   slh "sha2_192f" 48,
   slh "sha2_256f" 64,
   slh "shake128f" 32,
   slh "shake192f" 48,
   slh "shake256f" 64,
   viaDrop "drop_aead_randomized_nonce_key" "rind::mid::xchacha20poly1305::XChaCha20Poly1305",
   viaDrop "drop_aead_sealer" "rind::aead::Sealer",
   viaDrop "drop_aes_kek" "rind::mid::aes_kw::AesKek",
   viaDrop "drop_agreement_scalar" "rind::high::agreement::Scalar",
   viaDrop "drop_chacha20" "rind::mid::chacha20::ChaCha20",
   viaDrop "drop_ecdsa_key_pair" "rind::high::signature::ecdsa::KeyPair",
   viaDrop "drop_ecdsa_scalar" "rind::high::signature::ecdsa::Scalar",
   viaDrop "drop_ed25519_seed" "rind::high::signature::ed25519::Seed",
   viaDrop "drop_hkdf_prk" "rind::high::hmac::Keyed",
   viaDrop "drop_hkdf_salt" "rind::high::hmac::Keyed",
   viaDrop "drop_hmac" "rind::high::hmac::Keyed",
   viaDrop "drop_hmac_context" "rind::high::hmac::Context",
   viaDrop "drop_hpke_private_key_bytes" "rind::high::hpke::PrivateKeyBytes",
   viaWipe "drop_kem_decapsulation_key_bytes_512" 1632,
   viaWipe "drop_kem_decapsulation_key_bytes_768" 2400,
   viaWipe "drop_kem_decapsulation_key_bytes_1024" 3168,
   viaDrop "drop_kem_message" "rind::high::kem::Message",
   viaWipe "drop_kem_seed_1024" 64,
   viaWipe "drop_kem_seed_512" 64,
   viaWipe "drop_kem_seed_768" 64,
   viaWipe "drop_kem_seed_xwing" 32,
   viaDrop "drop_kem_shared_secret_1024" "rind::mid::mlkem::SharedSecret",
   viaDrop "drop_kem_shared_secret_512" "rind::mid::mlkem::SharedSecret",
   viaDrop "drop_kem_shared_secret_768" "rind::mid::mlkem::SharedSecret",
   viaDrop "drop_kem_shared_secret_xwing" "rind::mid::xwing::SharedSecret",
   viaDrop "drop_ml_dsa_seed" "rind::high::signature::ml_dsa::Seed",
   viaDrop "drop_private" "rind::high::agreement::PrivateKey",
   viaDrop "drop_sec1" "rind::high::signature::Sec1",
   viaDrop "drop_secret" "rind::high::agreement::SharedSecret",
   dropOf "rind::aead::Sealer" 200,
   dropOf "rind::high::agreement::PrivateKey" 240,
   dropOf "rind::high::agreement::Scalar" 80,
   dropOf "rind::high::agreement::SharedSecret" 67,
   dropOf "rind::high::hmac::Context" 384,
   dropOf "rind::high::hmac::Keyed" 160,
   dropOf "rind::high::hpke::PrivateKeyBytes" 80,
   dropOf "rind::high::kem::Message" 32,
   dropOf "rind::high::signature::Sec1" 336,
   dropOf "rind::high::signature::ecdsa::KeyPair" 2872,
   dropOf "rind::high::signature::ecdsa::Scalar" 80,
   dropOf "rind::high::signature::ed25519::Seed" 32,
   dropOf "rind::high::signature::ml_dsa::Seed" 32,
   dropOf "rind::mid::aes_kw::AesKek" 40,
   dropOf "rind::mid::chacha20::ChaCha20" 32,
   dropOf "rind::mid::mlkem::SharedSecret" 32,
   dropOf "rind::mid::xchacha20poly1305::XChaCha20Poly1305" 32,
   dropOf "rind::mid::xwing::SharedSecret" 32,
   dropOf "rind::high::hpke::Exporter" 176,
   dropOf "rind::high::pbkdf2::Secret" 168,
   dropOf "rind::aead::quic::Key" 320,
   dropAt "rind::high::oaep::DecryptingKey" 9352 3176,
   dropAt "rind::high::signature::rsa::KeyPair" 9352 3176,
   dropOf "rind::low::x86_64::rsa_ifma::IfmaCrt" 2056,
   dropAt "rind::high::signature::ed25519::KeyPair" 200 104,
   dropOf "rind::low::x86_64::aes::AesDecKey" 288,
   dropOf "rind::low::x86_64::aes::AesKey" 288,
   dropOf "rind::low::x86_64::aes_nohw::NohwKey" 248,
   dropOf "rind::low::x86_64::vpaes_x86_64::VpaesDecKey" 256,
   dropOf "rind::low::x86_64::vpaes_x86_64::VpaesKey" 256,
   dropOf "rind::mid::aes::AesCtr" 304,
   dropOf "rind::mid::aes_cbc::AesCbcDecryptingKey" 304,
   dropOf "rind::mid::aes_cbc::AesCbcEncryptingKey" 304,
   dropOf "rind::mid::ed25519::SigningKey" 200,
   zeroBytes,
   viaDrop "drop_aead_key" "rind::aead::Inner",
   viaDrop "drop_gcm_key" "rind::aead::gcm::Key",
   hpke "recipient" "Recipient",
   hpke "sender" "Sender",
   { name := "<rind::aead::Inner as core::ops::drop::Drop>::drop",
     body := [.push .r14, .push .rbx, .push .rax, .cmp .rdi 0 0, .jne (.here 3), .cmp .rdi 448 5, .jne (.here 3),
       .cmp .rdi 384 0, .je (.here 3), .get .rbx .rdi 392, .clear .rdi 392, .testq .rbx, .je (.here 3),
       .load features, .test, .je (.here 7), .label 0, .mov .r14 .rdi, .not, .imm .rsi 1088, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .imm .rsi 1088,
       .imm .rdx 64, .mov .rdi .rbx, .callGot dealloc, .mov .rdi .r14, .label 3, .load features, .test, .je (.here 6),
       .label 4, .not, .imm .rsi 896, .free, .mask 0x1003d0, .jne (.here 5), .pop .rbx, .pop .r14, .jmp (.sym avx2),
       .label 5, .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 6, .mov .rbx .rdi, .call detect, .mov .rdi .rbx,
       .jmp (.here 4), .label 7, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.here 0)] },
   { name := "<rind::aead::gcm::Key as core::ops::drop::Drop>::drop",
     body := [.push .r14, .push .rbx, .push .rax, .cmp .rdi 0 0, .jne (.here 3), .cmp .rdi 448 5, .jne (.here 3),
       .cmp .rdi 384 0, .je (.here 3), .get .rbx .rdi 392, .clear .rdi 392, .testq .rbx, .je (.here 3),
       .load features, .test, .je (.here 7), .label 0, .mov .r14 .rdi, .not, .imm .rsi 1088, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .imm .rsi 1088,
       .imm .rdx 64, .mov .rdi .rbx, .callGot dealloc, .mov .rdi .r14, .label 3, .load features, .test, .je (.here 6),
       .label 4, .not, .imm .rsi 960, .free, .mask 0x1003d0, .jne (.here 5), .pop .rbx, .pop .r14, .jmp (.sym avx2),
       .label 5, .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 6, .mov .rbx .rdi, .call detect, .mov .rdi .rbx,
       .jmp (.here 4), .label 7, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.here 0)] },
   { name := "<rind::high::hpke::Recipient as core::ops::drop::Drop>::drop",
     body := [.push .r14, .push .rbx, .push .rax, .cmp .rdi 0 0, .jne (.here 3), .cmp .rdi 448 5, .jne (.here 3),
       .cmp .rdi 384 0, .je (.here 3), .get .rbx .rdi 392, .clear .rdi 392, .testq .rbx, .je (.here 3),
       .load features, .test, .je (.here 7), .label 0, .mov .r14 .rdi, .not, .imm .rsi 1088, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .imm .rsi 1088,
       .imm .rdx 64, .mov .rdi .rbx, .callGot dealloc, .mov .rdi .r14, .label 3, .load features, .test, .je (.here 6),
       .label 4, .not, .imm .rsi 1152, .free, .mask 0x1003d0, .jne (.here 5), .pop .rbx, .pop .r14, .jmp (.sym avx2),
       .label 5, .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 6, .mov .rbx .rdi, .call detect, .mov .rdi .rbx,
       .jmp (.here 4), .label 7, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.here 0)] },
   { name := "<rind::high::hpke::Sender as core::ops::drop::Drop>::drop",
     body := [.push .r14, .push .rbx, .push .rax, .cmp .rdi 0 0, .jne (.here 3), .cmp .rdi 448 5, .jne (.here 3),
       .cmp .rdi 384 0, .je (.here 3), .get .rbx .rdi 392, .clear .rdi 392, .testq .rbx, .je (.here 3),
       .load features, .test, .je (.here 7), .label 0, .mov .r14 .rdi, .not, .imm .rsi 1088, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 1), .call avx2, .jmp (.here 2), .label 1, .call sse2, .label 2, .imm .rsi 1088,
       .imm .rdx 64, .mov .rdi .rbx, .callGot dealloc, .mov .rdi .r14, .label 3, .load features, .test, .je (.here 6),
       .label 4, .not, .imm .rsi 1152, .free, .mask 0x1003d0, .jne (.here 5), .pop .rbx, .pop .r14, .jmp (.sym avx2),
       .label 5, .pop .rbx, .pop .r14, .jmp (.sym sse2), .label 6, .mov .rbx .rdi, .call detect, .mov .rdi .rbx,
       .jmp (.here 4), .label 7, .mov .r14 .rdi, .call detect, .mov .rdi .r14, .jmp (.here 0)] },
   boxedBytes "argon2_secret" "rind::high::argon2::Secret",
   boxedBytes "pkcs8" "rind::high::signature::Pkcs8",
   { name := "<rind::high::argon2::Secret as core::ops::drop::Drop>::drop",
     body := [.push .r15, .push .r14, .push .rbx, .mov .rbx .rdi, .get .r14 .rdi 0, .get .r15 .rdi 8, .clear .rdi 0,
       .testq .r14, .je (.here 3), .load features, .test, .je (.here 7), .label 0, .not, .mov .rdi .r14,
       .mov .rsi .r15, .mask 0x1003d0, .jne (.here 1), .call avx2, .testq .r15, .jne (.here 2), .jmp (.here 3),
       .label 1, .call sse2, .testq .r15, .je (.here 3), .label 2, .imm .rdx 1, .mov .rdi .r14, .mov .rsi .r15,
       .callGot dealloc, .label 3, .load features, .test, .je (.here 6), .label 4, .not, .imm .rsi 16, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 5), .pop .rbx, .pop .r14, .pop .r15, .jmp (.sym avx2), .label 5, .pop .rbx,
       .pop .r14, .pop .r15, .jmp (.sym sse2), .label 6, .call detect, .jmp (.here 4), .label 7, .call detect,
       .jmp (.here 0)] },
   { name := "<rind::high::signature::Pkcs8 as core::ops::drop::Drop>::drop",
     body := [.push .r15, .push .r14, .push .rbx, .mov .rbx .rdi, .get .r14 .rdi 0, .get .r15 .rdi 8, .clear .rdi 0,
       .testq .r14, .je (.here 3), .load features, .test, .je (.here 7), .label 0, .not, .mov .rdi .r14,
       .mov .rsi .r15, .mask 0x1003d0, .jne (.here 1), .call avx2, .testq .r15, .jne (.here 2), .jmp (.here 3),
       .label 1, .call sse2, .testq .r15, .je (.here 3), .label 2, .imm .rdx 1, .mov .rdi .r14, .mov .rsi .r15,
       .callGot dealloc, .label 3, .load features, .test, .je (.here 6), .label 4, .not, .imm .rsi 16, .mov .rdi .rbx,
       .mask 0x1003d0, .jne (.here 5), .pop .rbx, .pop .r14, .pop .r15, .jmp (.sym avx2), .label 5, .pop .rbx,
       .pop .r14, .pop .r15, .jmp (.sym sse2), .label 6, .call detect, .jmp (.here 4), .label 7, .call detect,
       .jmp (.here 0)] },
   freeExpansion "44" 1376,
   freeExpansion "65" 2016,
   freeExpansion "87" 2656,
   { name := "<rind::mid::mldsa::Polys>::free",
     body := [.push .r15, .push .r14, .push .rbx, .get .rbx .rdi 0, .get .r15 .rdi 8, .clear .rdi 0, .testq .rbx,
       .je (.here 3), .load features, .test, .je (.here 4), .label 0, .mov .r14 .r15, .shl .r14, .not, .mov .rdi .rbx,
       .mov .rsi .r14, .mask 0x1003d0, .jne (.here 2), .call avx2, .testq .r15, .je (.here 3), .label 1, .imm .rdx 32,
       .mov .rdi .rbx, .mov .rsi .r14, .pop .rbx, .pop .r14, .pop .r15, .jmpGot dealloc, .label 2, .call sse2,
       .testq .r15, .jne (.here 1), .label 3, .pop .rbx, .pop .r14, .pop .r15, .ret, .label 4, .call detect,
       .jmp (.here 0)] },
   mlDsaPair "44" 1400 2616,
   mlDsaPair "65" 2040 4088,
   mlDsaPair "87" 2680 4952,
   mlDsaBoxed "44" 1400 2616,
   mlDsaBoxed "65" 2040 4088,
   mlDsaBoxed "87" 2680 4952,
   { name := "drop_boxed_rsa_key_pair",
     body := [.push .rbx, .get .rbx .rdi 0, .mov .rdi .rbx, .callGot (dropOf "rind::high::signature::rsa::KeyPair" 0).name,
       .mov .rdi .rbx, .call rsaGlue.name] ++ layout 12528 8 ++ [.mov .rdi .rbx, .pop .rbx, .jmpGot dealloc] }] ++
  [kem512.encaps "512" 848, kem512.decaps "512" 1720 848, kem768.encaps "768" 1232, kem768.decaps "768" 2488 1232,
   kem1024.encaps "1024" 1616, kem1024.decaps "1024" 3256 1616] ++ xwingKeys ++ boxCode ++
  [accessor "ecdsa_p256" 0 8,
   accessor "ecdsa_p384" 1 8,
   accessor "ecdsa_p521" 2 8,
   accessor "ed25519" 3 8,
   accessor "rsa" 4 8,
   accessor "ml_dsa_44" 5 8,
   accessor "ml_dsa_65" 6 8,
   accessor "ml_dsa_87" 7 8,
   accessor "slh_dsa_sha2_128s" 8 1,
   accessor "slh_dsa_sha2_128f" 9 1,
   accessor "slh_dsa_sha2_192s" 10 1,
   accessor "slh_dsa_sha2_192f" 11 1,
   accessor "slh_dsa_sha2_256s" 12 1,
   accessor "slh_dsa_sha2_256f" 13 1,
   accessor "slh_dsa_shake128s" 14 1,
   accessor "slh_dsa_shake128f" 15 1,
   accessor "slh_dsa_shake192s" 16 1,
   accessor "slh_dsa_shake192f" 17 1,
   accessor "slh_dsa_shake256s" 18 1,
   accessor "slh_dsa_shake256f" 19 1]

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : Entry) : Option (Fun × Glue) := do
  return (← code.find? (·.name == e.symbol), ← Rind.Drop.x86_64.find? (·.name == e.glue))

/-- The paths found over Kraken's instructions are exactly the certificate's. -/
theorem agrees : entries.all (fun e => (certified e).any fun (f, g) =>
    g.boxed && (explore (step code (shape e.glue g.size)) 2000 { loc := .fn f 0 }).any (found g.paths)) = true := by decide +kernel

/-- Every variant of every enum certified has an accessor whose paths find it. -/
theorem variants_agree : x86_64Enums.all (fun e => e.variants.all fun v =>
    (code.find? (·.name == e.accessor v)).any fun f =>
      (explore (step code { size := e.size }) 8 { loc := .fn f 0 }).any (v.found e)) = true := by decide +kernel

/-- No function of `code` has a jump table. -/
theorem code_plain : ∀ f ∈ code, f.tables = [] := by decide +kernel

/-- The program holds a function, wherever its layout puts it. -/
def Within (p : Program) (part : Program) : Prop := ∃ k : Nat, ∀ (i : Nat) d, part[i]? = some d → p[k + i]? = some d

/-- The program is linked from the release glue, both wipes, and a
`detect_once` and a `__rust_dealloc` that meet their contracts. -/
structure Holds (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) : Prop where
  glue : ∀ f ∈ code, ∃ k, Placed p f k
  wipes : ∀ avx, Within p (leaf avx)
  detect : ∃ pc, At p detect pc ∧ Detects p env pc
  dealloc : ∃ pc, At p dealloc pc ∧ Frees p env pc

theorem Holds.loaded {p : Program} [Kraken.WellFormedLayout p] {env : Env} {code : List Fun} (h : Holds p env code) : Loaded p env code where
  funs := h.glue
  sse2 := leaf_wipes (h.wipes false)
  avx2 := have ⟨pc, at', w⟩ := leaf_wipes (h.wipes true); ⟨pc, at', fun _ => w⟩
  detect := h.detect
  dealloc := h.dealloc

/-- Called at its symbol in any program that holds the release code, each entry
drops its value as its certificate says: a whole type's leaves every byte of
it zero and none of its blocks live. -/
theorem drops {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env code) {e : Entry}
    (he : e ∈ entries) :
    ∃ g ∈ Rind.Drop.x86_64, g.name = e.glue ∧ ∀ a ra m rest pc, Ready p env code a ra m (shape e.glue g.size) rest →
      At p e.symbol pc → Eventually (step1 p.toExecutable) (Dropped env a ra m (shape e.glue g.size) rest (gpr a .rdi) g.zeroed) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp agrees e he
  cases h : certified e with
  | none => simp [h] at ok
  | some fg =>
    obtain ⟨f, g⟩ := fg
    simp only [h, Option.any_some, Bool.and_eq_true] at ok
    simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq, Option.pure_def] at h
    obtain ⟨f', hf, g', hg, rfl, rfl⟩ := h
    have name := List.find?_some hf
    have entry := List.find?_some hg
    simp only [beq_iff_eq] at name entry
    refine ⟨g', List.mem_of_find?_eq_some hg, entry, fun a ra m rest pc ready at' => ?_⟩
    exact X86_64.wipes image.loaded (List.mem_of_find?_eq_some hf)
      (fun _ mem => Glue.covers (List.all_eq_true.mp x86_64_ok g' (List.mem_of_find?_eq_some hg)) ok.1 mem ..)
      ok.2 ready (.none p rfl code_plain) (name ▸ at')

/-- Called at its symbol in any program that holds the release code, the
accessor of a variant returns the address of the variant's payload if the
value is of that variant, or null if not, and every byte outside its scratch
stays as it was. -/
theorem finds {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env code) {e : Enum}
    (he : e ∈ x86_64Enums) {v : Variant} (hv : v ∈ e.variants) {a : MachineData} {ra : Int64} {m : VG.Mem} {pc : Int64}
    {rest : Cell → Prop} (ready : Ready p env code a ra m { size := e.size } rest) (at' : At p (e.accessor v) pc) :
    Eventually (step1 p.toExecutable) (fun z => Back a ra z ∧ gpr z.data .rax = v.payload e m (gpr a .rdi) ∧
      ∀ x u, a.dmem[x]? = some u → ¬ env.Scratch a x → env.heap.Spares rest x → z.data.dmem[x]? = some u) ⟨a, pc⟩ := by
  obtain ⟨f, hf, found⟩ := Option.any_eq_true _ _ |>.mp
    (List.all_eq_true.mp (List.all_eq_true.mp variants_agree e he) v hv)
  have name := List.find?_some hf
  simp only [beq_iff_eq] at name
  exact X86_64.finds_at image.loaded code_plain ready (List.mem_of_find?_eq_some hf) found (name ▸ at')

end Rind.Drop.X86_64
