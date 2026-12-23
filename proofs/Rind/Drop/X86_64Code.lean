module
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

/-- A relocation: its offset, its kind, its symbol, and an addend of -4, as
each field is the last four bytes of its instruction. -/
structure Reloc where
  off : Nat
  kind : String
  sym : String

def imm32 (n : BitVec 32) : List Nat := (List.range 4).map fun i => n.toNat / 256 ^ i % 256

/-- An instruction's bytes at the offset `at'`, where `labels` has the
function's own. A branch within the function is short. -/
def Op.encode (at' : Nat) (labels : Nat → Option Nat) : Op → Option (List Nat × List Reloc)
  | .label _ => some ([], [])
  | .load name => linked [0x8b, 0x05] "R_X86_64_PC32" name
  | .imm d n => some (low d ++ [0xb8 + num d % 8] ++ imm32 n, [])
  | .mov d s => some ([0x48 + 4 * (num s / 8) + num d / 8, 0x89, 0xc0 + 8 * (num s % 8) + num d % 8], [])
  | .test => some ([0x85, 0xc0], [])
  | .mask k => some (0xa9 :: imm32 k, [])
  | .not => some ([0xf7, 0xd0], [])
  | .push r => some (low r ++ [0x50 + num r % 8], [])
  | .pop r => some (low r ++ [0x58 + num r % 8], [])
  | .free => some ([0x48, 0x83, 0xc4, 0x08], [])
  | .add r n =>
    if n < 128 then some ([0x48 + num r / 8, 0x83, 0xc0 + num r % 8, n], [])
    else if n < 2 ^ 31 then some ([0x48 + num r / 8, 0x81, 0xc0 + num r % 8] ++ imm32 (.ofNat 32 n), [])
    else none
  | .je (.here n) => short 0x74 n
  | .jne (.here n) => short 0x75 n
  | .jmp (.here n) => short 0xeb n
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
  | .cmp k => some ([0x80, 0x3f, k.toNat], [])
  | .tag => some ([0x0f, 0xb6, 0x03], [])
  | .cmpTag k => if k.toNat < 128 then some ([0x83, 0xf8, k.toNat], []) else none
  | .lea off => if off < 128 then some ([0x48, 0x8d, 0x4f, off], []) else none
  | .cmove => some ([0x48, 0x0f, 0x44, 0xc1], [])
  | .ret => some ([0xc3], [])
where
  low (r : Reg64) : List Nat := if num r < 8 then [] else [0x41]
  linked (code : List Nat) (kind sym : String) : Option (List Nat × List Reloc) :=
    some (code ++ [0, 0, 0, 0], [⟨at' + code.length, kind, sym⟩])
  short (code n : Nat) : Option (List Nat × List Reloc) := do
    let d : Int := (← labels n) - (at' + 2)
    if -128 ≤ d ∧ d < 128 then some ([code, (d % 256).toNat], []) else none

/-- Instructions' bytes from the offset `at'`. A branch is as long wherever it goes. -/
def encodeAll (labels : Nat → Option Nat) : Nat → List Op → Option (List Nat × List Reloc)
  | _, [] => some ([], [])
  | at', op :: ops => do
    let (bytes, rels) ← op.encode at' labels
    let (rest, more) ← encodeAll labels (at' + bytes.length) ops
    return (bytes ++ rest, rels ++ more)

/-- Each label's offset, taking every branch to go nowhere. -/
def offsets (ops : List Op) (n : Nat) : Option Nat := do
  let i ← ops.findIdx? (· = .label n)
  let (before, _) ← encodeAll (fun _ => some 0) 0 (ops.take i)
  return before.length

def Fun.encode (f : Fun) : Option (List Nat × List Reloc) := encodeAll (offsets f.body) 0 f.body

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
def viaDrop (name ty : String) : Fun := ⟨name, [.jmpGot (dropOf ty 0).name]⟩
def viaWipe (name : String) (size : BitVec 32) : Fun := ⟨name, [.imm .rsi size, .jmpGot zeroName]⟩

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

/-- The end of an AES key's glue: it drops the implementation that the first
byte says the key is. The drops before it wiped that byte to the one with none. -/
def fallback (vpaes : String) : List Op :=
  [.tag, .test, .je (.here 0), .cmpTag 1, .jne (.here 1),
   .add .rbx 16, .mov .rdi .rbx, .pop .rbx, .jmpGot (dropOf vpaes 0).name,
   .label 0, .pop .rbx, .ret,
   .label 1, .add .rbx 8, .mov .rdi .rbx, .pop .rbx, .jmpGot (dropOf "rind::low::x86_64::aes_nohw::NohwKey" 0).name]

def aes (outer vpaes : String) : Fun where
  name := "drop_aes"
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf outer 0).name] ++ fallback vpaes

/-- The glue of an AES mode's key, which calls the mode's own drop first. -/
def aesMode (mode outer inner vpaes : String) : Fun where
  name := "drop_aes_" ++ mode
  body := [.push .rbx, .mov .rbx .rdi, .callGot (dropOf outer 0).name, .mov .rdi .rbx, .callGot (dropOf inner 0).name] ++
    fallback vpaes

/-- The accessor of a `rind::KeyPair` variant: the address of the payload at
`off` where the first byte is `k`, or null. -/
def accessor (variant : String) (k : BitVec 8) (off : Nat) : Fun where
  name := "variant_key_pair_" ++ variant
  body := [.zero, .cmp k, .lea off, .cmove, .ret]

/-- The exported entries of `admin/drop-glue.rs` proven here. -/
def entries : List String :=
  ["aes", "aes_cbc_decrypting_key", "aes_cbc_encrypting_key", "aes_ctr", "ed25519", "hpke_exporter",
   "slh_dsa_sha2_128f", "slh_dsa_sha2_192f", "slh_dsa_sha2_256f",
   "slh_dsa_shake128f", "slh_dsa_shake192f", "slh_dsa_shake256f",
   "aead_randomized_nonce_key", "aead_sealer", "aes_kek", "agreement_scalar", "chacha20",
   "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "hkdf_prk", "hkdf_salt", "hmac",
   "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
   "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024", "kem_message",
   "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
   "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
   "private", "sec1", "secret"]

/-- Those entries, every function they name but the wipes and `detect_once`,
and the enums' accessors. -/
def code : List Fun :=
  [aes "rind::low::x86_64::aes::AesKey" "rind::low::x86_64::vpaes_x86_64::VpaesKey",
   aesMode "cbc_decrypting_key" "rind::mid::aes_cbc::AesCbcDecryptingKey" "rind::low::x86_64::aes::AesDecKey"
     "rind::low::x86_64::vpaes_x86_64::VpaesDecKey",
   aesMode "cbc_encrypting_key" "rind::mid::aes_cbc::AesCbcEncryptingKey" "rind::low::x86_64::aes::AesKey"
     "rind::low::x86_64::vpaes_x86_64::VpaesKey",
   aesMode "ctr" "rind::mid::aes::AesCtr" "rind::low::x86_64::aes::AesKey" "rind::low::x86_64::vpaes_x86_64::VpaesKey",
   twice "ed25519" "rind::high::signature::ed25519::KeyPair" "rind::mid::ed25519::SigningKey",
   twice "hpke_exporter" "rind::high::hpke::Exporter" "rind::high::hmac::Keyed",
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
   dropOf "rind::high::signature::ecdsa::KeyPair" 2864,
   dropOf "rind::high::signature::ecdsa::Scalar" 80,
   dropOf "rind::high::signature::ed25519::Seed" 32,
   dropOf "rind::high::signature::ml_dsa::Seed" 32,
   dropOf "rind::mid::aes_kw::AesKek" 40,
   dropOf "rind::mid::chacha20::ChaCha20" 32,
   dropOf "rind::mid::mlkem::SharedSecret" 32,
   dropOf "rind::mid::xchacha20poly1305::XChaCha20Poly1305" 32,
   dropOf "rind::mid::xwing::SharedSecret" 32,
   dropOf "rind::high::hpke::Exporter" 176,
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
   accessor "ecdsa_p256" 0 8,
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
def certified (e : String) : Option (Fun × Glue) := do
  return (← code.find? (·.name == "drop_" ++ e), ← Rind.Drop.x86_64.find? (·.name == e))

/-- The paths found over Kraken's instructions are exactly the ones
admin/drop-glue lifts from the same bytes, which `admin/prove` compares with
the certificate. -/
theorem agrees : entries.all (fun e => (certified e).any fun (f, g) =>
    g.wipes == .whole && paths (step code g.size) 80 { loc := .fn f 0 } == some g.paths) = true := by decide +kernel

/-- Every variant of every enum certified has an accessor whose paths find it,
in the bytes that `admin/drop-glue` reads the variant's tag and payload from. -/
theorem variants_agree : x86_64Enums.all (fun e => e.variants.all fun v =>
    (code.find? (·.name == e.accessor v)).any fun f =>
      (explore (step code e.size) 5 { loc := .fn f 0 }).any (v.found e)) = true := by decide +kernel

/-- The program holds a function, wherever its layout puts it. -/
def Within (p : Program) (part : Program) : Prop := ∃ k : Nat, ∀ (i : Nat) d, part[i]? = some d → p[k + i]? = some d

/-- The program is linked from the release glue, both wipes, and a
`detect_once` that meets its contract. -/
structure Holds (p : Program) [Kraken.WellFormedLayout p] (env : Env) : Prop where
  glue : ∀ f ∈ code, ∃ k, Placed p f k
  wipes : ∀ avx, Within p (leaf avx)
  detect : ∃ pc, At p detect pc ∧ Detects p env pc

theorem Holds.loaded {p : Program} [Kraken.WellFormedLayout p] {env : Env} (h : Holds p env) : Loaded p env code where
  funs := h.glue
  sse2 := leaf_wipes (h.wipes false)
  avx2 := have ⟨pc, at', w⟩ := leaf_wipes (h.wipes true); ⟨pc, at', fun _ => w⟩
  detect := h.detect

/-- Called at its symbol in any program that holds the release code, each
entry returns to its caller with every byte of its value zero and every byte
outside its scratch as it was. -/
theorem drops {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env) {e : String}
    (he : e ∈ entries) :
    ∃ g ∈ Rind.Drop.x86_64, g.name = e ∧ ∀ a ra m pc, Ready p env code a ra m g.size → At p ("drop_" ++ e) pc →
      Eventually (step1 p.toExecutable) (fun z => Back a ra z ∧
        ∀ x v, a.dmem[x]? = some v → ¬ env.Scratch a x →
          z.data.dmem[x]? = some (if (x - gpr a .rdi).toNat < g.size then 0 else v)) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp agrees e he
  cases h : certified e with
  | none => simp [h] at ok
  | some fg =>
    obtain ⟨f, g⟩ := fg
    simp only [h, Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
    simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq, Option.pure_def] at h
    obtain ⟨f', hf, g', hg, rfl, rfl⟩ := h
    have name := List.find?_some hf
    have entry := List.find?_some hg
    simp only [beq_iff_eq] at name entry
    refine ⟨g', List.mem_of_find?_eq_some hg, entry, fun a ra m pc ready at' => ?_⟩
    exact wipes image.loaded ready (List.mem_of_find?_eq_some hf)
      (List.all_eq_true.mp x86_64_ok g' (List.mem_of_find?_eq_some hg)) ok.1 ok.2 (name ▸ at')

/-- Called at its symbol in any program that holds the release code, the
accessor of a variant returns the address of the variant's payload if the
value is of that variant, or null if not, and every byte outside its scratch
stays as it was. -/
theorem finds {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env) {e : Enum}
    (he : e ∈ x86_64Enums) {v : Variant} (hv : v ∈ e.variants) {a : MachineData} {ra : Int64} {m : VG.Mem} {pc : Int64}
    (ready : Ready p env code a ra m e.size) (at' : At p (e.accessor v) pc) :
    Eventually (step1 p.toExecutable) (fun z => Back a ra z ∧ gpr z.data .rax = v.payload e m (gpr a .rdi) ∧
      ∀ x u, a.dmem[x]? = some u → ¬ env.Scratch a x → z.data.dmem[x]? = some u) ⟨a, pc⟩ := by
  obtain ⟨f, hf, found⟩ := Option.any_eq_true _ _ |>.mp
    (List.all_eq_true.mp (List.all_eq_true.mp variants_agree e he) v hv)
  have name := List.find?_some hf
  simp only [beq_iff_eq] at name
  exact X86_64.finds_at image.loaded ready (List.mem_of_find?_eq_some hf) found (name ▸ at')

end Rind.Drop.X86_64
