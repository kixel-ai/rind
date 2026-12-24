module
public import Rind.Drop.X86_64Code
public import Rind.Drop.Tagged
@[expose] public section

/-!
# The x86_64 release drops of an HPKE private key and a `rind::KeyPair`

They branch on the value's tags, call through its static tables and jump
through their own, so each is proven once for every value of the tags.
-/

namespace Rind.Drop.X86_64
open VG

/-- LLVM's jump through the table at `off` by the index in `%rax`. -/
def switch (off : Nat) : List Op := [.table off, .entry, .based, .jmpReg .rax]

/-- Drops the second half, which the public tail calls the `free` of. -/
def lastHalf (kem : String) : List Op := [.add .rbx 264, .mov .rdi .rbx, .pop .rbx, .jmpGot (public' kem)]

/-- An HPKE private key's glue: its own drop, then each half's, which it left
as a wiped Diffie-Hellman key. -/
def hpkeKeyDrop : Fun where
  name := "drop_hpke_private_key"
  body := [.push .rbx, .mov .rbx .rdi, .callGot hpkePrivate, .tag 0, .lea .rdi .rbx 8, .cmpq 3, .ja (.far 4)] ++ switch 0 ++
    [.label 0, .callGot (dropOf "rind::high::agreement::PrivateKey" 0).name, .tag 256, .cmpq 3, .jbe (.here 5), .jmp (.far 10),
     .label 2, .callGot (private' (mlKem "768")), .tag 256, .cmpq 3, .jbe (.here 5), .jmp (.far 10),
     .label 3, .callGot (private' (mlKem "1024")), .tag 256, .cmpq 3, .jbe (.here 5), .jmp (.here 10),
     .label 1, .callGot (private' (mlKem "512")), .tag 256, .cmpq 3, .ja (.here 10), .label 5] ++ switch 16 ++
    [.label 6, .pop .rbx, .ret] ++ .label 8 :: lastHalf (mlKem "768") ++ .label 9 :: lastHalf (mlKem "1024") ++
    .label 7 :: lastHalf (mlKem "512") ++
    [.label 4, .callGot (private' xwing), .tag 256, .cmpq 3, .jbe (.here 5)] ++ .label 10 :: lastHalf xwing
  tables := [(0, [0, 1, 2, 3]), (16, [6, 7, 8, 9])]

/-- Its own drop calls each boxed half's `free`, all of which LLVM merged into one. -/
def hpkeDrop : Fun where
  name := hpkePrivate
  body :=
    let half : List Op := [.lea .rdi .rbx 8, .callGot (private' xwing)]
    let other : List Op := .tag 256 :: switch 20
    [.push .rbx, .mov .rbx .rdi, .tag 0 .rdi] ++ switch 0 ++ .label 1 :: half ++ other ++ .label 4 :: half ++ .label 0 :: other ++
    [.label 6, .lea .rdi .rbx 264, .callGot (private' xwing), .label 5, .load features, .test, .je (.here 8), .label 7, .not,
     .imm .rsi 432, .mov .rdi .rbx, .mask 0x1003d0, .jne (.here 9), .pop .rbx, .jmp (.sym avx2), .label 9, .pop .rbx,
     .jmp (.sym sse2)] ++ .label 2 :: half ++ other ++ .label 3 :: half ++ other ++ [.label 8, .call detect, .jmp (.here 7)]
  tables := [(0, [0, 1, 2, 3, 4]), (20, [5, 6, 6, 6, 6])]

/-- A `Key`'s `free`, which goes to the one in its table. -/
def keyFree (name : String) : Fun := ⟨name, [.get .rax .rdi 0, .add .rdi 8, .jmpMem .rax], []⟩

/-- An SLH-DSA key of `n`-byte halves, one byte past `%rdi`: its secret half's wipe, and the operands of its whole. -/
def slhKey (n : Nat) : List Op :=
  [.lea .rbx .rdi 1, .add .rdi (2 * n + 1), .loadGot .r14 zeroName, .imm .rsi (.ofNat 32 n), .callReg .r14, .imm .rsi (.ofNat 32 (2 * n))]

/-- An ML-DSA key pair in a block, but for the block, whose size it leaves in `%rsi`. -/
def mlDsaKey (set : String) (pub priv out : Nat) : List Op :=
  [.get .rbx .rdi 8, .mov .rdi .rbx] ++ mlDsaDrop set pub priv out ++ [.callGot dealloc, .label out, .imm .rsi (.ofNat 32 (pub + priv))]

/-- `rind::KeyPair`'s glue: a jump through its table by the tag. -/
def keyPairDrop : Fun where
  name := "drop_key_pair"
  body :=
    let pops := pops [.rbx, .r14, .r15] (pad := false)
    [.push .r15, .push .r14, .push .rbx, .tag 0 .rdi, .cmpq 18, .ja (.here 8)] ++ switch 0 ++
    .label 6 :: slhKey 32 ++ [.jmp (.here 9)] ++ .label 7 :: slhKey 48 ++ [.jmp (.here 9)] ++ .label 8 :: slhKey 64 ++
    [.label 9, .mov .rdi .rbx, .mov .rax .r14] ++ pops ++ [.jmpReg .rax,
     .label 0, .add .rdi 8] ++ pops ++ [.jmpGot (dropOf "rind::high::signature::ecdsa::KeyPair" 0).name] ++
    .label 4 :: mlDsaKey "65" 2040 4088 11 ++ [.jmp (.far 10),
     .label 2, .get .rbx .rdi 8, .mov .rdi .rbx, .callGot (dropOf "rind::high::signature::rsa::KeyPair" 0).name, .mov .rdi .rbx,
     .call rsaGlue.name, .imm .rsi 12528, .jmp (.far 10),
     .label 1, .add .rdi 8, .mov .rbx .rdi, .callGot (dropOf "rind::high::signature::ed25519::KeyPair" 0).name, .mov .rdi .rbx] ++ pops ++
    [.jmpGot (dropOf "rind::mid::ed25519::SigningKey" 0).name] ++ .label 5 :: mlDsaKey "87" 2680 4952 12 ++ [.jmp (.here 10)] ++
    .label 3 :: mlDsaKey "44" 1400 2616 13 ++ [.label 10, .imm .rdx 8, .mov .rdi .rbx] ++ pops ++ [.jmpGot dealloc]
  tables := [(0, [0, 0, 0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 6, 6, 7, 7, 8])]

/-- The HPKE key's glue and all it calls or that its static tables point to,
but for the wipes, `detect_once` and `__rust_dealloc`. -/
def hpkeCode : List Fun :=
  [hpkeKeyDrop, hpkeDrop, keyFree (private' (mlKem "512")), keyFree (private' (mlKem "768")), keyFree (private' (mlKem "1024")),
   keyFree (private' xwing), keyFree (public' (mlKem "512")), keyFree (public' (mlKem "768")), keyFree (public' (mlKem "1024")),
   keyFree (public' xwing), dropOf "rind::high::agreement::PrivateKey" 240] ++ boxCode

/-- The enum's glue, and `code` for what it calls. -/
def enumCode : List Fun := keyPairDrop :: code

/-- Every function of the drop and accessor theorems. -/
def all : List Fun := keyPairDrop :: hpkeCode.filter (!code.contains ·) ++ code

/-- The blocks of a certificate's value. -/
def table (e : String) : List Block := (shape e 0).blocks

/-- An HPKE private key, whose `tables` point to the certified `free`s. -/
def hpkeKeyShape : Nat → Nat → Shape := hpkeShape table id

/-- With the tag `d` on the first half and any on the other, the paths found are
the ones certified for them, each of which wipes the whole key. -/
def hpkeAgrees (d : Nat) : Bool := (List.range 5).all fun e =>
  (hpkePaths Rind.Drop.x86_64 d e).all (wipesLast 432 ·.reverse) &&
    (explore (step hpkeCode (hpkeKeyShape d e)) 20000 { loc := .fn hpkeKeyDrop 0 }).any (found (hpkePaths Rind.Drop.x86_64 d e))

-- One at a time, so that they check in parallel.
theorem hpke_dh : hpkeAgrees 0 = true := by decide +kernel
theorem hpke_ml_kem512 : hpkeAgrees 1 = true := by decide +kernel
theorem hpke_ml_kem768 : hpkeAgrees 2 = true := by decide +kernel
theorem hpke_ml_kem1024 : hpkeAgrees 3 = true := by decide +kernel
theorem hpke_xwing : hpkeAgrees 4 = true := by decide +kernel

theorem hpke_agrees : ∀ d < 5, hpkeAgrees d = true
  | 0, _ => hpke_dh
  | 1, _ => hpke_ml_kem512
  | 2, _ => hpke_ml_kem768
  | 3, _ => hpke_ml_kem1024
  | 4, _ => hpke_xwing

/-- And so are those under every tag of every variant of an enum. -/
theorem enums_agree : x86_64Enums.all (fun e => e.tagWidth == 1 && keyPairDrop.name == "drop_" ++ e.name &&
    e.variants.all fun v => (List.range' v.lo (v.hi + 1 - v.lo)).all fun t =>
      (explore (step enumCode (e.shape table v t)) 4000 { loc := .fn keyPairDrop 0 }).any (found (e.on t))) = true := by decide +kernel

/-- Called at its symbol in any program that holds `hpkeCode`, on a key whose
two halves have the tags `d` and `e` and whose static tables point to the
certified `free`s, the drop returns to its caller with the key wiped, its boxed
halves freed, wiped first unless public, and all other memory but its stack unchanged. -/
theorem drops_hpke {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env hpkeCode)
    {d e : Nat} (hd : d < 5) (he : e < 5) {a : MachineData} {ra : Int64} {m : VG.Mem} {rest : Cell → Prop} {pc : Int64}
    (ready : Ready p env hpkeCode a ra m (hpkeKeyShape d e) rest) (statics : Statics p env hpkeCode a m (hpkeKeyShape d e) rest)
    (at' : At p "drop_hpke_private_key" pc) :
    Eventually (step1 p.toExecutable) (Dropped env a ra m (hpkeKeyShape d e) rest (gpr a .rdi) 432) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp (hpke_agrees d hd) e (List.mem_range.mpr he)
  rw [Bool.and_eq_true, List.all_eq_true] at ok
  exact X86_64.wipes image.loaded (.head _) (fun es mem => wipesLast_run (by decide) (ok.1 es mem)) ok.2 ready statics at'

/-- Called at its symbol in any program that holds `enumCode` and its jump
table, on a value that is the variant `v` under the tag `t`, an enum's drop
returns to its caller with the payload that the variant's accessor returns
wiped, or its block wiped and freed, and all other memory but its stack unchanged. -/
theorem drops_enum {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env enumCode)
    {e : Enum} (he : e ∈ x86_64Enums) {v : Variant} (hv : v ∈ e.variants) {t : Nat} (ht : v.lo ≤ t ∧ t ≤ v.hi)
    {a : MachineData} {ra : Int64} {m : VG.Mem} {rest : Cell → Prop} {pc : Int64}
    (ready : Ready p env enumCode a ra m (e.shape table v t) rest) (statics : Statics p env enumCode a m (e.shape table v t) rest)
    (at' : At p ("drop_" ++ e.name) pc) :
    Eventually (step1 p.toExecutable) (Dropped env a ra m (e.shape table v t) rest (v.payload e m (gpr a .rdi)) v.span) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp enums_agree e he
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨width, name⟩, all⟩ := ok
  have does := List.all_eq_true.mp (List.all_eq_true.mp all v hv) t (List.mem_range'_1.mpr ⟨ht.1, by omega⟩)
  exact X86_64.wipes image.loaded (.head _)
    (fun _ mem => Enum.covers (List.all_eq_true.mp x86_64_enums_ok e he) width hv ht ready.owns mem) does ready statics (name ▸ at')

end Rind.Drop.X86_64
