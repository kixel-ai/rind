module
public import Rind.Drop.Aarch64Code
public import Rind.Drop.Tagged
@[expose] public section

/-!
# The AArch64 release drops of an HPKE private key and a `rind::KeyPair`

They branch on the value's tags and call through its static tables, so each is
proven once for every value of the tags.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

/-- `ldrb w8, [x0]`, `ldrb w8, [x0], #8`, `ldrb w8, [x19, #256]`, `cmp w8, #k`,
and `b.<c>`, `cbz w8` and `b`, `n` words on. -/
def tag : Nat := 0x39400008
def tagPast : Nat := 0x38408408
def tagNext : Nat := 0x39440268
def cmp (k : Nat) : Nat := 0x7100011f + 0x400 * k
def when (c n : Nat) : Nat := 0x54000000 + 0x20 * n + c
def eq := 0
def ne := 1
def hi := 8
def gt := 12
def le := 13
def cbzw (n : Nat) : Nat := 0x34000008 + 0x20 * n
def skip (n : Nat) : Nat := 0x14000000 + n

/-- An HPKE private key's glue: its own drop, then each half's, which it left
as a wiped Diffie-Hellman key. -/
def hpkeKeyDrop : Fun := .of "drop_hpke_private_key"
  [save, [.call hpkePrivate, self, tagPast, cmp 1, when gt 9, cbzw 22, cmp 1, when ne 15],
   [.call (private' "rind::mid::mlkem::MlKem512"), tagNext, cmp 1, when gt 20, skip 31, cmp 2, when eq 25, cmp 3, when ne 6],
   [.call (private' "rind::mid::mlkem::MlKem1024"), tagNext, cmp 1, when gt 11, skip 22],
   [.call (private' "rind::high::kem::XWing"), tagNext, cmp 1, when gt 6, skip 17],
   [.call "<rind::high::agreement::PrivateKey as core::ops::drop::Drop>::drop", tagNext, cmp 1, when le 13, cmp 2, when eq 22,
    cmp 3, when ne 16], at' 19 264, restore, [.tail (public' "rind::mid::mlkem::MlKem1024")],
   [.call (private' "rind::mid::mlkem::MlKem768"), tagNext, cmp 1, when gt (2 ^ 19 - 11), cbzw 15, cmp 1, when ne 5],
   at' 19 264, restore, [.tail (public' "rind::mid::mlkem::MlKem512")],
   at' 19 264, restore, [.tail (public' "rind::high::kem::XWing")],
   at' 19 264, restore, [.tail (public' "rind::mid::mlkem::MlKem768")], restore, [ret]]

/-- Its own drop calls each boxed half's `free`, all of which LLVM merged into one. -/
def hpkeDrop : Fun := .of hpkePrivate
  [save.take 3, [tag, mov 19 0, cbzw 3], at' 19 8, [.call (private' "rind::high::kem::XWing"), tagNext, cbzw 3],
   at' 19 264, [.call (private' "rind::high::kem::XWing"), self, len 432], restore, [.tail zeroName]]

/-- A `Key`'s `free`, which goes to the one in its table: `ldr x8, [x0], #8`,
`ldr x1, [x8]`, `br x1`. -/
def keyFree (name : String) : Fun := .of name [[0xf8408408, 0xf9400101, 0xd61f0020]]

/-- `ldr x8, [x0], #8`, `cmp x8, #k`, and `cbnz x8`, `n` words on. -/
def variant : Nat := 0xf8408408
def cmpx (k : Nat) : Nat := 0xf100011f + 0x400 * k
def cbnzx (n : Nat) : Nat := 0xb5000008 + 0x20 * n

/-- `rind::KeyPair`'s glue: a search for the tag, whose last branch LLVM leaves
to the last variant. -/
def keyPairDrop : Fun :=
  let ecdsa : List Item := join [restore, [.tail "<rind::high::signature::ecdsa::KeyPair as core::ops::drop::Drop>::drop"]]
  .of "drop_key_pair"
    [save.take 3, [variant, cmpx 3, when gt 7, cmpx 1, when gt 13, cbnzx 44], ecdsa,
     [cmpx 5, when gt 12, cmpx 4, when ne 40, ldr 0 0 0], restore, [.tail boxedRsa],
     [cmpx 2, when ne 58], ecdsa, [cmpx 6, when ne 59], mlDsaBlock "65" 2040 4088 0, ecdsa, mlDsaBlock "44" 1400 2616 0,
     [mov 19 0, .call "<rind::high::signature::ed25519::KeyPair as core::ops::drop::Drop>::drop", self], restore,
     [.tail "<rind::mid::ed25519::SigningKey as core::ops::drop::Drop>::drop"], mlDsaBlock "87" 2680 4952 0]

/-- The HPKE key's glue and all it calls or that its static tables point to,
but for the wipe and `__rust_dealloc`. -/
def hpkeCode : List Fun :=
  [hpkeKeyDrop, hpkeDrop,
   keyFree (private' "rind::mid::mlkem::MlKem512"), keyFree (private' "rind::mid::mlkem::MlKem768"),
   keyFree (private' "rind::mid::mlkem::MlKem1024"), keyFree (private' "rind::high::kem::XWing"),
   keyFree (public' "rind::mid::mlkem::MlKem512"), keyFree (public' "rind::mid::mlkem::MlKem768"),
   keyFree (public' "rind::mid::mlkem::MlKem1024"), keyFree (public' "rind::high::kem::XWing"),
   agreementDrop] ++ boxCode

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
  (hpkePaths Rind.Drop.aarch64 d e).all (wipesLast 432 ·.reverse) &&
    (explore (step hpkeCode (hpkeKeyShape d e) 128) 4000 { fn := hpkeKeyDrop }).any (found (hpkePaths Rind.Drop.aarch64 d e))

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
theorem enums_agree : aarch64Enums.all (fun e => decide (0 < e.tagWidth) && keyPairDrop.name == "drop_" ++ e.name &&
    e.variants.all fun v => decide (v.hi < 256) && (List.range' v.lo (v.hi + 1 - v.lo)).all fun t =>
      (explore (step enumCode (e.shape table v t) 80) 1000 { fn := keyPairDrop }).any (found (e.on t))) = true := by decide +kernel

/-- Called at its symbol in any image that loads `hpkeCode`, on a key whose two
halves have the tags `d` and `e` and whose static tables point to the certified
`free`s, the drop returns to its caller with the key wiped, its boxed halves
freed, wiped first unless public, and all other memory but its stack unchanged. -/
theorem drops_hpke {im : Image} {env : Env} (load : Loaded im hpkeCode) (frees : Frees im env) (under : env.room < 2 ^ 32)
    {d e : Nat} (hd : d < 5) (he : e < 5) {a : Machine} {rest : Cell → Prop} (ready : Ready a (hpkeKeyShape d e) env rest 128)
    (statics : Statics im a (hpkeKeyShape d e) env rest 128) (pc : a.pc = im.symbols "drop_hpke_private_key") :
    ∃ pcs z, im.Runs a pcs z ∧ Dropped a (hpkeKeyShape d e) env rest 128 (a.x 0) 432 z := by
  have ok := List.all_eq_true.mp (hpke_agrees d hd) e (List.mem_range.mpr he)
  rw [Bool.and_eq_true, List.all_eq_true] at ok
  exact wipes load frees (.head _) (fun es mem => wipesLast_run (by decide) (ok.1 es mem)) ok.2 (by omega) ready statics pc

/-- Called at its symbol in any image that loads `enumCode`,
on a value that is the variant `v` under the tag `t`, an enum's drop returns to
its caller with the payload that the variant's accessor returns wiped, or its
block wiped and freed, and all other memory but its stack unchanged. -/
theorem drops_enum {im : Image} {env : Env} (load : Loaded im enumCode) (frees : Frees im env) (under : env.room < 2 ^ 32)
    {e : Enum} (he : e ∈ aarch64Enums) {v : Variant} (hv : v ∈ e.variants) {t : Nat} (ht : v.lo ≤ t ∧ t ≤ v.hi)
    {a : Machine} {rest : Cell → Prop} (ready : Ready a (e.shape table v t) env rest 80)
    (statics : Statics im a (e.shape table v t) env rest 80) (pc : a.pc = im.symbols ("drop_" ++ e.name)) :
    ∃ pcs z, im.Runs a pcs z ∧ Dropped a (e.shape table v t) env rest 80 (v.payload e a.mem (a.x 0)) v.span z := by
  have ok := List.all_eq_true.mp enums_agree e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨wide, name⟩, all⟩ := ok
  have fits := List.all_eq_true.mp all v hv
  rw [Bool.and_eq_true, decide_eq_true_eq] at fits
  have does := List.all_eq_true.mp fits.2 t (List.mem_range'_1.mpr ⟨ht.1, by omega⟩)
  exact wipes load frees (.head _)
    (fun _ mem => Enum.covers (List.all_eq_true.mp aarch64_enums_ok e he) wide hv fits.1 ht ready.owns mem) does (by omega) ready statics (name ▸ pc)

end Rind.Drop.AArch64
