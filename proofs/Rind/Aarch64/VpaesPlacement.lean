module
import all ArmPilot.Scope
public import Rind.Aarch64.SailImage
public import RindIsa.AArch64.Vpaes

/-!
# Linked VPAES key schedule, one-block wrappers and modes

Check the actual function words and ELF relocation records at each reachable
offset. The linker supplies the loaded words, resolved calls and table addresses.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64 Vpaes

/-- Word offsets relative to the function entry, with wrapping PC arithmetic. -/
def wordPc (p : Addr) : Nat → Addr
  | 0 => p
  | i+1 => wordPc p i + 4

private theorem pc_eq (p : Addr) (i : Nat) : wordPc p i = p + BitVec.ofNat 64 (4*i) := by
  induction i with
  | zero => simp [wordPc]
  | succ i ih => rw [wordPc, ih, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl

private theorem dest (p : Addr) (i j : Nat) :
    wordPc p i + BitVec.ofInt 64 (4 * ((j : Int) - i)) = wordPc p j := by
  rw [pc_eq, pc_eq, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
    show ((4 * i : Nat) : Int) + 4 * ((j : Int) - i) = ((4 * j : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

/-- The object word and relocation at the corresponding byte offset. -/
def site (c : Prog isa) (i : Nat) : Option (Nat × Option Reloc) := do
  let (ws, rs) ← function c
  return (← ws[i]?, rs.find? (·.off == 4*i))

/-- Both halves of the address refer to the same symbol and addend. -/
def AddressAt (c : Prog isa) (i : Nat) (d : AArch64.Reg) (name : String) (off : Nat) : Prop :=
    site c i = some (0x90000000 ||| d.index, some ⟨4*i, "R_AARCH64_ADR_PREL_PG_HI21", name, off⟩) ∧
    site c (i+1) = some (0x91000000 ||| d.index <<< 5 ||| d.index,
      some ⟨4*i+4, "R_AARCH64_ADD_ABS_LO12_NC", name, off⟩)

/-- Linker obligations on an emitted function, including any CALL26 veneers. -/
structure Loaded (im : Image) (c : Prog isa) (p : Addr) : Prop where
  plain : ∀ i w, site c i = some (w, none) → im.fetch (wordPc p i) = some (.ofNat 32 w)
  call : ∀ i name, site c i = some (0x94000000, some ⟨4*i, "R_AARCH64_CALL26", name, 0⟩) →
    ∃ off : Int, -2^25 ≤ off ∧ off < 2^25 ∧
      im.fetch (wordPc p i) = (callWord off).map (BitVec.ofNat 32) ∧
      let via := wordPc p i + BitVec.ofInt 64 (4 * off)
      (im.veneerAt via).getD via = im.symbols name
  address : ∀ i (d : AArch64.Reg) name off,
    AddressAt c i d name off →
    let a := im.symbols name + BitVec.ofNat 64 off
    let page := delta (wordPc p i) a
    (page.setWidth 21).signExtend 64 = page ∧
      im.fetch (wordPc p i) = some (adrpWord d (page.setWidth 21)) ∧
      im.fetch (wordPc p (i+1)) = some (loWord d (a.setWidth 12))

variable {im : Image} {c : Prog isa} {p r : Addr}

private theorem Loaded.word (h : Loaded im c p) {i : Nat} {ins : Instr} {is : List Instr} {w : Nat}
    (enc : ins.encode = some [w]) (fits : w < 2^32) (obj : site c i = some (w, none))
    (rest : Placed im is (wordPc p (i+1)) r) : Placed im (ins :: is) (wordPc p i) r :=
  .word (by rw [enc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]) (h.plain i w obj) rest

private def Loaded.test (h : Loaded im c p) (cond : Cond) (i j : Nat)
    (reach : -2^18 ≤ (j : Int) - i ∧ (j : Int) - i < 2^18)
    (obj : site c i = (branchWord cond ((j : Int) - i)).map (·, none)) :
    Linked.Test im cond (wordPc p i) (wordPc p j) := by
  refine ⟨_, reach, ?_, dest p i j⟩
  simp only [branchWord, ite_eq_left reach, Option.map_some] at obj ⊢
  exact h.plain _ _ obj

private def Loaded.edge (h : Loaded im c p) (i j : Nat)
    (reach : -2^25 ≤ (j : Int) - i ∧ (j : Int) - i < 2^25)
    (obj : site c i = (jumpWord ((j : Int) - i)).map (·, none)) :
    Linked.Edge im (wordPc p i) (wordPc p j) := by
  refine ⟨_, reach, ?_, dest p i j⟩
  simp only [jumpWord, ite_eq_left reach, Option.map_some] at obj ⊢
  exact h.plain _ _ obj

private theorem Loaded.adr (h : Loaded im c p) {i d name off is}
    (obj : AddressAt c i d name off) (rest : Placed im is (wordPc p (i+2)) r) :
    Placed im (.adrOffset d name off :: is) (wordPc p i) r := by
  obtain ⟨fits, hi, lo⟩ := h.address i d name off obj
  exact .address fits hi lo (by rw [wordPc, wordPc, BitVec.add_assoc] at rest; exact rest)

private theorem Loaded.sym (h : Loaded im c p) {i d name is}
    (obj : AddressAt c i d name 0) (rest : Placed im is (wordPc p (i+2)) r) :
    Placed im (.vg (.adrSym d name) :: is) (wordPc p i) r := by
  have a := h.address i d name 0 obj
  have eq : im.symbols name + BitVec.ofNat 64 0 = im.symbols name := BitVec.add_zero _
  simp only [eq] at a
  exact .symbol a.1 a.2.1 a.2.2
    (by rw [wordPc, wordPc, BitVec.add_assoc] at rest; exact rest)

private def FunctionAt (im : Image) (c : Prog isa) (p : Addr) : Prop :=
  ∃ r, Layout im c p r ∧ im.fetch r = some (.ofNat 32 AArch64.retWord)

private theorem Loaded.bl (h : Loaded im c p) {i name body}
    (callee : FunctionAt im body (im.symbols name))
    (obj : site c i = some (0x94000000, some ⟨4*i, "R_AARCH64_CALL26", name, 0⟩)) :
    Layout im (.call name body) (wordPc p i) (wordPc p (i+1)) := by
  obtain ⟨off, lo, hi, fetch, target⟩ := h.call i name obj
  obtain ⟨_, layout, ret⟩ := callee
  exact .call ⟨lo, hi⟩ fetch target layout ret

private theorem Loaded.finish (h : Loaded im c p) (i : Nat)
    (obj : site c i = some (AArch64.retWord, none))
    (body : Layout im c (wordPc p 0) (wordPc p i)) : FunctionAt im c p :=
  ⟨_, body, h.plain _ _ obj⟩

local macro "words" h:ident : tactic => `(tactic| (
  apply Layout.block
  repeat' first
    | exact Placed.nil _
    | refine Loaded.adr $h ⟨rfl, rfl⟩ ?_
    | refine Loaded.sym $h ⟨rfl, rfl⟩ ?_
    | refine Loaded.word $h rfl (by decide +kernel) rfl ?_))

/-- Resolved entry of a VPAES helper. -/
def helperPc (im : Image) (name : String) : Addr :=
  im.symbols ("rind::low::aarch64::vpaes_armv8::vpaes_" ++ name)

/-- The six helper images used by the schedule core. -/
structure ScheduleHelpers (im : Image) : Prop where
  preheat : Loaded im (.block keyPreheat) (helperPc im "key_preheat")
  transform : Loaded im (.block Vpaes.transform) (helperPc im "schedule_transform")
  smear : Loaded im (.block Vpaes.smear) (helperPc im "schedule_192_smear")
  low : Loaded im (.block lowRound) (helperPc im "schedule_low_round")
  round : Loaded im (.block scheduleRound) (helperPc im "schedule_round")
  mangle : Loaded im scheduleMangle (helperPc im "schedule_mangle")
  aligned : ∃ n : Nat, helperPc im "schedule_mangle" = BitVec.ofNat 64 (16*n)

private theorem preheatAt (h : Loaded im (.block keyPreheat) p) :
    FunctionAt im (.block keyPreheat) p := by
  apply h.finish 16 rfl
  words h

private theorem roundAt (h : Loaded im (.block scheduleRound) p) :
    FunctionAt im (.block scheduleRound) p := by
  apply h.finish 28 rfl
  words h

private theorem mangleAt (h : Loaded im scheduleMangle p)
    (aligned : ∃ n : Nat, p = BitVec.ofNat 64 (16*n)) : FunctionAt im scheduleMangle p := by
  apply h.finish 38 rfl
  refine .seq (q := wordPc p 1) ?_ (.seq (q := wordPc p 34)
    (.branch (h.test decrypting 1 12 (by decide) rfl) ?_
      (.exit ?_ (h.edge 10 34 (by decide) rfl))) ?_)
  · words h
  · obtain ⟨n, hn⟩ := aligned
    have pc : wordPc p 12 = BitVec.ofNat 64 (4*(4*n+12)) := by
      rw [pc_eq, hn, ← BitVec.ofNat_add, show 16*n + 4*12 = 4*(4*n+12) by omega]
    have pad : padding (4*n+12) 4 = 0 := by simp [padding]
    refine .block (.align ⟨by decide, by decide⟩ pc (q := wordPc p 12) (pcs := [])
      (by rw [pad]; exact .nil _) ?_)
    repeat' first | exact Placed.nil _ | refine Loaded.word h rfl (by decide +kernel) rfl ?_
  · change Layout im _ (wordPc p 2) _
    words h
  · words h

private theorem transformAt (h : Loaded im (.block transform) p) :
    FunctionAt im (.block transform) p := by
  apply h.finish 5 rfl
  words h

private theorem smearAt (h : Loaded im (.block smear) p) :
    FunctionAt im (.block smear) p := by
  apply h.finish 9 rfl
  words h

private theorem lowAt (h : Loaded im (.block lowRound) p) :
    FunctionAt im (.block lowRound) p := by
  apply h.finish 22 rfl
  words h

/-- The unconditional jump bypasses any padding and repeats the same head.
The zero branch skips every remaining arm to reach the shared last round. -/
private theorem arm {init head tail : Prog isa} {start test back : Addr}
    (exit : Linked.Test im (.vg (.zero .x .x0)) test r)
    (edge : Linked.Edge im back start) (first : Layout im init p start)
    (shared : Layout im head start test) (more : Layout im tail (test+4) back) :
    Layout im (scheduleLoop init head tail) p r :=
  .seq first (.seq shared (.exitZero exit (.seq more (.jump edge shared))))

section
variable (h : Loaded im scheduleCore p) (helpers : ScheduleHelpers im)
include h helpers

private theorem smallAt : Layout im schedule128 (wordPc p 20) (wordPc p 64) := by
  refine arm (h.test _ 23 64 (by decide) rfl) (h.edge 25 21 (by decide) rfl) ?_
    (.seq (q := wordPc p 22) ?_ (h.bl (roundAt helpers.round) rfl)) ?_
  · words h
  · words h
  · exact h.bl (i := 24) (mangleAt helpers.mangle helpers.aligned) rfl

private theorem mediumAt : Layout im schedule192 (wordPc p 28) (wordPc p 64) := by
  have mangle := mangleAt helpers.mangle helpers.aligned
  have round := roundAt helpers.round
  have smear := smearAt helpers.smear
  refine arm (h.test _ 42 64 (by decide) rfl) (h.edge 45 35 (by decide) rfl)
    (.seq (q := wordPc p 30) ?_ (.seq (h.bl (transformAt helpers.transform) rfl) ?_))
    (.seq (q := wordPc p 36) ?_ (.seq (h.bl round rfl)
      (.seq (q := wordPc p 38) ?_ (.seq (h.bl mangle rfl) (.seq (h.bl smear rfl)
        (.seq (h.bl mangle rfl) (h.bl round rfl)))))))
    (.seq (h.bl (i := 43) mangle rfl) (h.bl smear rfl))
  all_goals words h

private theorem largeAt : Layout im schedule256 (wordPc p 48) (wordPc p 64) := by
  have mangle := mangleAt helpers.mangle helpers.aligned
  refine arm (h.test _ 55 64 (by decide) rfl) (h.edge 63 51 (by decide) rfl)
    (.seq (q := wordPc p 49) ?_ (.seq (h.bl (transformAt helpers.transform) rfl) ?_))
    (.seq (q := wordPc p 52) ?_ (.seq (h.bl mangle rfl)
      (.seq (q := wordPc p 54) ?_ (h.bl (roundAt helpers.round) rfl))))
    (.seq (h.bl (i := 56) mangle rfl) (.seq (q := wordPc p 61) ?_
      (.seq (h.bl (lowAt helpers.low) rfl) ?_)))
  all_goals words h

private theorem initAt : Layout im scheduleInit (wordPc p 0) (wordPc p 18) := by
  refine .seq (q := wordPc p 2) ?_ (.seq (h.bl (preheatAt helpers.preheat) rfl)
    (.seq (q := wordPc p 5) ?_ (.seq (h.bl (transformAt helpers.transform) rfl)
      (.seq (q := wordPc p 10) ?_ (.seq (q := wordPc p 17)
        (.branch (h.test decrypting 10 13 (by decide) rfl) ?_
          (.exit (show Layout im _ (wordPc p 11) _ from ?_) (h.edge 12 17 (by decide) rfl))) ?_)))))
  all_goals words h

private theorem lastAt : Layout im scheduleLast (wordPc p 64) (wordPc p 78) := by
  refine .seq (q := wordPc p 66) ?_ (.seq (q := wordPc p 72)
    (.branch (h.test decrypting 66 72 (by decide) rfl) (.block (.nil _))
      (show Layout im _ (wordPc p 67) _ from ?_))
    (.seq (q := wordPc p 75) ?_ (.seq (h.bl (transformAt helpers.transform) rfl) ?_)))
  all_goals words h

theorem scheduleCoreLayout :
    ∃ r, Layout im scheduleCore p r ∧ im.fetch r = some (.ofNat 32 AArch64.retWord) := by
  apply h.finish 78 rfl
  exact .seq (initAt h helpers) (.seq
    (.branch (h.test _ 18 48 (by decide) rfl) (largeAt h helpers)
      (.branch (h.test _ 19 28 (by decide) rfl) (mediumAt h helpers) (smallAt h helpers)))
    (lastAt h helpers))

end

/-- Encryption and decryption enter the same schedule core at distinct call offsets. -/
theorem setKeyLayout (dec : Bool) (caller : Loaded im (setKey dec) p)
    (core : Loaded im scheduleCore (helperPc im "schedule_core")) (helpers : ScheduleHelpers im) :
    ∃ r, Layout im (setKey dec) p r ∧ im.fetch r = some (.ofNat 32 AArch64.retWord) := by
  have inner := scheduleCoreLayout core helpers
  cases dec
  · apply caller.finish 12 rfl
    refine .seq (q := wordPc p 6) ?_ (.seq (q := wordPc p 8) ?_ (.seq (caller.bl inner rfl) ?_))
    all_goals words caller
  · apply caller.finish 16 rfl
    refine .seq (q := wordPc p 6) ?_ (.seq (q := wordPc p 13) ?_ (.seq (caller.bl inner rfl) ?_))
    all_goals words caller

/-! Both widths of the cipher core jump over the body to a shared
substitution step. The same conditional branch tests every round. -/
private theorem roundsAt {body entry : List Instr} {start shared test : Addr}
    (jump : Linked.Edge im p shared)
    (back : Linked.Test im (.vg (.nonzero .w .x8)) test start)
    (round : Layout im (.block body) start shared)
    (step : Layout im (.block entry) shared test) :
    Layout im (coreRounds body entry) p (test+4) :=
  .jump jump (.seq step (.branch back (.loop (.seq round step) back) (.block (.nil _))))

private theorem encOneAt (h : Loaded im encryptOne p) : FunctionAt im encryptOne p := by
  apply h.finish 51 rfl
  refine .seq (q := wordPc p 2) ?_ (.seq ?_ (.seq
    (roundsAt (h.edge 11 30 (by decide) rfl) (h.test _ 43 12 (by decide) rfl) ?_ ?_)
    (show Layout im _ (wordPc p 44) _ from ?_)))
  all_goals words h

set_option maxHeartbeats 600000 in
private theorem encPairAt (h : Loaded im encryptPair p) : FunctionAt im encryptPair p := by
  apply h.finish 89 rfl
  refine .seq (q := wordPc p 2) ?_ (.seq ?_ (.seq
    (roundsAt (h.edge 17 51 (by decide) rfl) (h.test _ 76 20 (by decide) rfl) ?_ ?_)
    (show Layout im _ (wordPc p 77) _ from ?_)))
  all_goals words h

private theorem decOneAt (h : Loaded im decryptOne p) : FunctionAt im decryptOne p := by
  apply h.finish 61 rfl
  refine .seq (q := wordPc p 2) ?_ (.seq ?_ (.seq
    (roundsAt (h.edge 18 41 (by decide) rfl) (h.test _ 54 20 (by decide) rfl) ?_ ?_)
    (show Layout im _ (wordPc p 55) _ from ?_)))
  all_goals words h

set_option maxHeartbeats 600000 in
private theorem decPairAt (h : Loaded im decryptPair p) : FunctionAt im decryptPair p := by
  apply h.finish 105 rfl
  refine .seq (q := wordPc p 2) ?_ (.seq ?_ (.seq
    (roundsAt (h.edge 24 68 (by decide) rfl) (h.test _ 93 28 (by decide) rfl) ?_ ?_)
    (show Layout im _ (wordPc p 94) _ from ?_)))
  all_goals words h

private theorem encPreheatAt (h : Loaded im (.block encryptPreheat) p) :
    FunctionAt im (.block encryptPreheat) p := by
  apply h.finish 6 rfl
  words h

private theorem decPreheatAt (h : Loaded im (.block decryptPreheat) p) :
    FunctionAt im (.block decryptPreheat) p := by
  apply h.finish 9 rfl
  words h

/-- The one-block encryption helpers also serve CTR and CBC. -/
structure EncryptHelpers (im : Image) : Prop where
  preheat : Loaded im (.block encryptPreheat) (helperPc im "encrypt_preheat")
  one : Loaded im encryptOne (helperPc im "encrypt_core")

/-- The one-block decryption helpers also serve CBC. -/
structure DecryptHelpers (im : Image) : Prop where
  invPreheat : Loaded im (.block decryptPreheat) (helperPc im "decrypt_preheat")
  invOne : Loaded im decryptOne (helperPc im "decrypt_core")

/-- Each wrapper calls only its own preheat and single-block core. -/
theorem blockLayout (dec : Bool) (caller : Loaded im (if dec then decrypt else encrypt) p)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im) :
    ∃ r, Layout im (if dec then decrypt else encrypt) p r ∧ im.fetch r = some (.ofNat 32 AArch64.retWord) := by
  cases dec
  · change EncryptHelpers im at helpers
    apply caller.finish 7 rfl
    refine .seq (q := wordPc p 3) ?_ (.seq (caller.bl (encPreheatAt helpers.preheat) rfl)
      (.seq (caller.bl (encOneAt helpers.one) rfl) ?_))
    all_goals words caller
  · change DecryptHelpers im at helpers
    apply caller.finish 7 rfl
    refine .seq (q := wordPc p 3) ?_ (.seq (caller.bl (decPreheatAt helpers.invPreheat) rfl)
      (.seq (caller.bl (decOneAt helpers.invOne) rfl) ?_))
    all_goals words caller

/-- CTR also processes pairs of blocks in parallel. -/
structure CtrHelpers (im : Image) : Prop extends EncryptHelpers im where
  pair : Loaded im encryptPair (helperPc im "encrypt_2x")

/-- Both directions are reachable in the same CBC function. -/
structure CbcHelpers (im : Image) : Prop extends EncryptHelpers im, DecryptHelpers im where
  invPair : Loaded im decryptPair (helperPc im "decrypt_2x")

/-- Even counts enter the same pair loop as the fall-through after one
odd block. A single block branches directly to the restore sequence. -/
theorem ctrLayout (h : Loaded im ctr p) (helpers : CtrHelpers im) :
    ∃ r, Layout im ctr p r ∧ im.fetch r = some (.ofNat 32 AArch64.retWord) := by
  have pairs : Layout im ctrPairs (wordPc p 24) (wordPc p 42) := by
    refine .seq ?_ (.loop (.seq (q := wordPc p 30) ?_
      (.seq (h.bl (encPairAt helpers.pair) rfl) ?_)) (h.test _ 41 29 (by decide) rfl))
    all_goals words h
  apply h.finish 47 rfl
  refine .seq ?_ (.seq (.branch (h.test _ 6 42 (by decide) rfl) (.block (.nil _))
    (.seq (q := wordPc p 11) (show Layout im _ (wordPc p 7) _ from ?_)
      (.seq (h.bl (encPreheatAt helpers.preheat) rfl) (.seq ?_
        (.branch (h.test _ 14 24 (by decide) rfl) pairs
          (.seq (.seq (q := wordPc p 16) (show Layout im _ (wordPc p 15) _ from ?_)
            (.seq (h.bl (encOneAt helpers.one) rfl) ?_))
            (.branch (h.test _ 23 42 (by decide) rfl) (.block (.nil _)) pairs))))))) ?_)
  all_goals words h

private theorem cbcEncAt (h : Loaded im cbc p) (helpers : EncryptHelpers im) :
    Layout im cbcEnc (wordPc p 3) (wordPc p 20) := by
  refine .seq (.seq (q := wordPc p 8) ?_ (h.bl (encPreheatAt helpers.preheat) rfl))
    (.jump (h.edge 9 12 (by decide) rfl) (.seq
      (.loop (.seq (q := wordPc p 14) ?_ (.seq (h.bl (encOneAt helpers.one) rfl) ?_))
        (h.test _ 17 12 (by decide) rfl)) (show Layout im _ (wordPc p 18) _ from ?_)))
  all_goals words h

private theorem cbcDecAt (h : Loaded im cbc p) (helpers : CbcHelpers im)
    (aligned : ∃ n : Nat, p = BitVec.ofNat 64 (16*n)) :
    Layout im cbcDec (wordPc p 24) (wordPc p 58) := by
  have loop : Layout im (.loop cbcPair (.flags .hi)) (wordPc p 44) (wordPc p 52) := by
    refine .loop (.seq (q := wordPc p 45) ?_ (.seq (h.bl (decPairAt helpers.invPair) rfl) ?_))
      (h.test _ 51 44 (by decide) rfl)
    all_goals words h
  obtain ⟨n, hn⟩ := aligned
  have pc (i : Nat) : wordPc p i = BitVec.ofNat 64 (4*(4*n+i)) := by
    rw [pc_eq, hn, ← BitVec.ofNat_add, show 16*n + 4*i = 4*(4*n+i) by omega]
  -- The even branch skips the NOP at word 43. Only odd fall-through fetches it.
  have even : Placed im [.vg (.align 4)] (wordPc p 44) (wordPc p 44) := by
    refine .align ⟨by decide, by decide⟩ (pc 44) (pcs := []) ?_ (.nil _)
    rw [show padding (4*n+44) 4 = 0 by simp [padding]]
    exact .nil _
  have odd : Placed im [.vg (.align 4)] (wordPc p 43) (wordPc p 44) := by
    refine .align ⟨by decide, by decide⟩ (pc 43) (pcs := [wordPc p 43]) ?_ (.nil _)
    rw [show padding (4*n+43) 4 = 1 by simp [padding]]
    exact .cons (h.plain 43 nopWord rfl) (.nil _)
  refine .seq (q := wordPc p 33) ?_ (.seq (h.bl (decPreheatAt helpers.invPreheat) rfl)
    (.seq ?_ (.seq (.branch (h.test _ 35 44 (by decide) rfl) (.seq (.block even) loop)
      (.seq (.seq (q := wordPc p 37) (show Layout im _ (wordPc p 36) _ from ?_)
        (.seq (h.bl (decOneAt helpers.invOne) rfl) ?_))
        (.branch (h.test _ 42 52 (by decide) rfl) (.block (.nil _)) (.seq (.block odd) loop)))) ?_)))
  all_goals words h

private theorem route {cond q} (test : Linked.Test im cond p q) : Routes im cond p q (p+4) := by
  obtain ⟨_, fetch, take⟩ := test.step
  exact .direct fetch take test.dest

/-- Empty CBC returns at the encryption RET. Decryption has its own RET. -/
theorem cbcThroughRet (h : Loaded im cbc p) (helpers : CbcHelpers im)
    (aligned : ∃ n : Nat, p = BitVec.ofNat 64 (16*n)) : ThroughRet im cbc p := by
  have ret := h.plain 20 AArch64.retWord rfl
  have cmp : Placed im [.cmpImmW .x5 0] (wordPc p 1) (wordPc p 2) :=
    h.word rfl (by decide +kernel) rfl (.nil _)
  exact .branch (route (h.test _ 0 20 (by decide) rfl))
    (((Placed.nil _).lifts (supported (by decide))).routine ret)
    (.cmp cmp (supported (by decide +kernel)) (.branch (route (h.test _ 2 24 (by decide) rfl))
      (((cbcDecAt h helpers aligned).lifts (by decide +kernel)).routine (h.plain 58 AArch64.retWord rfl))
      (((cbcEncAt h helpers.toEncryptHelpers).lifts (by decide +kernel)).routine ret)))

end ArmPilot.Routine

/-- info: 'ArmPilot.Routine.setKeyLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.setKeyLayout

/-- info: 'ArmPilot.Routine.ctrLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.ctrLayout

/-- info: 'ArmPilot.Routine.blockLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.blockLayout
