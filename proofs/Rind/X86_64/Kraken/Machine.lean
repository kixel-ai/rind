module
public import Rind.X86_64.Kraken.Link

/-!
# A machine and a site for an entry state

Every premise of a bound routine can be met at once. `machine_exists` builds
the Kraken machine a model state describes, and `Site.beside` links the text
beside the one symbol it names.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- The memory that maps just the addresses `as`. -/
def image (m : VG.Mem) : List VG.Addr → DataMem
  | [] => ∅
  | a :: as => (image m as).insert a (.ofBitVec (m a))

theorem image_mem {m : VG.Mem} {as : List VG.Addr} {a : VG.Addr} (h : a ∈ as) : a ∈ image m as := by
  induction h with
  | head => exact Std.ExtHashMap.mem_insert_self
  | tail _ _ ih => exact Std.ExtHashMap.mem_insert.mpr (.inr ih)

theorem image_bytes (m : VG.Mem) (as : List VG.Addr) : Bytes m (image m as) := by
  induction as with
  | nil => intro a b h; simp [image] at h
  | cons a as ih =>
    intro x b h
    rw [image, Std.ExtHashMap.getElem?_insert] at h
    split at h
    · rename_i same
      cases h
      rw [eq_of_beq same]
    · exact ih x b h

/-- The registers of `s`, and its flags with the ones it leaves unknown clear. -/
def machine (s : Cpu) (d : DataMem) : MachineData where
  regs :=
    { rax := .ofBitVec (s.gpr .rax), rbx := .ofBitVec (s.gpr .rbx), rcx := .ofBitVec (s.gpr .rcx)
      rdx := .ofBitVec (s.gpr .rdx), rsi := .ofBitVec (s.gpr .rsi), rdi := .ofBitVec (s.gpr .rdi)
      rsp := .ofBitVec (s.gpr .rsp), rbp := .ofBitVec (s.gpr .rbp), r8 := .ofBitVec (s.gpr .r8)
      r9 := .ofBitVec (s.gpr .r9), r10 := .ofBitVec (s.gpr .r10), r11 := .ofBitVec (s.gpr .r11)
      r12 := .ofBitVec (s.gpr .r12), r13 := .ofBitVec (s.gpr .r13), r14 := .ofBitVec (s.gpr .r14)
      r15 := .ofBitVec (s.gpr .r15) }
  zmms :=
    let low r := s.zmm r
    let high r := s.zmmHiH r ++ s.ymmH r
    { zmm0 := low .xmm0, zmm1 := low .xmm1, zmm2 := low .xmm2, zmm3 := low .xmm3
      zmm4 := low .xmm4, zmm5 := low .xmm5, zmm6 := low .xmm6, zmm7 := low .xmm7
      zmm8 := low .xmm8, zmm9 := low .xmm9, zmm10 := low .xmm10, zmm11 := low .xmm11
      zmm12 := low .xmm12, zmm13 := low .xmm13, zmm14 := low .xmm14, zmm15 := low .xmm15
      zmm16 := high .xmm16, zmm17 := high .xmm17, zmm18 := high .xmm18, zmm19 := high .xmm19
      zmm20 := high .xmm20, zmm21 := high .xmm21, zmm22 := high .xmm22, zmm23 := high .xmm23
      zmm24 := high .xmm24, zmm25 := high .xmm25, zmm26 := high .xmm26, zmm27 := high .xmm27
      zmm28 := high .xmm28, zmm29 := high .xmm29, zmm30 := high .xmm30, zmm31 := high .xmm31 }
  status := ⟨s.cf.getD false, false, false, s.zf.getD false, s.sf.getD false, s.of.getD false⟩
  dmem := d

theorem machine_related (s : Cpu) (d : DataMem) : Related s (machine s d) where
  gpr r := by cases r <;> rfl
  zmm r := by cases r <;> rfl
  upper r := by cases r <;> rfl
  cf b h := by simp [machine, h]
  of b h := by simp [machine, h]
  zf b h := by simp [machine, h]
  sf b h := by simp [machine, h]

/-- Any state whose regions do not wrap describes some machine. -/
theorem machine_exists (s : State) (fits : ∀ r ∈ s.vg.rd ++ reach s, r.base.toNat + r.len ≤ 2 ^ 64) :
    ∃ k : MachineData, Matches s.vg k ∧ Mapped k.dmem s := by
  let as := (s.vg.rd ++ reach s).flatMap fun r => (List.range r.len).map fun i => r.base + BitVec.ofNat 64 i
  have mapped : Mapped (image s.vg.mem as) s := by
    refine ⟨fun r hr x hx => image_mem (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr
      ⟨(x - r.base).toNat, List.mem_range.mpr hx, ?_⟩⟩), fits⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact ⟨machine s.vg (image s.vg.mem as),
    { machine_related s.vg _ with bytes := image_bytes _ _, regions := mapped.regions }, mapped⟩

/-- Whether a text of less than a gigabyte names no symbol but `name`, no
further than a gigabyte into it, and reads no static. -/
def Text.names (T : Text) (name : String) : Bool :=
  decide (T.offset T.length < 2 ^ 30) && T.all fun
    | .instr i _ => match symbol i, i with
      | some m, _ => m.name == name && decide (m.disp.natAbs < 2 ^ 30)
      | none, .rip .. => false
      | none, _ => true
    | _ => true

theorem Text.offset_le (T : Text) (n : Nat) : T.offset n ≤ T.offset T.length := by
  unfold Text.offset
  rw [List.take_length]
  conv => rhs; rw [← List.take_append_drop n T, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem beside {a : VG.Addr} {disp : Int} {off : Nat} (hd : disp.natAbs < 2 ^ 30) (ho : off < 2 ^ 30) :
    (a + BitVec.ofInt 64 disp - (Int64.ofBitVec a + Int64.ofNat off).toBitVec).toInt = disp - off := by
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat',
    show a + BitVec.ofInt 64 disp - (a + BitVec.ofNat 64 off) = BitVec.ofInt 64 (disp - off) by
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast]
      bv_omega,
    BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem symbol_alignment {i : Instr} {m : SymOp} (h : symbol i = some m) : alignment i = 1 := by
  unfold alignment
  split
  · exact nomatch (show none = some m from h)
  · exact nomatch (show none = some m from h)
  · rfl

/-- A linker may put such a text right where its symbol starts. -/
def Site.beside {T : Text} (N : Needs) (name : String) (addr : String → VG.Addr) (sound : T.sound = true)
    (ok : T.names name = true) : Site N T where
  start := .ofBitVec (addr name)
  addr := addr
  sound := sound
  near n i size here a ha := by
    simp only [Text.names, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    have fits := ok.2 _ (List.mem_of_getElem? here)
    have small := Nat.lt_of_le_of_lt (T.offset_le (n + 1)) ok.1
    simp only at fits
    unfold target at ha
    split at ha <;> rename_i sym
    · rw [sym] at fits
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fits
      cases ha
      rw [fits.1]
      have far := Ground.beside (a := addr name) fits.2 small
      simp only [Text.pc]
      omega
    · rw [sym] at fits; cases fits
    · cases ha
  aligned i size here a ha := by
    simp only [Text.names, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    have fits := ok.2 _ here
    simp only at fits
    cases sym : symbol i with
    | some m => rw [symbol_alignment sym, Nat.mod_one]
    | none =>
      rw [sym] at fits
      unfold target at ha
      rw [sym] at ha
      split at ha <;> first | cases fits | cases ha
      rename_i h; cases h

/-- A state a routine starts from that some machine is in. -/
structure Starts (Pre : State → Prop) (s : State) : Prop where
  pre : Pre s
  zeros : ∀ n, s.vg.unknowns n = 0
  fits : ∀ r ∈ s.vg.rd ++ reach s, r.base.toNat + r.len ≤ 2 ^ 64

/-- info: 'Rind.X86_64.Ground.machine_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms machine_exists

end Rind.X86_64.Ground
