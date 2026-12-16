module

public import VerifiedGarbage.Impl.Mont.AArch64

/-! # Montgomery products with the modulus's words in registers, on AArch64

A function that computes one modulus's products has registers to spare: with
the modulus's first words in some (`ms`), the reductions load only the others,
which a product of `mulR` loads twice a round. -/

@[expose] public section

namespace VG.Impl.Mont.AArch64

open VG.AArch64 VG.Impl.Mont

/-- Word `j` of the modulus at `mo`: a register of `ms`, or a load. -/
def mSrc (ms : List Reg) (mo j : Nat) : Src := match ms[j]? with
  | some r => .reg r
  | none => .mem (mo + 8 * j)

/-- The modulus's words `j`, …, `j + k - 1`. -/
def mWordsRegs (ms : List Reg) (mo : Nat) : Nat → Nat → List RWord
  | _, 0 => []
  | j, k + 1 => .gen (mSrc ms mo j) :: mWordsRegs ms mo (j + 1) k

/-- `round` for a general modulus, its first words in `ms`. -/
def roundRegs (M : Mod) (ra rb : Reg) (ms : List Reg) (a b i : Nat) : List Instr :=
  prodRow M ra rb a b i ++
    .mul .x .x1 (win M.n i 0) .x6 :: row .x0 .x1 (wins M.n i) (mWordsRegs ms M.mo 0 M.n)

/-- `mulR` for a general modulus, its first words loaded into `ms`. -/
def mulKeep (M : Mod) (ra rb ro : Reg) (ms : List Reg) (o a b : Nat) : List Instr :=
  let low := (List.range M.n).map (win M.n M.n)
  loadsR .x0 ms M.mo ++ mulSetup M rb b ++ (List.range M.n).flatMap (roundRegs M ra rb ms a b) ++
    csubR M low (win M.n M.n M.n) ++ storesR ro low o

/-- `mulKeep` where `ms` holds the modulus's first words, and `x6` its `minv`, already. -/
def mulHeld (M : Mod) (ra rb ro : Reg) (ms : List Reg) (o a b : Nat) : List Instr :=
  let low := (List.range M.n).map (win M.n M.n)
  zero7 :: (loadsR rb (bRegs.take M.n) b ++ zeros (accClear M.n)) ++
    (List.range M.n).flatMap (roundRegs M ra rb ms a b) ++ csubR M low (win M.n M.n M.n) ++ storesR ro low o

end VG.Impl.Mont.AArch64
