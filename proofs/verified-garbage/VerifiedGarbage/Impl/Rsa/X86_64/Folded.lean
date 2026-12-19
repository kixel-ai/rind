module

public import VerifiedGarbage.Impl.Rsa.X86_64.Checked
public import VerifiedGarbage.Impl.Rsa.X86_64.WordIO
public import VerifiedGarbage.Impl.Rsa.X86_64.Compare8
public import VerifiedGarbage.Impl.Rsa.X86_64

/-!
# `vg_rsa_public_precomputed_checked` on x86-64

`vg_rsa_public_precomputed`'s computation (`Impl/Rsa/X86_64.lean`) with
words in and out (`WordIO`, `Compare8`), for an odd `e` (`Checked.guarded`):
the exponentiation by `e - 1`, then one multiplication by the input itself,
which adds the last bit of `e` and leaves Montgomery form at once
(`Y x R⁻¹ = x^e` for `Y = x^(e-1) R`). The exponentiation is sixteen squares
for `e = 65537`, RSA's usual exponent (`exp65536`), and the scan of
`Precomputed.expLoop` otherwise.
-/

@[expose] public section

namespace VG.Impl.Rsa.X86_64.Folded
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public

def next : List Instr :=
  [.mov .rax (.mem (hdr sI)), .alu .sub .rax (.imm 1), .store (hdr sI) .rax]

def squareStep (mm : Nat → Nat → Nat → Prog isa) : Prog isa :=
  .seq (mm aY aY aY) (.block next)

/-- `Y := X`, then sixteen squarings: `x^65536 R`. -/
def exp65536 (mm : Nat → Nat → Nat → Prog isa) : Prog isa :=
  seqs [Precomputed.start, .block [.mov32 .rax (.imm 16), .store (hdr sI) .rax],
    .loop (squareStep mm) .ne]

/-- ZF set iff `e` is 65537: `e` from the header, saturated as
`Checked.expCheck` reads it (into `r11`). -/
def is65537 : Prog isa :=
  .seq (.block [.mov .r8 (.mem (hdr sE)), .mov .r9 (.mem (hdr sElen))])
    (.seq Checked.expCheck (.block [.alu .cmp .r11 (.imm 65537)]))

/-- `x^(e-1) R`, for an odd `e`. -/
def exp (mm : Nat → Nat → Nat → Prog isa) : Prog isa :=
  .seq is65537 (.ite .e (exp65536 mm) (Precomputed.expLoop mm))

/-- `X = input R mod m`, the exponentiation, and the result. -/
def expAll (mm : Nat → Nat → Nat → Prog isa) : Prog isa := seqs [mm aXm aX aR2, exp mm, mm aY aX aY]

/-- `expAll` by a call: the ADX functions, with and without AVX512_IFMA,
call the same one. -/
def expCall (mm : Nat → Nat → Nat → Prog isa) : Prog isa := .call "vg_rsa_public_exp_adx" (expAll mm)

/-- The computation, once the values are accepted; `ex` is `expAll`, or a
call of it. -/
def rest (mm : Nat → Nat → Nat → Prog isa) (ex : Prog isa := expAll mm) : Prog isa := seqs [
  .block [.mov .rsi (.mem (hdr sIn)), .mov .rcx (.mem (hdr sK)), .mov .rbx (.mem (hdr (sArr aX)))],
  WordIO.load,
  -- The mask of `input < m`.
  .block [.mov .r12 (.mem (hdr sW)), .mov .rbx (.mem (hdr (sArr aX))),
    .mov .r10 (.mem (hdr (sArr aN))), .alu32 .xor .rbp (.reg .rbp)],
  Compare8.code,
  -- `-m⁻¹`, and the number 1.
  .block (([.store (hdr sMask) .rbp, .mov .rbx (.mem (at0 .r10))] : List Instr) ++ minv ++
    ([.store (hdr sMinv) .r15, .mov32 .rdx (.imm 1), .alu32 .xor .rcx (.reg .rcx)] : List Instr)),
  setWord aOne .rcx,
  ex,
  .block [.mov .rbx (.mem (hdr (sArr aY))), .mov .rsi (.mem (hdr sOut)), .mov .rcx (.mem (hdr sK)),
    .mov .r15 (.mem (hdr sMask))],
  WordIO.store,
  .block (([.mov .rax (.mem (hdr sMask)), .alu .and .rax (.imm 1)] : List Instr) ++ exit)]

def code (mm : Nat → Nat → Nat → Prog isa) (ex : Prog isa := expAll mm) : Prog isa :=
  .seq (.block Precomputed.entry)
    (.seq (seqs (Precomputed.loadWith Compare8.code)) (.ite .e fail (rest mm ex)))

def checked (mm : Nat → Nat → Nat → Prog isa) (ex : Prog isa := expAll mm) : Prog isa :=
  Checked.guarded (code mm ex)

end VG.Impl.Rsa.X86_64.Folded
