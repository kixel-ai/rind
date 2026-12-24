module

public import VerifiedGarbage.Impl.Weierstrass.JacMul
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Comb

/-!
# Short Weierstrass curves on AArch64: scalar multiplication by windows

`[k]P` for a point `P` known only at run time and `k < 2^(64 n)`, by
signed 4-bit windows. The scalar is recoded as `k' = k + 8 Σ_{j<J} 16^j`
(`addConst`, `J = 16 n + 1` digits, so `k' < 16^J`), whose nibbles `k'_j`
give the digits `d_j = k'_j - 8 ∈ [-8, 7]` with `k = Σ_j d_j 16^j`. The
table `[m]P` for `m = 1 … 8` is built in the working space (`build`: `P`,
then a loop of seven complete additions, each copied into its entry); then, from `R = O`, for `j = J - 1` down
to `0`, `R = 16 R + [d_j]P`: four doublings (in Jacobian coordinates, `quad`), the
entry of `|d_j|` selected in
constant time and negated for a negative digit, and a complete addition. The
formulas are those for `a = -3` (`dblJ`, `rcb3`, with `b` in `S.b3`).

The digits are secret: every entry's every word is loaded and masked
(`selectWord`), the masks of the magnitudes as for the comb (`digit`), and
`y` negated by a mask of the digit's sign (`negY`). The counter `x19` is
public, as are every address and branch.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

namespace WinCfg

variable (K : WinCfg)

/-- `8 Σ_{j<J} 16^j`, the recoding's offset. -/
def offset (J : Nat) : Nat := 8 * ((16 ^ J - 1) / 15)

/-- `[dst] = [src] + c`, `n + 1` words from `n` (`c < 2^(64 (n + 1))`): `c` to
`dst`, then the carry chain of `src` (with a top word of zero) and `dst`, in the
registers `low n` and `top n`. -/
def addConst (n src dst c : Nat) : List Instr :=
  setConst (n + 1) dst c ++ loads (low n) src ++ [.movz .x (top n) 0 0] ++
    chain (.adds .x) (.adcs .x) (low n ++ [top n]) dst ++ stores (low n ++ [top n]) dst

/-- `[x1 + o] = [src]`, `n` words, through `x4`. -/
def storeWords (n o src : Nat) : List Instr :=
  (List.range n).flatMap fun i => [ld .x4 (src + 8 * i), .str .x .x4 .x1 (o + 8 * i)]

/-- `x1` at entry `8 - x19` of the table. -/
def entryPtr : List Instr :=
  [.movz .x .x2 (BitVec.ofNat 16 (24 * K.M.n)) 0, .mul .x .x2 .x19 .x2, .movz .x .x1 (BitVec.ofNat 16 (K.tblPt 8).x) 0,
    .add .x .x1 .x0 .x1, .sub .x .x1 .x1 .x2]

/-- `D` into entry `8 - x19` of the table, for `x19 ≤ 6`. -/
def storeEntry : Prog isa :=
  .block (entryPtr K ++ (storeWords K.M.n 0 K.D.x ++ (storeWords K.M.n (8 * K.M.n) K.D.y ++
    storeWords K.M.n (16 * K.M.n) K.D.z)))

/-- `D = E + P`: inline, or `R = P` (which the table's build leaves free)
then `D = R + E` by a call (`addP`, or `ca`), the same sum as Algorithm 4 is
symmetric. -/
def addEP (pa : Option AddFn) (ca : Option (Prog isa) := none) : Prog isa :=
  match ca with
  | some a => .seq (.block (copyPt K.M.n K.R K.P)) a
  | none => match pa with
    | none => fprogB K.M (rcb3 K.S K.E K.P K.D)
    | some f => .seq (.block (copyPt K.M.n K.R K.P)) (addP K.M K.S K.R K.E K.D (some f))

/-- An entry of the table, with `E = [m]P` and `x19 = 8 - m`: `D = E + P`
(`[m + 1]P`), then `E = D`, and `D` into entry `m + 1`. -/
def buildStep (pa : Option AddFn := none) (ca : Option (Prog isa) := none) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (addEP K pa ca) <|
  .seq (.block (copyPt K.M.n K.E K.D)) (storeEntry K)

/-- The table: `[1]P = P`, then `[m + 1]P = [m]P + P` by a loop of seven
additions into `D`, each copied into its entry (`storeEntry`). -/
def build (pa : Option AddFn := none) (ca : Option (Prog isa) := none) : Prog isa :=
  .seq (.block (copyPt K.M.n (K.tblPt 1) K.P ++ copyPt K.M.n K.E K.P ++ [.movz .x .x19 7 0]))
    (.loop (buildStep K pa ca) (.nonzero .x .x19))

/-- `x4 |= [x0 + d] & mask m`, through `x9` and `x2`. -/
def loadCand (d m : Nat) : List Instr :=
  [ld .x9 d, .logic .and .x .x2 .x9 (maskReg m), .logic .orr .x .x4 .x4 .x2]

/-- Word `w` of coordinate `c` (`0`, `1`, `2` for `X`, `Y`, `Z`) of the entry of
the magnitude whose mask is all ones, into `[o + 8 w]`: `(0 : R : 0)` for `0`. -/
def selectWord (c o w : Nat) : List Instr :=
  [.movz .x .x4 0 0] ++
    (if c = 1 then const64 .x9 (wordOf K.one w) ++ [.logic .and .x .x4 .x9 (maskReg 0)] else []) ++
    ((List.range 8).flatMap fun i =>
      loadCand (K.tbl + 24 * K.M.n * i + 8 * K.M.n * c + 8 * w) (i + 1)) ++
    [st .x4 (o + 8 * w)]

/-- The entry for the magnitude whose mask is all ones, into `E`. -/
def select : List Instr :=
  (List.range K.M.n).flatMap (selectWord K 0 K.E.x) ++
  (List.range K.M.n).flatMap (selectWord K 1 K.E.y) ++
  (List.range K.M.n).flatMap (selectWord K 2 K.E.z)

/-- The slots of zero, as a point (`toJ` and `fromJ` add zero to copy). -/
def zeroPt : Pt := ⟨K.zero, K.zero, K.zero⟩

/-- `R.y` = Montgomery's one where the mask `x2` is all ones, word `w`: through
`x4` and `x9`. -/
def ySelWord (w : Nat) : List Instr :=
  [ld .x9 (K.R.y + 8 * w), .bicRor .x .x9 .x9 .x2 0] ++ const64 .x4 (wordOf K.one w) ++
    [.logic .and .x .x4 .x4 .x2, .logic .orr .x .x4 .x4 .x9, st .x4 (K.R.y + 8 * w)]

/-- `R = (0 : 1 : 0)` where `E.z` is zero: `R.x` and `R.z` are zero then already. -/
def ySel : List Instr := zeroMask K.M.n K.E.z ++ (List.range K.M.n).flatMap (ySelWord K)

/-- Four-word fields use direct `2YZ` while its squares use the general multiplier. -/
def double (p o : Pt) : List FOp :=
  if K.M.n == 4 then dblJMul K.S p o else dblJ K.S p o

/-- A field program of the window, its products of four words calls where those of the complete
additions' function are. -/
def winProg (pa : Option AddFn) (M : Mod) (ops : List FOp) : Prog isa := fprogL (pa.bind AddFn.mul) M ops .v31

/-- Two doublings, `E` into `D` and back, then the count in the high half of
`x19` (the iteration's below `2 ^ 32`) less one, into `x2`. -/
def dbl2 (pa : Option AddFn) : Prog isa :=
  .seq (winProg pa K.M (double K K.E K.D)) <| .seq (winProg pa K.M (double K K.D K.E)) <|
  .block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32]

/-- `R = 16 R` but where it is `O`: into Jacobian coordinates in `E`, twice
two doublings (counted in the high half of `x19`), and back. -/
def jac (pa : Option AddFn) : Prog isa :=
  .seq (winProg pa K.M (toJ K.S K.R (zeroPt K) K.E)) <|
  .seq (.block [.movz .x .x2 2 2, .add .x .x19 .x19 .x2]) <|
  .seq (.loop (dbl2 K pa) (.nonzero .x .x2)) <|
  winProg pa K.M (fromJ K.S K.E (zeroPt K) K.R)

/-- `R = 16 R`. -/
def quad (pa : Option AddFn := none) : Prog isa := .seq (jac K pa) (.block (ySel K))

/-- Iteration `j = x19 - 1`: `R = 16 R + [d_j]P`. -/
def step (pa : Option AddFn := none) : Prog isa :=
  .seq (.block [decCounter]) <|
  .seq (quad K pa) <|
  .seq (.block (digit K.bits ++ select K ++ negY K.M K.neg K.zero K.E.y K.bits)) <|
  .seq (addP K.M K.S K.R K.E K.D pa) <|
  .block (copyPt K.M.n K.R K.D)

/-- `R = O` and the counter. -/
def init : List Instr :=
  setConst K.M.n K.R.x 0 ++ setConst K.M.n K.R.y K.one ++ setConst K.M.n K.R.z 0 ++
    [.movz .x .x19 (BitVec.ofNat 16 K.J) 0]

/-- `[k]P` into `R`, for the table of the bits of `k + offset J` at `K.bits`. -/
def window (pa : Option AddFn := none) : Prog isa :=
  .seq (build K pa) (.seq (.block (init K)) (.loop (step K pa) (.nonzero .x .x19)))

end WinCfg

end VG.Impl.Weierstrass.AArch64
