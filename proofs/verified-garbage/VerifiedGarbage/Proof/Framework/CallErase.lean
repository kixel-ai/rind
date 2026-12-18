module

public import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Code generic over a callee it calls at any depth

`Code.fillHoles` (`CallFill.lean`) fills the holes of code at its own level,
not in the bodies of the functions it calls. A function that calls the
sponge's functions, which call the permutation, reaches the permutation two
calls down, and those calls are named after it (`"vg_keccak_pad_scratch" ++
suffix`). With every call's name erased (`Code.eraseNames`), the code built
for an implementation `c` is the code built for an empty callee (a hole,
`.call _ (.block [])`) with its holes filled at every depth by `c`'s code
(`Code.fillDeep`), which the kernel checks with `c` a variable
(`kernel_rfl`). A property of every instruction (`allInstrs`, `all`), or one
that a callee's own bound bounds (the depth of its calls and frames), does not
depend on the names of calls: so it is decided once of the code with holes,
and holds of the code for every implementation that has it
(`Code.allInstrs_of_fillDeep`, `Code.all_of_fillDeep`).
-/

@[expose] public section

namespace VG

variable {M : ISA}

/-- `c` with the name of every call, in the bodies of calls too, erased. -/
def Code.eraseNames : Prog M → Prog M
  | .block is => .block is
  | .seq a b => .seq a.eraseNames b.eraseNames
  | .ite cd t e => .ite cd t.eraseNames e.eraseNames
  | .loop b cd => .loop b.eraseNames cd
  | .call _ b => .call "" b.eraseNames
  | .frame i b j => .frame i b.eraseNames j
  | .icall i _ b n => .icall i "" b.eraseNames n.eraseNames

/-- `c` with each call whose body is empty (a hole), in the bodies of calls
too, given the body `b`. -/
def Code.fillDeep (b : Prog M) : Prog M → Prog M
  | .block is => .block is
  | .seq x y => .seq (fillDeep b x) (fillDeep b y)
  | .ite cd t e => .ite cd (fillDeep b t) (fillDeep b e)
  | .loop x cd => .loop (fillDeep b x) cd
  | .call m (.block []) => .call m b
  | .call m (.block (i :: is)) => .call m (.block (i :: is))
  | .call m (.seq x y) => .call m (fillDeep b (.seq x y))
  | .call m (.ite cd t e) => .call m (fillDeep b (.ite cd t e))
  | .call m (.loop x cd) => .call m (fillDeep b (.loop x cd))
  | .call m (.call n x) => .call m (fillDeep b (.call n x))
  | .call m (.frame i x j) => .call m (fillDeep b (.frame i x j))
  | .call m (.icall i n x y) => .call m (fillDeep b (.icall i n x y))
  | .frame i x j => .frame i (fillDeep b x) j
  | .icall i m x y => .icall i m (fillDeep b x) (fillDeep b y)

theorem Code.allInstrs_eraseNames (p : M.Instr → Bool) (c : Prog M) :
    c.eraseNames.allInstrs p = c.allInstrs p := by
  induction c <;> simp_all [Code.eraseNames, Code.allInstrs]

theorem Code.all_eraseNames (p : M.Instr → Bool) (c : Prog M) :
    c.eraseNames.all p = c.all p := by
  induction c <;> simp_all [Code.eraseNames, Code.all]

theorem Code.allInstrs_fillDeep {p : M.Instr → Bool} {b : Prog M} (hb : b.allInstrs p = true) :
    ∀ {e : Prog M}, e.allInstrs p = true → (Code.fillDeep b e).allInstrs p = true
  | .block _, he => he
  | .seq x y, he => by
    simp only [Code.allInstrs, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.allInstrs, Bool.and_eq_true]
    exact ⟨allInstrs_fillDeep hb he.1, allInstrs_fillDeep hb he.2⟩
  | .ite _ t e, he => by
    simp only [Code.allInstrs, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.allInstrs, Bool.and_eq_true]
    exact ⟨allInstrs_fillDeep hb he.1, allInstrs_fillDeep hb he.2⟩
  | .loop x _, he => allInstrs_fillDeep (e := x) hb he
  | .call _ (.block []), _ => hb
  | .call _ (.block (_ :: _)), he => he
  | .call _ (.seq x y), he => allInstrs_fillDeep (e := .seq x y) hb he
  | .call _ (.ite cd t e), he => allInstrs_fillDeep (e := .ite cd t e) hb he
  | .call _ (.loop x cd), he => allInstrs_fillDeep (e := .loop x cd) hb he
  | .call _ (.call n x), he => allInstrs_fillDeep (e := .call n x) hb he
  | .call _ (.frame i x j), he => allInstrs_fillDeep (e := .frame i x j) hb he
  | .call _ (.icall i n x y), he => allInstrs_fillDeep (e := .icall i n x y) hb he
  | .frame _ x _, he => by
    simp only [Code.allInstrs, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.allInstrs, Bool.and_eq_true]
    exact ⟨⟨he.1.1, allInstrs_fillDeep hb he.1.2⟩, he.2⟩
  | .icall _ _ x y, he => by
    simp only [Code.allInstrs, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.allInstrs, Bool.and_eq_true]
    exact ⟨⟨he.1.1, allInstrs_fillDeep hb he.1.2⟩, allInstrs_fillDeep hb he.2⟩

theorem Code.all_fillDeep {p : M.Instr → Bool} {b : Prog M} (hb : b.all p = true) :
    ∀ {e : Prog M}, e.all p = true → (Code.fillDeep b e).all p = true
  | .block _, he => he
  | .seq x y, he => by
    simp only [Code.all, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.all, Bool.and_eq_true]
    exact ⟨all_fillDeep hb he.1, all_fillDeep hb he.2⟩
  | .ite _ t e, he => by
    simp only [Code.all, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.all, Bool.and_eq_true]
    exact ⟨all_fillDeep hb he.1, all_fillDeep hb he.2⟩
  | .loop x _, he => all_fillDeep (e := x) hb he
  | .call _ (.block []), _ => hb
  | .call _ (.block (_ :: _)), he => he
  | .call _ (.seq x y), he => all_fillDeep (e := .seq x y) hb he
  | .call _ (.ite cd t e), he => all_fillDeep (e := .ite cd t e) hb he
  | .call _ (.loop x cd), he => all_fillDeep (e := .loop x cd) hb he
  | .call _ (.call n x), he => all_fillDeep (e := .call n x) hb he
  | .call _ (.frame i x j), he => all_fillDeep (e := .frame i x j) hb he
  | .call _ (.icall i n x y), he => all_fillDeep (e := .icall i n x y) hb he
  | .frame _ x _, he => by
    simp only [Code.all, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.all, Bool.and_eq_true]
    exact ⟨⟨he.1.1, all_fillDeep hb he.1.2⟩, he.2⟩
  | .icall _ _ x y, he => by
    simp only [Code.all, Bool.and_eq_true] at he
    simp only [Code.fillDeep, Code.all, Bool.and_eq_true]
    exact ⟨⟨he.1.1, all_fillDeep hb he.1.2⟩, all_fillDeep hb he.2⟩

/-- A property of every instruction of `a`, from the code with holes `e` and
the callee `b`, where `a` with its names erased is `e` with its holes filled
by `b`. -/
theorem Code.allInstrs_of_fillDeep {p : M.Instr → Bool} {a b e : Prog M}
    (h : a.eraseNames = Code.fillDeep b.eraseNames e) (hb : b.allInstrs p = true)
    (he : e.allInstrs p = true) : a.allInstrs p = true := by
  rw [← Code.allInstrs_eraseNames, h]
  exact Code.allInstrs_fillDeep (by rw [Code.allInstrs_eraseNames]; exact hb) he

theorem Code.all_of_fillDeep {p : M.Instr → Bool} {a b e : Prog M}
    (h : a.eraseNames = Code.fillDeep b.eraseNames e) (hb : b.all p = true)
    (he : e.all p = true) : a.all p = true := by
  rw [← Code.all_eraseNames, h]
  exact Code.all_fillDeep (by rw [Code.all_eraseNames]; exact hb) he

end VG
