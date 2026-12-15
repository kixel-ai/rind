module
public import Rind.X86_64.MixAddFrame
public import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

/-!
# Entry to the mixed-addition core

The core starts by moving the affine pointer to RBP on P-256, or spilling
both input pointers above the temporary field elements on P-384.
-/

namespace rind.x86_64.mixAdd

open VG VG.X86_64 Rind.X86_64.MixAdd

def width (wide : Bool) : Nat := if wide then 48 else 32
def scratchSize (wide : Bool) : Nat := if wide then 304 else 192

def stack (wide : Bool) (s : S) : Region := ⟨s.vg.gpr .rsp, scratchSize wide⟩
def input₁ (wide : Bool) (s : S) : Region := ⟨s.vg.gpr .rsi, 3 * width wide⟩
def input₂ (wide : Bool) (s : S) : Region := ⟨s.vg.gpr .rdx, 2 * width wide⟩
def output (wide : Bool) (s : S) : Region := ⟨s.vg.gpr .rdi, 3 * width wide⟩

/-- The core owns its scratch area. There is no separation hypothesis
between any two of the three arguments. -/
structure CorePre (wide : Bool) (s : S) : Prop where
  scratch : ∀ a, (stack wide s).Contains a 8 → InRegions s.vg.wr a 8
  dest : ∀ a, (output wide s).Contains a 8 → InRegions s.vg.wr a 8
  src₁ : ∀ a, (input₁ wide s).Contains a 8 → InRegions (s.vg.rd ++ s.vg.wr) a 8
  src₂ : ∀ a, (input₂ wide s).Contains a 8 → InRegions (s.vg.rd ++ s.vg.wr) a 8
  sep₁ : (stack wide s).Disjoint (input₁ wide s)
  sep₂ : (stack wide s).Disjoint (input₂ wide s)
  sep₃ : (stack wide s).Disjoint (output wide s)

def wordAt (u : S) (p : Addr) (d : Nat) := u.vg.mem.readW (p + BitVec.ofNat 64 d) 64

structure Boundary (wide : Bool) (s u : S) : Prop where
  sp : u.vg.gpr .rsp = s.vg.gpr .rsp
  out : u.vg.gpr .rdi = s.vg.gpr .rdi
  left : wide = false → u.vg.gpr .rsi = s.vg.gpr .rsi
  right : wide = false → u.vg.gpr .rbp = s.vg.gpr .rdx
  spill₁ : wide → wordAt u (s.vg.gpr .rsp) 288 = s.vg.gpr .rsi
  spill₂ : wide → wordAt u (s.vg.gpr .rsp) 296 = s.vg.gpr .rdx
  mem : ∀ a, ¬ (stack wide s).Contains a 1 → u.vg.mem a = s.vg.mem a
  rest : fixed u = fixed s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr

private def put (u : S) (r : Reg) (p : Addr) : S := { u with vg := u.vg.setReg r p }

variable {w : Bool} {s : S}

def startCode (w : Bool) : List Ins :=
  if w then spill else [.vg (.mov .rbp (.reg .rdx))]

theorem start_run (hs : CorePre w s) :
    ∃ u t, execBlock I (startCode w) s = some (u, t) ∧ Boundary w s u ∧
      u.vg.gpr .rsi = s.vg.gpr .rsi := by
  cases w
  · exact ⟨put s .rbp (s.vg.gpr .rdx), [], rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl,
      by simp, by simp, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩
  · have h₁ : (stack true s).Contains (s.vg.ea (m .rsp 288)) 8 :=
      Offset.contains_base _ (d := 288) (by decide) (by decide)
    have h₂ : (stack true s).Contains (s.vg.ea (m .rsp 296)) 8 :=
      Offset.contains_base _ (d := 296) (by decide) (by decide)
    have hw := hs.scratch _ h₁
    have hw' := hs.scratch _ h₂
    have hd := ((Frame.refl [stack true s] s.vg.mem).writeW (List.mem_singleton_self _)
      (s.vg.gpr .rsi) h₁).writeW (List.mem_singleton_self _) (s.vg.gpr .rdx) h₂
    let mem := (s.vg.mem.writeW (s.vg.ea (m .rsp 288)) (s.vg.gpr .rsi)).writeW
      (s.vg.ea (m .rsp 296)) (s.vg.gpr .rdx)
    let u : S := { s with vg := { s.vg with mem } }
    refine ⟨u, [.addr (s.vg.ea (m .rsp 288)), .addr (s.vg.ea (m .rsp 296))], ?_,
      ⟨rfl, rfl, by simp, by simp, fun _ => ?_, fun _ => Mem.readW_writeW_self64 _ _ _,
        fun a ha => hd a (by simpa), rfl, rfl, rfl⟩, rfl⟩
    · have store (g : S) (d : Int) (r : Reg) (h : InRegions g.vg.wr (g.vg.ea (m .rsp d)) 8) :
          I.exec (.vg (.store (m .rsp d) r)) g = some
            {g with vg := {g.vg with mem := g.vg.mem.writeW (g.vg.ea (m .rsp d)) (g.vg.gpr r)}} := by
        change (g.vg.store64 _ _).map (fun v => ({ g with vg := v } : S)) = _
        rw [State.store64, ite_eq_left h]; rfl
      rw [show startCode true = spill from rfl, spill, execBlock, store s 288 .rsi hw]
      dsimp only
      rw [execBlock, store {s with vg := {s.vg with mem := s.vg.mem.writeW (s.vg.ea (m .rsp 288)) (s.vg.gpr .rsi)}} 296 .rdx hw']
      rfl
    · exact (Mem.readW_writeW_sep (w := 64) (w' := 64)
        (Offset.sep (s.vg.gpr .rsp) (d := 288) (n := 8) (e := 296) (k := 8)
          (by decide) (by decide) (by decide)) (by decide)).trans (Mem.readW_writeW_self64 _ _ _)

end rind.x86_64.mixAdd
