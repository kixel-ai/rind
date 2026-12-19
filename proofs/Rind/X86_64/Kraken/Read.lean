module
public import Rind.X86_64.Kraken.Moves
public import Rind.X86_64.Kraken.Alu
public import Rind.X86_64.Kraken.Adx
public import Rind.X86_64.Kraken.Cmov

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (AluOp)

/-- TEST encodes the memory operand first, all other forms write or
compare the register on the left. -/
def aluMem (op : AluOp) (w : Width) (d : Gpr) (a : AddrExpr) : _root_.Instr :=
  match op with
  | .test => .regular .W64 w (.test (.mem a) (.reg (g d w)))
  | _ => aluOp op w d (.mem a)

theorem aluRead (wide : Bool) (op : AluOp) (d : Gpr) (m : MemOp) (scale : Width)
    (hs : scale.bytes = m.scale) :
    Access (if wide then .alu op d (.mem m) else .alu32 op d (.mem m))
      (aluMem op (if wide then .W64 else .W32) d (address m scale)) := by
  intro s t k h e _ p
  let n := if wide then 8 else 4
  let w := 8 * n
  have hw : w = 32 ∨ w = 64 := by cases wide <;> decide
  let a := (s.gpr d).setWidth w
  let b := s.mem.read (s.ea m) n
  have fadd := addFlags hw a b false
  have fsub := subFlags hw a b false
  simp [Bool.toNat] at fadd fsub
  cases wide <;> simp only [↓reduceIte, Bool.false_eq_true, VG.X86_64.exec, VG.X86_64.execAlu,
    VG.X86_64.execAlu32, VG.X86_64.readSrc, VG.X86_64.readSrc32, VG.X86_64.State.load64,
    VG.X86_64.State.load32] at e ⊢
  all_goals
    split at e <;> try contradiction
    rename_i rd
    have mapped := h.regions _ _ rd
    cases op <;> simp only [Option.bind_some, Option.some.injEq, Option.map_eq_some_iff] at e
    all_goals
      try obtain ⟨c, hc, e⟩ := e
          have carry := h.cf c hc
          have fadc := addFlags hw a b c
          have fsbb := subFlags hw a b c
      subst t
      refine ⟨s.ea m, rfl, ?_⟩
      simp only [run, aluMem, aluOp, Instr.interp, Operation.interp, Operand.interp,
        RegOrMem.interp, MachineData.set, MachineData.load, h.ea m scale hs p, h.read,
        Width.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load mapped, readBits]
      apply transferWith (.inl rfl) mapped.bound
      try apply Finish.flag; intro af
      apply Finish.done
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      dsimp only
      try rw [carry]
      try erw [BitVec.add_comm b a, Int.add_comm b.unsigned a.unsigned, Int.add_comm b.signed a.signed]
      try erw [BitVec.and_comm b a]
      try erw [fadd.1, fadd.2]
      try erw [fsub.1, fsub.2]
      try erw [fadc.1, fadc.2]
      try erw [fsbb.1, fsbb.2]
      try rw [← BitVec.ofNat_toNat (x := BitVec.ofBool c), BitVec.toNat_ofBool]
      try first | apply Related.write32 | apply Related.write
      apply h.flags

inductive Read (m : MemOp) (a : AddrExpr) : VG.X86_64.Instr → _root_.Instr → Prop
  | alu (op : AluOp) (d : Gpr) : Read m a (.alu op d (.mem m)) (aluMem op .W64 d a)
  | alu32 (op : AluOp) (d : Gpr) : Read m a (.alu32 op d (.mem m)) (aluMem op .W32 d a)
  | adcx (d : Gpr) : Read m a (.adcx d (.mem m)) (.regular .W64 .W64 (.adcx (g d) (.mem a)))
  | adox (d : Gpr) : Read m a (.adox d (.mem m)) (.regular .W64 .W64 (.adox (g d) (.mem a)))
  | mulx (hi lo : Gpr) : Read m a (.mulx hi lo (.mem m))
      (.regular .W64 .W64 (.mulx (g hi) (g lo) (.mem a)))
  | cmov (c : VG.X86_64.Cond) (d : Gpr) : Read m a (.cmov c d (.mem m))
      (.regular .W64 .W64 (.cmovcc (vgCC c) (g d) (.mem a)))
  | vmovq (d : Xmm) : Read m a (.vmovqLoad d m)
      (.avx .W64 .W128 (.vmovIn .W64 (x d) (.mem a)))

theorem Read.access {m : MemOp} {w : Width} {i j}
    (form : Read m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  cases form with
  | alu op d => exact aluRead true op d m w hw
  | alu32 op d => exact aluRead false op d m w hw
  | _ =>
    intro s t k h e _ p
    simp only [VG.X86_64.exec, VG.X86_64.execAdcx, VG.X86_64.execAdox, VG.X86_64.execMulx,
      VG.X86_64.execCmov, VG.X86_64.readSrc, VG.X86_64.State.load64] at e
    split at e <;> try contradiction
    rename_i rd
    have b := h.regions _ _ rd
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, Option.map_eq_some_iff] at e
    try obtain ⟨c, hc, e⟩ := e
    try subst t
    refine ⟨s.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, AvxOperation.interp, RegOrMem.interp,
      Reg.interp, h.ea m w hw p, h.read64, MachineData.load, Width.bytes, BitVec.zeroExtend,
      BitVec.setWidth_eq, h.bytes.load b, readBits]
    apply transfer (.inl rfl) b.bound
    try have ok := h.vgCC _ _ hc
        rw [ok]
        cases c
    all_goals
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      try dsimp only
      first
      | rw [h.cf _ hc]; exact h.adcx _ _ c
      | rw [h.of _ hc]; exact h.adox _ _ c
      | exact h.write _ _
      | exact h.same _
      | have rdx : k.regs.get (.low .rdx .W64) = s.gpr .rdx := h.read64 .rdx
        simp only [rdx, BitVec.unsigned, Int.shiftRight_eq_div_pow, ← Int.natCast_mul,
          ← Int.natCast_ediv, BitVec.ofInt_natCast, Nat.mul_comm _ (s.gpr .rdx).toNat]
        exact (h.write _ _).write _ _
      | rw [BitVec.setWidth_eq_append (by decide)]
        exact h.writeV _ _ 0 .l128

end Rind.X86_64.Ground
