module
public import Rind.X86_64.Abi.MixAdd
public import Rind.X86_64.MixAddProof
public import Rind.X86_64.Kraken.Calls
import Rind.X86_64.Kraken.MixAdd
@[expose] public section

/-! The generic call rule gives the mixed additions' proofs their entry state
and turns the output's z into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi Rind.X86_64 Rind.X86_64.Ground Rind.X86_64.MixAdd
namespace rind.x86_64.mixAdd

variable {n k : Usize}

/-- The limbs that a proof observes are the ones whose bytes memory holds. -/
theorem observed {a : Std.Array U64 n} {s u : S} {r : Reg} {l : Nat}
    (h : memoryBytes u.vg.mem (base s r) l = bytes a) {off c : Nat} (fit : off + c ≤ n.val) :
    observe s u (cells r off c) = ((a.val.drop off).take c).map (·.bv) := by
  refine List.ext_getElem (by simp [observe, cells]; omega) fun i h1 h2 => ?_
  have hi : i < c := by simpa [observe, cells] using h1
  simp only [observe, cells, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  exact (BitVec.setWidth_eq _).trans (read_words h (off + i) (by simp; omega))

/-- A bound block gives the z that Rust sees. -/
theorem z_spec {w : Bool} {f : Field} {p3 p1 : Std.Array U64 n} {p2 : Std.Array U64 k}
    {b : kraken.MemoryBlock (Std.Array U64 n)} {N : Needs} {code : Prog Rind.X86_64.isa} (called : b.Sound)
    (routine : Grounded N code (Pre w) (Post w f)) (plain : N.statics = []) (calls : code.calls = [])
    (allow : b.code.all (kraken.allowed ·.directive) = true) (bound : binds N code b.code [] = true)
    (hn : n.val = 3 * limbs w) (hk : k.val = 2 * limbs w)
    (args : b.args = [(.rdi, .refMut (bytes p3) 8), (.rsi, .ref (bytes p1) 8), (.rdx, .ref (bytes p2) 8)])
    (stack : b.stack = size w)
    (clobbers : b.clobbers = [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rax, .rcx, .rdi, .rdx, .rsi]) :
    b.rust ⦃ r => Seen w f (p1.val.map (·.bv)) ((p2.val.take (limbs w)).map (·.bv))
      (((r.val.drop (2 * limbs w)).take (limbs w)).map (·.bv)) ⦄ := by
  have wide : 8 * limbs w = width w := by cases w <;> rfl
  have own (s : S) : b.owned (fun r => s.vg.gpr (gprOf r)) (s.vg.gpr .rsp) = [reserve w s, output w s] := by
    simp [gprOf, Operands.owned, refMuts, args, stack, reserve, available, cursor, output, hn, ← wide]; omega
  have writes (s : S) : refMuts b.args (fun r => s.vg.gpr (gprOf r)) = [output w s] := (List.cons.inj (own s)).2
  refine kraken.MemoryBlock.sound called routine plain calls allow bound (fun s e => ?_) fun s u e p => ?_
  · obtain ⟨⟨-, apart, shared⟩, room, rd, wr⟩ := e
    have reads : refs b.args (fun r => s.vg.gpr (gprOf r)) = [input₁ w s, input₂ w s] := by
      simp [gprOf, refs, args, input₁, input₂, hn, hk, ← wide]; omega
    rw [own] at apart shared
    rw [reads] at rd shared
    rw [writes] at wr
    exact ⟨rd, wr, (stack ▸ room).le, (shared _ (.head _) _ (.head _)).symm,
      (shared _ (.tail _ (.head _)) _ (.head _)).symm, (List.pairwise_cons.mp apart).1 _ (.head _)⟩
  have regs := e.args
  rw [args] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨jac, -⟩, ⟨aff, -⟩, -⟩ := regs
  have rest := p.rest
  simp only [preserved, Prod.mk.injEq] at rest
  obtain ⟨x, y, z, yh, zh, -⟩ := rest
  refine ⟨⟨fun r hr => p.regs r fun m => hr ?_, ?_, fun r => by rw [yh, zh]⟩, fun r out => ?_⟩
  · rw [clobbers]; revert m; cases r <;> simp [mixAdd.clobbers, reg]
  · funext r; simp only [VG.X86_64.State.zmm, VG.X86_64.State.ymm, x, y, z]
  rw [Operands.Returned, writes, contents, List.flatMap_singleton] at out
  have seen := p.seen
  rw [left, right, result, observed (a := p1) jac (by omega), observed (a := p2) (by cases w <;> exact aff) (by omega),
    observed (a := r) out.symm (by omega)] at seen
  rwa [List.drop_zero, List.drop_zero, List.take_of_length_le (by simp [hn])] at seen

-- The kernel checks that the release's code is the text each proof is about, and that every instruction is allowed.
private theorem p256_binds : binds { stack := true } (block256 p256) kraken.P256MixAdd.code [] = true := by decide +kernel
private theorem p256_allowed : kraken.P256MixAdd.code.all (kraken.allowed ·.directive) = true := by decide +kernel
private theorem p256_alt_binds : binds { stack := true } (block256 p256Alt) kraken.P256MixAddAlt.code [] = true := by decide +kernel
private theorem p256_alt_allowed : kraken.P256MixAddAlt.code.all (kraken.allowed ·.directive) = true := by decide +kernel
private theorem p384_binds : binds { stack := true } (block384 p384) kraken.P384MixAdd.code [] = true := by decide +kernel
private theorem p384_allowed : kraken.P384MixAdd.code.all (kraken.allowed ·.directive) = true := by decide +kernel
private theorem p384_alt_binds : binds { stack := true } (block384 p384Alt) kraken.P384MixAddAlt.code [] = true := by decide +kernel
private theorem p384_alt_allowed : kraken.P384MixAddAlt.code.all (kraken.allowed ·.directive) = true := by decide +kernel

theorem p256_z (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r => Seen false p256 (p1.val.map (·.bv))
      ((p2.val.take 4).map (·.bv)) (((r.val.drop 8).take 4).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p256 p3 p1 p2)) Ground.p256_montjmixadd rfl rfl p256_allowed p256_binds rfl rfl rfl rfl rfl

theorem p256_alt_z (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt p3 p1 p2 ⦃ r => Seen false p256Alt (p1.val.map (·.bv))
      ((p2.val.take 4).map (·.bv)) (((r.val.drop 8).take 4).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p256_alt p3 p1 p2)) Ground.p256_montjmixadd_alt rfl rfl p256_alt_allowed p256_alt_binds rfl rfl rfl rfl rfl

theorem p384_z (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r => Seen true p384 (p1.val.map (·.bv))
      ((p2.val.take 6).map (·.bv)) (((r.val.drop 12).take 6).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p384 p3 p1 p2)) Ground.p384_montjmixadd rfl rfl p384_allowed p384_binds rfl rfl rfl rfl rfl

theorem p384_alt_z (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt p3 p1 p2 ⦃ r => Seen true p384Alt (p1.val.map (·.bv))
      ((p2.val.take 6).map (·.bv)) (((r.val.drop 12).take 6).map (·.bv)) ⦄ :=
  z_spec (sysv_x86_64_call.mixadd (.p384_alt p3 p1 p2)) Ground.p384_montjmixadd_alt rfl rfl p384_alt_allowed p384_alt_binds rfl rfl rfl rfl rfl

end rind.x86_64.mixAdd
