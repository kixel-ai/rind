module
public import Rind.Aarch64.Abi.MixAdd
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.MixSail
@[expose] public section

/-! The generic call rule gives the mixed additions' proofs their entry state
and turns the output's z into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.AArch64 rind.abi rind.aarch64.model Rind.AArch64.MixAdd
namespace rind.aarch64.mix

/-- The first `n` pairs of limbs, as LDP reads them. -/
def pairs (l : List U64) (n : Nat) : List Pair :=
  (List.range n).map fun j => ((l.getD (2 * j) 0#u64).bv, (l.getD (2 * j + 1) 0#u64).bv)

variable {n k : Usize} {m : Mem} {p : Addr} {l : Nat}

theorem observed {a : Std.Array U64 n} (h : memoryBytes m p l = bytes a) {c : Nat} (fit : 2 * c ≤ n.val) :
    observe m p 0 c = pairs a.val c := by
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have lo := read_words h (2 * j) (by simp; omega)
  have hi := read_words h (2 * j + 1) (by simp; omega)
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), ← lo, ← hi, get, shift,
    BitVec.add_assoc, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
    show 16 * (0 + j) = 8 * (2 * j) by omega, show 8 * (2 * j) + 8 = 8 * (2 * j + 1) by omega]

theorem pairs_take (a : List U64) (c : Nat) : pairs (a.take (2 * c)) c = pairs a c := by
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 2 * j < 2 * c by omega),
    List.getElem?_take_of_lt (show 2 * j + 1 < 2 * c by omega)]

theorem limbs_eq (m : Mem) (p : Addr) (i c : Nat) :
    limbs m p i c = (List.range (2 * c)).map fun j => m.read (p + BitVec.ofNat 64 (8 * (2 * i + j))) 8 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [limbs, observe, List.range_succ, List.map_append, List.flatMap_append, ← observe, ← limbs, ih,
      show 2 * (c + 1) = 2 * c + 1 + 1 from rfl,
      List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil, List.flatMap_singleton, get, shift, BitVec.add_assoc,
      show (8 : Addr) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, List.cons_append, List.nil_append,
      show 16 * (i + c) = 8 * (2 * i + 2 * c) by omega, show 8 * (2 * i + 2 * c) + 8 = 8 * (2 * i + (2 * c + 1)) by omega]

theorem returned {a : Std.Array U64 n} (h : memoryBytes m p l = bytes a) {i c : Nat} (fit : 2 * i + 2 * c ≤ n.val) :
    limbs m p i c = ((a.val.drop (2 * i)).take (2 * c)).map (·.bv) := by
  rw [limbs_eq]
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < 2 * c := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  exact read_words h (2 * i + j) (by simp; omega)

/-- A proof of the block gives the z that Rust sees. -/
theorem z_spec {c : Curve} {p3 p1 : Std.Array U64 n} {p2 : Std.Array U64 k} {d : CallDesc (Std.Array U64 n)}
    {rust : Result (Std.Array U64 n)} (sound : abi.Sound (d.sailBlock rust (program c)))
    (hn : n.val = 6 * c.width) (hk : k.val = 4 * c.width) (statics : d.statics = [])
    (args : d.args = [(.x0, .refMut (bytes p3) 8), (.x1, .ref (bytes p1) 8), (.x2, .ref (bytes p2) 8)])
    (stack : d.stack = size c) {more} (clobbers : d.clobbers = volatile ++ more)
    (correct : ∀ s, Pre c s → ∃ t u, ArmPilot.Routine.SailBlock (program c) s t u ∧ Post c s u) :
    rust ⦃ r => Seen c (pairs p1.val (3 * c.width)) (pairs (p2.val.take (2 * c.width)) c.width)
      (((r.val.drop (4 * c.width)).take (2 * c.width)).map (·.bv)) ⦄ := by
  have scratch : ∀ r ∈ volatileRegs, r ∈ volatile := by decide
  refine sound _ fun s ⟨⟨⟨regs, apart, shared⟩, align, _, _, _⟩, rd, wr⟩ => ?_
  let a := mix.args c s
  have writes : refMuts d.args s.vg.gpr = [region c a .out] := by
    simp [refMuts, args, region, a, mix.args, Args.base, count, hn]; omega
  have own : d.owned s.vg.gpr s.vg.sp = [region c a .tmp, region c a .out] := by
    rw [Operands.owned, writes, stack]; rfl
  have reads : refs d.args s.vg.gpr = [region c a .jac, region c a .aff] := by
    simp [refs, args, region, a, mix.args, Args.base, count, hn, hk]; omega
  rw [own] at apart shared
  rw [reads] at shared
  rw [reads, CallDesc.tables, statics] at rd
  rw [args] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨jac, -⟩, ⟨aff, -⟩, -⟩ := regs
  have sep : ∀ q, q ≠ .tmp → (region c a q).Disjoint (region c a .tmp) := by
    rintro (_ | _ | _ | _) h
    · exact shared _ (.head _) _ (.head _)
    · exact shared _ (.tail _ (.head _)) _ (.head _)
    · exact absurd rfl h
    · exact ((List.pairwise_cons.mp apart).1 _ (.head _)).symm
  obtain ⟨t, u, run, frame, mem, seen⟩ := correct s ⟨⟨rd, wr.trans own, sep⟩, align⟩
  refine ⟨t, u, run, .of frame (fun r hr => clobbers ▸ List.mem_append_left _ (scratch r hr)) (by simp) (by simp) fun x hx => ?_, fun r out => ?_⟩
  · rw [own] at hx
    exact mem x (hx _ (.tail _ (.head _))) (hx _ (.head _))
  change bytes r = contents _ (refMuts d.args s.vg.gpr) at out
  rw [writes, contents, List.flatMap_singleton] at out
  have z : limbs u.vg.mem (s.vg.gpr .x0) (2 * c.width) c.width = _ := returned out.symm (by omega)
  rw [observed jac (by omega), observed aff (by omega), z] at seen
  rwa [pairs_take, show 4 * c.width = 2 * (2 * c.width) by omega]

theorem p256_released : object release.p256_montjmixadd.p256_montjmixadd.body =
    ArmPilot.Routine.inlineObject (program .p256) := aapcs64.plain_words (by decide +kernel)
theorem p384_released : object release.p384_montjmixadd.p384_montjmixadd.body =
    ArmPilot.Routine.inlineObject (program .p384) := aapcs64.plain_words (by decide +kernel)

theorem p256_z (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.aarch64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r => Seen .p256 (pairs p1.val 6)
      (pairs (p2.val.take 4) 2) (((r.val.drop 8).take 4).map (·.bv)) ⦄ :=
  z_spec ((aapcs64_call.mixadd (.p256 p3 p1 p2)).sailBlock p256_released) rfl rfl rfl rfl rfl (more := []) rfl p256_sail.1

theorem p384_z (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.aarch64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r => Seen .p384 (pairs p1.val 9)
      (pairs (p2.val.take 6) 3) (((r.val.drop 12).take 6).map (·.bv)) ⦄ :=
  z_spec ((aapcs64_call.mixadd (.p384 p3 p1 p2)).sailBlock p384_released) rfl rfl rfl rfl rfl
    (more := [.x20, .x21, .x22, .x23, .x24, .x25, .x26]) rfl p384_sail.1

end rind.aarch64.mix
