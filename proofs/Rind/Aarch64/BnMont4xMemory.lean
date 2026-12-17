module
public import Rind.Aarch64.BnMont4xMath
public import Rind.Aarch64.BnMontReturn
@[expose] public section

/-! The four-limb frame is one array of k + 20 words: four quotient words,
the k accumulator words and the 128-byte save area. `Held` tracks the whole
array and the output as digit functions. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn

namespace Args
variable (p : Args)
def low := p.sp - BitVec.ofNat 64 (8*p.k+160)
def region4 : Region := ⟨p.low, 8*p.k+160⟩
def input4 (a : Addr) (len : Nat) :=
  p.region4.Disjoint ⟨a,len⟩ ∧ p.dst.Disjoint ⟨a,len⟩
end Args

structure Valid4 (p : Args) (s : S) : Prop where
  small : 4 ≤ p.k
  big : p.k < 2^58
  four : p.k % 4 = 0
  mul : ¬(p.k % 8 = 0 ∧ p.x = p.y)
  /-- The code reads the carry of adding 32 to these pointers. -/
  xw : p.x.toNat + 32 < 2^64
  mw : p.m.toNat + 32 < 2^64
  align : p.sp.toNat % 16 = 0
  stack : InRegions s.vg.wr p.region4.base p.region4.len
  output : InRegions s.vg.wr p.z (8*p.k)
  rx : InRegions (s.vg.rd ++ s.vg.wr) p.x (8*p.k)
  ry : InRegions (s.vg.rd ++ s.vg.wr) p.y (8*p.k)
  rm : InRegions (s.vg.rd ++ s.vg.wr) p.m (8*p.k)
  ri : InRegions (s.vg.rd ++ s.vg.wr) p.inv 8
  sep : p.region4.Disjoint p.dst
  sx : p.input4 p.x (8*p.k)
  sy : p.input4 p.y (8*p.k)
  sm : p.input4 p.m (8*p.k)
  si : p.input4 p.inv 8
  inverse : (val (p.n s) p.k * (p.w s).toNat + 1) % 2^64 = 0

variable {p : Args} {s u u' : S}

theorem region4_eq (p : Args) : p.region4 = arr p.low (p.k+20) := by
  rw [arr, Args.region4, show 8*(p.k+20) = 8*p.k+160 by omega]

theorem ptr_bytes (a : Addr) (i j : Nat) : ptr a i + bytes j = ptr a (i+j) := by
  rw [ptr, ptr, BitVec.add_assoc, bytes, bytes, bytes, ← BitVec.ofNat_add, Nat.mul_add]

theorem ptr_sub (a : Addr) {i j : Nat} (h : j ≤ i) : ptr a i - bytes j = ptr a (i-j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, ← ptr_bytes, BitVec.add_sub_cancel, Nat.add_sub_cancel]

theorem ptr_diff (a : Addr) {i j : Nat} (h : j ≤ i) : ptr a i - ptr a j = bytes (i-j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← ptr_bytes, rind.asm.add_sub_left, Nat.add_sub_cancel_left]

theorem ptr8 (a : Addr) (i : Nat) : ptr a i + 8#64 = ptr a (i+1) := ptr_bytes a i 1
theorem ptr16 (a : Addr) (i : Nat) : ptr a i + 16#64 = ptr a (i+2) := ptr_bytes a i 2
theorem ptr24 (a : Addr) (i : Nat) : ptr a i + 24#64 = ptr a (i+3) := ptr_bytes a i 3
theorem ptr32 (a : Addr) (i : Nat) : ptr a i + 32#64 = ptr a (i+4) := ptr_bytes a i 4
theorem ptr48 (a : Addr) (i : Nat) : ptr a i + 48#64 = ptr a (i+6) := ptr_bytes a i 6
theorem ptr64 (a : Addr) (i : Nat) : ptr a i + 64#64 = ptr a (i+8) := ptr_bytes a i 8
theorem ptr80 (a : Addr) (i : Nat) : ptr a i + 80#64 = ptr a (i+10) := ptr_bytes a i 10
theorem ptr96 (a : Addr) (i : Nat) : ptr a i + 96#64 = ptr a (i+12) := ptr_bytes a i 12

theorem bytes_sub4 (n : Nat) : bytes (4*(n+1)) - 32#64 = bytes (4*n) := by
  rw [bytes, bytes, show 8*(4*(n+1)) = 8*(4*n)+32 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Valid4.fp_eq (_v : Valid4 p s) : p.sp - 128#64 = ptr p.low (p.k+4) := by
  rw [ptr, Args.low, bytes, show 8*p.k+160 = 8*(p.k+4)+128 by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8*(p.k+4)) = x
  bv_omega

theorem sp_eq (p : Args) : ptr p.low (p.k+20) = p.sp := by
  rw [ptr, Args.low, bytes, show 8*p.k+160 = 8*(p.k+20) by omega]
  exact BitVec.sub_add_cancel _ _

theorem Valid4.align_low (v : Valid4 p s) : (ptr p.low 0).toNat % 16 = 0 := by
  rw [ptr_zero]
  apply aligned_sub (by decide) (Nat.dvd_of_mod_eq_zero v.align)
  have := v.four
  rw [BitVec.toNat_ofNat]; omega

theorem Valid4.align_fp (v : Valid4 p s) : (ptr p.low (p.k+4)).toNat % 16 = 0 := by
  rw [← v.fp_eq]
  exact aligned_sub (by decide) (Nat.dvd_of_mod_eq_zero v.align) (by decide)

/-- Every access the routine makes, as word slots. -/
structure Access (p : Args) (g : VG.AArch64.State) : Prop where
  wt : ∀ i, i < p.k+20 → InRegions g.wr (ptr p.low i) 8
  wz : ∀ i, i < p.k → InRegions g.wr (ptr p.z i) 8
  rt : ∀ i, i < p.k+20 → InRegions (g.rd ++ g.wr) (ptr p.low i) 8
  rz : ∀ i, i < p.k → InRegions (g.rd ++ g.wr) (ptr p.z i) 8
  rx : ∀ i, i < p.k → InRegions (g.rd ++ g.wr) (ptr p.x i) 8
  ry : ∀ i, i < p.k → InRegions (g.rd ++ g.wr) (ptr p.y i) 8
  rm : ∀ i, i < p.k → InRegions (g.rd ++ g.wr) (ptr p.m i) 8
  ri : InRegions (g.rd ++ g.wr) p.inv 8

theorem Valid4.access (v : Valid4 p s) {g : VG.AArch64.State} (h : others g = others s.vg) : Access p g := by
  have rd : g.rd = s.vg.rd := congrArg (fun o => o.2.1) h
  have wr : g.wr = s.vg.wr := congrArg (fun o => o.2.2.1) h
  have st := v.stack
  rw [region4_eq] at st
  have w (i : Nat) (hi : i < p.k+20) : InRegions s.vg.wr (ptr p.low i) 8 := rd_slot st hi
  have z (i : Nat) (hi : i < p.k) : InRegions s.vg.wr (ptr p.z i) 8 := rd_slot v.output hi
  constructor <;> simp only [rd, wr]
  · exact w
  · exact z
  · exact fun i hi => readable (w i hi) _
  · exact fun i hi => readable (z i hi) _
  · exact fun i hi => rd_slot v.rx hi
  · exact fun i hi => rd_slot v.ry hi
  · exact fun i hi => rd_slot v.rm hi
  · exact v.ri

/-! ## Memory -/

theorem write_out {r : Region} {m : Mem} {a x : Addr} {v : W} (ha : r.Contains a 8) (hx : ¬r.Contains x 1) :
    m.write a 8 v x = m x := by
  apply write_other
  by_contra! he
  have eq : a + BitVec.ofNat 64 (x-a).toNat = x := by rw [BitVec.ofNat_toNat]; bv_omega
  exact hx (eq ▸ rind.asm.contains_byte ha he)

structure Held (p : Args) (s : S) (m : Mem) (T Z : Digits) : Prop where
  tmp : ∀ i, i < p.k+20 → words m p.low i = T i
  dst : ∀ i, i < p.k → words m p.z i = Z i
  ext : ∀ x, ¬p.region4.Contains x 1 → ¬p.dst.Contains x 1 → m x = s.vg.mem x

variable {m : Mem} {T Z : Digits} {i j : Nat}

theorem Held.put (h : Held p s m T Z) (v : Valid4 p s) (hi : i < p.k+20) (x : W) :
    Held p s (m.write (ptr p.low i) 8 x) (upd T i x) Z := by
  have := v.big
  have sep := v.sep
  rw [region4_eq] at sep
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun y hy hz => ?_⟩
  · by_cases he : j = i
    · rw [he, upd_same]; exact rind.asm.read_write8 _ _ _
    · rw [other_slot _ _ _ (by omega) (by omega) he, upd_ne he]; exact h.tmp j hj
  · rw [other_array sep hj hi]; exact h.dst j hj
  · rw [write_out (r := p.region4) (by rw [region4_eq]; exact slot _ hi) hy]; exact h.ext y hy hz

theorem Held.putZ (h : Held p s m T Z) (v : Valid4 p s) (hi : i < p.k) (x : W) :
    Held p s (m.write (ptr p.z i) 8 x) T (upd Z i x) := by
  have := v.big
  have sep := v.sep
  rw [region4_eq] at sep
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun y hy hz => ?_⟩
  · rw [other_array (fun a ha hb => sep a hb ha) hj hi]; exact h.tmp j hj
  · by_cases he : j = i
    · rw [he, upd_same]; exact rind.asm.read_write8 _ _ _
    · rw [other_slot _ _ _ (by omega) (by omega) he, upd_ne he]; exact h.dst j hj
  · rw [write_out (r := p.dst) (slot _ hi) hz]; exact h.ext y hy hz

theorem Held.read (h : Held p s m T Z) {a : Addr} {len : Nat} (sep : p.input4 a len) {x : Addr}
    (hx : Region.Contains ⟨a,len⟩ x 8) : m.read x 8 = s.vg.mem.read x 8 := by
  apply rind.asm.read_in hx
  intro y hy
  exact h.ext y (fun hf => sep.1 y hf hy) (fun hz => sep.2 y hz hy)

theorem Held.readA (h : Held p s m T Z) (v : Valid4 p s) (hi : i < p.k) : m.read (ptr p.x i) 8 = p.a s i :=
  h.read v.sx (slot _ hi)
theorem Held.readB (h : Held p s m T Z) (v : Valid4 p s) (hi : i < p.k) : m.read (ptr p.y i) 8 = p.b s i :=
  h.read v.sy (slot _ hi)
theorem Held.readN (h : Held p s m T Z) (v : Valid4 p s) (hi : i < p.k) : m.read (ptr p.m i) 8 = p.n s i :=
  h.read v.sm (slot _ hi)
theorem Held.readW (h : Held p s m T Z) (v : Valid4 p s) : m.read p.inv 8 = p.w s :=
  h.read v.si (by simp [Region.Contains])

/-! ## Save area -/

/-- X29, X30 and X19 through X28, then the output and the end of y. -/
def savedWord (p : Args) (s : S) : Nat → W
  | 0 => s.x29
  | 1 => s.vg.gpr .x30
  | 2 => s.vg.gpr .x19
  | 3 => s.vg.gpr .x20
  | 4 => s.vg.gpr .x21
  | 5 => s.vg.gpr .x22
  | 6 => s.vg.gpr .x23
  | 7 => s.vg.gpr .x24
  | 8 => s.vg.gpr .x25
  | 9 => s.vg.gpr .x26
  | 10 => s.vg.gpr .x27
  | 11 => s.vg.gpr .x28
  | 12 => p.z
  | _ => ptr p.y p.k

def Saved (p : Args) (s : S) (T : Digits) : Prop := ∀ i < 14, T (p.k+4+i) = savedWord p s i

theorem Saved.put (h : Saved p s T) (hi : i < p.k+4) (x : W) : Saved p s (upd T i x) :=
  fun j hj => (upd_ne (by omega)).trans (h j hj)

theorem Held.saved (h : Held p s m T Z) (sv : Saved p s T) (hi : i < 14) :
    m.read (ptr p.low (p.k+4+i)) 8 = savedWord p s i :=
  (h.tmp _ (by omega)).trans (sv i hi)

/-! ## The running state -/

structure Base (p : Args) (s u : S) : Prop where
  v : u.vg.v = s.vg.v
  oth : others u.vg = others s.vg
  fp : u.x29 = ptr p.low (p.k+4)
  sp : u.vg.sp = ptr p.low 0

theorem Base.frame {gs : List Reg} (h : Base p s u) (f : Frame u u' [] gs) : Base p s u' :=
  ⟨(funext fun r => f.v r List.not_mem_nil).trans h.v, f.others.trans h.oth, f.x29.trans h.fp, f.sp.trans h.sp⟩

theorem Base.access (h : Base p s u) (v : Valid4 p s) : Access p u.vg := v.access h.oth

/-! ## Branches -/

variable {l r : Label} {n : Reg}

theorem nz4_exit {E : Nat} (hE : E < 2^56) (hj : j ≤ E) (h : u.vg.gpr n = bytes (4*(E-j))) :
    (Exit.branch (.vg (.nonzero .x n)) l r).next u =
      some ([.branch (decide (j < E))], some (atLoop l r j E)) := by
  have he := bytes_nz (k := 4*E) (j := 4*j) (by omega) (by omega)
  rw [show 4*E-4*j = 4*(E-j) by omega, show decide (4*j < 4*E) = decide (j < E) by
    apply decide_eq_decide.mpr; omega] at he
  simp only [Exit.next, VG.AArch64.eval, read_x, h, he, Option.map_some, decide_eq_true_eq, atLoop]

theorem z4_exit {E : Nat} (hE : E < 2^56) (h : u.vg.gpr n = bytes (4*E)) :
    (Exit.branch (.vg (.zero .x n)) l r).next u =
      some ([.branch (decide (E = 0))], some (if E = 0 then l else r)) := by
  have he := bytes_nz (k := 4*E) (j := 0) (by omega) (by omega)
  simp only [Exit.next, VG.AArch64.eval, read_x, h, Option.map_some]
  by_cases hz : E = 0
  · subst E; rfl
  · rw [Nat.sub_zero, decide_eq_true (by omega), bne_iff_ne] at he
    rw [show (bytes (4*E) == (0 : W)) = false from beq_eq_false_iff_ne.mpr he, decide_eq_false hz,
      ite_eq_right hz]
    rfl

/-- X28 counts a row's four words of y and wraps to zero. -/
theorem nib_exit (hi : i < 4) (h : u.vg.gpr n = bytes ((i+1)%4)) :
    (Exit.branch (.vg (.nonzero .x n)) l r).next u =
      some ([.branch (decide (i+1 < 4))], some (atLoop l r (i+1) 4)) := by
  simp only [Exit.next, VG.AArch64.eval, read_x, h, Option.map_some]
  interval_cases i <;> rfl

theorem nib_next (hi : i < 4) : (bytes i + 8#64) &&& Rind.AArch64.bitMask 5 0 = bytes ((i+1)%4) := by
  interval_cases i <;> decide

/-! ## Running blocks -/

theorem reg_aligned (r : Reg) (s : S) : (Rind.AArch64.Base.reg r).aligned s = true := rfl
theorem sp_aligned (s : S) : Rind.AArch64.Base.sp.aligned s = (s.vg.sp.toNat % 16 == 0) := rfl
theorem ptr_assoc (a : Addr) (i j k : Nat) : ptr a (i+j+k) = ptr a (i+(j+k)) := by rw [Nat.add_assoc]

theorem off0 : (0 : Fin 64).val = 0 := rfl
theorem off2 : (2 : Fin 64).val = 2 := rfl
theorem off3 : (3 : Fin 64).val = 3 := rfl
theorem off4 : (4 : Fin 64).val = 4 := rfl
theorem off6 : (6 : Fin 64).val = 6 := rfl
theorem off8 : (8 : Fin 64).val = 8 := rfl
theorem off10 : (10 : Fin 64).val = 10 := rfl
theorem off12 : (12 : Fin 64).val = 12 := rfl
theorem imm0 : (0 : Fin 4096).val = 0 := rfl
theorem imm1 : (1 : Fin 4096).val = 1 := rfl
theorem imm12 : (12 : Fin 4096).val = 12 := rfl
theorem imm32 : (32 : Fin 4096).val = 32 := rfl
theorem post8 : (8 : Fin 256).val = 8 := rfl
theorem post32 : (32 : Fin 256).val = 32 := rfl

set_option hygiene false in
/-- Every memory access is a slot of `acc`. -/
scoped macro_rules
  | `(tactic| a64_disch) => `(tactic| no_recover (
      (try simp only [rd_write, wr_write, rd_addWithCarry, wr_addWithCarry, rd_flagsAdd, wr_flagsAdd,
        rd_setMem, wr_setMem])
      first
        | exact acc.ri
        | (refine acc.rt _ ?_; omega)
        | (refine acc.rx _ ?_; omega)
        | (refine acc.ry _ ?_; omega)
        | (refine acc.rm _ ?_; omega)
        | (refine acc.rz _ ?_; omega)
        | (refine acc.wt _ ?_; omega)
        | (refine acc.wz _ ?_; omega)))

set_option hygiene false in
scoped macro "four_run " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  mont_run [$xs,*, ptr8, ptr16, ptr24, ptr32, ptr48, ptr64, ptr80, ptr96, ptr_bytes, ptr_assoc,
    Nat.zero_add, Rind.AArch64.Base.addr, reg_aligned, sp_aligned, off0, off2, off4, off6, off8, off10, off12,
    imm0, imm1, imm12, imm32, post8, post32])

set_option hygiene false in
/-- Read the final registers without unfolding ADC. -/
scoped macro "four_out " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (try simp (config := { maxSteps := 4000000 }) only [$xs,*, gpr_write, v_write, mem_write, sp_write,
     others_write, gpr_addWithCarry, v_addWithCarry, mem_addWithCarry, sp_addWithCarry, others_addWithCarry,
     gpr_flagsAdd, v_flagsAdd, mem_flagsAdd, sp_flagsAdd, others_flagsAdd, gpr_setMem, v_setMem, mem_setMem,
     sp_setMem, others_setMem, c_addWithCarry, c_flagsAdd, c_write, c_setMem, reduceCtorEq, ↓reduceIte,
     ptr8, ptr16, ptr24, ptr32, ptr48, ptr64, ptr_bytes, ptr_assoc, Nat.zero_add, post8, post32,
     BitVec.setWidth_eq, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Option.elim, Fin.val_ofNat, Nat.reduceMod,
     Nat.reduceMul, Nat.reduceAdd]))

set_option hygiene false in
/-- Prove a block's register frame. -/
scoped macro "four_frame " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine ⟨fun r hr => ?_, fun _ _ => rfl, rfl, rfl, rfl⟩
   simp only [$xs,*, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
   simp (config := { maxSteps := 4000000 }) only [hr, gpr_write, gpr_addWithCarry, gpr_flagsAdd, gpr_setMem,
     ↓reduceIte]))

end rind.aarch64.bn
