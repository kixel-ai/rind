module
public import Rind.Aarch64.AesGcm8x192Setup
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm

/-!
# Straight-line vector code, one register at a time

The prepretail of either AES-192-GCM kernel is 275 vector operations and
loads into vector registers. They write no memory, general register or flag,
so `vrun` runs them on VG's state alone (`execBlock_vrun`). Its eight AES
lanes, its round keys, its counter and its GHASH read and write disjoint
registers, so `vrun_slice` runs each alone: the instructions that write a
set of registers closed under what they read compute those registers by
themselves. Each slice is then short enough to run symbolically.
-/

namespace rind.aarch64.gcm8x192

/-- A vector instruction `vrun` runs: one of VG's vector operations, or a
load of `q` or `d` registers. -/
inductive VI
  | rev (op : VRevOp) (d n : VReg)
  | add (a : VArr) (d n m : VReg)
  | ext (d n m : VReg) (imm : Nat)
  | logic (op : VLogicOp) (d n m : VReg)
  | aese (d n : VReg)
  | aesmc (d n : VReg)
  | pmull (hi : Bool) (d n m : VReg)
  | perm (op : VPermOp) (a : VArr) (d n m : VReg)
  | eor3 (d n m a : VReg)
  | ldq (t : VReg) (n : Reg) (off : Nat)
  | ldp (t₁ t₂ : VReg) (n : Reg) (off : Int)
  | ldd (t : VReg) (n : Reg)

namespace VI

/-- The instruction it is. -/
def ins : VI → Ins
  | .rev op d n => .vg (.vop (.rev op d n))
  | .add a d n m => .vg (.vop (.add a d n m))
  | .ext d n m imm => .vg (.vop (.ext d n m imm))
  | .logic op d n m => .vg (.vop (.logic op d n m))
  | .aese d n => .vg (.vop (.aese d n))
  | .aesmc d n => .vg (.vop (.aesmc d n))
  | .pmull hi d n m => .vg (.vop (.pmull hi d n m))
  | .perm op a d n m => .vg (.vop (.perm op a d n m))
  | .eor3 d n m a => .vg (.vop (.eor3 d n m a))
  | .ldq t n off => .vg (.ldrq t n off)
  | .ldp t₁ t₂ n off => .ldpQ t₁ t₂ n off
  | .ldd t n => .ldrD t n

/-- The `VI` an instruction is, if any. -/
def of : Ins → Option VI
  | .vg (.vop (.rev op d n)) => some (.rev op d n)
  | .vg (.vop (.add a d n m)) => some (.add a d n m)
  | .vg (.vop (.ext d n m imm)) => some (.ext d n m imm)
  | .vg (.vop (.logic op d n m)) => some (.logic op d n m)
  | .vg (.vop (.aese d n)) => some (.aese d n)
  | .vg (.vop (.aesmc d n)) => some (.aesmc d n)
  | .vg (.vop (.pmull hi d n m)) => some (.pmull hi d n m)
  | .vg (.vop (.perm op a d n m)) => some (.perm op a d n m)
  | .vg (.vop (.eor3 d n m a)) => some (.eor3 d n m a)
  | .vg (.ldrq t n off) => some (.ldq t n off)
  | .ldpQ t₁ t₂ n off => some (.ldp t₁ t₂ n off)
  | .ldrD t n => some (.ldd t n)
  | _ => none

theorem of_eq {i : Ins} {v : VI} (h : of i = some v) : i = v.ins := by
  unfold of at h
  split at h <;> first | (cases h; rfl) | cases h

/-- Its encodable immediates and distinct load pair, which `exec` checks. -/
def ok : VI → Bool
  | .ext _ _ _ imm => imm < 16
  | .ldq _ _ off => off % 16 = 0 ∧ off < 4096 * 16
  | .ldp t₁ t₂ _ off => t₁ ≠ t₂ ∧ off % 16 = 0 ∧ -1024 ≤ off ∧ off < 1024
  | _ => true

/-- The bytes it loads: base register, offset and length. -/
def loads : VI → List (Reg × Int × Nat)
  | .ldq _ n off => [(n, off, 16)]
  | .ldp _ _ n off => [(n, off, 16), (n, off + 16, 16)]
  | .ldd _ n => [(n, 0, 8)]
  | _ => []

/-- The registers it writes. -/
def dsts : VI → List VReg
  | .rev _ d _ | .add _ d _ _ | .ext d _ _ _ | .logic _ d _ _ | .aese d _ | .aesmc d _ | .pmull _ d _ _
  | .perm _ _ d _ _ | .eor3 d _ _ _ | .ldq d _ _ | .ldd d _ => [d]
  | .ldp t₁ t₂ _ _ => [t₁, t₂]

/-- The vector registers it reads. -/
def srcs : VI → List VReg
  | .rev _ _ n | .aesmc _ n => [n]
  | .add _ _ n m | .ext _ n m _ | .logic _ _ n m | .pmull _ _ n m | .perm _ _ _ n m | .aese n m => [n, m]
  | .eor3 _ n m a => [n, m, a]
  | .ldq .. | .ldp .. | .ldd .. => []

/-- What it does to VG's state, as `exec` does when `ok`. -/
def exec : VI → VG.AArch64.State → VG.AArch64.State
  | .rev op d n, g => g.setV d (op.eval (g.v n))
  | .add a d n m, g => g.setV d (a.map2 (fun _ x y => x + y) (g.v n) (g.v m))
  | .ext d n m imm, g => g.setV d (((g.v m ++ g.v n) >>> (imm * 8)).extractLsb' 0 128)
  | .logic op d n m, g => g.setV d (match op with
      | .and => g.v n &&& g.v m | .orr => g.v n ||| g.v m | .eor => g.v n ^^^ g.v m
      | .bic => g.v n &&& ~~~g.v m | .orn => g.v n ||| ~~~g.v m)
  | .aese d n, g => g.setV d (aesMapBytes aesSbox (aesShiftRows (g.v d ^^^ g.v n)))
  | .aesmc d n, g => g.setV d (aesMixColumns (g.v n))
  | .pmull hi d n m, g =>
    g.setV d (polyMul (vdword (g.v n) (if hi then 1 else 0)) (vdword (g.v m) (if hi then 1 else 0)))
  | .perm op a d n m, g => g.setV d (op.eval a (g.v n) (g.v m))
  | .eor3 d n m a, g => g.setV d (g.v n ^^^ g.v m ^^^ g.v a)
  | .ldq t n off, g => g.setV t (g.mem.read (g.gpr n + BitVec.ofNat 64 off) 16)
  | .ldp t₁ t₂ n off, g => (g.setV t₁ (g.mem.read (g.gpr n + BitVec.ofInt 64 off) 16)).setV t₂
      (g.mem.read (g.gpr n + BitVec.ofInt 64 (off + 16)) 16)
  | .ldd t n, g => g.setV t ((g.mem.read (g.gpr n) 8).setWidth 128)

/-- It changes only vector registers. -/
theorem exec_eq (v : VI) (g : VG.AArch64.State) : v.exec g = { g with v := (v.exec g).v } := by
  cases v <;> rfl

theorem exec_ne (v : VI) (g : VG.AArch64.State) {r : VReg} (h : r ∉ v.dsts) : (v.exec g).v r = g.v r := by
  cases v <;> simp_all [exec, dsts, VG.AArch64.State.setV]

theorem exec_congr (v : VI) {g h : VG.AArch64.State} (hv : ∀ r ∈ v.srcs, g.v r = h.v r)
    (hg : g.gpr = h.gpr) (hm : g.mem = h.mem) (r : VReg) (hr : r ∈ v.dsts) :
    (v.exec g).v r = (v.exec h).v r := by
  cases v <;> simp_all [exec, srcs, dsts, VG.AArch64.State.setV]
  rcases hr with rfl | rfl <;> simp

/-- `exec` runs it as `exec`, given its loads are allowed. -/
theorem exec_ins (v : VI) (s : S) (hv : v.ok = true)
    (hl : ∀ l ∈ v.loads, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr l.1 + BitVec.ofInt 64 l.2.1) l.2.2) :
    Rind.AArch64.exec v.ins s = some { s with vg := v.exec s.vg } := by
  cases v with
  | ldq t n off =>
    simp only [ok, decide_eq_true_eq] at hv
    have h := hl _ (List.mem_singleton_self _)
    simp only [BitVec.ofInt_natCast] at h
    simp [ins, exec, Rind.AArch64.exec, VG.AArch64.exec, addr, VG.AArch64.State.load, hv, h]
  | ldp t₁ t₂ n off =>
    simp only [ok, decide_eq_true_eq] at hv
    have h₁ := hl _ (List.mem_cons_self ..)
    have h₂ := hl _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp [ins, exec, Rind.AArch64.exec, ldQ, VG.AArch64.State.load, hv, h₁, h₂]
  | ldd t n =>
    have h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr n) 8 := by simpa using hl _ (List.mem_singleton_self _)
    simp [ins, exec, Rind.AArch64.exec, VG.AArch64.State.load, h]
  | ext d n m imm =>
    simp only [ok, decide_eq_true_eq] at hv
    simp [ins, exec, Rind.AArch64.exec, VG.AArch64.exec, VOp.eval, hv]
  | _ => rfl

end VI

/-- Run each instruction its `VI` says, skipping any other. -/
def vstep (i : Ins) (g : VG.AArch64.State) : VG.AArch64.State :=
  match VI.of i with
  | some v => v.exec g
  | none => g

/-- Run a block of vector instructions on VG's state. -/
def vrun : List Ins → VG.AArch64.State → VG.AArch64.State
  | [], g => g
  | i :: is, g => vrun is (vstep i g)

theorem vrun_append (a b : List Ins) (g : VG.AArch64.State) : vrun (a ++ b) g = vrun b (vrun a g) := by
  induction a generalizing g with
  | nil => rfl
  | cons i a ih => exact ih _

theorem vstep_eq (i : Ins) (g : VG.AArch64.State) : vstep i g = { g with v := (vstep i g).v } := by
  unfold vstep; split
  · exact VI.exec_eq _ _
  · rfl

/-- A run changes only vector registers. -/
theorem vrun_eq : ∀ (is : List Ins) (g : VG.AArch64.State), vrun is g = { g with v := (vrun is g).v }
  | [], _ => rfl
  | i :: is, g => by
    rw [vrun, vrun_eq is, vstep_eq i g]

theorem vrun_gpr (is : List Ins) (g : VG.AArch64.State) : (vrun is g).gpr = g.gpr := by rw [vrun_eq]
theorem vrun_mem (is : List Ins) (g : VG.AArch64.State) : (vrun is g).mem = g.mem := by rw [vrun_eq]
theorem vrun_sp (is : List Ins) (g : VG.AArch64.State) : (vrun is g).sp = g.sp := by rw [vrun_eq]
theorem vrun_others (is : List Ins) (g : VG.AArch64.State) : others (vrun is g) = others g := by
  rw [vrun_eq]; rfl
theorem vrun_flags (is : List Ins) (g : VG.AArch64.State) : flags (vrun is g) = flags g := by
  rw [vrun_eq]; rfl

/-- An instruction `vrun` runs as `exec` does: it is a `VI`, `ok`, and its loads are allowed. -/
def vok (rs : List Region) (gpr : Reg → BitVec 64) (i : Ins) : Prop :=
  ∃ v, VI.of i = some v ∧ v.ok = true ∧
    ∀ l ∈ v.loads, InRegions rs (gpr l.1 + BitVec.ofInt 64 l.2.1) l.2.2

/-- A block `vrun` runs is the block's run. -/
theorem execBlock_vrun : ∀ (is : List Ins) (s : S), (∀ i ∈ is, vok (s.vg.rd ++ s.vg.wr) s.vg.gpr i) →
    ∃ t, execBlock I is s = some ({ s with vg := vrun is s.vg }, t)
  | [], _, _ => ⟨[], rfl⟩
  | i :: is, s, h => by
    obtain ⟨v, hv, hok, hl⟩ := h i (List.mem_cons_self ..)
    have he : Rind.AArch64.exec i s = some { s with vg := v.exec s.vg } := by
      rw [VI.of_eq hv]; exact VI.exec_ins v s hok hl
    have hs : vstep i s.vg = v.exec s.vg := by simp [vstep, hv]
    have hg := VI.exec_eq v s.vg
    obtain ⟨t, ht⟩ := execBlock_vrun is { s with vg := v.exec s.vg } fun i' hi' => by
      obtain ⟨w, hw, hwok, hwl⟩ := h i' (List.mem_cons_of_mem _ hi')
      exact ⟨w, hw, hwok, by rw [hg]; exact hwl⟩
    refine ⟨(Rind.AArch64.addrs i s).map Leak.addr ++ t, ?_⟩
    simp only [execBlock, he, ht, Option.map_some, vrun, hs]

/-- The registers `i` writes, if `vrun` runs it. -/
def vdsts (i : Ins) : List VReg := (VI.of i).elim [] VI.dsts

/-- `i` belongs to the computation of the registers `R`: if it writes one,
it writes and reads only registers of `R`. -/
def closed (R : List VReg) (i : Ins) : Bool :=
  match VI.of i with
  | some v => !v.dsts.any (· ∈ R) || (v.dsts.all (· ∈ R) && v.srcs.all (· ∈ R))
  | none => true

/-- `i` writes a register of `R`. -/
def writes (R : List VReg) (i : Ins) : Bool := (vdsts i).any (· ∈ R)

theorem vstep_ne (i : Ins) (g : VG.AArch64.State) {r : VReg} (h : r ∉ vdsts i) : (vstep i g).v r = g.v r := by
  unfold vstep vdsts at *; split
  · next v hv => rw [hv] at h; exact VI.exec_ne v g h
  · rfl

theorem vrun_ne : ∀ (is : List Ins) (g : VG.AArch64.State) {r : VReg}, (∀ i ∈ is, r ∉ vdsts i) →
    (vrun is g).v r = g.v r
  | [], _, _, _ => rfl
  | i :: is, g, r, h => by
    rw [vrun, vrun_ne is _ fun i' hi' => h i' (List.mem_cons_of_mem _ hi'), vstep_ne i g (h i (List.mem_cons_self ..))]

/-- Running the instructions that write `R`, closed under what they read,
computes `R` as the whole block does. -/
theorem vrun_slice (R : List VReg) : ∀ (is : List Ins), is.all (closed R) = true →
    ∀ g h : VG.AArch64.State, g.gpr = h.gpr → g.mem = h.mem → (∀ r ∈ R, g.v r = h.v r) →
      ∀ r ∈ R, (vrun is g).v r = (vrun (is.filter (writes R)) h).v r
  | [], _, g, h, _, _, hR => hR
  | i :: is, hc, g, h, hg, hm, hR => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨hi, hc⟩ := hc
    have hg' (k : VG.AArch64.State) : (vstep i k).gpr = k.gpr := by rw [vstep_eq]
    have hm' (k : VG.AArch64.State) : (vstep i k).mem = k.mem := by rw [vstep_eq]
    by_cases hw : writes R i = true
    · rw [List.filter_cons_of_pos hw]
      simp only [vrun]
      refine vrun_slice R is hc _ _ (by rw [hg', hg', hg]) (by rw [hm', hm', hm]) fun r hr => ?_
      by_cases hd : r ∈ vdsts i
      · rcases hv : VI.of i with _ | v
        · simp [vdsts, hv] at hd
        · simp only [closed, hv] at hi
          simp only [vdsts, hv, Option.elim] at hd
          have hs : ∀ r' ∈ v.srcs, r' ∈ R := by
            have : v.dsts.any (· ∈ R) = true := List.any_eq_true.2 ⟨r, hd, decide_eq_true hr⟩
            simp only [this, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hi
            exact hi.2
          simp only [vstep, hv]
          exact VI.exec_congr v (fun r' hr' => hR r' (hs r' hr')) hg hm r hd
      · rw [vstep_ne i g hd, vstep_ne i h hd]; exact hR r hr
    · rw [List.filter_cons_of_neg hw]
      simp only [vrun]
      refine vrun_slice R is hc _ _ (by rw [hg', hg]) (by rw [hm', hm]) fun r hr => ?_
      rw [vstep_ne i g fun hd => hw (List.any_eq_true.2 ⟨r, hd, decide_eq_true hr⟩)]
      exact hR r hr

end rind.aarch64.gcm8x192
