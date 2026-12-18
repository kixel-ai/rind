module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample8
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Base
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
public import VerifiedGarbage.Proof.MlKem.X86_64.S4SqT
import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
import VerifiedGarbage.Proof.MlKem.X86_64.SHCT
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Impl.MlKem.X86_64.Sample8
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

/-!
# ML-KEM on x86-64: `SampleNTT` on eight seeds at once, with AVX-512

The contracts of the three functions of `Impl/MlKem/X86_64/Sample8.lean` and
their proofs. `SqM m p B n` is what the working space `p` of a group of four
seeds `B` holds after `n` blocks of each.
-/

-- separate module: its proofs cost more than their imports, and `Kg16` changes with every top-level layout
@[expose] public section

namespace VG.Proof.MlKem.X86_64.S8

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample8
open VG.Impl.MlKem.X86_64.Sample4 (oBuf oRc oSave pro absorb4 epi fin4)
open VG.Spec.Sha3 (RC keccakF)
open VG.Proof.MlKem (xofByte)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq)
open VG.Proof.Sha3.Seed34 (A0 xofByte_A0)
open VG.Proof.Sha3.X86_64.X4 (la Lanes4 Pre4)
open VG.Proof.Sha3.X86_64 (wp_mov wp_movm wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.MlKem.X86_64.S4 (wb_in wb_out)

/-- The fourth state of a group may be another than a seed's: of `K` seeds `B`, the states permuted
`l` times, with `n` blocks of their output in the buffers, and the round constants. -/
structure SqX (K : Nat) (m : Mem) (p : Addr) (B : Nat → List Byte) (l n : Nat) : Prop where
  rc : ∀ r < 24, ∀ k < 4, m.readW (la p (50 + r) k) 64 = RC r
  lanes : ∀ i < 25, ∀ k < K, m.readW (la p i k) 64 = (iterF l (A0 (B k)))[i]!
  buf : ∀ k < K, ∀ q < 168 * n, m (p + BitVec.ofNat 64 (oBuf + 504 * k + q)) = xofByte (B k) q

/-- After `n` blocks of each of the seeds `B`. -/
abbrev SqM (m : Mem) (p : Addr) (B : Nat → List Byte) (n : Nat) : Prop := SqX 4 m p B n n

/-- After `n` blocks of each of three seeds `B`. -/
abbrev Sq3 (m : Mem) (p : Addr) (B : Nat → List Byte) (n : Nat) : Prop := SqX 3 m p B n n

/-- After writes past the states, or of the states. -/
theorem SqX.perm {K : Nat} {m m' : Mem} {p : Addr} {B : Nat → List Byte} {l l' n : Nat} (hK : K ≤ 4) (hn : n ≤ 3) (h : SqX K m p B l n) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p + BitVec.ofNat 64 1600, 2784⟩ r)
    (hl : ∀ i < 25, ∀ k < K, m'.readW (la p i k) 64 = (iterF l' (A0 (B k)))[i]!) : SqX K m' p B l' n := by
  refine ⟨fun r hr k hk => ?_, hl, fun k hk q hq => ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (fun R hR => (hd R hR).sub_left
      (Offset.sub p (d := 32 * (50 + r) + 8 * k) (n := 8) (e := 1600) (k := 2784) (by omega_arith) (by omega_arith))) (by decide)]
    exact h.rc r hr k hk
  · rw [hf _ fun R hR hc => (hd R hR).sub_left
      (Offset.sub p (d := oBuf + 504 * k + q) (n := 1) (e := 1600) (k := 2784) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)) _
      (Region.contains_self _ _) hc]
    exact h.buf k hk q hq

theorem SqX.frame {K : Nat} {m m' : Mem} {p : Addr} {B : Nat → List Byte} {l n : Nat} (hK : K ≤ 4) (hn : n ≤ 3) (h : SqX K m p B l n) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, oSave⟩ r) : SqX K m' p B l n :=
  h.perm hK hn hf (fun r hr => (hd r hr).sub_left (Offset.sub_base p (by decide))) fun i hi k hk => by
    rw [hf.readW (Region.contains_self _ _) (fun R hR => (hd R hR).sub_left
      (Offset.sub_base p (d := 32 * i + 8 * k) (by simp only [oSave]; omega_arith))) (by decide)]
    exact h.lanes i hi k hk

theorem SqX.congr {K : Nat} {m : Mem} {p : Addr} {B B' : Nat → List Byte} {l n : Nat} (h : SqX K m p B l n) (e : ∀ k < K, B k = B' k) : SqX K m p B' l n :=
  ⟨h.rc, fun i hi k hk => (h.lanes i hi k hk).trans (congrArg (fun B => (iterF l (A0 B))[i]!) (e k hk)),
    fun k hk q hq => (h.buf k hk q hq).trans (congrArg (xofByte · q) (e k hk))⟩

/-- Three of the seeds. -/
theorem SqX.three {m : Mem} {p : Addr} {B : Nat → List Byte} {l n : Nat} (h : SqX 4 m p B l n) : SqX 3 m p B l n :=
  ⟨h.rc, fun i hi k hk => h.lanes i hi k (Nat.lt_succ_of_lt hk), fun k hk => h.buf k (Nat.lt_succ_of_lt hk)⟩

/-- State `k` of the four at `p`. -/
def laneS (m : Mem) (p : Addr) (k : Nat) : Spec.Sha3.State := Vector.ofFn fun i => m.readW (la p i.val k) 64

theorem laneS_get {m : Mem} {p : Addr} {k i : Nat} (hi : i < 25) : (laneS m p k)[i]! = m.readW (la p i k) 64 := by
  rw [VG.Proof.Sha3.getElem!_eq _ hi, laneS, Vector.getElem_ofFn]

theorem laneS_eq {m : Mem} {p : Addr} {k : Nat} {S : Spec.Sha3.State} (h : ∀ i < 25, m.readW (la p i k) 64 = S[i]!) : laneS m p k = S :=
  Vector.ext fun i hi => by rw [← VG.Proof.Sha3.getElem!_eq _ hi, ← VG.Proof.Sha3.getElem!_eq _ hi, laneS_get hi, h i hi]

/-! ## A block copied out -/

/-- During `ext` to block `n`: the first `I` lanes of state `K` copied, and all of the states before it. -/
structure XI (s₀ : State) (P : Addr) (S : Nat → Spec.Sha3.State) (n K I : Nat) (s : State) : Prop where
  keep : Keep [.rax] s₀ s
  fr : Frame [⟨P + BitVec.ofNat 64 oBuf, 2016⟩] s₀.mem s.mem
  out : ∀ k < 4, ∀ q < 504, s.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q)) =
    if 168 * n ≤ q ∧ q < 168 * n + 168 ∧ (k < K ∨ k = K ∧ q < 168 * n + 8 * I) then byteOf (S k) (q - 168 * n)
    else s₀.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q))

theorem XI.congr {s₀ s : State} {P : Addr} {S : Nat → Spec.Sha3.State} {n K I K' I' : Nat} (h : XI s₀ P S n K I s)
    (hc : ∀ k < 4, ∀ q, 168 * n ≤ q ∧ q < 168 * n + 168 → ((k < K ∨ k = K ∧ q < 168 * n + 8 * I) ↔ (k < K' ∨ k = K' ∧ q < 168 * n + 8 * I'))) :
    XI s₀ P S n K' I' s :=
  ⟨h.keep, h.fr, fun k hk q hq => (h.out k hk q hq).trans (ite_congr (propext ⟨fun ⟨a, b, c⟩ => ⟨a, b, (hc k hk q ⟨a, b⟩).mp c⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, (hc k hk q ⟨a, b⟩).mpr c⟩⟩) (fun _ => rfl) fun _ => rfl)⟩

section
variable {s₀ : State} {P : Addr} {S : Nat → Spec.Sha3.State} {p d : Reg} {n : Nat}

theorem ext_step (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P)
    (hd : s₀.gpr d = P + BitVec.ofNat 64 (oBuf + 168 * n)) (hw : InRegions s₀.wr P 4384) (hl : Lanes4 s₀.mem P S)
    (hn : n < 3) {K I : Nat} (hK : K < 4) (hI : I < 21) {s : State} (h : XI s₀ P S n K I s) :
    WP isa (.block [.mov .rax (.mem (at_ p (32 * I + 8 * K))), .store (at_ d (504 * K + 8 * I)) .rax]) s
      (XI s₀ P S n K (I + 1)) := by
  refine wp_movm (a := P + BitVec.ofNat 64 (32 * I + 8 * K)) (by rw [ea_at, h.keep.gpr (by simpa using hpa), hp])
    (by obtain ⟨R, hR, c⟩ := hw; exact ⟨R, List.mem_append_right _ (by rw [h.keep.2.2]; exact hR), VG.CallLay.contains_trans c (by omega_arith) (by omega_arith)⟩)
    fun s₁ u₁ => wp_store (a := P + BitVec.ofNat 64 (oBuf + 504 * K + (168 * n + 8 * I)))
      (by rw [ea_at, u₁.other _ hda, h.keep.gpr (by simpa using hda), hd, Offset.add_add,
        show oBuf + 168 * n + (504 * K + 8 * I) = oBuf + 504 * K + (168 * n + 8 * I) by omega_arith])
      (by rw [u₁.wr, h.keep.2.2]; exact VG.CallLay.inRegions_sub hw (by simp only [oBuf]; omega_arith) (by omega_arith))
      fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hv : s.mem.readW (P + BitVec.ofNat 64 (32 * I + 8 * K)) 64 = (S K)[I]! := by
    rw [h.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint P (d := 32 * I + 8 * K) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
        (by simp only [oBuf]; omega_arith)) (by decide)]
    exact hl I (by omega_arith) K hK
  have hm : s₂.mem = s.mem.writeW (P + BitVec.ofNat 64 (oBuf + 504 * K + (168 * n + 8 * I))) (S K)[I]! := by
    rw [m₂, u₁.mem, u₁.gpr, hv]
  refine ⟨⟨fun r hr => by rw [g₂, u₁.other r (by simpa using hr), h.keep.gpr hr], (r₂.trans u₁.rd).trans h.keep.2.1,
    (w₂.trans u₁.wr).trans h.keep.2.2⟩, ?_, fun k hk q hq => ?_⟩
  · rw [hm]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)
      (by simp only [oBuf]; omega_arith))
  · rw [hm]
    by_cases e : k = K ∧ 168 * n + 8 * I ≤ q ∧ q < 168 * n + 8 * I + 8
    · obtain ⟨rfl, h₁, h₂⟩ := e
      obtain ⟨j, rfl⟩ : ∃ j, q = 168 * n + (8 * I + j) := ⟨q - 168 * n - 8 * I, by omega_arith⟩
      rw [wb_in _ _ _ (by omega_arith) (by omega_arith) (by decide), ite_eq_left ⟨by omega_arith, by omega_arith, .inr ⟨rfl, by omega_arith⟩⟩,
        show 8 * (oBuf + 504 * k + (168 * n + (8 * I + j)) - (oBuf + 504 * k + (168 * n + 8 * I))) = 8 * j by omega_arith,
        Nat.add_sub_cancel_left, byteOf_eq _ (by omega_arith) (by omega_arith), VG.Proof.Sha3.getElem!_eq _ (by omega_arith)]
    · rw [wb_out _ _ _ (by omega_arith) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith), h.out k hk q hq]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      omega_arith

/-- A block of each of the four states `S` of a group copied out, as block `n` of its output. -/
theorem ext_ok (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P)
    (hd : s₀.gpr d = P + BitVec.ofNat 64 (oBuf + 168 * n)) (hw : InRegions s₀.wr P 4384) (hl : Lanes4 s₀.mem P S)
    (hn : n < 3) : WP isa (.block (ext p d)) s₀ (XI s₀ P S n 4 0) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => XI s₀ P S n K 0 s) (fun K s hK h => ?_) 4 (Nat.le_refl _) s₀
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun k _ q _ => (ite_eq_right (by omega_arith)).symm⟩) fun _ h => h
  exact WP.mono (wp_range_flatMap (M := isa) (fun I s => XI s₀ P S n K I s)
    (fun I s hI h => ext_step hpa hda hp hd hw hl hn hK hI h) 21 (Nat.le_refl _) s h) fun _ h => h.congr (by omega_arith)

end

/-- Block `n` of the buffer of the fourth state at `P` is its output after a permutation, and the blocks before it are as they were. -/
structure Fourth (m m' : Mem) (P : Addr) (n : Nat) : Prop where
  new : ∀ q < 168, m' (P + BitVec.ofNat 64 (oBuf + 504 * 3 + (168 * n + q))) = byteOf (keccakF (laneS m P 3)) q
  old : ∀ q < 168 * n, m' (P + BitVec.ofNat 64 (oBuf + 504 * 3 + q)) = m (P + BitVec.ofNat 64 (oBuf + 504 * 3 + q))

/-- Block `n` of each state's output in the buffers. -/
theorem SqX.ext {K : Nat} (hK : K ≤ 4) {s₀ s : State} {P : Addr} {B : Nat → List Byte} (hB : ∀ k, (B k).length = 34) {n : Nat} (hn : n < 3)
    (h : SqX K s₀.mem P B (n + 1) n) {S : Nat → Spec.Sha3.State} (hS : ∀ k < K, S k = iterF (n + 1) (A0 (B k)))
    (x : XI s₀ P S n 4 0 s) : SqX K s.mem P B (n + 1) (n + 1) := by
  refine ⟨fun r hr k hk => ?_, fun i hi k hk => ?_, fun k hk q hq => ?_⟩
  · rw [x.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint P (d := 32 * (50 + r) + 8 * k) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
        (by simp only [oBuf]; omega_arith)) (by decide)]
    exact h.rc r hr k hk
  · rw [x.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint P (d := 32 * i + 8 * k) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
        (by simp only [oBuf]; omega_arith)) (by decide)]
    exact h.lanes i hi k hk
  · rw [x.out k (Nat.lt_of_lt_of_le hk hK) q (by omega_arith)]
    by_cases e : 168 * n ≤ q
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
      rw [ite_eq_left ⟨e, by omega_arith, .inl (Nat.lt_of_lt_of_le hk hK)⟩, Nat.add_sub_cancel_left, hS k hk, xofByte_A0 (hB k) (by omega_arith)]
    · rw [ite_eq_right (by omega_arith)]
      exact h.buf k hk q (by omega_arith)

/-- The fourth state's block. -/
theorem XI.fourth {m : Mem} {s₀ s : State} {P : Addr} {S : Nat → Spec.Sha3.State} {n : Nat} (hn : n < 3) (x : XI s₀ P S n 4 0 s)
    (hS : S 3 = keccakF (laneS m P 3)) (hm : ∀ q < 168 * n, s₀.mem (P + BitVec.ofNat 64 (oBuf + 504 * 3 + q)) = m (P + BitVec.ofNat 64 (oBuf + 504 * 3 + q))) :
    Fourth m s.mem P n := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [x.out 3 (by decide) _ (by omega_arith), ite_eq_left ⟨by omega_arith, by omega_arith, .inl (by decide)⟩, hS, Nat.add_sub_cancel_left]
  · rw [x.out 3 (by decide) _ (by omega_arith), ite_eq_right (by omega_arith), hm q hq]

/-! ## The squeezes -/

section
variable {σ : State} {BA BB : Nat → List Byte} {K K' : Nat}

theorem dis_sub {A B : Addr} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (a n b m : Nat) (h : a + n ≤ 4384 := by decide)
    (h' : b + m ≤ 4384 := by decide) : Region.Disjoint ⟨A + BitVec.ofNat 64 a, n⟩ ⟨B + BitVec.ofNat 64 b, m⟩ :=
  (hd.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

theorem dis_sub0 {A B : Addr} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (n b m : Nat) (h : n ≤ 4384 := by decide)
    (h' : b + m ≤ 4384 := by decide) : Region.Disjoint ⟨A, n⟩ ⟨B + BitVec.ofNat 64 b, m⟩ :=
  (hd.sub_left (Region.sub_prefix h)).sub_right (Offset.sub_base _ h')

theorem pre8 {s : State} {A B : Addr} {l n : Nat} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (mA : (⟨A, 4384⟩ : Region) ∈ s.wr)
    (mB : (⟨B, 4384⟩ : Region) ∈ s.wr) (a : SqX K s.mem A BA l n) : Pre4 s A B (A + BitVec.ofNat 64 oRc) := by
  refine ⟨fun i _ => ⟨_, mA, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
    fun i _ => ⟨_, mB, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩, fun r _ => ?_,
    (hd.sub_left (Region.sub_prefix (by decide))).sub_right (Region.sub_prefix (by decide)),
    Offset.base_disjoint _ (by decide) (by decide), (dis_sub0 hd.symm 800 oRc 768), fun r hr k hk => ?_⟩
  · rw [Offset.add_add]
    exact ⟨_, List.mem_append_right _ mA, Offset.contains_base _ (by simp only [oRc]; omega_arith) (by simp only [oRc]; omega_arith)⟩
  · rw [la, Offset.add_add, show oRc + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by simp only [oRc]; omega_arith]
    exact a.rc r hr k hk

/-- The permutation of the eight states. -/
structure P8 (A B : Addr) (s s' : State) : Prop where
  keep : Keep [.rax, .rdx] s s'
  fr : Frame [⟨A, 800⟩, ⟨B, 800⟩] s.mem s'.mem
  a : Lanes4 s'.mem A fun k => keccakF (laneS s.mem A k)
  b : Lanes4 s'.mem B fun k => keccakF (laneS s.mem B k)

theorem perm8_ok {s : State} {A B : Addr} {l n : Nat} (hdi : s.gpr .rdi = A) (hsi : s.gpr .rsi = B)
    (hdx : s.gpr .rdx = A + BitVec.ofNat 64 oRc) (hcx : s.gpr .rcx = A + BitVec.ofNat 64 oBuf)
    (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (mA : (⟨A, 4384⟩ : Region) ∈ s.wr) (mB : (⟨B, 4384⟩ : Region) ∈ s.wr)
    (a : SqX K s.mem A BA l n) : WP isa Impl.Sha3.X86_64.X4R.permute8R s (P8 A B s) := by
  let S : Nat → Spec.Sha3.State := fun k => if k < 4 then laneS s.mem A k else laneS s.mem B (k - 4)
  have eS : ∀ k < 4, S k = laneS s.mem A k := fun k hk => ite_eq_left hk
  have eS' : ∀ k, S (k + 4) = laneS s.mem B k := fun k => (ite_eq_right (by omega_arith)).trans (by rw [Nat.add_sub_cancel])
  refine WP.mono (VG.Proof.Sha3.X86_64.X4R.permute8R_ok (pre8 hd mA mB a) (A := S) hdi hsi hdx
    (by rw [hcx, Offset.add_add]; rfl) (fun i hi k hk => by rw [eS k hk, laneS_get hi])
    (fun i hi k hk => (laneS_get hi).symm.trans (congrArg (·[i]!) (eS' k).symm)))
    fun s₃ ⟨la₃, lb₃, f₃, rd₃, wr₃, _, g₃⟩ => ⟨⟨fun r hr => ?_, rd₃, wr₃⟩, f₃, fun i hi k hk => ?_, fun i hi k hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact g₃ r hr.1 hr.2
  · exact (la₃ i hi k hk).trans (congrArg (fun S => (keccakF S)[i]!) (eS k hk))
  · exact (lb₃ i hi k hk).trans (congrArg (fun S => (keccakF S)[i]!) (eS' k))

theorem SqX.lane {m : Mem} {p : Addr} {B : Nat → List Byte} {l n : Nat} (h : SqX K m p B l n) {k : Nat} (hk : k < K) :
    laneS m p k = iterF l (A0 (B k)) := laneS_eq fun i hi => h.lanes i hi k hk

theorem SqX.kec {m : Mem} {p : Addr} {B : Nat → List Byte} {n : Nat} (h : SqX K m p B n n) {k : Nat} (hk : k < K) :
    keccakF (laneS m p k) = iterF (n + 1) (A0 (B k)) := by rw [h.lane hk, iterF_succ]

/-- What a squeeze of the eight states may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- The working spaces of the groups. -/
abbrev wR (A B : Addr) : List Region := [⟨A, 4384⟩, ⟨B, 4384⟩]

/-- After `n` squeezes of groups of `K` and `K'` seeds at `A` and `B`, from `σ`. -/
structure I8 (K K' : Nat) (σ : State) (A B : Addr) (BA BB : Nat → List Byte) (n : Nat) (s : State) : Prop where
  keep : Keep vol σ s
  fr : Frame (wR A B) σ.mem s.mem
  rcx : s.gpr .rcx = A + BitVec.ofNat 64 oBuf
  r8 : s.gpr .r8 = A + BitVec.ofNat 64 (oBuf + 168 * n)
  r9 : s.gpr .r9 = B + BitVec.ofNat 64 (oBuf + 168 * n)
  a : SqX K s.mem A BA n n
  b : SqX K' s.mem B BB n n

/-- The buffers of the squeezes, from `σ`. -/
structure E8 (σ : State) (A B : Addr) : Prop where
  rdi : σ.gpr .rdi = A
  rsi : σ.gpr .rsi = B
  mA : (⟨A, 4384⟩ : Region) ∈ σ.wr
  mB : (⟨B, 4384⟩ : Region) ∈ σ.wr
  dis : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩

theorem E8.of {W : List Region} (hw : σ.wr = ⟨σ.gpr .rdi, 4384⟩ :: ⟨σ.gpr .rsi, 4384⟩ :: W)
    (hd : Region.Disjoint ⟨σ.gpr .rdi, 4384⟩ ⟨σ.gpr .rsi, 4384⟩) : E8 σ (σ.gpr .rdi) (σ.gpr .rsi) :=
  ⟨rfl, rfl, by rw [hw]; exact List.mem_cons_self .., by rw [hw]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), hd⟩

/-- A squeeze, from `s`. -/
structure J8 (K K' : Nat) (σ : State) (A B : Addr) (BA BB : Nat → List Byte) (n : Nat) (s s' : State) : Prop where
  i : I8 K K' σ A B BA BB (n + 1) s'
  r10 : s'.gpr .r10 = s.gpr .r10
  r11 : s'.gpr .r11 = s.gpr .r11
  a4 : Fourth s.mem s'.mem A n
  b4 : Fourth s.mem s'.mem B n
  bl : laneS s'.mem B 3 = keccakF (laneS s.mem B 3)

theorem exts_ok (hK : K ≤ 4) (hK' : K' ≤ 4) (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) {s₀ s : State} {A B : Addr} {n : Nat} (hn : n < 3)
    (hdi : s.gpr .rdi = A) (hsi : s.gpr .rsi = B) (h8 : s.gpr .r8 = A + BitVec.ofNat 64 (oBuf + 168 * n))
    (h9 : s.gpr .r9 = B + BitVec.ofNat 64 (oBuf + 168 * n)) (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩)
    (mA : (⟨A, 4384⟩ : Region) ∈ s.wr) (mB : (⟨B, 4384⟩ : Region) ∈ s.wr)
    (a : SqX K s₀.mem A BA n n) (b : SqX K' s₀.mem B BB n n) (p : P8 A B s₀ s) :
    WP isa (.block (ext .rdi .r8 ++ ext .rsi .r9)) s fun s' => (Keep [.rax] s s' ∧ Frame [⟨A, 4384⟩, ⟨B, 4384⟩] s.mem s'.mem) ∧
      (SqX K s'.mem A BA (n + 1) (n + 1) ∧ SqX K' s'.mem B BB (n + 1) (n + 1)) ∧ Fourth s₀.mem s'.mem A n ∧ Fourth s₀.mem s'.mem B n ∧
      laneS s'.mem B 3 = keccakF (laneS s₀.mem B 3) := by
  have a₃ : SqX K s.mem A BA (n + 1) n := a.perm hK (by omega_arith) p.fr
    (by simpa using ⟨(Offset.base_disjoint A (by decide) (by decide)).symm, (dis_sub0 hd.symm 800 1600 2784).symm⟩)
    fun i hi k hk => (p.a i hi k (Nat.lt_of_lt_of_le hk hK)).trans (congrArg (·[i]!) (a.kec hk))
  have b₃ : SqX K' s.mem B BB (n + 1) n := b.perm hK' (by omega_arith) p.fr
    (by simpa using ⟨(dis_sub0 hd 800 1600 2784).symm, (Offset.base_disjoint B (by decide) (by decide)).symm⟩)
    fun i hi k hk => (p.b i hi k (Nat.lt_of_lt_of_le hk hK')).trans (congrArg (·[i]!) (b.kec hk))
  have old : ∀ q < 168 * n, (s.mem (A + BitVec.ofNat 64 (oBuf + 504 * 3 + q)) = s₀.mem (A + BitVec.ofNat 64 (oBuf + 504 * 3 + q))) ∧
      s.mem (B + BitVec.ofNat 64 (oBuf + 504 * 3 + q)) = s₀.mem (B + BitVec.ofNat 64 (oBuf + 504 * 3 + q)) := fun q hq => by
    constructor
    · refine p.fr _ fun R hR hc => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact (Offset.base_disjoint A (k := 800) (e := oBuf + 504 * 3 + q) (n := 1) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)).symm _ (Region.contains_self _ _) hc
      · exact (dis_sub0 hd.symm 800 (oBuf + 504 * 3 + q) 1 (by decide) (by simp only [oBuf]; omega_arith)).symm _ (Region.contains_self _ _) hc
    · refine p.fr _ fun R hR hc => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact (dis_sub0 hd 800 (oBuf + 504 * 3 + q) 1 (by decide) (by simp only [oBuf]; omega_arith)).symm _ (Region.contains_self _ _) hc
      · exact (Offset.base_disjoint B (k := 800) (e := oBuf + 504 * 3 + q) (n := 1) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)).symm _ (Region.contains_self _ _) hc
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok (P := A) (n := n) (by decide) (by decide) hdi h8 ⟨_, mA, Region.contains_self _ _⟩ p.a hn) fun s₄ x₄ => ?_
  have fB : ∀ r ∈ [(⟨A + BitVec.ofNat 64 oBuf, 2016⟩ : Region)], Region.Disjoint ⟨B, oSave⟩ r := by simpa using dis_sub0 hd.symm oSave oBuf 2016
  have b₄ : SqX K' s₄.mem B BB (n + 1) n := b₃.frame hK' (by omega_arith) x₄.fr fB
  have l₄ : Lanes4 s₄.mem B fun k => keccakF (laneS s₀.mem B k) := fun i hi k hk => by
    rw [x₄.fr.readW (Region.contains_self _ _) (fun R hR => (fB R hR).sub_left
      (Offset.sub_base B (d := 32 * i + 8 * k) (by simp only [oSave]; omega_arith))) (by decide)]
    exact p.b i hi k hk
  refine WP.mono (ext_ok (P := B) (n := n) (by decide) (by decide) (by rw [x₄.keep.gpr (by decide), hsi])
    (by rw [x₄.keep.gpr (by decide), h9]) (by rw [x₄.keep.2.2]; exact ⟨_, mB, Region.contains_self _ _⟩) l₄ hn) fun s₅ x₅ => ?_
  have fA : ∀ r ∈ [(⟨B + BitVec.ofNat 64 oBuf, 2016⟩ : Region)], Region.Disjoint ⟨A, oSave⟩ r := by simpa using dis_sub0 hd oSave oBuf 2016
  have a₄ := x₄.fourth hn rfl fun q hq => (old q hq).1
  refine ⟨⟨(x₄.keep.trans x₅.keep).mono (by decide), (x₄.fr.sub ?_).trans (x₅.fr.sub ?_)⟩,
    ⟨(a₃.ext hK hA hn (fun k hk => a.kec hk) x₄).frame hK (by omega_arith) x₅.fr fA, b₄.ext hK' hB hn (fun k hk => b.kec hk) x₅⟩,
    ⟨fun q hq => ?_, fun q hq => ?_⟩, x₅.fourth hn rfl fun q hq => ?_, laneS_eq fun i hi => ?_⟩
  · simpa using .inl (Offset.sub_base A (by decide))
  · simpa using .inr (Offset.sub_base B (by decide))
  · rw [x₅.fr _ fun R hR hc => (fA R hR).sub_left (Offset.sub_base A (d := oBuf + 504 * 3 + (168 * n + q)) (n := 1) (by simp only [oBuf, oSave]; omega_arith)) _
      (Region.contains_self _ _) hc]
    exact a₄.new q hq
  · rw [x₅.fr _ fun R hR hc => (fA R hR).sub_left (Offset.sub_base A (d := oBuf + 504 * 3 + q) (n := 1) (by simp only [oBuf, oSave]; omega_arith)) _
      (Region.contains_self _ _) hc]
    exact a₄.old q hq
  · rw [x₄.fr _ fun R hR hc => (fB R hR).sub_left (Offset.sub_base B (d := oBuf + 504 * 3 + q) (n := 1) (by simp only [oBuf, oSave]; omega_arith)) _
      (Region.contains_self _ _) hc]
    exact (old q hq).2
  · rw [x₅.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint B (d := 32 * i + 8 * 3) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
        (by simp only [oBuf]; omega_arith)) (by decide)]
    exact l₄ i hi 3 (by decide)

theorem step8_ok (hK : K ≤ 4) (hK' : K' ≤ 4) (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) {A B : Addr} (e : E8 σ A B) {n : Nat} (hn : n < 3)
    {s : State} (h : I8 K K' σ A B BA BB n s) : WP isa step8 s (J8 K K' σ A B BA BB n s) := by
  have mA : (⟨A, 4384⟩ : Region) ∈ s.wr := by rw [h.keep.2.2]; exact e.mA
  have mB : (⟨B, 4384⟩ : Region) ∈ s.wr := by rw [h.keep.2.2]; exact e.mB
  have hdi : s.gpr .rdi = A := (h.keep.gpr (by decide)).trans e.rdi
  have hsi : s.gpr .rsi = B := (h.keep.gpr (by decide)).trans e.rsi
  refine WP.seq (wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_nil ?_)
  have m₂ : s₂.mem = s.mem := u₂.mem.trans u₁.mem
  have k₂ : Keep [.rdx] s s₂ := ⟨fun r hr => by
    have hr : r ≠ .rdx := by simpa using hr
    rw [u₂.other r hr, u₁.other r hr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
  have a₂ : SqX K s₂.mem A BA n n := by rw [m₂]; exact h.a
  have b₂ : SqX K' s₂.mem B BB n n := by rw [m₂]; exact h.b
  refine WP.seq (WP.mono (perm8_ok (A := A) (B := B) ((k₂.gpr (by decide)).trans hdi)
    ((k₂.gpr (by decide)).trans hsi) (by rw [u₂.gpr, u₁.gpr, hdi]; rfl)
    (by rw [k₂.gpr (by decide), h.rcx]) e.dis (by rw [k₂.2.2]; exact mA) (by rw [k₂.2.2]; exact mB) a₂)
    fun s₃ p₃ => ?_)
  have k₃ : Keep [.rax, .rdx] s s₃ := (k₂.trans p₃.keep).mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (exts_ok hK hK' hA hB hn ((k₃.gpr (by decide)).trans hdi) ((k₃.gpr (by decide)).trans hsi)
    ((k₃.gpr (by decide)).trans h.r8) ((k₃.gpr (by decide)).trans h.r9) e.dis (by rw [k₃.2.2]; exact mA) (by rw [k₃.2.2]; exact mB) a₂ b₂ p₃)
    fun s₅ ⟨⟨k₅, f₅⟩, ⟨a₅, b₅⟩, a4, b4, bl⟩ => ?_
  rw [m₂] at a4 b4 bl
  have k₅' : Keep [.rax, .rdx] s s₅ := (k₃.trans k₅).mono (by decide)
  refine wp_addi fun s₆ u₆ => wp_addi fun s₇ u₇ => wp_nil ?_
  have m₇ : s₇.mem = s₅.mem := u₇.mem.trans u₆.mem
  have k₇ : Keep [.r8, .r9] s₅ s₇ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₇.other r hr.2, u₆.other r hr.1], u₇.rd.trans u₆.rd, u₇.wr.trans u₆.wr⟩
  refine ⟨⟨((h.keep.trans k₅').trans k₇).mono (by decide), ?_, ?_, ?_, ?_, by rw [m₇]; exact a₅, by rw [m₇]; exact b₅⟩,
    by rw [k₇.gpr (by decide), k₅'.gpr (by decide)], by rw [k₇.gpr (by decide), k₅'.gpr (by decide)], by rw [m₇]; exact a4, by rw [m₇]; exact b4, by rw [m₇]; exact bl⟩
  · rw [m₇]
    have f₃ := p₃.fr
    rw [m₂] at f₃
    refine (h.fr.trans (f₃.sub ?_)).trans f₅
    simpa using ⟨.inl (Region.sub_prefix (by decide)), .inr (Region.sub_prefix (by decide))⟩
  · rw [k₇.gpr (by decide), k₅'.gpr (by decide), h.rcx]
  · rw [u₇.other _ (by decide), u₆.gpr, k₅'.gpr (by decide), h.r8]
    exact (Offset.add_add _ _ 168).trans (congrArg (fun a => _ + BitVec.ofNat 64 a) (by omega_arith))
  · rw [u₇.gpr, u₆.other _ (by decide), k₅'.gpr (by decide), h.r9]
    exact (Offset.add_add _ _ 168).trans (congrArg (fun a => _ + BitVec.ofNat 64 a) (by omega_arith))

/-- The count of the squeezes. -/
theorem sub10_ok (s : State) : WP isa (.block [.alu .sub .r10 (.imm 1)]) s fun s' =>
    (Keep [.r10] s s' ∧ s'.mem = s.mem) ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) :=
  wp_subi fun _ u z => wp_nil ⟨⟨⟨fun r hr => u.other r (by simpa using hr), u.rd, u.wr⟩, u.mem⟩, u.gpr, z⟩

theorem I8.keep10 {A B : Addr} {n : Nat} {s s' : State} (h : I8 K K' σ A B BA BB n s) (k : Keep [.r10] s s') (hm : s'.mem = s.mem) : I8 K K' σ A B BA BB n s' :=
  ⟨(h.keep.trans k).mono (by decide), by rw [hm]; exact h.fr, by rw [k.gpr (by decide)]; exact h.rcx, by rw [k.gpr (by decide)]; exact h.r8,
    by rw [k.gpr (by decide)]; exact h.r9, by rw [hm]; exact h.a, by rw [hm]; exact h.b⟩

theorem init8_ok {A B : Addr} (e : E8 σ A B) {s : State} (k : Keep [.r11] σ s) (hm : s.mem = σ.mem) (ha : SqX K σ.mem A BA 0 0) (hb : SqX K' σ.mem B BB 0 0) :
    WP isa (.block init8) s fun s' => (I8 K K' σ A B BA BB 0 s' ∧ s'.gpr .r11 = s.gpr .r11 ∧ s'.mem = σ.mem) ∧ s'.gpr .r10 = BitVec.ofNat 64 3 := by
  refine wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_mov fun s₃ u₃ => wp_mov fun s₄ u₄ => wp_addi fun s₅ u₅ => wp_mov32i fun s₆ u₆ => wp_nil ?_
  have hm : s₆.mem = σ.mem := (u₆.mem.trans (u₅.mem.trans (u₄.mem.trans (u₃.mem.trans (u₂.mem.trans u₁.mem))))).trans hm
  have e2 : s₂.gpr .rcx = A + BitVec.ofNat 64 oBuf := by rw [u₂.gpr, u₁.gpr, k.gpr (by decide), e.rdi]; rfl
  have k6 : Keep [.rcx, .r8, .r9, .r10] s s₆ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₆.other r hr.2.2.2, u₅.other r hr.2.2.1, u₄.other r hr.2.2.1, u₃.other r hr.2.1, u₂.other r hr.1, u₁.other r hr.1],
    u₆.rd.trans (u₅.rd.trans (u₄.rd.trans (u₃.rd.trans (u₂.rd.trans u₁.rd)))), u₆.wr.trans (u₅.wr.trans (u₄.wr.trans (u₃.wr.trans (u₂.wr.trans u₁.wr))))⟩
  refine ⟨⟨⟨(k.trans k6).mono (by decide), by rw [hm]; exact Frame.refl _ _, ?_, ?_, ?_,
    by rw [hm]; exact ha, by rw [hm]; exact hb⟩, k6.gpr (by decide), hm⟩, u₆.gpr⟩
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), e2]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, e2, Nat.mul_zero, Nat.add_zero]
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), k.gpr (by decide), e.rsi,
      Nat.mul_zero, Nat.add_zero]
    rfl

end

/-- `squeeze8(p = rdi, q = rsi)`, for the seeds `BA` and `BB`. -/
def squeeze8K (BA BB : Nat → List Byte) : Contract isa where
  pre s :=
    s.rd = [] ∧ s.wr = [⟨s.gpr .rdi, 4384⟩, ⟨s.gpr .rsi, 4384⟩] ∧ Region.Disjoint ⟨s.gpr .rdi, 4384⟩ ⟨s.gpr .rsi, 4384⟩ ∧
    ((retR s).Disjoint ⟨s.gpr .rdi, 4384⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 4384⟩ ∧
      (below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rdi, 4384⟩ ∧ (below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rsi, 4384⟩) ∧
    SqM s.mem (s.gpr .rdi) BA 0 ∧ SqM s.mem (s.gpr .rsi) BB 0
  post s s' := SqM s'.mem (s.gpr .rdi) BA 3 ∧ SqM s'.mem (s.gpr .rsi) BB 3
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- The bytes below `rsp` that a call's return address takes are apart from the states. -/
theorem below8 {sp : Addr} {p : Addr} (h : (below sp 8).Disjoint ⟨p, 4384⟩) : ∀ r ∈ [holeN sp 1], Region.Disjoint ⟨p, oSave⟩ r := fun r hr => by
  rw [List.mem_singleton.mp hr]
  exact (h.sub_right (Region.sub_prefix (by decide))).symm

theorem below8' {sp : Addr} {p : Addr} (h : (below sp 8).Disjoint ⟨p, 4384⟩) :
    ∀ r ∈ [holeN sp 1], Region.Disjoint ⟨p + BitVec.ofNat 64 1600, 2784⟩ r := fun r hr => by
  rw [List.mem_singleton.mp hr]
  exact (h.sub_right (Offset.sub_base _ (by decide))).symm

theorem squeeze8_correct {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) (σ : State)
    (hp : (squeeze8K BA BB).pre σ) : ∃ t s', Exec isa (squeeze8 step8) σ t s' ∧ abiPreserved σ s' ∧ (squeeze8K BA BB).post σ s' := by
  obtain ⟨_, hw, hd, ⟨r₁, r₂, _⟩, ha, hb⟩ := hp
  have e : E8 σ (σ.gpr .rdi) (σ.gpr .rsi) := .of hw hd
  obtain ⟨t, s', he, h⟩ := WP.seq (WP.mono (init8_ok e ⟨fun _ _ => rfl, rfl, rfl⟩ rfl ha hb) fun s₀ ⟨⟨h₀, _⟩, h10⟩ =>
    wp_countdown (N := 3) (cnt := .r10) (by decide) (by decide) (I8 4 4 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB)
      (fun n hn s h _ => WP.seq (WP.mono (step8_ok (by decide) (by decide) hA hB e hn h) fun s₁ j => WP.mono (sub10_ok s₁) fun s₂ ⟨⟨k, m⟩, d, z⟩ =>
        ⟨j.i.keep10 k m, by rw [d, j.r10], by rw [z, j.r10]⟩)) (Q := I8 4 4 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB 3) (fun _ h => h) (s := s₀) h₀ h10)
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of h.keep (by decide) h.fr ?_), h.a, h.b⟩
  simpa using ⟨r₁, r₂⟩

theorem squeeze8_ct {BA BB : Nat → List Byte} : ConstantTime isa (squeeze8K BA BB).pre (squeeze8K BA BB).pub (squeeze8 step8) :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hq.1, hq.2.1]) (by taint_decide)

/-! ## `G` and outputs of `PRF₂` in the fourth states -/

section
open VG.Proof.Sha3.X86_64 (wp_movi64 Upd WP.cons)
open VG.Proof.MlKem.X86_64.Prf4 (P0 bytes_prf)
open VG.Proof.MlKem.X86_64.SH (PV P0_lane GV Pg Pg_lane wp_zero32)
open VG.Spec.MlKem (prf G)
open VG.Spec.Sha3 (bytesAt)

/-- During `pload`, from `s₀`: the first `i` lanes of the fourth state at `P` are `V`'s. -/
structure PL (s₀ : State) (P : Addr) (V : Nat → BitVec 64) (i : Nat) (s : State) : Prop where
  keep : Keep [.rax] s₀ s
  fr : Frame [⟨P, 800⟩] s₀.mem s.mem
  w : ∀ j < 25, ∀ k < 4, s.mem.readW (la P j k) 64 = if k = 3 ∧ j < i then V j else s₀.mem.readW (la P j k) 64

theorem PL.store {s₀ : State} {P : Addr} {V : Nat → BitVec 64} {p : Reg} (hpa : p ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384)
    {j : Nat} (hj : j < 25) {s s₁ : State} (h : PL s₀ P V j s) {v : BitVec 64} (u : Upd s s₁ .rax v) (hv : v = V j) :
    WP isa (.block [.store (at_ p (32 * j + 24)) .rax]) s₁ (PL s₀ P V (j + 1)) := by
  refine wp_store (a := P + BitVec.ofNat 64 (32 * j + 24)) (by rw [ea_at, u.other _ hpa, h.keep.gpr (by simpa using hpa), hp])
    (by rw [u.wr, h.keep.2.2]; exact VG.CallLay.inRegions_sub hw (by omega_arith) (by omega_arith)) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hm : s₂.mem = s.mem.writeW (P + BitVec.ofNat 64 (32 * j + 24)) v := by rw [m₂, u.mem, u.gpr]
  refine ⟨⟨fun r hr => by rw [g₂, u.other r (by simpa using hr), h.keep.gpr hr], (r₂.trans u.rd).trans h.keep.2.1, (w₂.trans u.wr).trans h.keep.2.2⟩, ?_,
    fun i hi k hk => ?_⟩
  · rw [hm]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [hm]
    by_cases e : i = j ∧ k = 3
    · obtain ⟨rfl, rfl⟩ := e
      rw [la, Mem.readW_writeW_self64, ite_eq_left ⟨rfl, by omega_arith⟩, hv]
    · have e' := readW_writeW_off s.mem P v (d := 32 * i + 8 * k) (e := 32 * j + 24) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)
      rw [la, e', ← la, h.w i hi k hk]
      by_cases c : k = 3 ∧ i < j
      · rw [ite_eq_left c, ite_eq_left ⟨c.1, by omega_arith⟩]
      · rw [ite_eq_right c, ite_eq_right (by omega_arith)]

variable {s₀ : State} {P S : Addr} {p : Reg} {v N : Nat}

theorem wp_subr {is : List Instr} {s : State} {Q : State → Prop} {d r : Reg}
    (k : ∀ s', Upd s s' d (s.gpr d - s.gpr r) → WP isa (.block is) s' Q) : WP isa (.block (.alu .sub d (.reg r) :: is)) s Q :=
  WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _))

/-- A lane of the fourth state from a lane at `r11`. -/
theorem lane_ok (hpa : p ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384) (hS : s₀.gpr .r11 = S) {n : Nat}
    (hr : ∃ R ∈ s₀.rd ++ s₀.wr, R.Contains S n) (hd : Region.Disjoint ⟨S, n⟩ ⟨P, 800⟩) (hn : n ≤ 64)
    {V : Nat → BitVec 64} {j : Nat} (hj : j < 25) (h8 : 8 * j + 8 ≤ n) (hV : V j = s₀.mem.readW (S + BitVec.ofNat 64 (8 * j)) 64) {s : State}
    (h : PL s₀ P V j s) :
    WP isa (.block [.mov .rax (.mem (at_ .r11 (8 * j))), .store (at_ p (32 * j + 24)) .rax]) s (PL s₀ P V (j + 1)) := by
  obtain ⟨R, hR, c⟩ := hr
  refine wp_movm (a := S + BitVec.ofNat 64 (8 * j)) (by rw [ea_at, h.keep.gpr (by decide), hS])
    ⟨R, by rw [h.keep.2.1, h.keep.2.2]; exact hR, VG.CallLay.contains_trans c (by omega_arith) (by omega_arith)⟩
    fun s₁ u₁ => h.store hpa hp hw hj u₁ ?_
  rw [hV]
  exact h.fr.readW (Region.contains_self _ _) (by
    simpa using hd.sub_left (Offset.sub_base S (d := 8 * j) (n := 8) (by omega_arith))) (by decide)

theorem plane_ok (hpa : p ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384) (hS : s₀.gpr .r11 = S)
    (hr : ∃ R ∈ s₀.rd ++ s₀.wr, R.Contains S 32)
    (hd : Region.Disjoint ⟨S, 32⟩ ⟨P, 800⟩) (hN : (BitVec.ofNat 32 v).setWidth 64 - s₀.gpr .r10 = BitVec.ofNat 64 (0x1f00 + N))
    {j : Nat} (hj : j < 25) {s : State} (h : PL s₀ P (PV s₀.mem S (BitVec.ofNat 64 (0x1f00 + N))) j s) :
    WP isa (.block (plane p v j)) s (PL s₀ P (PV s₀.mem S (BitVec.ofNat 64 (0x1f00 + N))) (j + 1)) := by
  unfold plane
  by_cases h4 : j < 4
  · rw [ite_eq_left h4]
    exact lane_ok hpa hp hw hS hr hd (by decide) hj (by omega_arith) (by rw [PV, ite_eq_left h4]) h
  · rw [ite_eq_right h4]
    by_cases e4 : j = 4
    · subst e4
      rw [ite_eq_left rfl]
      refine wp_mov32i fun s₁ u₁ => wp_subr fun s₂ u₂ => ?_
      refine h.store (v := BitVec.ofNat 64 (0x1f00 + N)) hpa hp hw hj ⟨?_, fun r hr => by rw [u₂.other r hr, u₁.other r hr], u₂.mem.trans u₁.mem, u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩ ?_
      · rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), h.keep.gpr (by decide), ← hN]
      · rw [PV, ite_eq_right (by decide), ite_eq_left rfl]
    · rw [ite_eq_right e4]
      by_cases e16 : j = 16
      · subst e16
        rw [ite_eq_left rfl]
        refine wp_movi64 fun s₁ u₁ => h.store hpa hp hw hj u₁ ?_
        rw [PV, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      · rw [ite_eq_right e16]
        refine wp_zero32 fun s₁ u₁ => h.store hpa hp hw hj u₁ ?_
        rw [PV, ite_eq_right h4, ite_eq_right e4, ite_eq_right e16]

theorem gplane_ok (hpa : p ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384) (hS : s₀.gpr .r11 = S)
    (hr : ∃ R ∈ s₀.rd ++ s₀.wr, R.Contains S 64) (hd : Region.Disjoint ⟨S, 64⟩ ⟨P, 800⟩)
    {j : Nat} (hj : j < 25) {s : State} (h : PL s₀ P (GV s₀.mem S) j s) :
    WP isa (.block (gplane p j)) s (PL s₀ P (GV s₀.mem S) (j + 1)) := by
  unfold gplane
  by_cases h8 : j < 8
  · rw [ite_eq_left h8]
    exact lane_ok hpa hp hw hS hr hd (by decide) hj (by omega_arith) (by rw [GV, ite_eq_left h8]) h
  · rw [ite_eq_right h8]
    by_cases e8 : j = 8
    · subst e8
      rw [ite_eq_left rfl]
      refine wp_movi64 fun s₁ u₁ => h.store hpa hp hw hj u₁ ?_
      rw [GV, ite_eq_right (by decide), ite_eq_left rfl]
    · rw [ite_eq_right e8]
      refine wp_zero32 fun s₁ u₁ => h.store hpa hp hw hj u₁ ?_
      rw [GV, ite_eq_right h8, ite_eq_right e8]

/-- The fourth state at `P` is `X` after writing only to the states, and the three others are as in `s₀`. -/
structure Ld4 (P : Addr) (X : Spec.Sha3.State) (s₀ s : State) : Prop where
  keep : Keep [.rax] s₀ s
  fr : Frame [⟨P, 800⟩] s₀.mem s.mem
  l : laneS s.mem P 3 = X
  u : ∀ i < 25, ∀ k < 3, s.mem.readW (la P i k) 64 = s₀.mem.readW (la P i k) 64

theorem ld4_ok {V : Nat → BitVec 64} {pl : Nat → List Instr} {X : Spec.Sha3.State} (hV : ∀ j < 25, X[j]! = V j)
    (hl : ∀ j s, j < 25 → PL s₀ P V j s → WP isa (.block (pl j)) s (PL s₀ P V (j + 1))) :
    WP isa (.block ((List.range 25).flatMap pl)) s₀ (Ld4 P X s₀) := by
  refine WP.mono (wp_range_flatMap (M := isa) (PL s₀ P V) hl 25 (Nat.le_refl _) s₀
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun j _ k _ => by rw [ite_eq_right (by omega_arith)]⟩)
    fun s h => ⟨h.keep, h.fr, laneS_eq fun i hi => ?_, fun i hi k hk => ?_⟩
  · rw [h.w i hi 3 (by decide), ite_eq_left ⟨rfl, hi⟩, hV i hi]
  · rw [h.w i hi k (by omega_arith), ite_eq_right (by omega_arith)]

/-- The fourth state of `p`: the padded block of `σ ‖ N`. -/
theorem pload_ok (hpa : p ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384) (hS : s₀.gpr .r11 = S)
    (hr : ∃ R ∈ s₀.rd ++ s₀.wr, R.Contains S 32)
    (hd : Region.Disjoint ⟨S, 32⟩ ⟨P, 800⟩) (hN : (BitVec.ofNat 32 v).setWidth 64 - s₀.gpr .r10 = BitVec.ofNat 64 (0x1f00 + N)) (hN' : N < 256) :
    WP isa (.block (pload p v)) s₀ (Ld4 P (P0 (bytesAt s₀.mem S 32) (BitVec.ofNat 8 N)) s₀) :=
  ld4_ok (fun _ hi => P0_lane hN' hi) fun _ _ hj h => plane_ok hpa hp hw hS hr hd hN hj h

/-- The fourth state of `p`: the padded block of `G`'s input. -/
theorem gload_ok (hpa : p ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384) (hS : s₀.gpr .r11 = S)
    (hr : ∃ R ∈ s₀.rd ++ s₀.wr, R.Contains S 64) (hd : Region.Disjoint ⟨S, 64⟩ ⟨P, 800⟩) :
    WP isa (.block (gload p)) s₀ (Ld4 P (Pg (bytesAt s₀.mem S 64)) s₀) :=
  ld4_ok (fun _ hi => Pg_lane hi) fun _ _ hj h => gplane_ok hpa hp hw hS hr hd hj h

/-- The outputs of `PRF₂(sg, ·)` from `N + 1` in the fourth state's buffer at `P`, after `n` squeezes:
all but the first one's. -/
def PO (m : Mem) (P : Addr) (sg : List Byte) (N n : Nat) : Prop :=
  ∀ j < n, 1 ≤ j → bytesAt m (P + BitVec.ofNat 64 (oBuf + 504 * 3 + 168 * j)) 128 = prf 2 sg (BitVec.ofNat 8 (N + j))

theorem PO.frame {m m' : Mem} {sg : List Byte} {n : Nat} (hn : n ≤ 3) (h : PO m P sg N n) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨P + BitVec.ofNat 64 1600, 2784⟩ r) : PO m' P sg N n := fun j hj h1 => by
  rw [VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub P (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith))) (by decide)]
  exact h j hj h1

theorem PO.step {m m' : Mem} {sg : List Byte} (hs : sg.length = 32) {n : Nat} (h : PO m P sg N n) (f : Fourth m m' P n)
    (e : laneS m P 3 = P0 sg (BitVec.ofNat 8 (N + n))) : PO m' P sg N (n + 1) := fun j hj h1 => by
  by_cases c : j = n
  · subst c
    refine bytes_prf hs fun q hq => ?_
    rw [Offset.add_add, Nat.add_assoc, f.new q (by omega_arith), e]
  · rw [← h j (by omega_arith) h1]
    refine VG.Proof.MlKem.bytesAt_congr fun q hq => ?_
    rw [Offset.add_add, Nat.add_assoc, f.old _ (by omega_arith)]

/-- `(K, r) = G(b)` at the start of the fourth state's buffer at `P`. -/
def KO (m : Mem) (P : Addr) (b : List Byte) : Prop :=
  bytesAt m (P + BitVec.ofNat 64 (oBuf + 504 * 3)) 32 = (G b).1 ∧ bytesAt m (P + BitVec.ofNat 64 (oBuf + 504 * 3 + 32)) 32 = (G b).2

theorem KO.frame {m m' : Mem} {b : List Byte} (h : KO m P b) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨P + BitVec.ofNat 64 1600, 2784⟩ r) : KO m' P b := by
  constructor
  · rw [VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub P (by decide) (by decide))) (by decide)]; exact h.1
  · rw [VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub P (by decide) (by decide))) (by decide)]; exact h.2

theorem KO.first {m m' : Mem} {b : List Byte} (hb : b.length = 64) (f : Fourth m m' P 0) (e : laneS m P 3 = Pg b) : KO m' P b := by
  have h := SH.bytes_G (m := m') (p := P + BitVec.ofNat 64 (oBuf + 504 * 3)) hb fun j hj => by
    have := f.new j (by omega_arith)
    rw [e, Nat.mul_zero, Nat.zero_add] at this
    rw [Offset.add_add, this]
  exact ⟨h.1, by rw [← Offset.add_add]; exact h.2⟩

theorem KO.step {m m' : Mem} {b : List Byte} (h : KO m P b) {n : Nat} (hn : 1 ≤ n) (f : Fourth m m' P n) : KO m' P b := by
  have k : ∀ d, d + 32 ≤ 168 → bytesAt m' (P + BitVec.ofNat 64 (oBuf + 504 * 3 + d)) 32 = bytesAt m (P + BitVec.ofNat 64 (oBuf + 504 * 3 + d)) 32 :=
    fun d hd => VG.Proof.MlKem.bytesAt_congr fun q hq => by rw [Offset.add_add, Nat.add_assoc, f.old _ (by omega_arith)]
  exact ⟨(k 0 (by decide)).trans h.1, (k 32 (by decide)).trans h.2⟩

/-- `squeezeG8(p = rdi, q = rsi, m = rdx)`, for the seeds `BA` and `BB`. -/
def squeezeG8K (BA BB : Nat → List Byte) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdx, 64⟩] ∧ s.wr = [⟨s.gpr .rdi, 4384⟩, ⟨s.gpr .rsi, 4384⟩] ∧ Region.Disjoint ⟨s.gpr .rdi, 4384⟩ ⟨s.gpr .rsi, 4384⟩ ∧
    ((retR s).Disjoint ⟨s.gpr .rdi, 4384⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 4384⟩ ∧
      (below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rdi, 4384⟩ ∧ (below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rsi, 4384⟩) ∧
    ((below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rdx, 64⟩ ∧ Region.Disjoint ⟨s.gpr .rdx, 64⟩ ⟨s.gpr .rdi, 4384⟩ ∧
      Region.Disjoint ⟨s.gpr .rdx, 64⟩ ⟨s.gpr .rsi, 4384⟩) ∧
    Sq3 s.mem (s.gpr .rdi) BA 0 ∧ Sq3 s.mem (s.gpr .rsi) BB 0
  post s s' := (Sq3 s'.mem (s.gpr .rdi) BA 3 ∧ Sq3 s'.mem (s.gpr .rsi) BB 3) ∧ KO s'.mem (s.gpr .rdi) (bytesAt s.mem (s.gpr .rdx) 64) ∧
    PO s'.mem (s.gpr .rdi) (G (bytesAt s.mem (s.gpr .rdx) 64)).2 2 3 ∧ PO s'.mem (s.gpr .rsi) (G (bytesAt s.mem (s.gpr .rdx) 64)).2 4 3
  pub s₁ s₂ := (s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx) ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `G`'s input. -/
abbrev gI (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdx) 64

/-- After `n ≥ 1` of the squeezes, the first with `G`. -/
structure IP (σ : State) (BA BB : Nat → List Byte) (n : Nat) (s : State) : Prop where
  i : I8 3 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB n s
  r11 : s.gpr .r11 = σ.gpr .rdi + BitVec.ofNat 64 (oBuf + 504 * 3 + 32)
  k : KO s.mem (σ.gpr .rdi) (gI σ)
  a : PO s.mem (σ.gpr .rdi) (G (gI σ)).2 2 n
  b : PO s.mem (σ.gpr .rsi) (G (gI σ)).2 4 n

theorem cnt_sub {n : Nat} (h1 : 1 ≤ n) (hn : n < 3) : (BitVec.ofNat 32 0x1f05).setWidth 64 - BitVec.ofNat 64 (3 - n) = BitVec.ofNat 64 (0x1f00 + (2 + n)) ∧
    (BitVec.ofNat 32 0x1f07).setWidth 64 - BitVec.ofNat 64 (3 - n) = BitVec.ofNat 64 (0x1f00 + (4 + n)) := by
  rcases (by omega_arith : n = 1 ∨ n = 2) with rfl | rfl <;> decide

/-- After the fourth states are written. -/
structure IL (σ : State) (BA BB : Nat → List Byte) (n : Nat) (s₀ s : State) : Prop where
  p : IP σ BA BB n s
  r10 : s.gpr .r10 = s₀.gpr .r10
  la : laneS s.mem (σ.gpr .rdi) 3 = P0 (G (gI σ)).2 (BitVec.ofNat 8 (2 + n))
  lb : laneS s.mem (σ.gpr .rsi) 3 = P0 (G (gI σ)).2 (BitVec.ofNat 8 (4 + n))

/-- The eight states after the fourth of the first group is written. -/
theorem I8.ld {K K' : Nat} (hK : K ≤ 3) (hK' : K' ≤ 4) {σ : State} {A B : Addr} {BA BB : Nat → List Byte} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩)
    {n : Nat} (hn : n ≤ 3) {s t : State} (h : I8 K K' σ A B BA BB n s) {X : Spec.Sha3.State} (l : Ld4 A X s t) : I8 K K' σ A B BA BB n t :=
  have k := l.keep
  ⟨(h.keep.trans k).mono (by decide), h.fr.trans (l.fr.sub (by simpa using .inl (Region.sub_prefix (by decide)))),
    (k.gpr (by decide)).trans h.rcx, (k.gpr (by decide)).trans h.r8, (k.gpr (by decide)).trans h.r9,
    h.a.perm (by omega_arith) hn l.fr (by simpa using (Offset.base_disjoint A (by decide) (by decide)).symm)
      fun i hi k hk => (l.u i hi k (Nat.lt_of_lt_of_le hk hK)).trans (h.a.lanes i hi k hk),
    h.b.frame hK' hn l.fr (by
      simpa using (hd.symm.sub_right (Region.sub_prefix (by decide))).sub_left (Region.sub_prefix (by decide)))⟩

/-- The eight states after the fourth of the second group is written. -/
theorem I8.ldB {K K' : Nat} (hK : K ≤ 4) (hK' : K' ≤ 3) {σ : State} {A B : Addr} {BA BB : Nat → List Byte} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩)
    {n : Nat} (hn : n ≤ 3) {s t : State} (h : I8 K K' σ A B BA BB n s) {X : Spec.Sha3.State} (l : Ld4 B X s t) : I8 K K' σ A B BA BB n t :=
  have k := l.keep
  ⟨(h.keep.trans k).mono (by decide), h.fr.trans (l.fr.sub (by simpa using .inr (Region.sub_prefix (by decide)))),
    (k.gpr (by decide)).trans h.rcx, (k.gpr (by decide)).trans h.r8, (k.gpr (by decide)).trans h.r9,
    h.a.frame hK hn l.fr (by simpa using (hd.sub_right (Region.sub_prefix (by decide))).sub_left (Region.sub_prefix (by decide))),
    h.b.perm (by omega_arith) hn l.fr (by simpa using (Offset.base_disjoint B (by decide) (by decide)).symm)
      fun i hi k hk => (l.u i hi k (Nat.lt_of_lt_of_le hk hK')).trans (h.b.lanes i hi k hk)⟩

theorem ploads_ok {BA BB : Nat → List Byte} {σ : State} (hp : (squeezeG8K BA BB).pre σ) {n : Nat} (h1 : 1 ≤ n) (hn : n < 3) {s : State} (h : IP σ BA BB n s)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 (3 - n)) :
    WP isa (.block (pload .rdi 0x1f05 ++ pload .rsi 0x1f07)) s (IL σ BA BB n s) := by
  obtain ⟨hr, hw, hd, _⟩ := hp
  have hdi := h.i.keep.gpr (r := .rdi) (by decide)
  have hsi := h.i.keep.gpr (r := .rsi) (by decide)
  have fs : Frame [⟨σ.gpr .rdi, 4384⟩, ⟨σ.gpr .rsi, 4384⟩] σ.mem s.mem := h.i.fr
  have c : Region.Contains ⟨σ.gpr .rdi, 4384⟩ (σ.gpr .rdi + BitVec.ofNat 64 (oBuf + 504 * 3 + 32)) 32 := Offset.contains_base _ (by decide) (by decide)
  have dA : ∀ r ∈ [(⟨σ.gpr .rdi, 800⟩ : Region)], Region.Disjoint ⟨σ.gpr .rdi + BitVec.ofNat 64 1600, 2784⟩ r := by
    simpa using (Offset.base_disjoint (σ.gpr .rdi) (by decide) (by decide)).symm
  have dB : ∀ r ∈ [(⟨σ.gpr .rsi, 800⟩ : Region)], Region.Disjoint ⟨σ.gpr .rsi + BitVec.ofNat 64 1600, 2784⟩ r := by
    simpa using (Offset.base_disjoint (σ.gpr .rsi) (by decide) (by decide)).symm
  have xA : ∀ r ∈ [(⟨σ.gpr .rsi, 800⟩ : Region)], Region.Disjoint ⟨σ.gpr .rdi, 4384⟩ r := by
    simpa using hd.sub_right (Region.sub_prefix (by decide))
  have xB : ∀ r ∈ [(⟨σ.gpr .rdi, 800⟩ : Region)], Region.Disjoint ⟨σ.gpr .rsi, 4384⟩ r := by
    simpa using hd.symm.sub_right (Region.sub_prefix (by decide))
  have lo : ∀ {p : Addr} {r : Region}, Region.Disjoint ⟨p, 4384⟩ r → Region.Disjoint ⟨p, oSave⟩ r := fun h => h.sub_left (Region.sub_prefix (by decide))
  have hi : ∀ {p : Addr} {r : Region}, Region.Disjoint ⟨p, 4384⟩ r → Region.Disjoint ⟨p + BitVec.ofNat 64 1600, 2784⟩ r := fun h => h.sub_left (Offset.sub_base _ (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (pload_ok (N := 2 + n) (by decide) hdi ⟨_, by rw [h.i.keep.2.2, hw]; exact List.mem_cons_self .., Region.contains_self _ _⟩ h.r11
    ⟨_, List.mem_append_right _ (by rw [h.i.keep.2.2, hw]; exact List.mem_cons_self ..), c⟩
    (Offset.base_disjoint (σ.gpr .rdi) (by decide) (by decide)).symm (by rw [h10]; exact (cnt_sub h1 hn).1) (by omega_arith)) fun t l₁ => ?_
  have i₁ := I8.ld (by decide) (by decide) hd (by omega_arith) h.i l₁
  have k₁ := h.k.frame l₁.fr dA
  refine WP.mono (pload_ok (N := 4 + n) (by decide) ((l₁.keep.gpr (by decide)).trans hsi)
    ⟨_, by rw [l₁.keep.2.2, h.i.keep.2.2, hw]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.contains_self _ _⟩ ((l₁.keep.gpr (by decide)).trans h.r11)
    ⟨_, List.mem_append_right _ (by rw [l₁.keep.2.2, h.i.keep.2.2, hw]; exact List.mem_cons_self ..), c⟩
    ((hd.sub_left (Offset.sub_base _ (by decide))).sub_right (Region.sub_prefix (by decide)))
    (by rw [l₁.keep.gpr (by decide), h10]; exact (cnt_sub h1 hn).2) (by omega_arith)) fun t' l₂ => ?_
  have k : Keep [.rax] s t' := (l₁.keep.trans l₂.keep).mono (by decide)
  refine ⟨⟨⟨(i₁.keep.trans l₂.keep).mono (by decide), ?_, (l₂.keep.gpr (by decide)).trans i₁.rcx, (l₂.keep.gpr (by decide)).trans i₁.r8,
      (l₂.keep.gpr (by decide)).trans i₁.r9, i₁.a.frame (by decide) (by omega_arith) l₂.fr fun r hr => lo (xA r hr),
      i₁.b.perm (by decide) (by omega_arith) l₂.fr dB fun i hi k hk => (l₂.u i hi k hk).trans (i₁.b.lanes i hi k hk)⟩,
    (k.gpr (by decide)).trans h.r11, k₁.frame l₂.fr fun r hr => hi (xA r hr),
    (h.a.frame (by omega_arith) l₁.fr dA).frame (by omega_arith) l₂.fr fun r hr => hi (xA r hr),
    (h.b.frame (by omega_arith) l₁.fr fun r hr => hi (xB r hr)).frame (by omega_arith) l₂.fr dB⟩, k.gpr (by decide), ?_, by rw [l₂.l, k₁.2]⟩
  · exact i₁.fr.trans (l₂.fr.sub (by simpa using .inr (Region.sub_prefix (by decide))))
  · rw [← h.k.2, ← l₁.l]
    exact laneS_eq fun i hi => by
      rw [laneS_get hi, l₂.fr.readW (Region.contains_self _ _) (fun R hR => (xA R hR).sub_left (Offset.sub_base _ (d := 32 * i + 8 * 3) (by omega_arith))) (by decide)]

theorem stepP_ok {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) {σ : State}
    (hp : (squeezeG8K BA BB).pre σ) {n : Nat} (h1 : 1 ≤ n) (hn : n < 3) {s : State} (h : IP σ BA BB n s) (h10 : s.gpr .r10 = BitVec.ofNat 64 (3 - n)) :
    WP isa (.seq (.block (pload .rdi 0x1f05 ++ pload .rsi 0x1f07)) (.seq step8 (.block [.alu .sub .r10 (.imm 1)]))) s fun s' =>
      IP σ BA BB (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have e : E8 σ (σ.gpr .rdi) (σ.gpr .rsi) := .of hp.2.1 hp.2.2.1
  have hs : (G (gI σ)).2.length = 32 := by rw [← h.k.2]; exact VG.Proof.MlKem.bytesAt_length _ _ _
  refine WP.seq (WP.mono (ploads_ok hp h1 hn h h10) fun s₁ l => WP.seq (WP.mono (step8_ok (by decide) (by decide) hA hB e hn l.p.i) fun s₂ j =>
    WP.mono (sub10_ok s₂) fun s₃ ⟨⟨k, m⟩, d, z⟩ => ⟨⟨j.i.keep10 k m, by rw [k.gpr (by decide), j.r11, l.p.r11], ?_, ?_, ?_⟩, by rw [d, j.r10, l.r10], by rw [z, j.r10, l.r10]⟩))
  · rw [m]; exact l.p.k.step h1 j.a4
  · rw [m]; exact l.p.a.step hs j.a4 l.la
  · rw [m]; exact l.p.b.step hs j.b4 l.lb

/-- The first squeeze, with `G`. -/
theorem stepG_ok {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) {σ : State}
    (hp : (squeezeG8K BA BB).pre σ) {s : State} (h : I8 3 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB 0 s) (h11 : s.gpr .r11 = σ.gpr .rdx)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 3) {c : Prog isa} {Q : State → Prop}
    (hk : ∀ s', IP σ BA BB 1 s' → s'.gpr .r10 = BitVec.ofNat 64 2 → WP isa c s' Q) :
    WP isa (.seq (.block (gload .rdi)) (.seq step8 (.seq (.block gnext) c))) s Q := by
  obtain ⟨hr, hw, hd, _, ⟨_, sA, sB⟩, _⟩ := hp
  have e : E8 σ (σ.gpr .rdi) (σ.gpr .rsi) := .of hw hd
  have fs : Frame [⟨σ.gpr .rdi, 4384⟩, ⟨σ.gpr .rsi, 4384⟩] σ.mem s.mem := h.fr
  have hb : bytesAt s.mem (σ.gpr .rdx) 64 = gI σ := VG.Proof.MlKem.bytesAt_frame fs (by simpa using ⟨sA, sB⟩) (by decide)
  refine WP.seq (WP.mono (gload_ok (by decide) (h.keep.gpr (by decide)) ⟨_, by rw [h.keep.2.2, hw]; exact List.mem_cons_self .., Region.contains_self _ _⟩ h11
    ⟨_, List.mem_append_left _ (by rw [h.keep.2.1, hr]; exact List.mem_cons_self ..), Region.contains_self _ _⟩
    (sA.sub_right (Region.sub_prefix (by decide)))) fun s₁ l => WP.seq (WP.mono (step8_ok (by decide) (by decide) hA hB e (by decide) (I8.ld (by decide) (by decide) hd (by decide) h l)) fun s₂ j =>
      WP.seq (wp_mov fun s₃ u₃ => wp_addi fun s₄ u₄ => WP.mono (sub10_ok s₄) fun s₅ ⟨⟨k, m⟩, d, _⟩ => ?_)))
  have kk : Keep [.r11] s₂ s₄ := ⟨fun r hr => by
    have hr : r ≠ .r11 := by simpa using hr
    rw [u₄.other r hr, u₃.other r hr], u₄.rd.trans u₃.rd, u₄.wr.trans u₃.wr⟩
  have m4 : s₄.mem = s₂.mem := u₄.mem.trans u₃.mem
  have i₄ : I8 3 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB 1 s₄ := ⟨(j.i.keep.trans kk).mono (by decide), by rw [m4]; exact j.i.fr,
    by rw [kk.gpr (by decide)]; exact j.i.rcx, by rw [kk.gpr (by decide)]; exact j.i.r8, by rw [kk.gpr (by decide)]; exact j.i.r9,
    by rw [m4]; exact j.i.a, by rw [m4]; exact j.i.b⟩
  refine hk s₅ ⟨i₄.keep10 k m, ?_, ?_, fun _ h h1 => absurd h (by omega_arith), fun _ h h1 => absurd h (by omega_arith)⟩ ?_
  · rw [k.gpr (by decide), u₄.gpr, u₃.gpr, j.i.keep.gpr (by decide)]; rfl
  · rw [m, m4]; exact KO.first (VG.Proof.MlKem.bytesAt_length _ _ _) j.a4 (by rw [l.l, hb])
  · rw [d, kk.gpr (by decide), j.r10, l.keep.gpr (by decide), h10]; rfl

theorem squeezeG8_correct {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) (σ : State)
    (hp : (squeezeG8K BA BB).pre σ) : ∃ t s', Exec isa (squeezeG8 step8) σ t s' ∧ abiPreserved σ s' ∧ (squeezeG8K BA BB).post σ s' := by
  obtain ⟨_, hw, hd, ⟨r₁, r₂, _⟩, _, ha, hb⟩ := id hp
  have e : E8 σ (σ.gpr .rdi) (σ.gpr .rsi) := .of hw hd
  have hi : WP isa (.block (.mov .r11 (.reg .rdx) :: init8)) σ fun s => (I8 3 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB 0 s ∧ s.gpr .r11 = σ.gpr .rdx) ∧
      s.gpr .r10 = BitVec.ofNat 64 3 :=
    wp_mov fun s₁ u₁ => WP.mono (init8_ok e ⟨fun r hr => u₁.other r (by simpa using hr), u₁.rd, u₁.wr⟩ u₁.mem ha hb) fun s₂ ⟨⟨i, r, _⟩, c⟩ =>
      ⟨⟨i, by rw [r, u₁.gpr]⟩, c⟩
  obtain ⟨t, s', he, h⟩ := WP.seq (WP.mono hi fun s₀ ⟨⟨h₀, h11⟩, h10⟩ => stepG_ok hA hB hp h₀ h11 h10 fun s₁ h₁ c₁ =>
    wp_countdown (N := 2) (cnt := .r10) (by decide) (by decide) (fun n => IP σ BA BB (n + 1))
      (fun n hn s h c => stepP_ok hA hB hp (by omega_arith) (by omega_arith) h (by rw [c, show 2 - n = 3 - (n + 1) by omega_arith]))
      (Q := IP σ BA BB 3) (fun _ h => h) (s := s₁) h₁ c₁)
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of h.i.keep (by decide) h.i.fr ?_), ⟨h.i.a, h.i.b⟩, h.k, h.a, h.b⟩
  simpa using ⟨r₁, r₂⟩

theorem squeezeG8_ct {BA BB : Nat → List Byte} : ConstantTime isa (squeezeG8K BA BB).pre (squeezeG8K BA BB).pub (squeezeG8 step8) :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx]) (fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1.1, hq.1.2.1, hq.1.2.2]) (by taint_decide)

end

/-! ## A sponge in the last of the states -/

section
open VG.Proof.Sha3 (xorAt)
open VG.Proof.Sha3.X86_64 (Upd wp_xorm)
open VG.Proof.MlKem.X86_64.SH (habs stateAt_lane stateAt_of_lanes xorAt_lane)
open VG.Spec.Sha3 (bytesAt stateAt)

variable {s₀ : State} {P M : Addr} {p d : Reg} {e : Nat → Nat}

/-- The fourth state at `P` from the state at `M`, whose lane `i` is at `d + e i`. -/
theorem stLoad_ok (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384)
    (he : ∀ i < 25, s₀.gpr d + BitVec.ofNat 64 (e i) = M + BitVec.ofNat 64 (8 * i)) (hr : InRegions (s₀.rd ++ s₀.wr) M 200)
    (hd : Region.Disjoint ⟨M, 200⟩ ⟨P, 800⟩) :
    WP isa (.block ((List.range 25).flatMap fun i => [.mov .rax (.mem (at_ d (e i))), .store (at_ p (32 * i + 24)) .rax])) s₀
      (Ld4 P (stateAt s₀.mem M) s₀) :=
  ld4_ok (V := fun i => s₀.mem.readW (M + BitVec.ofNat 64 (8 * i)) 64) (fun _ hi => stateAt_lane _ _ hi) fun i s hi h => by
    refine wp_movm (a := M + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, h.keep.gpr (by simpa using hda), he i hi])
      (by rw [h.keep.2.1, h.keep.2.2]; exact VG.CallLay.inRegions_sub hr (by omega_arith) (by decide)) fun s₁ u₁ => h.store hpa hp hw hi u₁ ?_
    exact h.fr.readW (Region.contains_self _ _) (by simpa using hd.sub_left (Offset.sub_base M (d := 8 * i) (n := 8) (by omega_arith))) (by decide)

/-- The 136 bytes at `M`, whose lane `i` is at `d + e i`, XORed into the fourth state at `P`. -/
theorem stXor_ok (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384)
    (he : ∀ i < 17, s₀.gpr d + BitVec.ofNat 64 (e i) = M + BitVec.ofNat 64 (8 * i)) (hr : InRegions (s₀.rd ++ s₀.wr) M 136)
    (hd : Region.Disjoint ⟨M, 136⟩ ⟨P, 800⟩) :
    WP isa (.block ((List.range 17).flatMap fun i => [.mov .rax (.mem (at_ d (e i))), .alu .xor .rax (.mem (at_ p (32 * i + 24))),
      .store (at_ p (32 * i + 24)) .rax])) s₀ (Ld4 P (xorAt (laneS s₀.mem P 3) 0 (bytesAt s₀.mem M 136)) s₀) := by
  let V : Nat → BitVec 64 := fun i => (xorAt (laneS s₀.mem P 3) 0 (bytesAt s₀.mem M 136))[i]!
  refine WP.mono (wp_range_flatMap (M := isa) (PL s₀ P V) (fun i s hi h => ?_) 17 (Nat.le_refl _) s₀
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun j _ k _ => by rw [ite_eq_right (by omega_arith)]⟩)
    fun s h => ⟨h.keep, h.fr, laneS_eq fun i hi => ?_, fun i hi k hk => by rw [h.w i hi k (by omega_arith), ite_eq_right (by omega_arith)]⟩
  · refine wp_movm (a := M + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, h.keep.gpr (by simpa using hda), he i hi])
      (by rw [h.keep.2.1, h.keep.2.2]; exact VG.CallLay.inRegions_sub hr (by omega_arith) (by decide)) fun s₁ u₁ =>
      wp_xorm (a := P + BitVec.ofNat 64 (32 * i + 24)) (by rw [ea_at, u₁.other _ hpa, h.keep.gpr (by simpa using hpa), hp])
        (by
          rw [u₁.rd, u₁.wr, h.keep.2.1, h.keep.2.2]
          obtain ⟨R, hR, c⟩ := hw
          exact ⟨R, List.mem_append_right _ hR, VG.CallLay.contains_trans c (by omega_arith) (by omega_arith)⟩) fun s₂ u₂ =>
        h.store (v := V i) hpa hp hw (by omega_arith) ⟨?_, fun r hr => by rw [u₂.other r hr, u₁.other r hr], u₂.mem.trans u₁.mem, u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩ rfl
    rw [u₂.gpr, u₁.gpr, u₁.mem, h.fr.readW (Region.contains_self _ _) (by
      simpa using hd.sub_left (Offset.sub_base M (d := 8 * i) (n := 8) (by omega_arith))) (by decide), show P + BitVec.ofNat 64 (32 * i + 24) = la P i 3 from rfl,
      h.w i (by omega_arith) 3 (by decide), ite_eq_right (by omega_arith), ← laneS_get (by omega_arith)]
    show _ = (xorAt _ _ _)[i]!
    rw [xorAt_lane _ _ _ (by omega_arith), ite_eq_left hi, BitVec.xor_comm]
  · rw [h.w i hi 3 (by decide)]
    by_cases c : i < 17
    · rw [ite_eq_left ⟨rfl, c⟩]
    · rw [ite_eq_right (by omega_arith), xorAt_lane _ _ _ hi, ite_eq_right c, laneS_get hi]

/-- During `stSave_ok`. -/
structure SV (s₀ : State) (P M : Addr) (i : Nat) (s : State) : Prop where
  keep : Keep [.rax] s₀ s
  fr : Frame [⟨M, 200⟩] s₀.mem s.mem
  w : ∀ j < i, s.mem.readW (M + BitVec.ofNat 64 (8 * j)) 64 = s₀.mem.readW (la P j 3) 64

/-- The fourth state at `P` to `M`, whose lane `i` is at `d + e i`. -/
theorem stSave_ok (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P) (hw : InRegions s₀.wr P 4384)
    (he : ∀ i < 25, s₀.gpr d + BitVec.ofNat 64 (e i) = M + BitVec.ofNat 64 (8 * i)) (hr : InRegions s₀.wr M 200)
    (hd : Region.Disjoint ⟨M, 200⟩ ⟨P, 800⟩) :
    WP isa (.block ((List.range 25).flatMap fun i => [.mov .rax (.mem (at_ p (32 * i + 24))), .store (at_ d (e i)) .rax])) s₀ fun s =>
      Keep [.rax] s₀ s ∧ Frame [⟨M, 200⟩] s₀.mem s.mem ∧ stateAt s.mem M = laneS s₀.mem P 3 := by
  refine WP.mono (wp_range_flatMap (M := isa) (SV s₀ P M) (fun i s hi h => ?_) 25 (Nat.le_refl _) s₀
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun _ h => absurd h (by omega_arith)⟩)
    fun s h => ⟨h.keep, h.fr, stateAt_of_lanes fun i hi => by rw [h.w i hi, laneS_get hi]⟩
  refine wp_movm (a := la P i 3) (by rw [ea_at, h.keep.gpr (by simpa using hpa), hp])
    (by
      rw [h.keep.2.1, h.keep.2.2]
      obtain ⟨R, hR, c⟩ := hw
      exact ⟨R, List.mem_append_right _ hR, VG.CallLay.contains_trans c (by omega_arith) (by omega_arith)⟩) fun s₁ u₁ =>
    wp_store (a := M + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, u₁.other _ hda, h.keep.gpr (by simpa using hda), he i hi])
      (by rw [u₁.wr, h.keep.2.2]; exact VG.CallLay.inRegions_sub hr (by omega_arith) (by decide)) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hm : s₂.mem = s.mem.writeW (M + BitVec.ofNat 64 (8 * i)) (s₀.mem.readW (la P i 3) 64) := by
    rw [m₂, u₁.mem, u₁.gpr, h.fr.readW (Region.contains_self _ _) (by
      simpa using hd.symm.sub_left (Offset.sub_base P (d := 32 * i + 8 * 3) (n := 8) (by omega_arith))) (by decide)]
  refine ⟨⟨fun r hr => by rw [g₂, u₁.other r (by simpa using hr), h.keep.gpr hr], (r₂.trans u₁.rd).trans h.keep.2.1, (w₂.trans u₁.wr).trans h.keep.2.2⟩,
    by rw [hm]; exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith)), fun j hj => ?_⟩
  rw [hm]
  by_cases c : j = i
  · subst c; exact Mem.readW_writeW_self64 _ _ _
  · rw [readW_writeW_off s.mem M _ (d := 8 * j) (e := 8 * i) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)]
    exact h.w j (by omega_arith)

theorem stateAt_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨M, 200⟩ r) : stateAt m' M = stateAt m M :=
  VG.Proof.Sha3.stateAt_congr fun _ hi => hf.bytes (R := ⟨M, 200⟩) hd (by show 200 ≤ 2 ^ 64; decide) hi

/-- The state of the sponge at `M` after absorbing `n` of the blocks after it. -/
abbrev spA (m : Mem) (M : Addr) (n : Nat) : Spec.Sha3.State :=
  habs (stateAt m M) (fun i => bytesAt m (M + BitVec.ofNat 64 (200 + 136 * i)) 136) n

/-- The first block of the fourth state `X` at `P`, after its permutation. -/
def B0 (m : Mem) (P : Addr) (X : Spec.Sha3.State) : Prop :=
  ∀ q < 168, m (P + BitVec.ofNat 64 (oBuf + 504 * 3 + q)) = byteOf (keccakF X) q

/-- `squeezeJ8(p = rdi, q = rsi, m = rdx)`, for the `K` seeds `BA` and the three `BB`. -/
def squeezeJ8K (K : Nat) (BA BB : Nat → List Byte) : Contract isa where
  pre s :=
    s.rd = [] ∧ s.wr = [⟨s.gpr .rdi, 4384⟩, ⟨s.gpr .rsi, 4384⟩, ⟨s.gpr .rdx, 608⟩] ∧ Region.Disjoint ⟨s.gpr .rdi, 4384⟩ ⟨s.gpr .rsi, 4384⟩ ∧
    ((retR s).Disjoint ⟨s.gpr .rdi, 4384⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 4384⟩ ∧ (retR s).Disjoint ⟨s.gpr .rdx, 608⟩ ∧
      (below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rdi, 4384⟩ ∧ (below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rsi, 4384⟩ ∧
      (below (s.gpr .rsp) 8).Disjoint ⟨s.gpr .rdx, 608⟩) ∧
    (Region.Disjoint ⟨s.gpr .rdx, 608⟩ ⟨s.gpr .rdi, 4384⟩ ∧ Region.Disjoint ⟨s.gpr .rdx, 608⟩ ⟨s.gpr .rsi, 4384⟩) ∧
    SqX K s.mem (s.gpr .rdi) BA 0 0 ∧ Sq3 s.mem (s.gpr .rsi) BB 0
  post s s' := (SqX K s'.mem (s.gpr .rdi) BA 3 3 ∧ Sq3 s'.mem (s.gpr .rsi) BB 3) ∧
    B0 s'.mem (s.gpr .rdi) (laneS s.mem (s.gpr .rdi) 3) ∧ stateAt s'.mem (s.gpr .rdx) = spA s.mem (s.gpr .rdx) 3
  pub s₁ s₂ := (s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx) ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- After `n` of the squeezes, each with a block of the sponge. -/
structure IJ (K : Nat) (σ : State) (BA BB : Nat → List Byte) (n : Nat) (s : State) : Prop where
  i : I8 K 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB n s
  r11 : s.gpr .r11 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n)
  l : laneS s.mem (σ.gpr .rsi) 3 = spA σ.mem (σ.gpr .rdx) n
  f : if n = 0 then laneS s.mem (σ.gpr .rdi) 3 = laneS σ.mem (σ.gpr .rdi) 3 else B0 s.mem (σ.gpr .rdi) (laneS σ.mem (σ.gpr .rdi) 3)

theorem laneS_frame {m m' : Mem} {P : Addr} {k : Nat} (hk : k < 4) {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨P, 4384⟩ r) :
    laneS m' P k = laneS m P k := laneS_eq fun i hi => by
  rw [laneS_get hi, hf.readW (Region.contains_self _ _) (fun R hR => (hd R hR).sub_left (Offset.sub_base P (d := 32 * i + 8 * k) (by omega_arith))) (by decide)]

theorem B0.frame {m m' : Mem} {P : Addr} {X : Spec.Sha3.State} (h : B0 m P X) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨P + BitVec.ofNat 64 1600, 2784⟩ r) : B0 m' P X := fun q hq => by
  rw [hf _ fun R hR hc => (hd R hR).sub_left (Offset.sub P (d := oBuf + 504 * 3 + q) (n := 1) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)) _
    (Region.contains_self _ _) hc]
  exact h q hq

theorem stepJ_ok {K : Nat} (hK : K ≤ 4) {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) {σ : State}
    (hp : (squeezeJ8K K BA BB).pre σ) {n : Nat} (hn : n < 3) {s : State} (h : IJ K σ BA BB n s) :
    WP isa (.seq (.block jxor) (.seq step8 (.block [.alu .sub .r10 (.imm 1)]))) s fun s' =>
      IJ K σ BA BB (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  obtain ⟨_, hw, hd, _, ⟨sA, sB⟩, _⟩ := hp
  have e : E8 σ (σ.gpr .rdi) (σ.gpr .rsi) := .of hw hd
  have hb : bytesAt s.mem (σ.gpr .rdx + BitVec.ofNat 64 (200 + 136 * n)) 136 = bytesAt σ.mem (σ.gpr .rdx + BitVec.ofNat 64 (200 + 136 * n)) 136 :=
    VG.Proof.MlKem.bytesAt_frame h.i.fr (by
      simpa using ⟨sA.sub_left (Offset.sub_base _ (by omega_arith)), sB.sub_left (Offset.sub_base _ (by omega_arith))⟩) (by decide)
  have hx : jxor = (List.range 17).flatMap (fun i => [.mov .rax (.mem (at_ .r11 (200 + 8 * i))), .alu .xor .rax (.mem (at_ .rsi (32 * i + 24))),
      .store (at_ .rsi (32 * i + 24)) .rax]) ++ ([.alu .add .r11 (.imm 136)] : List Instr) := rfl
  rw [hx]
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (stXor_ok (P := σ.gpr .rsi) (M := σ.gpr .rdx + BitVec.ofNat 64 (200 + 136 * n)) (by decide) (by decide)
    (h.i.keep.gpr (by decide)) ⟨_, by rw [h.i.keep.2.2]; exact e.mB, Region.contains_self _ _⟩ (fun i hi => by
      rw [h.r11, Offset.add_add, Offset.add_add]; exact congrArg (fun a => _ + BitVec.ofNat 64 a) (by omega_arith))
    ⟨⟨σ.gpr .rdx, 608⟩, by rw [h.i.keep.2.1, h.i.keep.2.2, hw]; simp, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    ((sB.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Region.sub_prefix (by decide)))) fun s₁ l => wp_addi fun s₂ u₂ => wp_nil ?_))
  have i₁ := I8.ldB hK (by decide) hd (by omega_arith) h.i l
  have k₂ : Keep [.r11] s₁ s₂ := ⟨fun r hr => u₂.other r (by simpa using hr), u₂.rd, u₂.wr⟩
  have i₂ : I8 K 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB n s₂ := ⟨(i₁.keep.trans k₂).mono (by decide), by rw [u₂.mem]; exact i₁.fr,
    by rw [k₂.gpr (by decide)]; exact i₁.rcx, by rw [k₂.gpr (by decide)]; exact i₁.r8, by rw [k₂.gpr (by decide)]; exact i₁.r9,
    by rw [u₂.mem]; exact i₁.a, by rw [u₂.mem]; exact i₁.b⟩
  refine WP.seq (WP.mono (step8_ok hK (by decide) hA hB e hn i₂) fun s₃ j => WP.mono (sub10_ok s₃) fun s₄ ⟨⟨k, m⟩, c, z⟩ => ⟨⟨j.i.keep10 k m, ?_, ?_, ?_⟩,
    by rw [c, j.r10, k₂.gpr (by decide), l.keep.gpr (by decide)], by rw [z, j.r10, k₂.gpr (by decide), l.keep.gpr (by decide)]⟩)
  · rw [k.gpr (by decide), j.r11, u₂.gpr, l.keep.gpr (by decide), h.r11]
    exact (Offset.add_add _ _ 136).trans (congrArg (fun a => _ + BitVec.ofNat 64 a) (by omega_arith))
  · rw [m, j.bl, u₂.mem, l.l, h.l, hb]
    rfl
  · have fA : ∀ r ∈ [(⟨σ.gpr .rsi, 800⟩ : Region)], Region.Disjoint ⟨σ.gpr .rdi, 4384⟩ r := by simpa using hd.sub_right (Region.sub_prefix (by decide))
    rw [ite_eq_right (by omega_arith), m]
    have f := h.f
    by_cases c : n = 0
    · subst c
      rw [ite_eq_left rfl] at f
      intro q hq
      have := j.a4.new q hq
      rwa [Nat.mul_zero, Nat.zero_add, u₂.mem, laneS_frame (by decide) l.fr fA, f] at this
    · rw [ite_eq_right c] at f
      intro q hq
      rw [j.a4.old q (by omega_arith), u₂.mem]
      exact f.frame l.fr (fun r hr => (fA r hr).sub_left (Offset.sub_base _ (by decide))) q hq

theorem squeezeJ8_correct {K : Nat} (hK : K ≤ 4) {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) (σ : State)
    (hp : (squeezeJ8K K BA BB).pre σ) : ∃ t s', Exec isa (squeezeJ8 step8) σ t s' ∧ abiPreserved σ s' ∧ (squeezeJ8K K BA BB).post σ s' := by
  obtain ⟨_, hw, hd, ⟨r₁, r₂, r₃, _⟩, ⟨sA, sB⟩, ha, hb⟩ := id hp
  have e : E8 σ (σ.gpr .rdi) (σ.gpr .rsi) := .of hw hd
  have mM : (⟨σ.gpr .rdx, 608⟩ : Region) ∈ σ.wr := by rw [hw]; simp
  have hi : WP isa (.block (.mov .r11 (.reg .rdx) :: init8)) σ fun s => (I8 K 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB 0 s ∧ s.gpr .r11 = σ.gpr .rdx ∧ s.mem = σ.mem) ∧
      s.gpr .r10 = BitVec.ofNat 64 3 :=
    wp_mov fun s₁ u₁ => WP.mono (init8_ok e ⟨fun r hr => u₁.other r (by simpa using hr), u₁.rd, u₁.wr⟩ u₁.mem ha hb) fun s₂ ⟨⟨i, r, m⟩, c⟩ =>
      ⟨⟨i, by rw [r, u₁.gpr], m⟩, c⟩
  have fA : ∀ r ∈ [(⟨σ.gpr .rsi, 800⟩ : Region)], Region.Disjoint ⟨σ.gpr .rdi, 4384⟩ r := by simpa using hd.sub_right (Region.sub_prefix (by decide))
  have hl : ∀ s, I8 K 3 σ (σ.gpr .rdi) (σ.gpr .rsi) BA BB 0 s → s.mem = σ.mem → s.gpr .r11 = σ.gpr .rdx → WP isa (.block jload) s fun s' =>
      IJ K σ BA BB 0 s' ∧ s'.gpr .r10 = s.gpr .r10 := fun s h m h11 =>
    WP.mono (stLoad_ok (p := .rsi) (d := .r11) (P := σ.gpr .rsi) (M := σ.gpr .rdx) (by decide) (by decide) (h.keep.gpr (by decide)) ⟨_, by rw [h.keep.2.2]; exact e.mB, Region.contains_self _ _⟩
      (fun i _ => by rw [h11]) ⟨_, List.mem_append_right _ (by rw [h.keep.2.2]; exact mM), by simp [Region.Contains]⟩
      ((sB.sub_left (Region.sub_prefix (by decide))).sub_right (Region.sub_prefix (by decide)))) fun s₁ l =>
      ⟨⟨I8.ldB hK (by decide) hd (by decide) h l, by rw [l.keep.gpr (by decide), h11, Nat.mul_zero, BitVec.add_zero], by rw [l.l, m]; rfl,
        (ite_eq_left rfl).mpr (by rw [laneS_frame (by decide) l.fr fA, m])⟩, l.keep.gpr (by decide)⟩
  have fM : ∀ r ∈ [(⟨σ.gpr .rdx, 200⟩ : Region)], Region.Disjoint ⟨σ.gpr .rdi, 4384⟩ r ∧ Region.Disjoint ⟨σ.gpr .rsi, 4384⟩ r := by
    simpa using ⟨(sA.sub_left (Region.sub_prefix (by decide))).symm, (sB.sub_left (Region.sub_prefix (by decide))).symm⟩
  have hs : jsave = ([.alu .sub .r11 (.imm 408)] : List Instr) ++
      (List.range 25).flatMap (fun i => [.mov .rax (.mem (at_ .rsi (32 * i + 24))), .store (at_ .r11 (8 * i)) .rax]) := rfl
  have hw' : ∀ s, IJ K σ BA BB 3 s → WP isa (.block jsave) s fun s' => Keep vol σ s' ∧ Frame σ.wr σ.mem s'.mem ∧ (squeezeJ8K K BA BB).post σ s' := fun s h => by
    rw [hs]
    refine wp_subi fun s₁ u₁ _ => ?_
    have k₁ : Keep [.r11] s s₁ := ⟨fun r hr => u₁.other r (by simpa using hr), u₁.rd, u₁.wr⟩
    have e11 : s₁.gpr .r11 = σ.gpr .rdx := by
      rw [u₁.gpr, h.r11, show (408 : BitVec 32).signExtend 64 = BitVec.ofNat 64 408 from rfl]
      exact BitVec.add_sub_cancel _ _
    refine WP.mono (stSave_ok (p := .rsi) (d := .r11) (P := σ.gpr .rsi) (M := σ.gpr .rdx) (by decide) (by decide) (by rw [k₁.gpr (by decide), h.i.keep.gpr (by decide)])
      ⟨_, by rw [k₁.2.2, h.i.keep.2.2]; exact e.mB, Region.contains_self _ _⟩ (fun i _ => by rw [e11])
      ⟨_, by rw [k₁.2.2, h.i.keep.2.2]; exact mM, by simp [Region.Contains]⟩
      ((sB.sub_left (Region.sub_prefix (by decide))).sub_right (Region.sub_prefix (by decide)))) fun s₂ ⟨k₂, f₂, l₂⟩ => ?_
    rw [u₁.mem] at f₂ l₂
    refine ⟨((h.i.keep.trans k₁).trans k₂).mono (by decide), ?_, ⟨h.i.a.frame hK (by decide) f₂ fun r hr => (fM r hr).1.sub_left (Region.sub_prefix (by decide)),
      h.i.b.frame (by decide) (by decide) f₂ fun r hr => (fM r hr).2.sub_left (Region.sub_prefix (by decide))⟩,
      ((ite_eq_right (by decide)).mp h.f).frame f₂ fun r hr => (fM r hr).1.sub_left (Offset.sub_base _ (by decide)), by rw [l₂, h.l]⟩
    rw [hw]
    refine (h.i.fr.sub ?_).trans (f₂.sub ?_)
    · simpa using ⟨.inl fun _ h => h, .inr (.inl fun _ h => h)⟩
    · simpa using .inr (.inr (Region.sub_prefix (by decide)))
  obtain ⟨t, s', he, hk, hf, hP⟩ := WP.seq (WP.mono hi fun s₀ ⟨⟨h₀, h11, m₀⟩, h10⟩ => WP.seq (WP.mono (hl s₀ h₀ m₀ h11) fun s₁ ⟨h₁, c₁⟩ =>
    WP.seq (WP.mono (wp_countdown (N := 3) (cnt := .r10) (by decide) (by decide) (IJ K σ BA BB)
      (fun n hn s h _ => stepJ_ok hK hA hB hp hn h) (Q := IJ K σ BA BB 3) (fun _ h => h) (s := s₁) h₁ (c₁.trans h10)) hw')))
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf ?_), hP⟩
  rw [hw]
  simpa using ⟨r₁, r₂, r₃⟩

theorem squeezeJ8_ct {K : Nat} {BA BB : Nat → List Byte} : ConstantTime isa (squeezeJ8K K BA BB).pre (squeezeJ8K K BA BB).pub (squeezeJ8 step8) :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx]) (fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1.1, hq.1.2.1, hq.1.2.2]) (by taint_decide)

end

/-! ## `PRF₂` in three states, and the sponge in the fourth -/

section
open VG.Impl.MlKem.X86_64.Sample4 (plane3 prfJ oHS oHB oPJ oTmp permArgs squeeze squeezeH hload hxor hsave extract blocks)
open VG.Proof.Sha3 (xorAt)
open VG.Proof.Sha3.X86_64 (Upd wp_movi64 WP.cons)
open VG.Proof.MlKem.X86_64.S4 (PreW EnvW scr scrR at' lowR pre4 args_ok in_scr in_scr' rc_ok buf_frame blocks_ok vz_ok epi_ok)
open VG.Proof.MlKem.X86_64.SH (PV hsA wp_zero32)
open VG.Proof.MlKem.X86_64.Prf4 (P0 bytes_prf)
open VG.Proof.MlKem.X86_64.SH (P0_lane)
open VG.Spec.MlKem (prf)
open VG.Spec.Sha3 (bytesAt stateAt)

variable {σ s₀ : State}

/-- During `plane3`, from `s₀`: the lanes of the first three states before lane `J`, and `K` of lane `J`, are `V`'s. -/
structure T3 (s₀ : State) (P : Addr) (V : Nat → Nat → BitVec 64) (J K : Nat) (s : State) : Prop where
  keep : Keep [.rax, .r9] s₀ s
  fr : Frame [⟨P, 800⟩] s₀.mem s.mem
  w : ∀ j < 25, ∀ k < 4, s.mem.readW (la P j k) 64 = if k < 3 ∧ (j < J ∨ j = J ∧ k < K) then V k j else s₀.mem.readW (la P j k) 64

theorem T3.st {P : Addr} {V : Nat → Nat → BitVec 64} (hp : s₀.gpr .rbx = P) (hw : InRegions s₀.wr P 4384) {J K : Nat} (hJ : J < 25) (hK : K < 3)
    {s : State} (h : T3 s₀ P V J K s) {g : Reg} (hg : s.gpr g = V K J) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', T3 s₀ P V J (K + 1) s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .rbx (32 * J + 8 * K)) g :: is)) s Q := by
  refine wp_store (a := P + BitVec.ofNat 64 (32 * J + 8 * K)) (by rw [ea_at, h.keep.gpr (by decide), hp])
    (by rw [h.keep.2.2]; exact VG.CallLay.inRegions_sub hw (by omega_arith) (by omega_arith)) fun s₂ g₂ m₂ r₂ w₂ => k s₂ ?_ g₂
  rw [hg] at m₂
  refine ⟨⟨fun r hr => by rw [g₂, h.keep.gpr hr], r₂.trans h.keep.2.1, w₂.trans h.keep.2.2⟩, ?_, fun i hi k hk => ?_⟩
  · rw [m₂]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [m₂]
    by_cases e : i = J ∧ k = K
    · obtain ⟨rfl, rfl⟩ := e
      rw [la, Mem.readW_writeW_self64, ite_eq_left ⟨hK, .inr ⟨rfl, by omega_arith⟩⟩]
    · have e' := readW_writeW_off s.mem P (V K J) (d := 32 * i + 8 * k) (e := 32 * J + 8 * K) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)
      rw [la, e', ← la, h.w i hi k hk]
      exact ite_congr (propext (by omega_arith)) (fun _ => rfl) fun _ => rfl

/-- Three stores of `rax`. -/
theorem T3.st3 {P : Addr} {V : Nat → Nat → BitVec 64} (hp : s₀.gpr .rbx = P) (hw : InRegions s₀.wr P 4384) {J : Nat} (hJ : J < 25) {s s₁ : State}
    (h : T3 s₀ P V J 0 s) {v : BitVec 64} (u : Upd s s₁ .rax v) (hv : ∀ K < 3, V K J = v) :
    WP isa (.block ((List.range 3).map fun k => .store (at_ .rbx (32 * J + 8 * k)) .rax)) s₁ fun s' => T3 s₀ P V (J + 1) 0 s' ∧ s'.gpr .r9 = s.gpr .r9 := by
  have h₁ : T3 s₀ P V J 0 s₁ := ⟨⟨fun r hr => by rw [u.other r (by rintro rfl; simp at hr), h.keep.gpr hr], u.rd.trans h.keep.2.1, u.wr.trans h.keep.2.2⟩,
    by rw [u.mem]; exact h.fr, by rw [u.mem]; exact h.w⟩
  refine h₁.st hp hw hJ (by decide) (by rw [u.gpr, hv 0 (by decide)]) fun s₂ h₂ g₂ => h₂.st hp hw hJ (by decide) (by rw [g₂, u.gpr, hv 1 (by decide)])
    fun s₃ h₃ g₃ => h₃.st hp hw hJ (by decide) (by rw [g₃, g₂, u.gpr, hv 2 (by decide)]) fun s₄ h₄ g₄ => wp_nil ⟨⟨h₄.keep, h₄.fr, fun j hj k hk => ?_⟩, ?_⟩
  · rw [h₄.w j hj k hk]
    exact ite_congr (propext (by omega_arith)) (fun _ => rfl) fun _ => rfl
  · rw [g₄, g₃, g₂, u.other _ (by decide)]

/-- Lane `J` of the three blocks of `r ‖ N`, `r ‖ (N + 1)` and `r ‖ (N + 2)`, with `r` at `S`. -/
theorem plane3_ok {P S : Addr} (hp : s₀.gpr .rbx = P) (hw : InRegions s₀.wr P 4384) (hS : S = P + BitVec.ofNat 64 oPJ) (hr : InRegions (s₀.rd ++ s₀.wr) S 32)
    {N J : Nat} (hJ : J < 25) {s : State} (h : T3 s₀ P (fun k => PV s₀.mem S (BitVec.ofNat 64 (0x1f00 + (N + k)))) J 0 s ∧ s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + (N + if J ≤ 4 then 0 else 3))) :
    WP isa (.block (plane3 J)) s fun s' => T3 s₀ P (fun k => PV s₀.mem S (BitVec.ofNat 64 (0x1f00 + (N + k)))) (J + 1) 0 s' ∧
      s'.gpr .r9 = BitVec.ofNat 64 (0x1f00 + (N + if J + 1 ≤ 4 then 0 else 3)) := by
  obtain ⟨h, c⟩ := h
  unfold plane3
  by_cases h4 : J < 4
  · rw [ite_eq_left h4]
    refine wp_movm (a := S + BitVec.ofNat 64 (8 * J)) (by rw [ea_at, h.keep.gpr (by decide), hp, hS, Offset.add_add])
      (by rw [h.keep.2.1, h.keep.2.2]; exact VG.CallLay.inRegions_sub hr (by omega_arith) (by decide)) fun s₁ u₁ => WP.mono (h.st3 hp hw hJ u₁ fun K _ => ?_) fun s' ⟨a, b⟩ => ⟨a, ?_⟩
    · rw [PV, ite_eq_left h4]
      exact (h.fr.readW (Region.contains_self _ _) (by
        rw [hS, Offset.add_add]
        simpa using (Offset.base_disjoint P (k := 800) (e := oPJ + 8 * J) (n := 8) (by simp only [oPJ]; omega_arith) (by simp only [oPJ]; omega_arith)).symm) (by decide)).symm
    · rw [b, c, ite_eq_left (by omega_arith), ite_eq_left (by omega_arith)]
  · rw [ite_eq_right h4]
    by_cases e4 : J = 4
    · subst e4
      rw [ite_eq_left rfl]
      have ad : ∀ {s s' : State} {K : Nat}, s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + (N + K)) → Upd s s' .r9 (s.gpr .r9 + (1 : BitVec 32).signExtend 64) →
          s'.gpr .r9 = BitVec.ofNat 64 (0x1f00 + (N + (K + 1))) := fun h u => by
        rw [u.gpr, h, show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; rfl
      have up : ∀ {s s' : State} {K : Nat} {v : BitVec 64}, T3 s₀ P (fun k => PV s₀.mem S (BitVec.ofNat 64 (0x1f00 + (N + k)))) 4 K s → Upd s s' .r9 v →
          T3 s₀ P (fun k => PV s₀.mem S (BitVec.ofNat 64 (0x1f00 + (N + k)))) 4 K s' := fun h u =>
        ⟨⟨fun r hr => by rw [u.other r (by rintro rfl; simp at hr), h.keep.gpr hr], u.rd.trans h.keep.2.1, u.wr.trans h.keep.2.2⟩,
          by rw [u.mem]; exact h.fr, by rw [u.mem]; exact h.w⟩
      have hv : ∀ K, PV s₀.mem S (BitVec.ofNat 64 (0x1f00 + (N + K))) 4 = BitVec.ofNat 64 (0x1f00 + (N + K)) := fun K => by
        rw [PV, ite_eq_right (by decide), ite_eq_left rfl]
      rw [ite_eq_left (by decide)] at c
      refine h.st hp hw hJ (by decide) (by rw [c, hv]) fun s₁ h₁ g₁ => wp_addi fun s₂ u₂ => (up h₁ u₂).st hp hw hJ (by decide)
        (by rw [ad (by rw [g₁]; exact c) u₂, hv]) fun s₃ h₃ g₃ => wp_addi fun s₄ u₄ => (up h₃ u₄).st hp hw hJ (by decide)
        (by rw [ad (by rw [g₃]; exact ad (by rw [g₁]; exact c) u₂) u₄, hv]) fun s₅ h₅ g₅ => wp_addi fun s₆ u₆ => wp_nil ?_
      have h₆ := up h₅ u₆
      refine ⟨⟨h₆.keep, h₆.fr, fun j hj k hk => ?_⟩, ?_⟩
      · rw [h₆.w j hj k hk]
        exact ite_congr (propext (by omega_arith)) (fun _ => rfl) fun _ => rfl
      · rw [ite_eq_right (by decide)]
        exact ad (by rw [g₅]; exact ad (by rw [g₃]; exact ad (by rw [g₁]; exact c) u₂) u₄) u₆
    · rw [ite_eq_right e4]
      have fin : ∀ s' : State, s'.gpr .r9 = s.gpr .r9 → s'.gpr .r9 = BitVec.ofNat 64 (0x1f00 + (N + if J + 1 ≤ 4 then 0 else 3)) := fun s' b => by
        rw [b, c, ite_eq_right (by omega_arith), ite_eq_right (by omega_arith)]
      by_cases e16 : J = 16
      · subst e16
        rw [ite_eq_left rfl]
        refine wp_movi64 fun s₁ u₁ => WP.mono (h.st3 hp hw hJ u₁ fun K _ => ?_) fun s' ⟨a, b⟩ => ⟨a, fin s' b⟩
        rw [PV, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      · rw [ite_eq_right e16]
        refine wp_zero32 fun s₁ u₁ => WP.mono (h.st3 hp hw hJ u₁ fun K _ => ?_) fun s' ⟨a, b⟩ => ⟨a, fin s' b⟩
        rw [PV, ite_eq_right h4, ite_eq_right e4, ite_eq_right e16]

/-- A squeeze of the states `A`, as block `n` of their output. -/
theorem sqA_ok (hp : PreW true σ) {A : Nat → Spec.Sha3.State} {n : Nat} (hn : n < 3) {s : State} (env : EnvW true σ s)
    (rc : ∀ r < 24, ∀ k < 4, s.mem.readW (la (scr σ) (50 + r) k) 64 = RC r) (l : Lanes4 s.mem (scr σ) A)
    (hbp : s.gpr .rbp = at' σ (oBuf + 168 * n)) : WP isa (squeeze true) s fun s' => EnvW true σ s' ∧
      (∀ r < 24, ∀ k < 4, s'.mem.readW (la (scr σ) (50 + r) k) 64 = RC r) ∧ Lanes4 s'.mem (scr σ) (fun k => keccakF (A k)) ∧
      (∀ k < 4, ∀ q < 504, s'.mem (at' σ (oBuf + 504 * k + q)) =
        if 168 * n ≤ q ∧ q < 168 * n + 168 then byteOf (keccakF (A k)) (q - 168 * n) else s.mem (at' σ (oBuf + 504 * k + q))) ∧
      Frame [lowR σ] s.mem s'.mem ∧ ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rdi → g ≠ .rsi → g ≠ .rcx → s'.gpr g = s.gpr g := by
  refine WP.seq (WP.mono (args_ok env) fun s₁ ⟨⟨hm, hdi, hsi, hdx, hcx⟩, k₁⟩ => ?_)
  obtain hrd : s₁.rd = σ.rd := k₁.2.1.trans env.rd
  obtain hwr : s₁.wr = σ.wr := k₁.2.2.trans env.wr
  refine WP.seq (WP.mono (VG.Proof.Sha3.X86_64.X4.permute4_ok (fast := true) (A := A)
    (pre4 hp hrd hwr (by rw [hm]; exact rc)) hdi hsi hdx (by rw [hcx, at', at', Offset.add_add])
    (by rw [hm]; exact l)) fun s₂ ⟨hl, hf, hrd₂, hwr₂, _, hg⟩ => ?_)
  rw [show extract = Sample8.ext .rbx .rbp from rfl]
  refine WP.mono (ext_ok (P := scr σ) (n := n) (by decide) (by decide) (by rw [hg _ (by decide) (by decide), k₁.gpr (by decide), env.rbx])
    (by rw [hg _ (by decide) (by decide), k₁.gpr (by decide), hbp]) (by
      rw [hwr₂, hwr, hp.wr]; exact ⟨scrR σ, by simp, by simp [Region.Contains]⟩) hl hn) fun s₃ x => ?_
  have hsub : ∀ r ∈ [(⟨scr σ, 800⟩ : Region), ⟨at' σ 800, 800⟩], Region.Sub r ⟨scr σ, oSave⟩ := by
    simpa using ⟨Region.sub_prefix (by decide), Offset.sub_base _ (by decide)⟩
  have hsub' : ∀ r ∈ [(⟨at' σ oBuf, 2016⟩ : Region)], Region.Sub r ⟨scr σ, oSave⟩ := by
    simpa using Offset.sub_base _ (by decide)
  have f₂ : Frame [lowR σ] s.mem s₂.mem := by rw [← hm]; exact hf.sub fun r hr => ⟨lowR σ, List.mem_singleton_self _, hsub r hr⟩
  have hg' : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rdi → g ≠ .rsi → g ≠ .rcx → s₃.gpr g = s.gpr g := fun g h₁ h₂ h₃ h₄ h₅ => by
    rw [x.keep.gpr (by simpa using h₁), hg g h₁ h₂, k₁.gpr (by simp [h₃, h₄, h₂, h₅])]
  have f₃ : Frame [lowR σ] s.mem s₃.mem := f₂.trans (x.fr.sub fun r hr => ⟨lowR σ, List.mem_singleton_self _, hsub' r hr⟩)
  refine ⟨EnvW.low env (rs := [lowR σ]) (fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h) f₃
      (x.keep.2.1.trans (hrd₂.trans k₁.2.1)) (x.keep.2.2.trans (hwr₂.trans k₁.2.2)) fun r hr => ?_, fun r hr k hk => ?_, fun i hi k hk => ?_, fun k hk q hq => ?_, f₃, hg'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hg' _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [x.fr.readW (Region.contains_self _ _) (by
        simpa using Offset.disjoint (scr σ) (d := 32 * (50 + r) + 8 * k) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
          (by simp only [oBuf]; omega_arith)) (by decide),
      hf.readW (Region.contains_self _ _) (by
        simpa using ⟨Offset.disjoint_base (scr σ) (k := 800) (d := 32 * (50 + r) + 8 * k) (n := 8) (by omega_arith) (by omega_arith),
          Offset.disjoint (scr σ) (d := 32 * (50 + r) + 8 * k) (n := 8) (e := 800) (k := 800) (by omega_arith) (by omega_arith)
            (by omega_arith)⟩) (by decide), hm]
    exact rc r hr k hk
  · rw [x.fr.readW (Region.contains_self _ _) (by
        simpa using Offset.disjoint (scr σ) (d := 32 * i + 8 * k) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
          (by simp only [oBuf]; omega_arith)) (by decide)]
    exact hl i hi k hk
  · rw [show at' σ (oBuf + 504 * k + q) = scr σ + BitVec.ofNat 64 (oBuf + 504 * k + q) from rfl, x.out k hk q hq]
    refine ite_congr (propext (by omega_arith)) (fun _ => rfl) fun _ => ?_
    exact (buf_frame (by simpa using ⟨Offset.disjoint_base (scr σ) (k := 800) (d := oBuf) (n := 2016)
        (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith), Offset.disjoint (scr σ) (d := oBuf) (n := 2016)
          (e := 800) (k := 800) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith) (by omega_arith)⟩) hf hk hq).trans (by rw [hm])

/-- `r`. -/
abbrev rJ (σ : State) : List Byte := bytesAt σ.mem (at' σ oPJ) 32

/-- After `n` of `prfJ`'s squeezes. -/
structure PJ (σ : State) (n : Nat) (s : State) : Prop where
  env : EnvW true σ s
  rc : ∀ r < 24, ∀ k < 4, s.mem.readW (la (scr σ) (50 + r) k) 64 = RC r
  l : laneS s.mem (scr σ) 3 = spA σ.mem (at' σ oHS) n
  r8 : s.gpr .r8 = at' σ (oHB + 136 * n)
  r9 : s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + 3 * n)
  out : ∀ i < n, ∀ k < 3, ∀ q < 168, s.mem (at' σ (oBuf + 504 * k + (168 * i + q))) = byteOf (keccakF (P0 (rJ σ) (BitVec.ofNat 8 (3 * i + k)))) q
  fr : Frame [⟨scr σ, 4424⟩] σ.mem s.mem

theorem stepPJ_ok (hp : PreW true σ) {n : Nat} (hn : n < 3) {s : State} (h : PJ σ n s) (hbp : s.gpr .rbp = at' σ (oBuf + 168 * n)) :
    WP isa (.seq (.block ((List.range 25).flatMap plane3)) (squeezeH true)) s fun t =>
      PJ σ (n + 1) t ∧ t.gpr .rbp = s.gpr .rbp ∧ t.gpr .r10 = s.gpr .r10 := by
  have hw : ∀ {t : State}, t.wr = s.wr → InRegions t.wr (scr σ) 4384 := fun e => by
    rw [e, h.env.wr, hp.wr]; exact ⟨scrR σ, by simp, by simp [Region.Contains]⟩
  refine WP.seq (WP.mono (wp_range_flatMap (M := isa) (fun J t => T3 s (scr σ) (fun k => PV s.mem (at' σ oPJ) (BitVec.ofNat 64 (0x1f00 + (3 * n + k)))) J 0 t ∧
      t.gpr .r9 = BitVec.ofNat 64 (0x1f00 + (3 * n + if J ≤ 4 then 0 else 3)))
    (fun J t hJ ht => plane3_ok h.env.rbx (hw rfl) rfl (in_scr' hp h.env.rd h.env.wr (by decide)) hJ ht) 25 (Nat.le_refl _) s
    ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun j _ k _ => by rw [ite_eq_right (by omega_arith)]⟩, h.r9⟩) fun s₁ ⟨t₁, c₁⟩ => ?_)
  have hb : bytesAt s₁.mem (at' σ (oHB + 136 * n)) 136 = bytesAt σ.mem (at' σ oHS + BitVec.ofNat 64 (200 + 136 * n)) 136 := by
    rw [at', at', Offset.add_add, show oHS + (200 + 136 * n) = oHB + 136 * n by simp only [oHS, oHB]; omega_arith]
    refine (VG.Proof.MlKem.bytesAt_frame t₁.fr ?_ (by decide)).trans (VG.Proof.MlKem.bytesAt_frame h.fr ?_ (by decide)) <;>
      simpa using (Offset.base_disjoint (scr σ) (by simp only [oHB]; omega_arith) (by simp only [oHB]; omega_arith)).symm
  rw [squeezeH, SH.hxor_eq]
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (stXor_ok (P := scr σ) (M := at' σ (oHB + 136 * n)) (by decide) (by decide)
    (by rw [t₁.keep.gpr (by decide), h.env.rbx]) (hw t₁.keep.2.2) (fun i _ => by rw [t₁.keep.gpr (by decide), h.r8])
    (in_scr' hp (t₁.keep.2.1.trans h.env.rd) (t₁.keep.2.2.trans h.env.wr) (by simp only [oHB]; omega_arith))
    (Offset.base_disjoint (scr σ) (by simp only [oHB]; omega_arith) (by simp only [oHB]; omega_arith)).symm) fun s₂ l₂ => wp_addi fun s₃ u₃ => wp_nil ?_))
  rw [hb, show laneS s₁.mem (scr σ) 3 = laneS s.mem (scr σ) 3 from laneS_eq fun i hi => by
    rw [t₁.w i hi 3 (by decide), ite_eq_right (by omega_arith), laneS_get hi], h.l] at l₂
  have k₃ : Keep [.rax, .r9, .r8] s s₃ := ((t₁.keep.trans l₂.keep).trans (⟨fun r hr => u₃.other r (by simpa using hr), u₃.rd, u₃.wr⟩ : Keep [.r8] s₂ s₃)).mono (by decide)
  have f₃ : Frame [⟨scr σ, 800⟩] s.mem s₃.mem := by rw [u₃.mem]; exact t₁.fr.trans l₂.fr
  have hN : ∀ k < 3, ∀ i < 25, s₃.mem.readW (la (scr σ) i k) 64 = (P0 (rJ σ) (BitVec.ofNat 8 (3 * n + k)))[i]! := fun k hk i hi => by
    rw [u₃.mem, l₂.u i hi k hk, t₁.w i hi k (by omega_arith), ite_eq_left ⟨hk, .inl hi⟩, ← P0_lane (by omega_arith) hi,
      VG.Proof.MlKem.bytesAt_frame h.fr (by simpa using (Offset.base_disjoint (scr σ) (by decide) (by decide)).symm) (by decide)]
  refine WP.mono (sqA_ok hp hn (A := fun k => if k < 3 then P0 (rJ σ) (BitVec.ofNat 8 (3 * n + k)) else
      xorAt (spA σ.mem (at' σ oHS) n) 0 (bytesAt σ.mem (at' σ oHS + BitVec.ofNat 64 (200 + 136 * n)) 136))
    (EnvW.low h.env (rs := [⟨scr σ, 800⟩]) (by simpa using Region.sub_prefix (by decide)) f₃ k₃.2.1 k₃.2.2 fun r hr => k₃.gpr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
    (fun r hr k hk => (f₃.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint_base (scr σ) (k := 800) (d := 32 * (50 + r) + 8 * k) (n := 8) (by omega_arith) (by omega_arith)) (by decide)).trans (h.rc r hr k hk))
    (fun i hi k hk => ?_) (by rw [k₃.gpr (by decide), hbp])) fun t ⟨env, rc, l, out, fr, g⟩ => ⟨⟨env, rc, ?_, ?_, ?_, fun i hi k hk q hq => ?_, ?_⟩, ?_, ?_⟩
  · by_cases c : k < 3
    · rw [hN k c i hi]
      exact congrArg (·[i]!) (ite_eq_left c).symm
    · obtain rfl : k = 3 := by omega_arith
      rw [← laneS_get hi, u₃.mem, l₂.l]
      exact congrArg (·[i]!) (ite_eq_right (by decide)).symm
  · exact (laneS_eq fun i hi => l i hi 3 (by decide)).trans (congrArg keccakF (ite_eq_right (by decide)))
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), u₃.gpr, l₂.keep.gpr (by decide), t₁.keep.gpr (by decide), h.r8]
    exact (Offset.add_add _ _ 136).trans (congrArg (fun a => _ + BitVec.ofNat 64 a) (by omega_arith))
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), u₃.other _ (by decide), l₂.keep.gpr (by decide), c₁]
    rfl
  · rw [out k (by omega_arith) _ (by omega_arith)]
    by_cases c : i = n
    · subst c
      rw [ite_eq_left (by omega_arith), Nat.add_sub_cancel_left, ite_eq_left hk]
    · have hd : Region.Disjoint ⟨at' σ oBuf, 2016⟩ ⟨scr σ, 800⟩ := (Offset.base_disjoint (scr σ) (by decide) (by decide)).symm
      rw [ite_eq_right (by omega_arith), buf_frame (by simpa using hd) f₃ (by omega_arith) (by omega_arith)]
      exact h.out i (by omega_arith) k hk q hq
  · exact (h.fr.trans (f₃.sub (by simpa using Region.sub_prefix (by decide)))).trans (fr.sub (by simpa using Region.sub_prefix (by decide)))
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), k₃.gpr (by decide)]
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), k₃.gpr (by decide)]

/-- `prfJ(scratch = rdx)`: `rdi` and `rsi` are those of a sampler, and not read. -/
def prfJK : Contract isa where
  pre := (sample4KW true).pre
  post s s' := stateAt s'.mem (s.gpr .rdx + BitVec.ofNat 64 oHS) = spA s.mem (s.gpr .rdx + BitVec.ofNat 64 oHS) 3 ∧
    ∀ i < 3, ∀ k < 3, bytesAt s'.mem (s.gpr .rdx + BitVec.ofNat 64 (oBuf + 504 * k + 168 * i)) 128 =
      prf 2 (bytesAt s.mem (s.gpr .rdx + BitVec.ofNat 64 oPJ) 32) (BitVec.ofNat 8 (3 * i + k))
  pub s₁ s₂ := (s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx) ∧ s₁.gpr .rsp = s₂.gpr .rsp

theorem startPJ_ok (hp : PreW true σ) : WP isa (.block (pro ++ Impl.Sha3.X86_64.X4.rcTable .rbx (Impl.MlKem.X86_64.Sample4.oRc / 32) ++ hload ++
    ([.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oHB)), .mov32 .r9 (.imm 0x1f00)] : List Instr))) σ (PJ σ 0) := by
  rw [SH.hload_eq]
  refine WP.block_append_iff.mpr (WP.block_append_iff.mpr (WP.block_append_iff.mpr (WP.mono (SH.proF_ok hp) fun s₁ ⟨h₁, f₁⟩ =>
    WP.mono (rc_ok hp h₁.env) fun s₂ h₂ => ?_)))
  have e₂ : EnvW true σ s₂ := EnvW.low h₁.env (rs := [⟨at' σ oRc, 768⟩]) (by simpa using Offset.sub_base _ (by decide))
    h₂.frame h₂.keep.2.1 h₂.keep.2.2 fun r hr => h₂.keep.gpr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  have f₂ : Frame [⟨scr σ, 4424⟩] σ.mem s₂.mem := (f₁.sub (by simpa using Offset.sub_base _ (by decide))).trans (h₂.frame.sub (by simpa using Offset.sub_base _ (by decide)))
  refine WP.mono (stLoad_ok (P := scr σ) (M := at' σ oHS) (p := .rbx) (d := .rbx) (by decide) (by decide) e₂.rbx
    (by rw [e₂.wr, hp.wr]; exact ⟨scrR σ, by simp, by simp [Region.Contains]⟩) (fun i _ => by rw [e₂.rbx, at', Offset.add_add])
    (in_scr' hp e₂.rd e₂.wr (by decide)) (Offset.base_disjoint (scr σ) (by decide) (by decide)).symm) fun s₃ l₃ =>
    wp_mov fun s₄ u₄ => wp_addi fun s₅ u₅ => wp_mov32i fun s₆ u₆ => wp_nil ?_
  have m₆ : s₆.mem = s₃.mem := (u₆.mem.trans u₅.mem).trans u₄.mem
  have k₆ : Keep [.rax, .r8, .r9] s₂ s₆ := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u₆.other r hr.2.2, u₅.other r hr.2.1, u₄.other r hr.2.1, l₃.keep.gpr (by simpa using hr.1)],
    (u₆.rd.trans (u₅.rd.trans u₄.rd)).trans l₃.keep.2.1, (u₆.wr.trans (u₅.wr.trans u₄.wr)).trans l₃.keep.2.2⟩
  refine ⟨EnvW.low e₂ (rs := [⟨scr σ, 800⟩]) (by simpa using Region.sub_prefix (by decide)) (by rw [m₆]; exact l₃.fr) k₆.2.1 k₆.2.2 fun r hr => k₆.gpr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
    fun r hr k hk => ?_, ?_, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
  · rw [m₆, l₃.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint_base (scr σ) (k := 800) (d := 32 * (50 + r) + 8 * k) (n := 8) (by omega_arith) (by omega_arith)) (by decide)]
    exact h₂.rc r hr k hk
  · rw [m₆, l₃.l]
    exact stateAt_frame f₂ (by simpa using (Offset.base_disjoint (scr σ) (by decide) (by decide)).symm)
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, l₃.keep.gpr (by decide), e₂.rbx]
    rfl
  · rw [u₆.gpr]
    rfl
  · rw [m₆]
    exact f₂.trans (l₃.fr.sub (by simpa using Region.sub_prefix (by decide)))

theorem prfJ_correct (σ : State) (hs : prfJK.pre σ) : ∃ t s', Exec isa (prfJ true) σ t s' ∧ abiPreserved σ s' ∧ prfJK.post σ s' := by
  have hp := S4.preW_of hs
  have h : WP isa (prfJ true) σ fun s' => prfJK.post σ s' ∧ gprPreserved σ s' := by
    rw [prfJ, SH.hsave_eq]
    refine WP.seq (WP.mono (startPJ_ok hp) fun s₁ h₁ => WP.seq (WP.mono (blocks_ok (P := PJ σ) (b := 0) (n := 3) (by decide) (by decide) (by decide) (by decide)
      (fun i s s' h hm hr hw hg => ⟨h.env.keep hm (rs := [.rbp, .r10]) ⟨fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hr, hw⟩ (by decide),
        by rw [hm]; exact h.rc, by rw [hm]; exact h.l, (hg _ (by decide) (by decide)).trans h.r8, (hg _ (by decide) (by decide)).trans h.r9,
        by rw [hm]; exact h.out, by rw [hm]; exact h.fr⟩)
      (fun i t _ hi h hbp => stepPJ_ok hp (by omega_arith) h (by rw [hbp, h₁.env.rbx, Offset.add_add, Nat.sub_zero])) h₁) fun s₂ h₂ => ?_))
    refine WP.block_append_iff.mpr (WP.block_append_iff.mpr (WP.mono (stSave_ok (P := scr σ) (M := at' σ oHS) (p := .rbx) (d := .rbx) (by decide) (by decide) h₂.env.rbx
      (by rw [h₂.env.wr, hp.wr]; exact ⟨scrR σ, by simp, by simp [Region.Contains]⟩) (fun i _ => by rw [h₂.env.rbx, at', Offset.add_add])
      (in_scr hp h₂.env.wr (by decide)) (Offset.base_disjoint (scr σ) (by decide) (by decide)).symm) fun s₃ ⟨k₃, f₃, l₃⟩ =>
      WP.mono (vz_ok s₃) fun s₄ ⟨m₄, k₄⟩ => ?_))
    have e₄ : EnvW true σ s₄ := by
      have k := k₃.trans k₄
      refine ⟨k.2.1.trans h₂.env.rd, k.2.2.trans h₂.env.wr, (k.gpr (by decide)).trans h₂.env.rbx, (k.gpr (by decide)).trans h₂.env.r12,
        (k.gpr (by decide)).trans h₂.env.r13, (k.gpr (by decide)).trans h₂.env.rsp, (k.gpr (by decide)).trans h₂.env.r15, fun i hi => ?_, ?_⟩
      · rw [m₄, f₃.readW (Region.contains_self _ _) (by
          simpa using Offset.disjoint (scr σ) (d := oSave + 8 * i) (n := 8) (e := oHS) (k := 200) (.inl (by simp only [oSave, oHS]; omega_arith))
            (by simp only [oSave]; omega_arith) (by simp only [oHS]; omega_arith)) (by decide)]
        exact h₂.env.saved i hi
      · rw [m₄]
        exact h₂.env.frame.trans (f₃.sub (by simpa using .inr (.inl (Offset.sub_base _ (by decide)))))
    refine WP.mono (epi_ok hp e₄) fun s₅ ⟨m₅, _, g₅⟩ => ⟨⟨?_, fun i hi k hk => ?_⟩, g₅⟩
    · rw [m₅, m₄, l₃, h₂.l]
    · rw [m₅, m₄]
      refine bytes_prf (VG.Proof.MlKem.bytesAt_length _ _ _) fun j hj => ?_
      rw [Offset.add_add, Nat.add_assoc, f₃ _ fun R hR hc => ?_]
      · exact h₂.out i hi k hk j (by omega_arith)
      · rw [List.mem_singleton.mp hR] at hc
        exact Offset.disjoint (scr σ) (d := oBuf + 504 * k + (168 * i + j)) (n := 1) (e := oHS) (k := 200) (.inl (by simp only [oBuf, oHS]; omega_arith))
          (by simp only [oBuf]; omega_arith) (by simp only [oHS]; omega_arith) _ (Region.contains_self _ _) hc
  obtain ⟨t, s', he, hF⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hF.2, hF.1⟩

theorem prfJ_ct : ConstantTime isa prfJK.pre prfJK.pub (prfJ true) :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx]) (fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1.1, hq.1.2.1, hq.1.2.2]) (by taint_decide)

end

/-! ## The start -/

/-- `start(seeds = rdi, a = rsi, scratch = rdx)`. -/
def startK : Contract isa where
  pre := (sample4KW true).pre
  post s s' := SqM s'.mem (s.gpr .rdx) (seed4 s.mem (s.gpr .rdi)) 0
  pub := sample4K.pub

theorem start_eq : start = .block ((pro ++ Impl.Sha3.X86_64.X4.rcTable .rbx (Impl.MlKem.X86_64.Sample4.oRc / 32) ++ absorb4) ++ epi) := rfl

theorem start_correct (σ : State) (hp : startK.pre σ) : ∃ t s', Exec isa start σ t s' ∧ abiPreserved σ s' ∧ startK.post σ s' := by
  have hp' := S4.preW_of hp
  have h : WP isa start σ fun s' => startK.post σ s' ∧ gprPreserved σ s' := by
    rw [start_eq, WP.block_append_iff]
    refine WP.mono (S4.start_ok hp') fun s h => WP.mono (S4.epi_ok hp' h.env) fun s' ⟨hm, _, hg⟩ => ⟨?_, hg⟩
    refine ⟨fun r hr k hk => ?_, ?_, fun _ _ q hq => absurd hq (by omega_arith)⟩
    · rw [hm]; exact h.rc r hr k hk
    · rw [hm]; exact h.lanes
  obtain ⟨t, s', he, hF⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hF.2, hF.1⟩

theorem start_ct : ConstantTime isa startK.pre startK.pub start :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx]) (fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1]) (by taint_decide)

/-! ## The end -/

/-- `fin(seeds = rdi, a = rsi, scratch = rdx) -> eax`. -/
def finK : Contract isa where
  pre s := (sample4KW true).pre s ∧ SqM s.mem (s.gpr .rdx) (seed4 s.mem (s.gpr .rdi)) 3
  post := (sample4KW true).post
  pub := sample4K.pub

/-- `fin`, its calls inlined. -/
abbrev finI (c : Bool) : Prog isa := .seq (.block pro) (fin4 true true (c := c))

theorem proT_ok {σ : State} (hp : finK.pre σ) : WP isa (.block pro) σ (S4.SqTW true σ 0 3) := by
  refine WP.mono (SH.proF_ok (S4.preW_of hp.1)) fun s ⟨h, f⟩ => ?_
  have q := hp.2.frame (by decide) (by decide) f (by simpa using Offset.base_disjoint (σ.gpr .rdx) (by decide) (by decide))
  exact ⟨h.env, h.r14, q.rc, by rw [Nat.zero_add]; exact q.lanes, fun k hk p hp => by rw [Nat.mul_zero, Nat.zero_add]; exact q.buf k hk p hp⟩

theorem finI_correct (c : Bool) (σ : State) (hp : finK.pre σ) : ∃ t s', Exec isa (finI c) σ t s' ∧ abiPreserved σ s' ∧ finK.post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (proT_ok hp) fun _ h => S4.fin4_ok (S4.preW_of hp.1) h)
  exact ⟨t, s', he, abiPreserved_of_exec (by cases c <;> decide +kernel) he hF.2, hF.1⟩

theorem finI_ct (c : Bool) : ConstantTime isa finK.pre finK.pub (finI c) := by
  have h : RelCT isa (Rel2 finK.pre finK.pub fun σ s => s = σ) (.block pro) (S4.R4W true fun σ s => S4.SqTW true σ 0 3 s) :=
    RelCT.mono (relInv (I' := fun σ s => S4.SqTW true σ 0 3 s) (fun σ s hp h => by subst h; exact proT_ok hp)
      (taintRel [.rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
        subst h₁ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [hq.1, hq.2.1, hq.2.2.1]) (by taint_decide))) (fun _ _ h => h)
      fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁.1, p₂.1, hq, h₁, h₂⟩
  exact relStart (Q := fun _ _ => True) (RelCT.seq h S4.fin4_ct)

/-- `fin3(seeds = rdi, a = rsi, scratch = rdx) -> eax`. -/
def fin3K : Contract isa where
  pre s := (sample4KW true).pre s ∧ Sq3 s.mem (s.gpr .rdx) (seed4 s.mem (s.gpr .rdi)) 3
  post := SH.Post3 true
  pub := sample4K.pub

/-- `fin3`, its calls inlined. -/
abbrev fin3I (c : Bool) : Prog isa := .seq (.block pro) (Impl.MlKem.X86_64.Sample4.sampleTail true true (c := c))

/-- The fourth state at the start. -/
abbrev Y3 (σ : State) : Spec.Sha3.State := laneS σ.mem (σ.gpr .rdx) 3

theorem pro3_ok {σ : State} (hp : fin3K.pre σ) : WP isa (.block pro) σ fun s => SH.SqY true σ (Y3 σ) 0 3 s ∧ True := by
  refine WP.mono (SH.proF_ok (S4.preW_of hp.1)) fun s ⟨h, f⟩ => ?_
  have hd : ∀ r ∈ [(⟨σ.gpr .rdx + BitVec.ofNat 64 oSave, 40⟩ : Region)], Region.Disjoint ⟨σ.gpr .rdx, oSave⟩ r := by
    simpa using Offset.base_disjoint (σ.gpr .rdx) (by decide) (by decide)
  have q := hp.2.frame (by decide) (by decide) f hd
  refine ⟨⟨h.env, h.r14, q.rc, fun i hi k hk => ?_, fun k hk p hp => by rw [Nat.mul_zero, Nat.zero_add]; exact q.buf k hk p hp⟩, trivial⟩
  by_cases c : k < 3
  · rw [SH.L3_lt c, Nat.zero_add]; exact q.lanes i hi k c
  · rw [show k = 3 by omega_arith, SH.L3_three, laneS_get hi]
    exact f.readW (Region.contains_self _ _) (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (d := 32 * i + 8 * 3) (by simp only [oSave]; omega_arith))) (by decide)

theorem fin3I_correct (c : Bool) (σ : State) (hp : fin3K.pre σ) : ∃ t s', Exec isa (fin3I c) σ t s' ∧ abiPreserved σ s' ∧ fin3K.post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro3_ok hp) fun _ h =>
    SH.run3G_ok (fast := true) (c := c) (H := fun _ => True) (S4.preW_of hp.1) h.1 trivial fun _ _ _ => trivial)
  exact ⟨t, s', he, abiPreserved_of_exec (by cases c <;> decide +kernel) he hF.2.2, hF.1⟩

theorem fin3I_ct (c : Bool) : ConstantTime isa fin3K.pre fin3K.pub (fin3I c) := by
  have h : RelCT isa (Rel2 fin3K.pre fin3K.pub fun σ s => s = σ) (.block pro) (S4.R4W true fun σ s => SH.SqY true σ (Y3 σ) 0 3 s ∧ True) :=
    RelCT.mono (relInv (I' := fun σ s => SH.SqY true σ (Y3 σ) 0 3 s ∧ True) (fun σ s hp h => by subst h; exact pro3_ok hp)
      (taintRel [.rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
        subst h₁ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [hq.1, hq.2.1, hq.2.2.1]) (by taint_decide))) (fun _ _ h => h)
      fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁.1, p₂.1, hq, h₁, h₂⟩
  refine relStart (Q := fun _ _ => True) (RelCT.seq h (RelCT.seq (SH.tabY_ct (Y := Y3) (H := fun _ _ => True) fun _ _ _ _ _ _ _ => trivial) ?_))
  refine RelCT.seq (SH.run1Y_ct (K := 0) (by decide) (by taint_decide)) ?_
  refine RelCT.seq (SH.run1Y_ct (K := 1) (by decide) (by taint_decide)) ?_
  refine RelCT.seq (SH.run1Y_ct (K := 2) (by decide) (by taint_decide)) ?_
  exact SH.tail3_ct

/-! ## The functions, as emitted -/

/-- What a caller needs of a function: it meets `K`, in constant time,
never writes the stack pointer and calls at most three deep. -/
structure FnOk (K : Contract isa) (c : Prog isa) : Prop where
  ok : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s'
  ct : ConstantTime isa K.pre K.pub c
  nosp : NoSp c
  depth_le : c.depth ≤ 3

/-- `Sample4.prfJ`, as emitted. -/
abbrev prfJC : Prog isa := Impl.MlKem.X86_64.Sample4.prfJ true (Impl.MlKem.X86_64.Sample4.squeezeCall true)

/-- The checks of the functions' instructions, at once. -/
theorem checks8 (c : Bool) : Sample4Impl.codeChecks start = true ∧ (Sample4Impl.codeChecks squeeze8 = true ∧ squeeze8.InlineOkN 1 = true) ∧
    (Sample4Impl.codeChecks (fin c) = true ∧ (fin c).InlineOkN 2 = true) ∧ (Sample4Impl.codeChecks squeezeG8 = true ∧ squeezeG8.InlineOkN 1 = true) ∧
    (Sample4Impl.codeChecks (fin3 c) = true ∧ (fin3 c).InlineOkN 2 = true) ∧ (Sample4Impl.codeChecks squeezeJ8 = true ∧ squeezeJ8.InlineOkN 1 = true) ∧
    Sample4Impl.codeChecks prfJC = true ∧ prfJC.InlineOkN 2 = true := by
  have h : ([false, true].all fun c => Sample4Impl.codeChecksB start && ((Sample4Impl.codeChecksB squeeze8 && squeeze8.InlineOkN 1) &&
      ((Sample4Impl.codeChecksB (fin c) && (fin c).InlineOkN 2) && ((Sample4Impl.codeChecksB squeezeG8 && squeezeG8.InlineOkN 1) &&
      ((Sample4Impl.codeChecksB (fin3 c) && (fin3 c).InlineOkN 2) && ((Sample4Impl.codeChecksB squeezeJ8 && squeezeJ8.InlineOkN 1) &&
      (Sample4Impl.codeChecksB prfJC && prfJC.InlineOkN 2))))))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp h c (by cases c <;> decide)
  simp only [Bool.and_eq_true] at h
  obtain ⟨h₁, ⟨h₂, i₂⟩, ⟨h₃, i₃⟩, ⟨h₄, i₄⟩, ⟨h₅, i₅⟩, ⟨h₆, i₆⟩, h₇, i₇⟩ := h
  exact ⟨Sample4Impl.codeChecks_of_B h₁, ⟨Sample4Impl.codeChecks_of_B h₂, i₂⟩, ⟨Sample4Impl.codeChecks_of_B h₃, i₃⟩,
    ⟨Sample4Impl.codeChecks_of_B h₄, i₄⟩, ⟨Sample4Impl.codeChecks_of_B h₅, i₅⟩, ⟨Sample4Impl.codeChecks_of_B h₆, i₆⟩, Sample4Impl.codeChecks_of_B h₇, i₇⟩

theorem FnOk.of {K : Contract isa} {c : Prog isa} (hc : Sample4Impl.codeChecks c = true)
    (ok : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s') (ct : ConstantTime isa K.pre K.pub c) : FnOk K c :=
  ⟨ok, ct, (Sample4Impl.codeChecks_spec hc).1, (Sample4Impl.codeChecks_spec hc).2.1⟩

theorem start_fn : FnOk startK start := .of (checks8 false).1 start_correct start_ct

/-- A function that calls one that calls none: it meets `K` if its code with the call inlined does,
and `K` reads only buffers apart from the return address. -/
theorem FnOk.ofCall {K : Contract isa} {c ci : Prog isa} (hc : Sample4Impl.codeChecks c = true) (hi : c.InlineOkN 1 = true) (e : c.inlineAll = ci)
    (clear : ∀ s, K.pre s → Clear (holeN (s.gpr .rsp) 1) s) (rsp : ∀ s₁ s₂, K.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp)
    (post : ∀ s (b b' : State), K.pre s → Frame [holeN (s.gpr .rsp) 1] b.mem b'.mem → K.post s b → K.post s b')
    (ok : ∀ s, K.pre s → ∃ t s', Exec isa ci s t s' ∧ abiPreserved s s' ∧ K.post s s') (ct : ConstantTime isa K.pre K.pub ci) : FnOk K c := by
  subst e
  exact .of hc (fun s hs => ok_of_inlineAll hi (by decide) ok (fun s b hv u hs _ hp => post s b _ hs (patch_frame _ b hv u) hp) s ⟨hs, clear s hs⟩)
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => ct_of_inlineAll hi (by decide) (fun s hs => let ⟨t, s', x, _⟩ := ok s hs; ⟨t, s', x⟩)
      rsp ct s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, clear _ h₁⟩ ⟨h₂, clear _ h₂⟩

theorem squeeze8_fn {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) :
    FnOk (squeeze8K BA BB) squeeze8 := by
  refine .ofCall (checks8 false).2.1.1 (checks8 false).2.1.2 (by kernel_rfl) (fun s ⟨hr, hw, _, ⟨_, _, ha, hb⟩, _⟩ r h => ?_) (fun _ _ h => h.2.2)
    (fun s b b' ⟨_, _, _, ⟨_, _, ha, hb⟩, _⟩ f ⟨pa, pb⟩ => ⟨pa.frame (by decide) (by decide) f (below8 ha), pb.frame (by decide) (by decide) f (below8 hb)⟩)
    (squeeze8_correct hA hB) squeeze8_ct
  rw [hr, hw] at h
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  exacts [ha.symm, hb.symm]

theorem squeezeG8_fn {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) :
    FnOk (squeezeG8K BA BB) squeezeG8 := by
  refine .ofCall (checks8 false).2.2.2.1.1 (checks8 false).2.2.2.1.2 (by kernel_rfl) (fun s ⟨hr, hw, _, ⟨_, _, ha, hb⟩, ⟨hs, _⟩, _⟩ r h => ?_) (fun _ _ h => h.2)
    (fun s b b' ⟨_, _, _, ⟨_, _, ha, hb⟩, _⟩ f ⟨⟨pa, pb⟩, ka, oa, ob⟩ =>
      ⟨⟨pa.frame (by decide) (by decide) f (below8 ha), pb.frame (by decide) (by decide) f (below8 hb)⟩, ka.frame f (below8' ha),
        oa.frame (by decide) f (below8' ha), ob.frame (by decide) f (below8' hb)⟩)
    (squeezeG8_correct hA hB) squeezeG8_ct
  rw [hr, hw] at h
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  exacts [hs.symm, ha.symm, hb.symm]

theorem squeezeJ8_fn {K : Nat} (hK : K ≤ 4) {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) :
    FnOk (squeezeJ8K K BA BB) squeezeJ8 := by
  refine .ofCall (checks8 false).2.2.2.2.2.1.1 (checks8 false).2.2.2.2.2.1.2 (by kernel_rfl) (fun s ⟨hr, hw, _, ⟨_, _, _, ha, hb, hm⟩, _⟩ r h => ?_) (fun _ _ h => h.2)
    (fun s b b' ⟨_, _, _, ⟨_, _, _, ha, hb, hm⟩, _⟩ f ⟨⟨pa, pb⟩, oa, os⟩ =>
      ⟨⟨pa.frame hK (by decide) f (below8 ha), pb.frame (by decide) (by decide) f (below8 hb)⟩, oa.frame f (below8' ha), ?_⟩)
    (squeezeJ8_correct hK hA hB) squeezeJ8_ct
  · rw [hr, hw] at h
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [ha.symm, hb.symm, hm.symm]
  · exact (stateAt_frame f fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (hm.sub_right (Region.sub_prefix (by decide))).symm).trans os

theorem fin_inline (c : Bool) : (fin c).inlineAll = finI c := by cases c <;> kernel_rfl

theorem finCtr : S4Ctr finK where
  pre _ h := h.1
  rsp _ _ h := h.2.2.2.1
  post s b b' hs := s4Ctr.post s b b' hs.1

theorem fin_fn (c : Bool) : FnOk finK (fin c) := by
  have h : ∀ s, finK.pre s → ∃ t s', Exec isa (fin c).inlineAll s t s' ∧ abiPreserved s s' ∧ finK.post s s' := by
    rw [fin_inline]; exact finI_correct c
  exact .of (checks8 c).2.2.1.1 (finCtr.ok (checks8 c).2.2.1.2 h) (finCtr.ct (checks8 c).2.2.1.2 h (by rw [fin_inline]; exact finI_ct c))

theorem fin3_inline (c : Bool) : (fin3 c).inlineAll = fin3I c := by cases c <;> kernel_rfl

theorem fin3Ctr : S4Ctr fin3K where
  pre _ h := h.1
  rsp _ _ h := h.2.2.2.1
  post _ _ _ hs hr hf h := ⟨by rw [hr]; exact h.1, fun k hk f hk' => s4_polys hs.1 hf (by omega_arith) (h.2 k hk f hk')⟩

theorem fin3_fn (c : Bool) : FnOk fin3K (fin3 c) := by
  have h : ∀ s, fin3K.pre s → ∃ t s', Exec isa (fin3 c).inlineAll s t s' ∧ abiPreserved s s' ∧ fin3K.post s s' := by
    rw [fin3_inline]; exact fin3I_correct c
  exact .of (checks8 c).2.2.2.2.1.1 (fin3Ctr.ok (checks8 c).2.2.2.2.1.2 h) (fin3Ctr.ct (checks8 c).2.2.2.2.1.2 h (by rw [fin3_inline]; exact fin3I_ct c))

/-- `fin` and `fin3` keep MXCSR's control bits, and never write the stack pointer. -/
theorem fin_ctl (c : Bool) : ctlOk (fin c) = true := (Sample4Impl.codeChecks_spec (checks8 c).2.2.1.1).2.2.1
theorem fin3_ctl (c : Bool) : ctlOk (fin3 c) = true := (Sample4Impl.codeChecks_spec (checks8 c).2.2.2.2.1.1).2.2.1
theorem fin_sp (c : Bool) : (fin c).all (fun i => !isa.writesSp i) = true := (Sample4Impl.codeChecks_spec (checks8 c).2.2.1.1).2.2.2
theorem fin3_sp (c : Bool) : (fin3 c).all (fun i => !isa.writesSp i) = true :=
  (Sample4Impl.codeChecks_spec (checks8 c).2.2.2.2.1.1).2.2.2

theorem prfJ_inline : prfJC.inlineAll = Impl.MlKem.X86_64.Sample4.prfJ true := by kernel_rfl

theorem prfJCtr : S4Ctr prfJK where
  pre _ h := h
  rsp _ _ h := h.2
  post s _ _ hs _ hf h := ⟨(stateAt_frame hf (s4_apart hs _ 200 (.inr (Offset.sub_base _ (by decide))))).trans h.1, fun i hi k hk =>
    (VG.Proof.MlKem.bytesAt_frame hf (s4_apart hs _ 128 (.inr (Offset.sub_base _ (by simp only [oBuf]; omega_arith)))) (by decide)).trans (h.2 i hi k hk)⟩

theorem prfJ_fn : FnOk prfJK prfJC := by
  have h : ∀ s, prfJK.pre s → ∃ t s', Exec isa prfJC.inlineAll s t s' ∧ abiPreserved s s' ∧ prfJK.post s s' := by
    rw [prfJ_inline]; exact prfJ_correct
  exact .of (checks8 false).2.2.2.2.2.2.1 (prfJCtr.ok (checks8 false).2.2.2.2.2.2.2 h) (prfJCtr.ct (checks8 false).2.2.2.2.2.2.2 h (by rw [prfJ_inline]; exact prfJ_ct))

end VG.Proof.MlKem.X86_64.S8
