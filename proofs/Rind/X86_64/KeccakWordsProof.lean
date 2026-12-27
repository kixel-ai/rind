module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakWords
public import Rind.X86_64.KeccakLanesLayout
public import Rind.X86_64.Taint
@[expose] public section

/-!
# `interleave` and `deinterleave`

`KeccakWords.run` says which word each block stores at each place, and the kernel compares its
answer with the transpose.
-/

open VG VG.X86_64 Rind.X86_64.KeccakLanes rind.x86_64.asm rind.x86_64.taint
open rind.x86_64.keccakWords (Bufs Sym W run Ctx Rel run_sound inRegions_left inRegions_right)

namespace rind.x86_64.keccakLanes

/-- The buffers of a block that reads `n` words at RSI and writes `m` at RDI. -/
def bufs (n m : Nat) : Bufs := ⟨.rsi, .rdi, n, m⟩

/-- Whether `is` stores source word `f n` as word `n`, leaving `zmm16`–`zmm31` alone. -/
def moves (n m : Nat) (f : Nat → Nat) (is : List Rind.X86_64.Instr) : Bool :=
  match run (bufs n m) keccakWords.init is with
  | some σ => σ.low && (List.range m).all fun i => σ.out i == some (.src (f i))
  | none => false

theorem moves_run {n m : Nat} {f : Nat → Nat} {is : List Rind.X86_64.Instr}
    (h : moves n m f is = true) (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) {s : S} (hs : Pre (8 * n) (8 * m) s) :
    ∃ u tr, execBlock I (is ++ [.vg (.vop .vzeroupper)]) s = some (u, tr) ∧
      Frame [.rax] (8 * m) s u ∧ high u = high s ∧
      ∀ i < m, u.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (8 * i)) 64 =
        s.vg.mem.readW (s.vg.gpr .rsi + BitVec.ofNat 64 (8 * f i)) 64 := by
  unfold moves at h
  split at h
  · rename_i σ e
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨hl, ho⟩ := h
    have ctx : Ctx (bufs n m) s := {
      srcIn := fun _ => inRegions_left ⟨_, by rw [hs.rd]; exact List.mem_singleton_self _, by simp [Region.Contains, bufs]⟩
      dstIn := fun _ => ⟨_, by rw [hs.wr]; exact List.mem_singleton_self _, by simp [Region.Contains, bufs]⟩
      apart := hs.sep
      small := ⟨hn, hm⟩
      notRax := by simp [bufs] }
    obtain ⟨t, tr, ht, R⟩ := run_sound ctx is _ σ s (Rel.init _ s) e
    have key := R.eq
    refine ⟨{ t with vg := { t.vg with ymmHi := fun _ => 0, zmmHi := fun _ => 0 } }, tr ++ [], ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [rind.asm.execBlock_append, ht]; rfl
    · intro g hg
      exact R.gpr (List.ne_of_not_mem_cons hg)
    · show other t = other s
      rw [← key]; rfl
    · intro x hx
      exact R.mem x (hx _ (List.mem_singleton_self _))
    · obtain ⟨h₁, h₂⟩ := R.low hl
      simp only [high, h₁, h₂]
    · intro i hi
      exact (R.out i _ (ho i hi)).2
  · cases h

/-! ## Transposes -/

/-- Where the transpose of `n` rows of `c` words takes word `k` from. -/
def column (c n k : Nat) : Nat := c * (k % n) + k / n

theorem transposed {c n : Nat} {s u : S}
    (h : ∀ k < n * c, u.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (8 * k)) 64 =
      s.vg.mem.readW (s.vg.gpr .rsi + BitVec.ofNat 64 (8 * column c n k)) 64) :
    rows u.vg.mem (s.vg.gpr .rdi) n c = transpose (rows s.vg.mem (s.vg.gpr .rsi) c n) c n := by
  unfold transpose
  rw [rows]
  apply List.map_congr_left
  intro j hj
  apply List.map_congr_left
  intro i hi
  have hj := List.mem_range.mp hj
  have hi := List.mem_range.mp hi
  have hlt : n * j + i < n * c := by
    calc n * j + i < n * j + n := by omega
      _ = n * (j + 1) := by rw [Nat.mul_succ]
      _ ≤ n * c := Nat.mul_le_mul_left n hj
  rw [rows_get _ _ hi hj, h _ hlt]
  congr 3
  unfold column
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]

set_option maxRecDepth 100000 in
theorem interleave_moves : moves 200 200 (column 25 8)
    (((List.range 3).flatMap fun g => square (fun j => 200 * j + 64 * g) fun i => 512 * g + 64 * i) ++
      copy (fun j => 200 * j + 192) (fun j => 1536 + 8 * j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem deinterleave_moves : moves 200 200 (column 8 25)
    (((List.range 3).flatMap fun g => square (fun i => 512 * g + 64 * i) fun j => 200 * j + 64 * g) ++
      copy (fun j => 1536 + 8 * j) (fun j => 200 * j + 192)) = true := by decide +kernel

theorem interleave_run {s : S} (h : Pre 1600 1600 s) : ∃ tr u, Exec I interleave s tr u ∧ Moved 25 8 s u := by
  obtain ⟨u, tr, e, hf, hh, ho⟩ := moves_run interleave_moves (by decide) (by decide) h
  exact ⟨tr, u, .block e, hf, hh, transposed ho⟩

theorem deinterleave_run {s : S} (h : Pre 1600 1600 s) : ∃ tr u, Exec I deinterleave s tr u ∧ Moved 8 25 s u := by
  obtain ⟨u, tr, e, hf, hh, ho⟩ := moves_run deinterleave_moves (by decide) (by decide) h
  exact ⟨tr, u, .block e, hf, hh, transposed ho⟩

/-! ## Constant time -/

/-- RDI and RSI. -/
def entry : Taint := ⟨2 ^ 7 + 2 ^ 6, false, false, 0⟩

theorem agree {s t : S} (h : Public s t) : Agree [] entry s t := by
  obtain ⟨hdi, hsi⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), fun _ hn => absurd hn (by simp)⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

/-- A block whose addresses and branches depend only on public registers. -/
theorem ct {p : Prog Rind.X86_64.isa} (h : (check [] p entry).isSome = true) (P : S → Prop) :
    ConstantTime Rind.X86_64.isa P Public p := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial (agree hp) e₁ e₂

set_option maxRecDepth 100000 in
theorem interleave_checked : (check [] interleave entry).isSome = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem deinterleave_checked : (check [] deinterleave entry).isSome = true := by decide +kernel

/-! ## The blocks -/

/-- An entry: the shared bytes at 0 and the exclusive ones at 1 MiB. -/
def initial (src dst : Nat) : S where
  vg := {
    gpr := fun r => if r = .rdi then 0x100000 else 0
    cf := none, zf := none, of := none, sf := none
    mem := fun a => if a.toNat < 768 then (constants[a.toNat / 8]!).extractLsb' (8 * (a.toNat % 8)) 8 else 0
    rd := [⟨0, src⟩]
    wr := [⟨0x100000, dst⟩] }
  lo := 0

theorem initial_pre {src dst : Nat} (hs : src ≤ 0x100000) (hd : dst ≤ 0x100000) : Pre src dst (initial src dst) := by
  refine ⟨rfl, rfl, fun x hx hy => ?_⟩
  change (x - 0).toNat + 1 ≤ src at hx
  change (x - 0x100000).toNat + 1 ≤ dst at hy
  bv_omega

theorem interleave_correct :
    (∀ s, Pre 1600 1600 s → ∃ tr u, Exec I interleave s tr u ∧ Moved 25 8 s u) ∧
      ConstantTime I (Pre 1600 1600) Public interleave ∧ ∃ s, Pre 1600 1600 s :=
  ⟨fun _ => interleave_run, ct interleave_checked _, _, initial_pre (by decide) (by decide)⟩

theorem deinterleave_correct :
    (∀ s, Pre 1600 1600 s → ∃ tr u, Exec I deinterleave s tr u ∧ Moved 8 25 s u) ∧
      ConstantTime I (Pre 1600 1600) Public deinterleave ∧ ∃ s, Pre 1600 1600 s :=
  ⟨fun _ => deinterleave_run, ct deinterleave_checked _, _, initial_pre (by decide) (by decide)⟩

end rind.x86_64.keccakLanes
