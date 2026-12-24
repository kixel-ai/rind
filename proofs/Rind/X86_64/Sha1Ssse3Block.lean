module
public import Rind.X86_64.Sha1Block
public import Rind.X86_64.Sha1Ssse3Interleave
public import Rind.X86_64.Sha1Ssse3Vector
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # The eighty rounds of a block, with the schedule among them -/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm rind.spec.holSha1
open rind.x86_64.sha1 (word at4 slots)

variable {M H : List (BitVec 32)} {s u : S}

/-- The working variables before round `i`. -/
def Work (M H : List (BitVec 32)) (s : S) (i : Nat) : Prop :=
  let r := compressRounds M H i
  Regs s i r[0]! r[1]! r[2]! r[3]! r[4]!

/-- What a block keeps: all but seven registers, the flags, the XMM registers and memory. -/
def env (s : S) := (s.vg.rd, s.vg.wr, s.lo, s.k, s.vg.syms, upper s.vg, s.vg.gpr .rsp, s.vg.gpr .r8,
  s.vg.gpr .r9, s.vg.gpr .r10, s.vg.gpr .r11, s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r14, s.vg.gpr .r15)

theorem keyed_word (M : List (BitVec 32)) (q : Nat) {l : Nat} (hl : l < 4) :
    dword (keyed M q) l = k (4 * q + l) + msgSchedule M (4 * q + l) := by
  have hk : k (4 * q) = k (4 * q + l) := by
    unfold k
    simp only [show (4 * q < 20) = (4 * q + l < 20) by simp; omega, show (4 * q < 40) = (4 * q + l < 40) by simp; omega,
      show (4 * q < 60) = (4 * q + l < 60) by simp; omega]
  rw [← hk, keyed, constant, quad, sha2asm.paddd_Q]
  interval_cases l
  · exact dword_ofDwords_0 ..
  · exact dword_ofDwords_1 ..
  · exact dword_ofDwords_2 ..
  · exact dword_ofDwords_3 ..

theorem Ring.word {g : Mem} {a : Addr} {j : Nat} (h : Ring M g a j) (hj : j < 20) {l : Nat} (hl : l < 4) :
    g.readW (at4 a ((4 * j + l) % 16)) 32 = k (4 * j + l) + msgSchedule M (4 * j + l) := by
  rw [← keyed_word M j hl, ← h j (Nat.le_refl _) (by omega) hj, dword_readW _ _ hl, quadAt, at4, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 16 * (j % 4) + 4 * l = 4 * ((4 * j + l) % 16) by omega]

theorem Stack.word (h : Stack s) (i : Nat) :
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsp + BitVec.ofNat 64 (4 * (i % 16))) 4 := by
  obtain ⟨r, hr, hc⟩ := h.write (i / 4)
  refine ⟨r, List.mem_append_right _ hr, ?_⟩
  simp only [Region.Contains, quadAt] at hc ⊢
  rw [show s.vg.gpr .rsp + BitVec.ofNat 64 (4 * (i % 16)) - r.base =
      s.vg.gpr .rsp + BitVec.ofNat 64 (16 * (i / 4 % 4)) - r.base + BitVec.ofNat 64 (4 * (i % 4)) by
    rw [show 4 * (i % 16) = 16 * (i / 4 % 4) + 4 * (i % 4) by omega, BitVec.ofNat_add]; bv_omega,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le (4 * (i % 4)) (2 ^ 64)
  refine Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) 4) ?_
  omega

theorem Work.step {i : Nat} (hi : i < 80) (h : Work M H s i) (st : Stack s)
    (hx : s.vg.mem.readW (at4 (s.vg.gpr .rsp) (i % 16)) 32 = k i + msgSchedule M i) :
    ∃ u, Runs (Rind.X86_64.Sha1Ssse3.round i) s u ∧ Work M H u (i + 1) ∧ kept u = kept s := by
  obtain ⟨u, run, r, e⟩ := round_run s ⟨i, hi⟩ h (st.word i)
  rw [hx] at r
  exact ⟨u, run, r, e⟩

theorem kept_env (h : kept u = kept s) : env u = env s ∧ u.vg.mem = s.vg.mem := by
  simp only [kept, sha1.vectors, Prod.mk.injEq] at h
  simp only [env, upper, Prod.mk.injEq]
  tauto

theorem Stack.keep (h : Stack s) (e : env u = env s) : Stack u := by
  simp only [env, Prod.mk.injEq] at e
  obtain ⟨-, wr, -, -, -, -, sp, -, -, -, -, -, -, r14, -⟩ := e
  constructor <;> simp only [sp, wr, r14]
  · exact h.align
  · exact h.write
  · exact h.apart

/-- The four rounds of a group alone. -/
theorem Work.four {j : Nat} (hj : j < 20) (h : Work M H s (4 * j)) (st : Stack s)
    (ring : Ring M s.vg.mem (s.vg.gpr .rsp) j) :
    ∃ u, Runs (rounds j) s u ∧ Work M H u (4 * (j + 1)) ∧ kept u = kept s := by
  have all : ∀ n ≤ 4, ∃ u, Runs ((List.range n).flatMap fun i => Rind.X86_64.Sha1Ssse3.round (4 * j + i)) s u ∧
      Work M H u (4 * j + n) ∧ kept u = kept s := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, ⟨[], rfl⟩, h, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, run, hu, e⟩ := ih (by omega)
      obtain ⟨e', mem⟩ := kept_env e
      have sp : u.vg.gpr .rsp = s.vg.gpr .rsp := congrArg (·.2.2.2.2.2.2.1) e'
      obtain ⟨z, run', hz, e''⟩ := hu.step (by omega) (st.keep e')
        (by rw [mem, sp]; exact ring.word hj (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact ⟨z, run.append run', hz, e''.trans e⟩
  exact all 4 (by decide)

/-- The two halves put together. -/
theorem group_env {j : Nat} (hj : j < 20) {a b : S} (hs : Runs (rounds j) s a) (ha : kept a = kept s)
    (hv : Runs (schedule j) s b) (hb : still b = still s) :
    ∃ u, Runs (group j) s u ∧ env u = env s ∧ u.vg.mem = b.vg.mem ∧ u.vg.xmm = b.vg.xmm ∧ u.vg.gpr = a.vg.gpr := by
  refine ⟨_, group_run hj hs hv, ?_, rfl, rfl, rfl⟩
  simp only [kept, Prod.mk.injEq] at ha
  simp only [still, Prod.mk.injEq] at hb
  simp only [env, mix, upper, Prod.mk.injEq] at hb ⊢
  tauto

theorem Work.congr {i : Nat} (h : Work M H s i) (e : u.vg.gpr = s.vg.gpr) : Work M H u i := by
  obtain ⟨a, b, c, d, f, g, i⟩ := h
  constructor <;> simp only [word, e] <;> assumption

theorem Table.keep (h : Table s) (st : Stack s) (e : env u = env s) {q : Nat} {x : BitVec 128}
    (hm : u.vg.mem = s.vg.mem.writeW (quadAt (s.vg.gpr .rsp) q) x) : Table u := by
  simp only [env, Prod.mk.injEq] at e
  obtain ⟨rd, wr, -, -, -, -, sp, -, -, -, -, -, -, r14, -⟩ := e
  constructor <;> simp only [rd, wr, r14, hm]
  · exact h.align
  · exact h.read
  · intro i hi
    rw [st.key q (by omega)]
    exact h.key i hi
  · rw [st.key q (by decide)]
    exact h.swap

/-- The machine before the rounds from `4j` on, begun from `s`. -/
structure Mid (M H : List (BitVec 32)) (s u : S) (j : Nat) : Prop where
  work : Work M H u (4 * j)
  ring : Ring M u.vg.mem (u.vg.gpr .rsp) j
  table : Table u
  stack : Stack u
  mem : VG.Frame [slots (s.vg.gpr .rsp)] s.vg.mem u.vg.mem
  env : env u = env s

theorem Mid.rsp {j : Nat} (h : Mid M H s u j) : u.vg.gpr .rsp = s.vg.gpr .rsp := congrArg (·.2.2.2.2.2.2.1) h.env

theorem Mid.step {j : Nat} (hj : j < 20) (h : Mid M H s u j) {b : S} {q : Nat} {x : BitVec 128}
    (hv : Runs (schedule j) u b) (hb : still b = still u)
    (hm : b.vg.mem = u.vg.mem.writeW (quadAt (u.vg.gpr .rsp) q) x)
    (ring : Ring M b.vg.mem (b.vg.gpr .rsp) (j + 1)) :
    ∃ v, Runs (group j) u v ∧ Mid M H s v (j + 1) ∧ v.vg.xmm = b.vg.xmm ∧ v.vg.mem = b.vg.mem := by
  obtain ⟨a, hs, ha, ka⟩ := h.work.four hj h.stack h.ring
  obtain ⟨v, run, e, mem, xmm, gpr⟩ := group_env hj hs ka hv hb
  have sp : v.vg.gpr .rsp = u.vg.gpr .rsp := congrArg (·.2.2.2.2.2.2.1) e
  have bp : b.vg.gpr .rsp = u.vg.gpr .rsp := congrArg (·.1 .rsp) hb
  refine ⟨v, run, ⟨ha.congr gpr, ?_, h.table.keep h.stack e (mem.trans hm), h.stack.keep e, ?_, e.trans h.env⟩,
    xmm, mem⟩
  · rw [mem, sp, ← bp]; exact ring
  · rw [mem, hm, h.rsp]
    exact h.mem.writeW (List.mem_singleton_self _) _ (quad_in _ _)

/-- Rounds 0 to 67, which make the rest of the schedule. -/
theorem groups_run (h : Mid M H s u 0) (v : Vec M u 0) :
    ∃ z, Runs ((List.range 17).flatMap group) u z ∧ Mid M H s z 17 := by
  have all : ∀ n ≤ 16, ∃ z, Runs ((List.range n).flatMap group) u z ∧ Mid M H s z n ∧ Vec M z n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨u, ⟨[], rfl⟩, h, v⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, run, hz, vz⟩ := ih (by omega)
      obtain ⟨b, hv, vb, still, mem⟩ := vz.step (by omega) hz.table hz.stack
      obtain ⟨w, run', hw, xmm, wm⟩ := hz.step (by omega) hv still mem vb.ring
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨w, run.append run', hw, ?_⟩
      exact ⟨by rw [xmm]; exact vb.msg, by rw [xmm]; exact vb.early, by rw [xmm]; exact vb.late,
        by rw [xmm]; exact vb.part, hw.ring⟩
  obtain ⟨z, run, hz, vz⟩ := all 16 (by decide)
  obtain ⟨b, hv, ring, still, mem⟩ := vz.last hz.stack
  obtain ⟨w, run', hw, -⟩ := hz.step (by decide) hv still mem ring
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  exact ⟨w, run.append run', hw⟩

/-- Rounds 68 to 79 of the last block. -/
theorem drain_run (h : Mid M H s u 17) :
    ∃ z, Runs ((List.range 3).flatMap fun j => rounds (17 + j)) u z ∧ Work M H z 80 ∧ z.vg.mem = u.vg.mem ∧
      env z = env s := by
  have all : ∀ n ≤ 3, ∃ z, Runs ((List.range n).flatMap fun j => rounds (17 + j)) u z ∧
      Work M H z (4 * (17 + n)) ∧ kept z = kept u := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨u, ⟨[], rfl⟩, h.work, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, run, hz, e⟩ := ih (by omega)
      obtain ⟨e', mem⟩ := kept_env e
      have sp : z.vg.gpr .rsp = u.vg.gpr .rsp := congrArg (·.2.2.2.2.2.2.1) e'
      obtain ⟨w, run', hw, e''⟩ := hz.four (by omega) (h.stack.keep e')
        (by rw [mem, sp]; exact fun q lo hi lt => h.ring q (by omega) (by omega) lt)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact ⟨w, run.append run', hw, e''.trans e⟩
  obtain ⟨z, run, hz, e⟩ := all 3 (by decide)
  obtain ⟨e', mem⟩ := kept_env e
  exact ⟨z, run, hz, mem, e'.trans h.env⟩

end rind.x86_64.sha1ssse3
