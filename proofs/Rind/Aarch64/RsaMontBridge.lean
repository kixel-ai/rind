module
public import Rind.RsaLemmas
public import Rind.Aarch64.Abi
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.BnMulMontJoin
@[expose] public section

/-! The generic call rule gives the proof of aws-lc's Montgomery product its
entry state and turns the numbers it leaves in memory into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.AArch64 ArmPilot.Routine rind.abi rind.mont rind.aarch64.model
open rind.aarch64.bn (args seen words arr DispatchPre bn_mul_mont_sail)
open rind.spec hiding words
namespace rind.aarch64.montCall

/-- The number that some words make. -/
theorem value : ∀ {xs : List U64} {f : Nat → BitVec 64}, (∀ i (hi : i < xs.length), f i = xs[i].bv) →
    val f xs.length = wordsNat xs
  | [], _, _ => rfl
  | x :: xs, f, h => by
    rw [List.length_cons, val, gsum_succ, rsa.wordsNat_cons, h 0 (Nat.succ_pos _)]
    exact congrArg (x.val + 2 ^ 64 * ·) (value fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-- The number that a slice's words make. -/
theorem held {m : Mem} {p : Addr} {n k : Nat} {xs : Slice U64} (h : memoryBytes m p n = bytes xs)
    (len : xs.length = k) : val (words m p) k = wordsNat xs.val := by
  subst len
  exact value fun i hi => read_words h i hi

theorem product {z x y m : Slice U64} {n0 : U64} {d : CallDesc (Slice U64)} {rust : Result (Slice U64)}
    (sound : abi.Sound (d.words rust Mont.object))
    (operands : d.args = [(.x0, .refMut (bytes z)), (.x1, .ref (bytes x)), (.x2, .ref (bytes y)), (.x3, .ref (bytes m)),
      (.x4, .ref (bytes n0) 8), (.x5, .imm (BitVec.ofNat 64 m.length))])
    (stack : d.stack = 16 * m.length + 128)
    (hz : z.length = m.length) (hx : x.length = m.length) (hy : y.length = m.length)
    (hk : 2 ≤ m.length) (hw : m.length < 2 ^ 58) (inverse : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0) :
    rust ⦃ r => r.length = z.length ∧
      (wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * m.length) * wordsNat m.val →
        wordsNat r.val = holInverseMod (wordsNat m.val) (2 ^ (64 * m.length)) * (wordsNat x.val * wordsNat y.val) %
          wordsNat m.val) ⦄ := by
  refine sound _ fun s ⟨loaded, ⟨⟨regs, apart, shared⟩, align, _, _, below⟩, loads, stores⟩ => ?_
  have size {xs : Slice U64} (h : xs.length = m.length) : (bytes xs).length = 8 * m.length := by
    rw [slice_length, ← h]; simp
  let gpr : Reg → Addr := (s.cpu.x ·.index)
  let k := m.length
  have reads : refs d.args gpr = [arr (gpr .x1) k, arr (gpr .x2) k, arr (gpr .x3) k, arr (gpr .x4) 1] := by
    rw [operands]; simp [refs, arr, size hx, size hy, size rfl, k]
  have writes : refMuts d.args gpr = [arr (gpr .x0) k] := by
    rw [operands]; simp [refMuts, arr, size hz, k]
  have own : d.owned gpr s.cpu.sp = [⟨s.cpu.sp - BitVec.ofNat 64 (16 * k + 128), 16 * k + 128⟩, arr (gpr .x0) k] := by
    rw [Operands.owned, writes, stack]
  rw [own] at apart shared
  rw [reads] at shared
  rw [reads, writes] at below
  rw [operands] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨mx, -⟩, ⟨my, -⟩, ⟨mm, -⟩, ⟨mi, -⟩, count, -⟩ := regs
  have e : args (seen s (refs d.args gpr) (d.owned gpr s.cpu.sp)) =
      ⟨gpr .x0, gpr .x1, gpr .x2, gpr .x3, gpr .x4, s.cpu.sp, k⟩ := by
    refine congrArg (rind.aarch64.bn.Args.mk _ _ _ _ _ _) ?_
    change (s.cpu.x _).toNat = _
    rw [count, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have self (p : Addr) (n : Nat) : (⟨p, n⟩ : Region).Contains p n := by simp [Region.Contains]
  have fits {r : Region} (h : r ∈ [arr (gpr .x1) k, arr (gpr .x2) k, arr (gpr .x3) k, arr (gpr .x4) 1]) :
      r.base.toNat + r.len < 2 ^ 64 := below r (List.mem_append_left _ h)
  have clear {r : Region} (h : r ∈ [arr (gpr .x1) k, arr (gpr .x2) k, arr (gpr .x3) k, arr (gpr .x4) 1]) :
      Region.Disjoint ⟨s.cpu.sp - BitVec.ofNat 64 (16 * k + 128), 16 * k + 128⟩ r ∧ (arr (gpr .x0) k).Disjoint r :=
    ⟨(shared r h _ (.head _)).symm, (shared r h _ (.tail _ (.head _))).symm⟩
  have readable {p : Addr} {j : Nat} (h : arr p j ∈ [arr (gpr .x1) k, arr (gpr .x2) k, arr (gpr .x3) k, arr (gpr .x4) 1]) :
      InRegions (refs d.args gpr ++ d.owned gpr s.cpu.sp) p (8 * j) :=
    ⟨_, List.mem_append_left _ (reads ▸ h), self ..⟩
  have pre : DispatchPre (seen s (refs d.args gpr) (d.owned gpr s.cpu.sp)) := by
    rw [DispatchPre, e]
    exact {
      small := hk
      big := hw
      nowrap := fun four => by
        have fx := fits (.head _)
        have fm := fits (.tail _ (.tail _ (.head _)))
        simp only [arr] at fx fm
        simp only at four ⊢
        omega
      align := align
      stack := own ▸ ⟨_, .head _, self ..⟩
      output := own ▸ ⟨_, .tail _ (.head _), self ..⟩
      rx := readable (by simp)
      ry := readable (by simp)
      rm := readable (by simp)
      ri := readable (j := 1) (by simp)
      sep := (List.pairwise_cons.mp apart).1 _ (.head _)
      sx := clear (by simp)
      sy := clear (by simp)
      sm := clear (by simp)
      si := clear (by simp)
      inverse := by
        have low := read_words (xs := [n0]) (by simpa using mi) 0 (by simp)
        have low : Mem.read s.cpu.mem (gpr .x4) 8 = n0.bv := by simpa using low
        change (val (words s.cpu.mem (gpr .x3)) k * (Mem.read s.cpu.mem (gpr .x4) 8).toNat + 1) % 2 ^ 64 = 0
        rw [held mm rfl, low]
        exact inverse }
  have admits : Admits s.image (seen s (refs d.args gpr) (d.owned gpr s.cpu.sp)) :=
    ⟨rfl, fun p ⟨r, mem, at'⟩ => loads p ⟨r, by
      rcases List.mem_append.mp mem with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h, at'⟩, stores⟩
  obtain ⟨t, run, kept, out⟩ := bn_mul_mont_sail.1 s _ _ loaded admits pre
  rw [e] at kept out
  refine ⟨[], ⟨s.image, t⟩, run, ?_, fun r hr => ?_⟩
  · change Preserves (fun x => InRegions (d.owned gpr s.cpu.sp) x 1) s.cpu t
    rw [own]; exact kept
  change bytes r = contents _ (refMuts d.args gpr) at hr
  rw [writes, contents, List.flatMap_singleton] at hr
  have len : r.length = m.length := by
    have := congrArg List.length hr
    rw [slice_length] at this
    simp [memoryBytes, arr, k] at this
    omega
  refine ⟨len.trans hz.symm, fun small => ?_⟩
  have vx : val (words s.cpu.mem (gpr .x1)) k = _ := held mx hx
  have vy : val (words s.cpu.mem (gpr .x2)) k = _ := held my hy
  have vm : val (words s.cpu.mem (gpr .x3)) k = _ := held mm rfl
  have vr : val (words t.mem (gpr .x0)) k = _ := held hr.symm len
  rw [← vx, ← vy, ← vm] at small ⊢
  exact vr.symm.trans (out small)

theorem released : object release.mont.bn_mul_mont.body = Mont.object := by
  have words : (object release.mont.bn_mul_mont.body).emitted = Rind.AArch64.BnMulMont.code.map (·, []) := by
    decide +kernel
  unfold Mont.object
  exact congrArg Object.mk words

/-- `bn_mul_mont`, called as Rust calls it. -/
theorem mul_mont (z x y m : Slice U64) (n0 : U64) (hz : z.length = m.length) (hx : x.length = m.length)
    (hy : y.length = m.length) (hk : 2 ≤ m.length) (hw : m.length < 2 ^ 58)
    (inverse : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0) :
    low.aarch64.mont.mul_mont z x y m n0 ⦃ r => r.length = z.length ∧
      (wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * m.length) * wordsNat m.val →
        wordsNat r.val = holInverseMod (wordsNat m.val) (2 ^ (64 * m.length)) * (wordsNat x.val * wordsNat y.val) %
          wordsNat m.val) ⦄ :=
  product ((aapcs64_call.rsamont (.mulMont z x y m n0 (by omega) hz hx hy hk)).words released) rfl rfl hz hx hy hk hw inverse

end rind.aarch64.montCall
