module
public import Rind.X86_64.ChaCha20Poly1305AvxLoops
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open Rind.X86_64.ChaCha20Poly1305 SealAvx2

/-!
# The AVX2 seal's inner loop

The branch targets the middle of a column round. Carry the run from
the header to the next complete double round as a hypothesis, so the
invariant only ever describes whole rounds. The count is tested twice,
first after the decrement and again after starting the next column.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

/-- The generated loop, including the alignment directive and the re-test. -/
def sealLoop : Prog I :=
  .loop (seqs [.block align32, .block mainLoopRoundsEntry,
    .ite (.vg .e) (.block []) (seqs [.block mainLoopRounds, .block testqRcxRcx])]) (.vg .ne)

private def innerLoops (inside : Bool) : Prog I → List (Prog I)
  | .seq a b | .ite _ a b => innerLoops inside a ++ innerLoops inside b
  | .loop body c => if inside then [.loop body c] else innerLoops true body
  | _ => []

/-- Check the loop control as well as the blocks against the two generated programs. -/
example : (innerLoops false sealAvx2).head? = some sealLoop ∧
    (innerLoops false openAvx2).head? = some (.loop (.block OpenAvx2.mainLoopRounds) (.vg .ne)) := ⟨rfl, rfl⟩

/-- After `j` rounds and `n` hashes, with `m` rounds still to go. -/
private structure Done (s : S) (r0 r1 : Addr) (a j n m : Nat) (t : S) : Prop where
  frame : AvxFrame s j t
  keep : ∀ r ∉ Reg.rcx :: .rdi :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  ptr : t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * n)
  count : t.vg.gpr .rcx = BitVec.ofNat 64 m
  acc : Acc t (hashed s (s.vg.gpr .rdi) r0 r1 a n)

private theorem advance (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (hm : MasksY s.vg) (hs : SpillY s.vg)
    (a j n m : Nat) (t : S) (h : Done s r0 r1 a j n (m + 1) t) (hm' : m < 10)
    (read : ∀ i, n ≤ i → i < n + 3 → Input s.vg (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i))) :
    ∃ u tr, execBlock I (mainCode true) t = some (u, tr) ∧
      u.vg.zf = some (decide (m = 0)) ∧ Done s r0 r1 a (j + 1) (n + 3) m u := by
  obtain ⟨v, tr, ev, ac, ptr, fv⟩ := h.frame.triple true kp r0 r1 k hr0 hr1 hm hs _ _ _ h.acc h.ptr read
  have cnt : v.vg.gpr .rcx - 1 = BitVec.ofNat 64 m := by
    rw [fv.gpr _ (by decide), h.count, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  let u : S := { v with vg := decR v.vg .rcx }
  have bp : u.vg.gpr .rbp = t.vg.gpr .rbp := fv.gpr .rbp (by decide)
  refine ⟨_, tr, ev, ?_, h.frame.advance u bp, ?_, ?_, cnt, ⟨ac.lt, ac.mod⟩⟩
  · change some (v.vg.gpr .rcx - 1 == 0) = _
    rw [cnt, beq_toNat]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
    rfl
  · intro r hr
    rw [List.mem_cons, not_or] at hr
    change (decR v.vg .rcx).gpr r = _
    rw [gpr_decR, ite_eq_right hr.1, fv.gpr r hr.2]
    exact h.keep _ (by rwa [List.mem_cons, not_or])
  · change v.vg.gpr .rdi = t.vg.gpr .rdi + 48#64 at ptr
    change v.vg.gpr .rdi = _
    rw [ptr, h.ptr, add_ofNat, Nat.mul_add]

private theorem finish (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (hm : MasksY s.vg) (hs : SpillY s.vg)
    (a total : Nat) (read : ∀ i < total, Input s.vg (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i)))
    (m j n : Nat) (hj : j + m = 10) (hn : n + 3 * m = total)
    (v t : S) (tr : List Leak) (entry : execBlock I mainLoopRoundsEntry v = some (t, tr))
    (flag : t.vg.zf = some (decide (m = 0))) (h : Done s r0 r1 a j n m t) :
    ∃ u w, Exec I sealLoop v w u ∧ Done s r0 r1 a 10 total 0 u := by
  induction m generalizing j n v t tr with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at hj hn
    subst j n
    have al : execBlock I align32 v = some (v, []) := rfl
    have e : I.eval (.vg .e) t = some true := flag
    have ne : I.eval (.vg .ne) t = some false := by rw [eval_ne, flag]; rfl
    exact ⟨t, _, Exec.loopExit (Exec.seq (Exec.block al)
      (Exec.seq (Exec.block entry) (Exec.iteT e (Exec.block rfl)))) ne, h⟩
  | succ m ih =>
    obtain ⟨u, _, eu, z, hu⟩ := advance s kp r0 r1 k hr0 hr1 hm hs a j n m t h (by omega)
      (fun i _ hi => read i (by omega))
    obtain ⟨w, _, _, ew, ex⟩ := cut (a := mainLoopRounds ++ testqRcxRcx) (b := mainLoopRoundsEntry) eu
    obtain ⟨b, _, _, eb, test⟩ := cut ew
    have i : Input s.vg (t.vg.gpr .rdi) := by rw [h.ptr]; exact read n (by omega)
    obtain ⟨mt, st⟩ := h.frame.masks hm hs
    have rcx := (sealAvx2_prefix_keep t kp r0 r1 (h.frame.key k) hr0 hr1 _ h.acc mt st (h.frame.input i) eb .rcx (by decide)).trans h.count
    have go : I.eval (.vg .ne) w = some true := by
      let c := b.vg.gpr .rcx
      have eq : execBlock I testqRcxRcx b = some ({ b with vg := arithFlags b.vg (c &&& c) false false }, []) := rfl
      rw [eq] at test
      cases test
      change some (!(b.vg.gpr .rcx &&& b.vg.gpr .rcx == 0)) = _
      rw [BitVec.and_self, rcx, beq_toNat]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ 64)]
      simp
    obtain ⟨out, _, run, result⟩ := ih (j + 1) (n + 3) (by omega) (by omega) w u _ ex z hu
    have al : execBlock I align32 v = some (v, []) := rfl
    have e : I.eval (.vg .e) t = some false := flag
    exact ⟨out, _, Exec.loopNext (Exec.seq (Exec.block al)
      (Exec.seq (Exec.block entry) (Exec.iteF e (Exec.seq (Exec.block eb) (Exec.block test))))) go run, result⟩

/-- On the outer back edge the loop reaches the header through a compare
of the remaining length. The next nine vector instructions ignore the
flags and the following add overwrites them. -/
private theorem entry_flags (s : S) :
    execBlock I (testqRcxRcx ++ mainLoopRoundsEntry) s = execBlock I (cmpq512Rbx ++ mainLoopRoundsEntry) s := by
  have pre : execBlock I (testqRcxRcx ++ mainLoopRoundsEntry.take 10) s =
      execBlock I (cmpq512Rbx ++ mainLoopRoundsEntry.take 10) s := rfl
  rw [← List.take_append_drop 10 mainLoopRoundsEntry, ← List.append_assoc testqRcxRcx, ← List.append_assoc cmpq512Rbx,
    execBlock_append, execBlock_append (a := cmpq512Rbx ++ _), pre]

/-- What the seal's ten double rounds leave at feed-forward. -/
structure SealResult (s : S) (r0 r1 : Addr) (a bytes : Nat) (t : S) : Prop where
  vec : t = mix t (vectors s 10)
  keep : ∀ r ∉ Reg.rcx :: .rdi :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  ptr : t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 bytes
  count : t.vg.gpr .rcx = 0
  acc : Acc t (padBlocks (r0.toNat + 2 ^ 64 * r1.toNat) a (bytesAt s.vg.mem (s.vg.gpr .rdi) bytes))

private theorem greater (r : Addr) :
    (!(r - 512 == 0) && (r - 512).msb == subOverflow r 512 (r - 512)) = decide (512 < r.toInt) := by
  have hr := r.isLt
  have signs (x y : Bool) : (y == (x != false && y != x)) = (!x && !y) := by cases x <;> cases y <;> rfl
  rw [subOverflow, show (512 : Addr).msb = false from rfl, signs, sub_beq_zero, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub,
    decide_eq_true_iff, decide_eq_false_iff_not, show (512 : Addr).toNat = 512 from rfl]
  split <;> omega

/-- The later batches start at the top of a column and hash 30 blocks.
The outer loop tests the length between the first 41 instructions and
the header. This run supplies the state at that test as well. -/
theorem sealAvx2_main_loop (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : MasksY s.vg) (hs : SpillY s.vg) (count : s.vg.gpr .rcx = 10)
    (read : ∀ i < 30, Input s.vg (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i))) :
    ∃ v u tr w, Exec I (seqs [.block mainLoopRounds, .block cmpq512Rbx]) s tr v ∧
      v.vg.gpr .rbx = s.vg.gpr .rbx ∧ I.eval .g v = some (decide (512 < (s.vg.gpr .rbx).toInt)) ∧
      Exec I sealLoop v w u ∧ SealResult s r0 r1 a 480 u := by
  have init : Done s r0 r1 a 0 0 10 s := ⟨⟨rfl, rfl⟩, fun _ _ => rfl,
    (BitVec.add_zero _).symm, count, by simpa [hashed, bytesAt] using acc⟩
  obtain ⟨t, _, et, z, ht⟩ := advance s kp r0 r1 k hr0 hr1 hm hs a 0 0 9 s init (by decide)
    (fun i _ hi => read i (by omega))
  unfold mainCode at et
  simp only [↓reduceIte, List.append_assoc] at et
  obtain ⟨b, _, _, eb, rest⟩ := cut et
  rw [entry_flags] at rest
  obtain ⟨v, _, _, cmp, entry⟩ := cut rest
  obtain ⟨u, w, eu, hu⟩ := finish s kp r0 r1 k hr0 hr1 hm hs a 30 read 9 1 3 rfl rfl v t _ entry z ht
  have i : Input s.vg (s.vg.gpr .rdi) := by simpa using read 0 (by decide)
  have len := sealAvx2_prefix_keep s kp r0 r1 k hr0 hr1 a acc hm hs i eb .rbx (by decide)
  let r := b.vg.gpr .rbx
  have c : execBlock I cmpq512Rbx b =
      some ({ b with vg := arithFlags b.vg (r - 512) (r.toNat < 512) (subOverflow r 512 (r - 512)) }, []) := rfl
  rw [c] at cmp
  cases cmp
  refine ⟨_, u, _, w, Exec.seq (Exec.block eb) (Exec.block c), len, ?_, eu, hu.frame.vec, hu.keep,
    hu.ptr, hu.count, hu.acc⟩
  rw [← len]
  exact congrArg some (greater r)

/-- The first batch starts just after the 21 setup instructions. It hashes
26 blocks, none in the first double round, two in the next and three in
each of the last eight. -/
theorem sealAvx2_init_loop (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : MasksY s.vg) (hs : SpillY s.vg)
    (read : ∀ i < 26, Input s.vg (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i))) :
    ∃ u tr, Exec I (.seq (.block (initRounds_6.drop 21)) sealLoop) s tr u ∧ SealResult s r0 r1 a 416 u := by
  let first := col4Avx2.take 41 ++ [.vg (.alu .sub .rdi (.imm 16)), .vg (.mov .rcx (.imm 9))]
  let t : S := { s with vg := half4OutY diagV (half4OutY colV s.vg) }
  have et := execBlock_append_of (col4Avx2_eq s hm hs)
    (diag4Avx2_eq { s with vg := half4OutY colV s.vg } (masksY_half4OutY _ _ hm hs) (spillY_half4OutY _ _ hs))
  have f : AvxFrame s 1 t := ⟨rfl, rfl⟩
  obtain ⟨mt, st⟩ := f.masks hm hs
  have i : Input s.vg (t.vg.gpr .rdi) := by simpa [t] using read 0 (by decide)
  have j : Input s.vg (t.vg.gpr .rdi + 16#64) := read 1 (by decide)
  obtain ⟨v, _, ev, ac, ptr, cnt, fv⟩ := sealAvx2_first_round t kp r0 r1 (f.key k) hr0 hr1 a
    ⟨acc.lt, acc.mod⟩ mt st (f.input i) (f.input j)
  obtain ⟨b, _, _, eb, entry⟩ := cut (a := first) (b := mainLoopRoundsEntry) ev
  let u : S := { v with vg := decR v.vg .rcx }
  let w := mix u { t with vg := half4OutY diagV (half4OutY colV t.vg) }
  have flag : w.vg.zf = some (decide (8 = 0)) := by
    change some (v.vg.gpr .rcx - 1 == 0) = _
    rw [cnt]
    rfl
  have done : Done s r0 r1 a 2 2 8 w := by
    refine ⟨f.advance u (fv.gpr _ (by decide)), ?_, ptr, ?_, ac.lt, ?_⟩
    · intro r hr
      have ne : r ≠ .rcx := fun e => hr (by simp [e])
      change (decR v.vg .rcx).gpr r = _
      rw [gpr_decR, ite_eq_right ne, fv.gpr _ hr]
      rfl
    · change v.vg.gpr .rcx - 1 = _
      rw [cnt]
      rfl
    · have ha : a ≡ hashed s (s.vg.gpr .rdi) r0 r1 a 0 [MOD p] := by
        simp [hashed, bytesAt, Nat.ModEq]
      have x : t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * 0) := (BitVec.add_zero _).symm
      exact ac.mod.trans (f.next j (n := 1) rfl (f.next i x ha))
  obtain ⟨out, _, run, result⟩ := finish s kp r0 r1 k hr0 hr1 hm hs a 26 read 8 2 2 rfl rfl b w _ entry flag done
  have code : initRounds_6.drop 21 = (col4Avx2 ++ diag4Avx2) ++ first := rfl
  rw [code]
  exact ⟨out, _, Exec.seq (Exec.block (execBlock_append_of et eb)) run, result.frame.vec, result.keep,
    result.ptr, result.count, result.acc⟩

end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.sealAvx2_init_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.sealAvx2_init_loop

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.sealAvx2_main_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.sealAvx2_main_loop
