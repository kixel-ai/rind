module
public import Rind.X86_64.ChaCha20Poly1305AvxTail
public import Rind.X86_64.ChaCha20Poly1305SseTail
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305 OpenAvx2
open Rind.X86_64.PolyHashAd (addAt)

namespace rind.x86_64.chacha20poly1305asm.Interleave.AvxTail

/-- Open adds a third hash to each of the first four rounds. -/
def openBody : Prog I := seqs [.block cmpq4Rcx,
  .ite .ge (.block []) (.block tail512RoundsAndX2hash),
  .block tail512RoundsAndX1hash, .block tail512RoundsAndX1hash_1]

private def cmp (g : State) (limit : Addr) : State :=
  let n := g.gpr .rcx
  arithFlags g (n - limit) (n.toNat < limit.toNat) (subOverflow n limit (n - limit))

private def openInv (s : S) (r0 r1 : Addr) (a j : Nat) (t : S) :=
  Inv false s r0 r1 a j (2 * j + min j 4) t ∧ t.vg.gpr .rcx = BitVec.ofNat 64 j

private theorem openStep {s : S} {r0 r1 : Addr} (k : Setup false s r0 r1 24)
    (a j : Nat) (t : S) (h : openInv s r0 r1 a j t) (hj : j < 10) :
    ∃ u w, Exec I openBody t w u ∧ I.eval (.vg .ne) u = some (decide (j + 1 < 10)) ∧
      openInv s r0 r1 a (j + 1) u := by
  let v : S := { t with vg := cmp t.vg 4 }
  have test : execBlock I cmpq4Rcx t = some (v, []) := rfl
  have ge : I.eval .ge v = some (decide (4 ≤ j)) := by
    let x := t.vg.gpr .rcx
    change some ((x - 4).msb == subOverflow x 4 (x - 4)) = _
    unfold x
    rw [h.2]
    exact (by decide +kernel : ∀ i : Fin 10, let y := BitVec.ofNat 64 i.val
      some ((y - 4).msb == subOverflow y 4 (y - 4)) = some (decide (4 ≤ i.val))) ⟨j, hj⟩
  have hv : Inv false s r0 r1 a j (2 * j + min j 4) v := h.1.flags v rfl
  have opt : ∃ u w, Exec I (.ite .ge (.block []) (.block tail512RoundsAndX2hash)) v w u ∧
      Inv false s r0 r1 a j (2 * j + min (j + 1) 4) u ∧ u.vg.gpr .rcx = BitVec.ofNat 64 j := by
    by_cases skip : 4 ≤ j
    · rw [min_eq_right skip] at hv
      rw [min_eq_right (by omega : 4 ≤ j + 1)]
      exact ⟨v, _, Exec.iteT (by simpa [skip] using ge) (Exec.block rfl), hv, h.2⟩
    · obtain ⟨u, _, e, hu, cnt, _⟩ := one k hv (by omega)
      rw [show 2 * j + min (j + 1) 4 = 2 * j + min j 4 + 1 by omega]
      exact ⟨u, _, Exec.iteF (by simpa [skip] using ge) e, hu, cnt.trans h.2⟩
  obtain ⟨u, _, eu, hu, cnt⟩ := opt
  obtain ⟨z, _, ez, hz, cz, _⟩ := pair k hu (by omega)
  have idx : z.vg.gpr .rcx = BitVec.ofNat 64 (j + 1) := by rw [cz, cnt, BitVec.ofNat_add]; rfl
  let out : S := { z with vg := cmp z.vg 10 }
  have last : execBlock I tail512RoundsAndX1hash_1 z = some (out, []) := rfl
  refine ⟨out, _, Exec.seq (Exec.block test) (Exec.seq eu (Exec.seq ez (Exec.block last))), ?_, ?_, idx⟩
  · rw [eval_ne]
    change (some (z.vg.gpr .rcx - 10#64 == 0)).map (!·) = _
    rw [idx, sub_beq_zero]
    simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)]
    congr 1
    by_cases e : j + 1 < 10 <;> simp [e] <;> omega
  · rw [show 2 * (j + 1) + min (j + 1) 4 = 2 * j + min (j + 1) 4 + 2 by omega]
    exact hz.flags out rfl

/-- The fused loop leaves the tag accumulator over the first 384 bytes. -/
theorem open_rounds {s : S} {r0 r1 : Addr} {a : Nat} (k : Setup false s r0 r1 24)
    (acc : Acc s a) (zero : s.vg.gpr .rcx = 0) :
    ∃ u w, Exec I (.loop openBody (.vg .ne)) s w u ∧ Inv false s r0 r1 a 10 24 u ∧ u.vg.gpr .rcx = 10 :=
  loop_exists (openInv s r0 r1 a) 10 (openStep k a) 9 0 s rfl ⟨initial false r0 r1 acc, zero⟩



/-- A zero count skips the hash loop, including for lengths 385 through 399. -/
def rest : Prog I := seqs [.block tail512Hash, .ite (.vg .e) (.block [])
  (.loop (seqs [.block tail512Hash_1, .block tail512Hash]) (.vg .ne))]

private def test (v : S) : S :=
  let x := v.vg.gpr .rcx
  { v with vg := arithFlags v.vg (x &&& x) false false }

private theorem test_ok (v : S) (m : Nat) (hm : m ≤ 8) (cnt : v.vg.gpr .rcx = BitVec.ofNat 64 (16 * m)) :
    execBlock I tail512Hash v = some (test v, []) ∧ (test v).vg.zf = some (decide (m = 0)) := by
  refine ⟨rfl, ?_⟩
  change some ((v.vg.gpr .rcx &&& v.vg.gpr .rcx) == 0) = _
  rw [cnt, BitVec.and_self, beq_toNat]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * m < 2 ^ 64)]
  simp

private theorem remaining {s : S} {r0 r1 : Addr} {a n : Nat} (k : Setup false s r0 r1 n)
    (hi : n ≤ 32) (m j : Nat) (eq : j + m = n) (lo : 24 ≤ j) (t : S) (h : Inv false s r0 r1 a 10 j t)
    (count : t.vg.gpr .rcx = BitVec.ofNat 64 (16 * m)) :
    ∃ u w, Exec I rest t w u ∧ Inv false s r0 r1 a 10 n u ∧ u.vg.gpr .rcx = 0 := by
  obtain ⟨e, z⟩ := test_ok t m (by omega) count
  have ht : Inv false s r0 r1 a 10 j (test t) := h.flags (test t) rfl
  cases m with
  | zero =>
    rw [Nat.add_zero] at eq
    subst j
    exact ⟨_, _, Exec.seq (Exec.block e) (Exec.iteT z (Exec.block rfl)), ht, count⟩
  | succ num =>
    let inv := fun i t => Inv false s r0 r1 a 10 i t ∧ j ≤ i ∧
      t.vg.gpr .rcx = BitVec.ofNat 64 (16 * (n - i))
    have step : ∀ i t, inv i t → i < n → ∃ u w, Exec I (seqs [.block tail512Hash_1, .block tail512Hash]) t w u ∧
        I.eval (.vg .ne) u = some (decide (i + 1 < n)) ∧ inv (i + 1) u := by
      rintro i v ⟨hv, ji, cv⟩ lt
      have input : Input s.vg (v.vg.gpr .r8) := by
        rw [show v.vg.gpr .r8 = _ from hv.ptr]
        exact k.read i lt
      have addr : v.vg.ea (m .r8 0) = v.vg.gpr .r8 := by simp [State.ea, m]
      obtain ⟨l, r⟩ := (hv.frame.input input).loads (Frame.refl v _) addr
      obtain ⟨y, ey, ay, _, f⟩ := hash_ok polyMulx_multiplies v (m .r8 0) (by decide) (by decide) l r _ _ _
        (hv.frame.key k.key) k.hr0 k.hr1 _ hv.acc
      rw [addr] at ay
      have ac := ay.mod.trans (hv.frame.next input hv.ptr (Nat.ModEq.refl _))
      let x := y.vg.gpr .rcx
      let g := y.vg.setReg .r8 (y.vg.gpr .r8 + 16#64)
      let out : S := { y with vg := (arithFlags g (x - 16) (x.toNat < 16)
        (subOverflow x 16 (x - 16))).setReg .rcx (x - 16) }
      have tail : execBlock I [.lea .r8 (m .r8 16), .vg (.alu .sub .rcx (.imm 16))] y = some (out, []) := rfl
      have split : Split .regs tail512Hash_1 tail512Hash_1 [] := ⟨rfl, rfl, rfl⟩
      obtain ⟨_, run⟩ := split.exec (execBlock_append_of ey tail)
        (show execBlock I [] v = some (v, []) from rfl) (fun _ _ => trivial)
      have ptr : out.vg.gpr .r8 = s.vg.gpr (cursor false) + BitVec.ofNat 64 (16 * (i + 1)) := by
        change y.vg.gpr .r8 + 16#64 = _
        rw [f.gpr .r8 (by decide), show v.vg.gpr .r8 = _ from hv.ptr, add_ofNat, Nat.mul_succ]
      have ho : Inv false s r0 r1 a 10 (i + 1) (mix out v) := by
        refine ⟨⟨?_, (f.gpr .rbp (by decide)).trans hv.frame.bp⟩, ?_, ptr, ⟨ay.lt, ac⟩⟩
        · change mix out v = mix out (vectors s 10)
          rw [hv.frame.vec]
          rfl
        · intro r hr
          have ne := hr
          rw [List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or] at ne
          change out.vg.gpr r = _
          simp only [out, g, arithFlags, gpr_setFlags, gpr_setReg, ne.1, ne.2.1, ↓reduceIte,
            f.gpr r ne.2.2.2, hv.keep r hr]
      have c : (mix out v).vg.gpr .rcx = BitVec.ofNat 64 (16 * (n - (i + 1))) := by
        change y.vg.gpr .rcx - 16#64 = _
        rw [f.gpr .rcx (by decide), cv, show n - i = n - (i + 1) + 1 by omega, Nat.mul_succ, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      obtain ⟨check, zero⟩ := test_ok _ _ (by omega) c
      refine ⟨_, _, Exec.seq (Exec.block run) (Exec.block check), ?_, ho.flags (test (mix out v)) rfl, by omega, c⟩
      rw [eval_ne, zero]
      by_cases done : i + 1 = n
      · simp [done]
      · simp [show i + 1 < n by omega, show n - (i + 1) ≠ 0 by omega]
    have init : inv j (test t) := ⟨ht, le_rfl, by rw [show n - j = num + 1 by omega]; exact count⟩
    obtain ⟨out, _, eout, hout, _, c⟩ := loop_exists inv n step num j (test t) (by omega) init
    exact ⟨out, _, Exec.seq (Exec.block e) (Exec.iteF (show I.eval (.vg .e) (test t) = some false from z) eout), hout, by simpa using c⟩

/-- Open authenticates the whole-block prefix of the tail before any XOR store. -/
theorem open_correct {s : S} {r0 r1 : Addr} {a : Nat}
    (k : Setup false s r0 r1 ((s.vg.gpr .rbx).toNat / 16))
    (acc : Acc s a) (zero : s.vg.gpr .rcx = 0) (lo : 384 < (s.vg.gpr .rbx).toNat)
    (hi : (s.vg.gpr .rbx).toNat ≤ 512) :
    ∃ u w, Exec I (seqs [.loop openBody (.vg .ne), .block tail512RoundsAndX1hash_2, rest]) s w u ∧
      Inv false s r0 r1 a 10 ((s.vg.gpr .rbx).toNat / 16) u ∧ u.vg.gpr .rcx = 0 := by
  have k' : Setup false s r0 r1 24 := { k with read := fun i h => k.read i (by omega) }
  obtain ⟨v, _, ev, hv, _⟩ := open_rounds k' acc zero
  let len := v.vg.gpr .rbx
  let x := len - 384#64
  let y := x &&& (-16#64)
  let g := (arithFlags (v.vg.setReg .rcx len) x (len.toNat < 384) (subOverflow len 384 x)).setReg .rcx x
  let u : S := { v with vg := (arithFlags g y false false).setReg .rcx y }
  have e : execBlock I tail512RoundsAndX1hash_2 v = some (u, []) := rfl
  have hu : Inv false s r0 r1 a 10 24 u := by
    refine ⟨⟨?_, hv.frame.bp⟩, ?_, hv.ptr, ⟨hv.acc.lt, hv.acc.mod⟩⟩
    · change mix u v = mix u (vectors s 10)
      rw [hv.frame.vec]
      rfl
    · intro r hr
      have ne : r ≠ .rcx := fun eq => hr (by simp [eq])
      simp only [u, g, arithFlags, gpr_setFlags, gpr_setReg, ne, ↓reduceIte, hv.keep r hr]
  let n := (s.vg.gpr .rbx).toNat / 16
  have cnt : u.vg.gpr .rcx = BitVec.ofNat 64 (16 * (n - 24)) := by
    change x &&& (-16#64) = _
    rw [SseTail.round_down]
    have a : x.toNat = (s.vg.gpr .rbx).toNat - 384 := by
      unfold x len
      rw [hv.keep .rbx (by decide), BitVec.toNat_sub_of_le (show (384#64).toNat ≤ (s.vg.gpr .rbx).toNat from Nat.le_of_lt lo)]
      rfl
    rw [a, show ((s.vg.gpr .rbx).toNat - 384) / 16 = n - 24 by unfold n; omega]
  obtain ⟨out, _, run, result⟩ := remaining k (by omega) (n - 24) 24 (by unfold n; omega) (by decide) u hu cnt
  exact ⟨out, _, Exec.seq ev (Exec.seq (Exec.block e) run), result⟩

end rind.x86_64.chacha20poly1305asm.Interleave.AvxTail

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.AvxTail.open_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.AvxTail.open_correct
