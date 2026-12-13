module
public import Rind.X86_64.ChaCha20Poly1305Indexed
public import Rind.X86_64.ChaCha20Poly1305OpenTail
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305 OpenAvx2
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# The 256- and 384-byte AVX2 open tails

The loops swap RSI and RBX, using RBX as a running ciphertext pointer.
Both hash an optional block with MULX in the first b rounds. The wider
loop also hashes one block per round with MUL. Neither spills.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor

inductive Tail | a256 | a384

def width : Tail → Width
  | .a256 => .a256
  | .a384 => .a384

def fused : Tail → List Ins
  | .a256 => tail256Rounds
  | .a384 => tail384RoundsAndX1hash

def body (d : Tail) : Prog I :=
  seqs [.block cmpqRcxR8, .ite (.vg .ae) (.block []) (.block tail256RoundsAndX1hash),
    .block (fused d), .block tail256Rounds_1]

example : Indexed.loops openAvx2 =
    [AvxTail.openBody, body .a384, body .a256, Indexed.body .a128].map (fun p => .loop p (.vg .ne)) := rfl

/-- Include the unused diagonal in the 256-byte case and reverse the 384-byte sweep. -/
def round : Tail → State → State
  | .a256 => fun g => Group.apply (halfOutY diagV (Small.round .a256 g)) .third
  | .a384 => fun g =>
    let gs := [Group.third, .second, .first]
    sweep (halfOutY diagV) gs (sweep (halfOutY colV) gs g)

def vec (d : Tail) (s : S) (j : Nat) : S := { s with vg := (round d)^[j] s.vg }

theorem vec_novec (d : Tail) (s : S) (j : Nat) : novec (vec d s j).vg = novec s.vg := by
  have once (g : State) : novec (round d g) = novec g := by
    cases d <;> simp only [round, Small.round, groups, sweep, List.foldl_cons, List.foldl_nil,
      Group.apply, novec_halfOutY]
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold vec
    rw [Function.iterate_succ_apply', once]
    exact ih

def base : Tail → Nat → Nat
  | .a256 => fun _ => 0
  | .a384 => id

structure Inv (d : Tail) (s : S) (r0 r1 : Addr) (a j n : Nat) (t : S) : Prop where
  state : t = mix t (vec d s j)
  keep : ∀ r ∉ Reg.r8 :: .rbx :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  ptr : t.vg.gpr .rbx = s.vg.gpr .rbx + BitVec.ofNat 64 (16 * n)
  off : t.vg.gpr .r8 = BitVec.ofNat 64 j
  acc : Acc t (hashed s (s.vg.gpr .rbx) r0 r1 a n)

variable {d : Tail} {s t : S} {r0 r1 : Addr} {a b j n total : Nat}

private theorem mask (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 total) (h : Inv d s r0 r1 a j n t) :
    MasksY t.vg := by
  have hm : MasksY s.vg := by cases d <;> exact k.mask
  have eq : MasksY (novec (vec d s j).vg) := by
    rw [vec_novec]
    exact ⟨hm.ld8, hm.ld16⟩
  rw [h.state]
  exact ⟨eq.ld8, eq.ld16⟩

private theorem advance (h : Inv d s r0 r1 a j n t) (u : S) :
    mix u { t with vg := round d t.vg } = mix u (vec d s (j + 1)) := by
  rw [h.state]
  unfold vec
  rw [Function.iterate_succ_apply']
  cases d <;> rfl

private theorem one (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 total)
    (h : Inv d s r0 r1 a j n t) (lt : n < total)
    {code : List Ins} {trace : Addr → List Leak} (M : Multiplies code trace)
    (split : Split .regs (addAt (m .rbx 0) ++ code) (addAt (m .rbx 0) ++ code) []) :
    ∃ u w, execBlock I (addAt (m .rbx 0) ++ code ++ [.lea .rbx (m .rbx 16)]) t = some (u, w) ∧
      Inv d s r0 r1 a j (n + 1) u := by
  obtain ⟨v, _, e, ac, f, hv⟩ := hash (vec_novec d s j) k h.state (h.keep _ (by decide)) h.acc lt M
    (m .rbx 0) (by decide) (by decide) (by simp [State.ea, m, h.ptr]) split
  let u := { v with vg := v.vg.setReg .rbx (v.vg.gpr .rbx + 16#64) }
  have lea : execBlock I [.lea .rbx (m .rbx 16)] v = some (u, []) := rfl
  refine ⟨u, _, execBlock_append_of e lea, ?_, ?_, ?_, (f.gpr _ (by decide)).trans h.off, ⟨ac.lt, ac.mod⟩⟩
  · change mix u v = _
    rw [hv]; rfl
  · intro r hr
    have ne := hr
    rw [List.mem_cons, List.mem_cons, not_or, not_or] at ne
    simp only [u, gpr_setReg, ne.2.1, ↓reduceIte, f.gpr _ ne.2.2, h.keep _ hr]
  · change v.vg.gpr .rbx + 16#64 = _
    rw [f.gpr _ (by decide), h.ptr, add_ofNat, Nat.mul_succ]

private theorem inc {i : Nat} (h : Inv d s r0 r1 a j n t) (u : S) (hu : Inv d s r0 r1 a j i u) :
    Inv d s r0 r1 a (j + 1) i
      (mix { u with vg := incCount u.vg } { t with vg := round d t.vg }) := by
  refine ⟨advance h _, ?_, hu.ptr, ?_, ⟨hu.acc.lt, hu.acc.mod⟩⟩
  · intro r hr
    have ne : r ≠ .r8 := fun e => hr (by simp [e])
    change (incCount u.vg).gpr r = _
    simp only [incCount, gpr_setReg, ne, ↓reduceIte, gpr_arithFlags, hu.keep _ hr]
  · change u.vg.gpr .r8 + 1 = _
    rw [hu.off, BitVec.ofNat_add]; rfl

private theorem run (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 total)
    (h : Inv d s r0 r1 a j (base d j + n) t) (lt : base d (j + 1) + n ≤ total) :
    ∃ u w, execBlock I (fused d) t = some (u, w) ∧ Inv d s r0 r1 a (j + 1) (base d (j + 1) + n) u := by
  have hm := mask k h
  cases d
  · obtain ⟨_, e⟩ := openAvx2_tail256_eq t hm
    exact ⟨_, _, e, inc h t h⟩
  · simp only [base, id_eq] at h lt ⊢
    obtain ⟨v, _, e, hv⟩ := one k h (by omega) mul_multiplies ⟨rfl, rfl, rfl⟩
    have ei : execBlock I [.inc .r8] v = some ({ v with vg := incCount v.vg }, []) := rfl
    have scalar := execBlock_append_of e ei
    rw [List.append_assoc (addAt (m .rbx 0) ++ mul)] at scalar
    obtain ⟨_, ex⟩ := openAvx2_tail384.avx2_tail scalar hm
    rw [show j + 1 + n = j + n + 1 by omega]
    exact ⟨_, _, ex, inc h v hv⟩

private def cmp (g : State) (y : Addr) :=
  let x := g.gpr .r8
  arithFlags g (x - y) (x.toNat < y.toNat) (subOverflow x y (x - y))

private theorem flags (h : Inv d s r0 r1 a j n t) (x : Addr) : Inv d s r0 r1 a j n { t with vg := cmp t.vg x } := by
  refine ⟨?_, h.keep, h.ptr, h.off, ⟨h.acc.lt, h.acc.mod⟩⟩
  rw [h.state]; rfl

private theorem step (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 total)
    (hb : b ≤ 10) (enough : base d 10 + b ≤ total) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b)
    (h : Inv d s r0 r1 a j (base d j + min j b) t) (hj : j < 10) :
    ∃ u w, Exec I (body d) t w u ∧ I.eval (.vg .ne) u = some (decide (j + 1 < 10)) ∧
      Inv d s r0 r1 a (j + 1) (base d (j + 1) + min (j + 1) b) u := by
  let v := { t with vg := cmp t.vg (t.vg.gpr .rcx) }
  have ec : execBlock I cmpqRcxR8 t = some (v, []) := rfl
  have flag : I.eval (.vg .ae) v = some (decide (b ≤ j)) := by
    change some (!decide ((t.vg.gpr .r8).toNat < (t.vg.gpr .rcx).toNat)) = _
    rw [h.off, h.keep _ (by decide), cnt]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    by_cases e : j < b <;> simp [e, show b ≤ j ↔ ¬ j < b by omega]
  have bound : base d j ≤ base d 10 ∧ base d (j + 1) ≤ base d 10 := by
    cases d <;> simp only [base, id_eq] <;> omega
  have hv := flags h (t.vg.gpr .rcx)
  have opt : ∃ u w, Exec I (.ite (.vg .ae) (.block []) (.block tail256RoundsAndX1hash)) v w u ∧
      Inv d s r0 r1 a j (base d j + min (j + 1) b) u := by
    by_cases done : b ≤ j
    · rw [min_eq_right done] at hv
      rw [min_eq_right (by omega : b ≤ j + 1)]
      exact ⟨v, _, Exec.iteT (by simpa [done] using flag) (Exec.block rfl), hv⟩
    · obtain ⟨u, _, e, hu⟩ := one k hv (by omega) polyMulx_multiplies ⟨rfl, rfl, rfl⟩
      rw [show base d j + min (j + 1) b = base d j + min j b + 1 by omega]
      exact ⟨u, _, Exec.iteF (by simpa [done] using flag) (Exec.block e), hu⟩
  obtain ⟨u, _, eo, hu⟩ := opt
  obtain ⟨z, _, ez, hz⟩ := run k hu (by omega)
  let out := { z with vg := cmp z.vg 10 }
  have endRun : execBlock I tail256Rounds_1 z = some (out, []) := rfl
  refine ⟨out, _, Exec.seq (Exec.block ec) (Exec.seq eo (Exec.seq (Exec.block ez) (Exec.block endRun))),
    ?_, flags hz 10⟩
  rw [eval_ne]
  change (some (z.vg.gpr .r8 - 10#64 == 0)).map (!·) = _
  rw [hz.off, sub_beq_zero]
  simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)]
  by_cases e : j + 1 < 10 <;> simp [e] <;> omega

/-- Ten double rounds with b optional hashes and, for 384 bytes, ten mandatory hashes. -/
theorem rounds (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 total)
    (hb : b ≤ 10) (enough : base d 10 + b ≤ total) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b)
    (zero : s.vg.gpr .r8 = 0) (acc : Acc s a) :
    ∃ u w, Exec I (.loop (body d) (.vg .ne)) s w u ∧ Inv d s r0 r1 a 10 (base d 10 + b) u := by
  have init : Inv d s r0 r1 a 0 (base d 0 + min 0 b) s := by
    have z : base d 0 = 0 := by cases d <;> rfl
    rw [z, Nat.zero_min]
    exact ⟨rfl, fun _ _ => rfl, by simp, zero, by simpa [hashed, VG.Spec.Poly1305.bytesAt] using acc⟩
  obtain ⟨u, w, e, hu⟩ := loop_exists (fun j => Inv d s r0 r1 a j (base d j + min j b)) 10
    (fun _ _ h hj => step k hb enough cnt h hj) 9 0 s rfl init
  rw [min_eq_right hb] at hu
  exact ⟨u, w, e, hu⟩

/-- CMP and ADC raise a zero count to one for lengths 129 through 143.
At least eight whole blocks are available even at the low end. -/
theorem adjust256 (s : S) (lo : 128 < (s.vg.gpr .rsi).toNat) (hi : (s.vg.gpr .rsi).toNat ≤ 256)
    (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 (((s.vg.gpr .rsi).toNat - 128) / 16)) :
    ∃ t b, execBlock I cmpq1RcxAdcq0Rcx s = some (t, []) ∧ t = mix t s ∧
      (∀ r ≠ .rcx, t.vg.gpr r = s.vg.gpr r) ∧ t.vg.gpr .rcx = BitVec.ofNat 64 b ∧
      b = max 1 (((s.vg.gpr .rsi).toNat - 128) / 16) ∧ b ≤ 10 ∧ b ≤ (s.vg.gpr .rsi).toNat / 16 := by
  let x := s.vg.gpr .rcx
  let c := decide (x.toNat < 1)
  let y := x + 0 + (BitVec.ofBool c).setWidth 64
  let t := { s with vg := (arithFlags s.vg y (2 ^ 64 ≤ x.toNat + 0 + c.toNat) (addOverflow x 0 y)).setReg .rcx y }
  let n := ((s.vg.gpr .rsi).toNat - 128) / 16
  refine ⟨t, max 1 n, rfl, rfl, ?_, ?_, rfl, by unfold n; omega, by unfold n; omega⟩
  · intro r ne; simp [t, ne]
  · have table : ∀ i : Fin 9, let v := BitVec.ofNat 64 i.val
      v + 0 + (BitVec.ofBool (decide (v.toNat < 1))).setWidth 64 = BitVec.ofNat 64 (max 1 i.val) := by
        decide +kernel
    change y = _
    unfold y c x
    rw [cnt]
    exact table ⟨n, by unfold n; omega⟩

def reset : Tail → List Ins
  | .a256 => tail256Rounds_2
  | .a384 => tail384RoundsAndX1hash_2

/-- The last hash loop tests the next 16-byte boundary before its first iteration. -/
def remaining : Prog I := seqs [.block tail256Hash, .ite .g (.block [])
  (.loop (seqs [.block tail256Hash_1, .block tail256Hash]) .le)]

example : tail384Hash = tail256Hash ∧ tail384Hash_1 = tail256Hash_1 := ⟨rfl, rfl⟩

/-- The input pointer and byte count are back in RSI and RBX. -/
structure Rest (d : Tail) (s : S) (r0 r1 : Addr) (a n : Nat) (t : S) : Prop where
  state : t = mix t (vec d s 10)
  keep : ∀ r ∉ Reg.rcx :: .r8 :: .rbx :: .rsi :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  src : t.vg.gpr .rsi = s.vg.gpr .rbx
  len : t.vg.gpr .rbx = s.vg.gpr .rsi
  ptr : t.vg.gpr .r8 = s.vg.gpr .rbx + BitVec.ofNat 64 (16 * n)
  acc : Acc t (hashed s (s.vg.gpr .rbx) r0 r1 a n)

private def restore (d : Tail) (g : State) : State :=
  let p := g.gpr .rbx
  let n := (g.gpr .rcx + BitVec.ofNat 64 (base d 10)) <<< 4
  let v := g.setReg .r8 p
  let pre := match d with
    | .a256 => v
    | .a384 => v.setReg .rcx (g.gpr .rcx + 10)
  let v := ((pre.setReg .rcx n).setReg .rbx (g.gpr .rsi)).setReg .rsi p
  (arithFlags v (p - n) (p.toNat < n.toNat) (subOverflow p n (p - n))).setReg .rsi (p - n)

private theorem restore_ok (h : Inv d s r0 r1 a 10 (base d 10 + b) t) (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b) :
    ∃ u w, execBlock I (reset d) t = some (u, w) ∧ Rest d s r0 r1 a (base d 10 + b) u ∧
      u.vg.gpr .rcx = BitVec.ofNat 64 (16 * (base d 10 + b)) := by
  let u := { t with vg := restore d t.vg }
  have e : execBlock I (reset d) t = some (u, []) := by
    cases d
    · simp only [u, restore, base, BitVec.add_zero]
      rfl
    · rfl
  have c : (t.vg.gpr .rcx + BitVec.ofNat 64 (base d 10)) <<< 4 = BitVec.ofNat 64 (16 * (base d 10 + b)) := by
    rw [h.keep .rcx (by decide), cnt, BitVec.add_comm, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_mul_mod]
    rw [Nat.mul_comm]
  refine ⟨u, _, e, ⟨?_, ?_, ?_, h.keep .rsi (by decide), ?_, ?_⟩, c⟩
  · have resetFrame (v : S) (hv : t = mix t v) : u = mix u v := by
      have eq := congrArg (mix u) hv
      cases d <;> exact eq
    exact resetFrame _ h.state
  · intro r hr
    have ne := hr
    rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or, not_or] at ne
    have keep := h.keep r (by rw [List.mem_cons, List.mem_cons, not_or, not_or]; exact ⟨ne.2.1, ne.2.2.1, ne.2.2.2.2⟩)
    cases d <;> simp only [u, restore, gpr_setReg, gpr_arithFlags, ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1,
      ↓reduceIte, keep]
  · change t.vg.gpr .rbx - ((t.vg.gpr .rcx + BitVec.ofNat 64 (base d 10)) <<< 4) = _
    rw [c, h.ptr, BitVec.add_sub_cancel]
  · cases d <;> exact h.ptr
  · cases d <;> exact ⟨h.acc.lt, h.acc.mod⟩

private def next (g : State) :=
  let x := g.gpr .rcx + 16
  let y := g.gpr .rbx
  arithFlags (g.setReg .rcx x) (x - y) (x.toNat < y.toNat) (subOverflow x y (x - y))

private theorem signed (x y : Addr) (hx : x.toNat ≤ 400) (hy : y.toNat ≤ 384) :
    (!(x - y == 0) && (x - y).msb == subOverflow x y (x - y)) = decide (y.toNat < x.toNat) ∧
    ((x - y == 0) || (x - y).msb != subOverflow x y (x - y)) = decide (x.toNat ≤ y.toNat) := by
  have mx : x.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  have my : y.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  have sf : (x - y).msb = decide (x.toNat < y.toNat) := by
    by_cases h : x.toNat < y.toNat
    · rw [decide_eq_true h, ← Bool.not_eq_false, BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_sub]
      omega
    · rw [decide_eq_false h, BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_sub]
      omega
  rw [sub_beq_zero]
  simp only [subOverflow, mx, my, sf]
  rcases lt_trichotomy x.toNat y.toNat with h | h | h
  · simp [h, h.ne, h.le, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_le.mpr h, not_lt.mpr h.le]

private theorem next_ok (h : Rest d s r0 r1 a n t) (cnt : t.vg.gpr .rcx = BitVec.ofNat 64 (16 * n))
    (hi : (s.vg.gpr .rsi).toNat ≤ 384) (hn : n ≤ (s.vg.gpr .rsi).toNat / 16) :
    let u := { t with vg := next t.vg }
    execBlock I tail256Hash t = some (u, []) ∧ Rest d s r0 r1 a n u ∧
      u.vg.gpr .rcx = BitVec.ofNat 64 (16 * (n + 1)) ∧
      I.eval .g u = some (decide ((s.vg.gpr .rsi).toNat / 16 ≤ n)) ∧
      I.eval .le u = some (decide (n < (s.vg.gpr .rsi).toNat / 16)) := by
  intro u
  let x := t.vg.gpr .rcx + 16
  let y := t.vg.gpr .rbx
  have cx : x = BitVec.ofNat 64 (16 * (n + 1)) := by unfold x; rw [cnt, Nat.mul_succ, BitVec.ofNat_add]; rfl
  have xx : x.toNat = 16 * (n + 1) := by rw [cx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have yy : y = s.vg.gpr .rsi := h.len
  obtain ⟨g, l⟩ := signed x y (by omega) (by rw [yy]; exact hi)
  refine ⟨rfl, ⟨?_, ?_, h.src, h.len, h.ptr, ⟨h.acc.lt, h.acc.mod⟩⟩, cx, ?_, ?_⟩
  · change mix u t = _
    have eq := congrArg (mix u) h.state
    exact eq
  · intro r hr
    have ne : r ≠ .rcx := fun e => hr (by simp [e])
    simp only [u, next, gpr_arithFlags, gpr_setReg, ne, ↓reduceIte, h.keep _ hr]
  · change some (!(x - y == 0) && (x - y).msb == subOverflow x y (x - y)) = _
    rw [g, xx, yy]
    simp only [show (s.vg.gpr .rsi).toNat < 16 * (n + 1) ↔ (s.vg.gpr .rsi).toNat / 16 ≤ n by omega]
  · change some ((x - y == 0) || (x - y).msb != subOverflow x y (x - y)) = _
    rw [l, xx, yy]
    simp only [show 16 * (n + 1) ≤ (s.vg.gpr .rsi).toNat ↔ n < (s.vg.gpr .rsi).toNat / 16 by omega]

private theorem more (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 ((s.vg.gpr .rsi).toNat / 16))
    (hi : (s.vg.gpr .rsi).toNat ≤ 384) (h : Rest d s r0 r1 a n t)
    (c : t.vg.gpr .rcx = BitVec.ofNat 64 (16 * (n + 1))) (lt : n < (s.vg.gpr .rsi).toNat / 16) :
    ∃ u w, Exec I (seqs [.block tail256Hash_1, .block tail256Hash]) t w u ∧
      I.eval .le u = some (decide (n + 1 < (s.vg.gpr .rsi).toNat / 16)) ∧
      Rest d s r0 r1 a (n + 1) u ∧ u.vg.gpr .rcx = BitVec.ofNat 64 (16 * (n + 1 + 1)) := by
  obtain ⟨v, _, e, ac, f, hv⟩ := hash (vec_novec d s 10) k h.state (h.keep _ (by decide)) h.acc lt
    polyMulx_multiplies (m .r8 0) (by decide) (by decide) (by simp [State.ea, m, h.ptr]) ⟨rfl, rfl, rfl⟩
  let u := { v with vg := v.vg.setReg .r8 (v.vg.gpr .r8 + 16#64) }
  have lea : execBlock I [.lea .r8 (m .r8 16)] v = some (u, []) := rfl
  have hu : Rest d s r0 r1 a (n + 1) u := by
    refine ⟨?_, ?_, (f.gpr _ (by decide)).trans h.src, (f.gpr _ (by decide)).trans h.len, ?_,
      ⟨ac.lt, ac.mod⟩⟩
    · have eq := congrArg (mix u) hv
      exact eq
    · intro r hr
      have ne := hr
      rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or, not_or] at ne
      simp only [u, gpr_setReg, ne.2.1, ↓reduceIte, f.gpr r ne.2.2.2.2, h.keep r hr]
    · change v.vg.gpr .r8 + 16#64 = _
      rw [f.gpr _ (by decide), h.ptr, add_ofNat, Nat.mul_succ]
  obtain ⟨check, hh, cc, _, flag⟩ := next_ok hu ((f.gpr .rcx (by decide)).trans c) hi lt
  exact ⟨_, _, Exec.seq (Exec.block (execBlock_append_of e lea)) (Exec.block check), flag, hh, cc⟩

private theorem finish (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 ((s.vg.gpr .rsi).toNat / 16))
    (hi : (s.vg.gpr .rsi).toNat ≤ 384) (h : Rest d s r0 r1 a n t)
    (c : t.vg.gpr .rcx = BitVec.ofNat 64 (16 * n)) (le : n ≤ (s.vg.gpr .rsi).toNat / 16) :
    ∃ u w, Exec I remaining t w u ∧ Rest d s r0 r1 a ((s.vg.gpr .rsi).toNat / 16) u := by
  let total := (s.vg.gpr .rsi).toNat / 16
  obtain ⟨e, hv, cv, flag, _⟩ := next_ok h c hi le
  by_cases done : total ≤ n
  · rw [show (s.vg.gpr .rsi).toNat / 16 = n by unfold total at done; omega]
    exact ⟨_, _, Exec.seq (Exec.block e) (Exec.iteT (flag.trans
      (congrArg some (decide_eq_true done))) (Exec.block rfl)), hv⟩
  let inv := fun i v => Rest d s r0 r1 a i v ∧ v.vg.gpr .rcx = BitVec.ofNat 64 (16 * (i + 1))
  obtain ⟨out, _, run, ho, _⟩ := loop_exists inv total (fun _ _ hx lt => more k hi hx.1 hx.2 lt)
    (total - n - 1) n _ (by omega) ⟨hv, cv⟩
  exact ⟨out, _, Exec.seq (Exec.block e) (Exec.iteF (flag.trans (congrArg some (decide_eq_false done))) run), ho⟩

/-- Restore RSI and RBX and hash every remaining whole block before feed-forward. -/
theorem correct (k : Setup (width d) s (s.vg.gpr .rbx) r0 r1 ((s.vg.gpr .rsi).toNat / 16))
    (hi : (s.vg.gpr .rsi).toNat ≤ 384) (hb : b ≤ 10) (enough : base d 10 + b ≤ (s.vg.gpr .rsi).toNat / 16)
    (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 b) (zero : s.vg.gpr .r8 = 0) (acc : Acc s a) :
    ∃ u w, Exec I (seqs [.loop (body d) (.vg .ne), .block (reset d), remaining]) s w u ∧
      Rest d s r0 r1 a ((s.vg.gpr .rsi).toNat / 16) u := by
  obtain ⟨v, _, ev, hv⟩ := rounds k hb enough cnt zero acc
  obtain ⟨z, _, ez, hz, cz⟩ := restore_ok hv cnt
  obtain ⟨u, _, eu, hu⟩ := finish k hi hz cz enough
  exact ⟨u, _, Exec.seq ev (Exec.seq (Exec.block ez) eu), hu⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.correct
