module
public import Rind.X86_64.ChaCha20Poly1305Small
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# Open tails indexed by byte offset

R8 advances by 16 even after the last whole block. The 64-byte SSE4.1
tail counts remaining bytes in RCX. The other three loops compare R8
against a fixed byte limit, capped at 160 in the 192-byte tail.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed

inductive Tail | s64 | s128 | s192 | a128

def width : Tail → Width
  | .s64 => .s64
  | .s128 => .s128
  | .s192 => .s192
  | .a128 => .a128

def rounds : Tail → List Ins
  | .s64 => OpenSse.tail64Rounds
  | .s128 => OpenSse.tail128Rounds
  | .s192 => OpenSse.tail192Rounds
  | .a128 => OpenAvx2.tail128Rounds

def check : Tail → List Ins
  | .s64 => OpenSse.cmpq16Rcx
  | _ => OpenSse.cmpqRcxR8

def skip : Tail → Rind.X86_64.Cond
  | .s64 => .vg .b
  | _ => .vg .ae

def block : Tail → List Ins
  | .s64 => OpenSse.tail64RoundsAndX1hash
  | _ => OpenSse.tail128RoundsAndX1hash

def body (d : Tail) : Prog I :=
  seqs [.block (check d), .ite (skip d) (.block []) (.block (block d)),
    .block (rounds d), .block OpenSse.tail128Rounds_1]

/-- Locate loops that conditionally hash before each double round. -/
def loops : Prog I → List (Prog I)
  | .seq a b | .ite _ a b => loops a ++ loops b
  | p@(.loop (.seq (.block _) (.seq (.ite ..) (.seq (.block _) (.block _)))) (.vg .ne)) => [p]
  | _ => []

example : loops openSse = [Tail.s192, .s128, .s64].map (fun d => .loop (body d) (.vg .ne)) ∧
    (loops openAvx2).drop 3 = [.loop (body .a128) (.vg .ne)] := ⟨rfl, rfl⟩

def count (d : Tail) (n rest i : Nat) : Addr :=
  match d with
  | .s64 => BitVec.ofNat 64 (16 * (n - i) + rest)
  | _ => BitVec.ofNat 64 (16 * n)

structure Inv (d : Tail) (s : S) (r0 r1 : Addr) (a n rest j i : Nat) (t : S) : Prop where
  state : t = mix t (vec (width d) s j)
  keep : ∀ r ∉ Reg.rcx :: .r8 :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  off : t.vg.gpr .r8 = BitVec.ofNat 64 (16 * j)
  cnt : t.vg.gpr .rcx = count d n rest i
  acc : Acc t (hashed s (s.vg.gpr .rsi) r0 r1 a i)

variable {d : Tail} {s t : S} {r0 r1 : Addr} {a n rest j i : Nat}

private def cmp (g : State) (x y : Addr) := arithFlags g (x - y) (x.toNat < y.toNat) (subOverflow x y (x - y))

private def test (d : Tail) (g : State) :=
  match d with
  | .s64 => cmp g (g.gpr .rcx) 16
  | _ => cmp g (g.gpr .r8) (g.gpr .rcx)

private theorem test_ok (h : Inv d s r0 r1 a n rest j (min j n) t)
    (hj : j < 10) (hn : n ≤ 10) (hr : rest < 16) :
    let v := { t with vg := test d t.vg }
    execBlock I (check d) t = some (v, []) ∧ I.eval (skip d) v = some (decide (n ≤ j)) ∧
      Inv d s r0 r1 a n rest j (min j n) v := by
  intro v
  refine ⟨by cases d <;> rfl, ?_, ?_⟩
  · cases d
    · change some (decide ((t.vg.gpr .rcx).toNat < 16)) = _
      rw [h.cnt]
      simp only [count, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (by omega : 16 * (n - min j n) + rest < 2 ^ 64),
        show 16 * (n - min j n) + rest < 16 ↔ n ≤ j by omega]
    all_goals
      change some (!decide ((t.vg.gpr .r8).toNat < (t.vg.gpr .rcx).toNat)) = _
      rw [h.off, h.cnt]
      simp only [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * j < 2 ^ 64), Nat.mul_lt_mul_left (by decide : 0 < 16)]
      by_cases e : j < n <;> simp [e, show n ≤ j ↔ ¬ j < n by omega]
  · have e : v = mix v t := by cases d <;> rfl
    have g : v.vg.gpr = t.vg.gpr := by cases d <;> rfl
    refine ⟨?_, ?_, g ▸ h.off, g ▸ h.cnt, ?_⟩
    · exact e.trans (by rw [h.state]; rfl)
    · intro r hr; rw [g, h.keep _ hr]
    · constructor <;> rw [g]
      · exact h.acc.lt
      · exact h.acc.mod

private def sub (g : State) :=
  let x := g.gpr .rcx
  (cmp g x 16).setReg .rcx (x - 16)

private theorem one (k : Setup (width d) s (s.vg.gpr .rsi) r0 r1 n)
    (h : Inv d s r0 r1 a n rest j j t) (hj : j < n) :
    ∃ u w, execBlock I (block d) t = some (u, w) ∧ Inv d s r0 r1 a n rest j (j + 1) u := by
  obtain ⟨v, _, e, ac, f, hv⟩ := hash (vec_novec (width d) s j) k h.state (h.keep _ (by decide)) h.acc hj mul_multiplies
    (mi .rsi .r8 0) (by decide) (by decide) (by simp [State.ea, mi, h.keep .rsi (by decide), h.off])
    ⟨rfl, rfl, rfl⟩
  have keep (r : Reg) (hr : r ∉ Reg.rcx :: .r8 :: hashClobbers) : v.vg.gpr r = s.vg.gpr r :=
    (f.gpr r fun hx => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).trans (h.keep _ hr)
  have off := (f.gpr .r8 (by decide)).trans h.off
  have cnt := (f.gpr .rcx (by decide)).trans h.cnt
  cases d
  · let u := { v with vg := sub v.vg }
    have dec : execBlock I [.vg (.alu .sub .rcx (.imm 16))] v = some (u, []) := rfl
    refine ⟨u, _, execBlock_append_of e dec, ?_, ?_, off, ?_, ⟨ac.lt, ac.mod⟩⟩
    · change mix u v = _
      rw [hv]; rfl
    · intro r hr
      have ne : r ≠ .rcx := fun eq => hr (by simp [eq])
      simp only [u, sub, cmp, gpr_setReg, ne, ↓reduceIte, gpr_arithFlags, keep _ hr]
    · change v.vg.gpr .rcx - 16#64 = _
      rw [cnt]
      simp only [count]
      rw [show 16 * (n - j) + rest = 16 * (n - (j + 1)) + rest + 16 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
  all_goals exact ⟨v, _, e, hv, keep, off, cnt, ac⟩

private def add (g : State) :=
  let x := g.gpr .r8
  (arithFlags g (x + 16) (2 ^ 64 ≤ x.toNat + 16) (addOverflow x 16 (x + 16))).setReg .r8 (x + 16)

private theorem run (hm : masks (width d) t.vg) :
    ∃ w, execBlock I (rounds d) t =
      some (mix { t with vg := add t.vg } { t with vg := round (width d) t.vg }, w) := by
  have e : execBlock I [.vg (.alu .add .r8 (.imm 16))] t = some ({ t with vg := add t.vg }, []) := rfl
  cases d
  · exact openSse_tail64.sse_tail e hm
  · exact openSse_tail128.sse_tail e hm
  · exact openSse_tail192.sse_tail e hm
  · exact openAvx2_tail128.avx2_tail e hm

private theorem step (k : Setup (width d) s (s.vg.gpr .rsi) r0 r1 n) (hn : n ≤ 10) (hr : rest < 16)
    (h : Inv d s r0 r1 a n rest j (min j n) t) (hj : j < 10) :
    ∃ u w, Exec I (body d) t w u ∧ I.eval (.vg .ne) u = some (decide (j + 1 < 10)) ∧
      Inv d s r0 r1 a n rest (j + 1) (min (j + 1) n) u := by
  let v := { t with vg := test d t.vg }
  obtain ⟨ec, flag, hv⟩ := test_ok h hj hn hr
  have opt : ∃ u w, Exec I (.ite (skip d) (.block []) (.block (block d))) v w u ∧
      Inv d s r0 r1 a n rest j (min (j + 1) n) u := by
    by_cases done : n ≤ j
    · rw [min_eq_right done] at hv
      rw [min_eq_right (by omega : n ≤ j + 1)]
      exact ⟨v, _, Exec.iteT (by simpa [done] using flag) (Exec.block rfl), hv⟩
    · rw [min_eq_left (by omega : j ≤ n)] at hv
      rw [min_eq_left (by omega : j + 1 ≤ n)]
      obtain ⟨u, _, e, hu⟩ := one k hv (by omega)
      exact ⟨u, _, Exec.iteF (by simpa [done] using flag) (Exec.block e), hu⟩
  obtain ⟨u, _, eo, hu⟩ := opt
  obtain ⟨w, run⟩ := run (mask_at hu.state k.mask)
  let z := mix { u with vg := add u.vg } { u with vg := round (width d) u.vg }
  let out := { z with vg := cmp z.vg (z.vg.gpr .r8) 160 }
  have endRun : execBlock I OpenSse.tail128Rounds_1 z = some (out, []) := rfl
  have off : z.vg.gpr .r8 = BitVec.ofNat 64 (16 * (j + 1)) := by
    change u.vg.gpr .r8 + 16#64 = _
    rw [hu.off, Nat.mul_succ, BitVec.ofNat_add]
  refine ⟨out, _, Exec.seq (Exec.block ec) (Exec.seq eo (Exec.seq (Exec.block run) (Exec.block endRun))),
    ?_, ?_, ?_, off, hu.cnt, ⟨hu.acc.lt, hu.acc.mod⟩⟩
  · rw [eval_ne]
    change (some (z.vg.gpr .r8 - 160#64 == 0)).map (!·) = _
    rw [off, sub_beq_zero]
    simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (j + 1) < 2 ^ 64)]
    change some (!decide (16 * (j + 1) = 160)) = _
    by_cases lt : j + 1 < 10
    · simp [lt, show 16 * (j + 1) ≠ 160 by omega]
    · simp [lt, show 16 * (j + 1) = 160 by omega]
  · exact advance (width d) s u out j hu.state
  · intro r hr'
    have ne : r ≠ .r8 := fun eq => hr' (by simp [eq])
    change (add u.vg).gpr r = _
    simp only [add, gpr_setReg, ne, ↓reduceIte, gpr_arithFlags, hu.keep _ hr']

/-- Run the ten double rounds and authenticate the first n whole ciphertext blocks. -/
theorem correct (k : Setup (width d) s (s.vg.gpr .rsi) r0 r1 n) (hn : n ≤ 10) (hr : rest < 16)
    (acc : Acc s a) (zero : s.vg.gpr .r8 = 0) (cnt : s.vg.gpr .rcx = count d n rest 0) :
    ∃ t w, Exec I (.loop (body d) (.vg .ne)) s w t ∧ Inv d s r0 r1 a n rest 10 n t := by
  have init : Inv d s r0 r1 a n rest 0 (min 0 n) s := by
    rw [Nat.zero_min]
    exact ⟨rfl, fun _ _ => rfl, zero, cnt, by simpa [hashed, VG.Spec.Poly1305.bytesAt] using acc⟩
  obtain ⟨u, w, e, hu⟩ := loop_exists (fun j => Inv d s r0 r1 a n rest j (min j n)) 10
    (fun _ _ h hj => step k hn hr h hj) 9 0 s rfl init
  rw [min_eq_right hn] at hu
  exact ⟨u, w, e, hu⟩

open OpenSse in
/-- The two optional hashes between the 192-byte loop and feed-forward. -/
def lastTwo : Prog I :=
  seqs [.block tail192Rounds_2, .ite (.vg .b) (.block [])
    (seqs [.block tail192Rounds_3, .ite (.vg .b) (.block []) (.block tail192Rounds_4)])]

private theorem atOffset (k : Setup .s192 s (s.vg.gpr .rsi) r0 r1 n)
    (h : Inv .s192 s r0 r1 a 10 0 10 i t) (lt : i < n) (off : Int)
    (offset : BitVec.ofInt 64 off = BitVec.ofNat 64 (16 * i)) :
    ∃ u w, execBlock I (addAt (m .rsi off) ++ mul) t = some (u, w) ∧
      Inv .s192 s r0 r1 a 10 0 10 (i + 1) u := by
  obtain ⟨u, _, e, ac, f, hu⟩ := hash (vec_novec .s192 s 10) k h.state (h.keep _ (by decide)) h.acc lt mul_multiplies
    (m .rsi off) (by simp [m]) (by simp [m])
    (by simp [State.ea, m, h.keep .rsi (by decide), offset]) ⟨rfl, rfl, rfl⟩
  refine ⟨u, _, e, hu, ?_, (f.gpr _ (by decide)).trans h.off, (f.gpr _ (by decide)).trans h.cnt, ac⟩
  intro r hr
  exact (f.gpr _ fun hx => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).trans (h.keep _ hr)

private def compareLength (t : S) (limit : Addr) := { t with vg := cmp t.vg (t.vg.gpr .rbx) limit }

private theorem compareLength_ok (h : Inv .s192 s r0 r1 a n 0 j i t) (limit : Addr) :
    Inv .s192 s r0 r1 a n 0 j i (compareLength t limit) ∧
    I.eval (.vg .b) (compareLength t limit) = some (decide ((s.vg.gpr .rbx).toNat < limit.toNat)) := by
  refine ⟨⟨?_, h.keep, h.off, h.cnt, ⟨h.acc.lt, h.acc.mod⟩⟩, ?_⟩
  · rw [h.state]; rfl
  · change some (decide ((t.vg.gpr .rbx).toNat < limit.toNat)) = _
    rw [h.keep _ (by decide)]

/-- For 129–192 bytes, hash up to ten blocks in the loop and at most two afterwards. -/
theorem correct192 (k : Setup .s192 s (s.vg.gpr .rsi) r0 r1 ((s.vg.gpr .rbx).toNat / 16))
    (hi : (s.vg.gpr .rbx).toNat ≤ 192) (acc : Acc s a) (zero : s.vg.gpr .r8 = 0)
    (cnt : s.vg.gpr .rcx = BitVec.ofNat 64 (16 * min ((s.vg.gpr .rbx).toNat / 16) 10)) :
    let n := (s.vg.gpr .rbx).toNat / 16
    ∃ t w, Exec I (.seq (.loop (body .s192) (.vg .ne)) lastTwo) s w t ∧
      Inv .s192 s r0 r1 a (min n 10) 0 10 n t := by
  intro n
  have sub : Setup (width .s192) s (s.vg.gpr .rsi) r0 r1 (min n 10) :=
    { k with read := fun i hi => k.read i (lt_of_lt_of_le hi (min_le_left _ _)) }
  obtain ⟨v, _, e, hv⟩ := correct (d := .s192) (rest := 0) sub (min_le_right _ _) (by decide) acc zero cnt
  have test : execBlock I OpenSse.tail192Rounds_2 v = some (compareLength v 176, []) := rfl
  obtain ⟨ht, flag⟩ := compareLength_ok hv 176
  change _ = some (decide ((s.vg.gpr .rbx).toNat < 176)) at flag
  by_cases short : (s.vg.gpr .rbx).toNat < 176
  · rw [min_eq_left (by unfold n; omega : n ≤ 10)] at ht ⊢
    exact ⟨_, _, Exec.seq e (Exec.seq (Exec.block test)
      (Exec.iteT (by simpa [short] using flag) (Exec.block rfl))), ht⟩
  rw [min_eq_right (by unfold n; omega : 10 ≤ n)] at ht ⊢
  obtain ⟨u, _, eu, hu⟩ := atOffset k ht (by omega) 160 rfl
  have check : execBlock I [.vg (.alu .cmp .rbx (.imm 192))] u = some (compareLength u 192, []) := rfl
  have hashRun : Exec I (.block OpenSse.tail192Rounds_3) (compareLength v 176) _ (compareLength u 192) :=
    Exec.block (execBlock_append_of eu check)
  obtain ⟨hz, flag'⟩ := compareLength_ok hu 192
  change _ = some (decide ((s.vg.gpr .rbx).toNat < 192)) at flag'
  by_cases last : (s.vg.gpr .rbx).toNat < 192
  · rw [show n = 11 by unfold n; omega]
    exact ⟨_, _, Exec.seq e (Exec.seq (Exec.block test) (Exec.iteF (by simpa [short] using flag)
      (Exec.seq hashRun (Exec.iteT (by simpa [last] using flag') (Exec.block rfl))))), hz⟩
  obtain ⟨out, _, run, hout⟩ := atOffset k hz (by omega) 176 rfl
  rw [show n = 12 by unfold n; omega]
  exact ⟨out, _, Exec.seq e (Exec.seq (Exec.block test) (Exec.iteF (by simpa [short] using flag)
    (Exec.seq hashRun (Exec.iteF (by simpa [last] using flag') (Exec.block run))))), hout⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed.correct192' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed.correct192
