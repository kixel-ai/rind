module
public import Rind.X86_64.ChaCha20Poly1305Cursor
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# Setting up the hash counts in the smaller open tails

The indexed loops retain RSI and RBX. The two cursor loops exchange them
and count optional hashes in blocks. The 384-byte loop also hashes ten
mandatory blocks, so it adds six after subtracting sixteen blocks.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small

private def cap (n : BitVec 32) : List Ins :=
  [.vg (.mov .r8 (.imm n)), .vg (.alu .cmp .rcx (.imm n)), .cmov .g .rcx .r8]

private theorem cap_ok (s : S) (n : BitVec 32) (hi : (s.vg.gpr .rcx).toNat ≤ 400)
    (hn : (n.signExtend 64).toNat ≤ 384) :
    ∃ t, execBlock I (cap n) s = some (t, []) ∧ t = mix t s ∧
      (∀ r ∉ [Reg.rcx, .r8], t.vg.gpr r = s.vg.gpr r) ∧
      (t.vg.gpr .rcx).toNat = min (s.vg.gpr .rcx).toNat (n.signExtend 64).toNat := by
  let x := s.vg.gpr .rcx
  let y := n.signExtend 64
  let g := arithFlags (s.vg.setReg .r8 y) (x - y) (x.toNat < y.toNat) (subOverflow x y (x - y))
  let b := !(x - y == 0) && (x - y).msb == subOverflow x y (x - y)
  let t : S := if b then {s with vg := g.setReg .rcx y} else {s with vg := g}
  have e : execBlock I (cap n) s = some (t, []) := rfl
  refine ⟨t, e, ?_⟩
  unfold t b
  rw [(Cursor.signed x y (lt_of_le_of_lt hi (by decide)) (lt_of_le_of_lt hn (by decide))).1]
  split
  · rename_i h
    have lt := of_decide_eq_true h
    refine ⟨rfl, ?_, min_eq_right lt.le |>.symm⟩
    intro r hr
    simp only [List.mem_cons, not_or] at hr
    simp [g, arithFlags, hr.1, hr.2.1]
  · rename_i h
    have le : x.toNat ≤ y.toNat := by simpa using h
    refine ⟨rfl, ?_, (min_eq_left le).symm⟩
    intro r hr
    simp only [List.mem_cons, not_or] at hr
    simp [g, arithFlags, hr.2.1]

private def clear : Ins := .vg (.alu .xor .r8 (.reg .r8))

private def zero (g : State) : State :=
  let x := g.gpr .r8 ^^^ g.gpr .r8
  (arithFlags g x false false).setReg .r8 x

namespace Indexed

def prepare : Tail → List Ins
  | .s64 => OpenSse.tail_4.drop 6
  | .s128 => OpenSse.tail128.drop 12
  | .s192 => OpenSse.tail192.drop 18
  | .a128 => OpenAvx2.mainLoopDone_4.drop 6

example : OpenSse.tail_4 = SealSse.tail64 ++ prepare .s64 ∧
    OpenSse.tail128 = SealSse.tail128 ++ prepare .s128 ∧
    OpenSse.tail192 = SealSse.tail192 ++ prepare .s192 ∧
    OpenAvx2.mainLoopDone_4 = SealAvx2.tail128 ++ prepare .a128 := ⟨rfl, rfl, rfl, rfl⟩

def limit : Tail → Nat → Nat
  | .s192 => fun n => min (n / 16) 10
  | _ => fun n => n / 16

private def down (g : State) : State :=
  let x := g.gpr .rcx &&& (-16#64)
  (arithFlags g x false false).setReg .rcx x

theorem prepare_ok (s : S) (d : Tail) (hi : (s.vg.gpr .rbx).toNat ≤ 192) :
    let n := (s.vg.gpr .rbx).toNat
    ∃ t, execBlock I (prepare d) s = some (t, []) ∧ t = mix t s ∧
      (∀ r ∉ [Reg.rcx, .r8], t.vg.gpr r = s.vg.gpr r) ∧ t.vg.gpr .r8 = 0 ∧
      t.vg.gpr .rcx = count d (limit d n) (n % 16) 0 := by
  intro n
  let a := s.vg.setReg .rcx (s.vg.gpr .rbx)
  let b := (zero s.vg).setReg .rcx (s.vg.gpr .rbx)
  cases d
  · refine ⟨{s with vg := b}, rfl, rfl, ?_, by simp [b, zero], ?_⟩
    · intro r hr; simp only [List.mem_cons, not_or] at hr
      simp [b, zero, arithFlags, hr.1, hr.2.1]
    · change s.vg.gpr .rbx = BitVec.ofNat 64 (16 * (n / 16 - 0) + n % 16)
      rw [Nat.sub_zero, show 16 * (n / 16) + n % 16 = n by omega]; simp [n]
  · refine ⟨{s with vg := zero (down a)}, rfl, rfl, ?_, by simp [zero], ?_⟩
    · intro r hr; simp only [List.mem_cons, not_or] at hr
      simp [a, down, zero, arithFlags, hr.1, hr.2.1]
    · exact SseTail.round_down _
  · let u : S := {s with vg := a}
    have e : execBlock I [.vg (.mov .rcx (.reg .rbx))] s = some (u, []) := rfl
    obtain ⟨t, et, state, keep, cnt⟩ := cap_ok u 160 (Nat.le_trans hi (by decide)) (by decide)
    have ez : execBlock I [.vg (.alu .and .rcx (.imm (-16))), clear] t =
        some ({t with vg := zero (down t.vg)}, []) := rfl
    refine ⟨_, execBlock_append_of (execBlock_append_of e et) ez, ?_, ?_, by simp [zero], ?_⟩
    · rw [state]; rfl
    · intro r hr
      have h := keep r hr
      simp only [List.mem_cons, not_or] at hr
      simp [zero, down, arithFlags, h, u, a, hr.1, hr.2.1]
    · change t.vg.gpr .rcx &&& (-16#64) = BitVec.ofNat 64 (16 * min (n / 16) 10)
      change (t.vg.gpr .rcx).toNat = min n 160 at cnt
      rw [SseTail.round_down, cnt, show min n 160 / 16 = min (n / 16) 10 by omega]
  · refine ⟨{s with vg := down b}, rfl, rfl, ?_, by simp [down, b, zero, arithFlags], ?_⟩
    · intro r hr; simp only [List.mem_cons, not_or] at hr
      simp [b, down, zero, arithFlags, hr.1, hr.2.1]
    · exact SseTail.round_down _

end Indexed

namespace Cursor

private def countCode : Tail → List Ins
  | .a256 => OpenAvx2.tail256.drop 11 |>.take 3
  | .a384 => OpenAvx2.tail384.drop 16 |>.take 4

private def swap : List Ins :=
  [.vg (.mov .r8 (.reg .rsi)), .vg (.mov .rsi (.reg .rbx)), .vg (.mov .rbx (.reg .r8)), clear]

def prepare : Tail → List Ins
  | .a256 => OpenAvx2.tail256.drop 11
  | .a384 => OpenAvx2.tail384.drop 16

example : OpenAvx2.tail256 = SealAvx2.tail256 ++ prepare .a256 ∧
    OpenAvx2.tail384 = SealAvx2.tail384 ++ prepare .a384 := ⟨rfl, rfl⟩

def lower : Tail → Nat
  | .a256 => 128
  | .a384 => 256

def extra : Tail → Nat
  | .a256 => 0
  | .a384 => 6

private def shifted (g : State) (k : Addr) : State :=
  let x := g.gpr .rbx
  let y := x - k
  let z := y >>> 4
  let a := (arithFlags (g.setReg .rcx x) y (x.toNat < k.toNat) (subOverflow x k y)).setReg .rcx y
  (a.setFlags (some (y.getLsbD 3)) none (some (z == 0)) (some z.msb)).setReg .rcx z

private def countOut : Tail → State → State
  | .a256 => fun g => shifted g 128
  | .a384 => fun g =>
    let a := shifted g 256
    let x := a.gpr .rcx
    (arithFlags a (x + 6) (2 ^ 64 ≤ x.toNat + 6) (addOverflow x 6 (x + 6))).setReg .rcx (x + 6)

private theorem count_ok (s : S) (d : Tail) (lo : lower d < (s.vg.gpr .rbx).toNat)
    (hi : (s.vg.gpr .rbx).toNat ≤ lower d + 128) :
    let t := {s with vg := countOut d s.vg}
    execBlock I (countCode d) s = some (t, []) ∧ t = mix t s ∧
      (∀ r ≠ .rcx, t.vg.gpr r = s.vg.gpr r) ∧
      (t.vg.gpr .rcx).toNat = ((s.vg.gpr .rbx).toNat - lower d) / 16 + extra d := by
  intro t
  refine ⟨by cases d <;> rfl, by cases d <;> rfl, ?_, ?_⟩
  · intro r hr
    cases d <;> simp [t, countOut, shifted, arithFlags, hr]
  · cases d <;> simp only [lower, extra] at lo hi ⊢
    · change ((s.vg.gpr .rbx - 128#64) >>> 4).toNat = _
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le
        (show (128#64).toNat ≤ (s.vg.gpr .rbx).toNat from Nat.le_of_lt lo), Nat.shiftRight_eq_div_pow]
      rfl
    · change (((s.vg.gpr .rbx - 256#64) >>> 4) + 6#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le
        (show (256#64).toNat ≤ (s.vg.gpr .rbx).toNat from Nat.le_of_lt lo),
        Nat.shiftRight_eq_div_pow]
      change (((s.vg.gpr .rbx).toNat - 256) / 16 + 6) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)

private def exchange (g : State) :=
  zero (((g.setReg .r8 (g.gpr .rsi)).setReg .rsi (g.gpr .rbx)).setReg .rbx (g.gpr .rsi))

structure Prepared (s t : S) : Prop where
  state : t = mix t s
  keep : ∀ r ∉ [Reg.rcx, .r8, .rsi, .rbx], t.vg.gpr r = s.vg.gpr r
  src : t.vg.gpr .rbx = s.vg.gpr .rsi
  len : t.vg.gpr .rsi = s.vg.gpr .rbx
  zero : t.vg.gpr .r8 = 0

private theorem prepare_ok (s : S) (d : Tail) (lo : lower d < (s.vg.gpr .rbx).toNat)
    (hi : (s.vg.gpr .rbx).toNat ≤ lower d + 128) :
    ∃ t, execBlock I (prepare d) s = some (t, []) ∧ Prepared s t ∧
      (t.vg.gpr .rcx).toNat = min (((s.vg.gpr .rbx).toNat - lower d) / 16 + extra d) 10 := by
  obtain ⟨e, state, keep, cnt⟩ := count_ok s d lo hi
  have small : extra d ≤ 6 := by cases d <;> decide
  obtain ⟨u, eu, hu, ku, cu⟩ := cap_ok {s with vg := countOut d s.vg} 10 (by rw [cnt]; omega) (by decide)
  have ex : execBlock I swap u = some ({u with vg := exchange u.vg}, []) := rfl
  rw [show prepare d = countCode d ++ cap 10 ++ swap by cases d <;> rfl]
  refine ⟨_, execBlock_append_of (execBlock_append_of e eu) ex, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change mix {u with vg := exchange u.vg} u = _
    have mv : u = mix u s := hu.trans (by rw [state]; rfl)
    rw [mv]; rfl
  · intro r hr
    simp only [List.mem_cons, not_or] at hr
    have h := (ku r (by simp [hr.1, hr.2.1])).trans (keep r hr.1)
    simp [exchange, zero, arithFlags, hr.2.1, hr.2.2.1, hr.2.2.2.1, h]
  · exact (ku .rsi (by decide)).trans (keep _ (by decide))
  · exact (ku .rbx (by decide)).trans (keep _ (by decide))
  · simp [exchange, zero]
  · rw [cnt] at cu
    exact cu

def adjust : Tail → List Ins
  | .a256 => OpenAvx2.cmpq1RcxAdcq0Rcx
  | .a384 => []

/-- The optional hashes fit both the ten rounds and the available whole blocks. -/
theorem ready (s : S) (d : Tail) (lo : lower d < (s.vg.gpr .rbx).toNat)
    (hi : (s.vg.gpr .rbx).toNat ≤ lower d + 128) :
    ∃ t b, execBlock I (prepare d ++ adjust d) s = some (t, []) ∧ Prepared s t ∧
      t.vg.gpr .rcx = BitVec.ofNat 64 b ∧ b ≤ 10 ∧ base d 10 + b ≤ (t.vg.gpr .rsi).toNat / 16 := by
  obtain ⟨u, eu, pre, cnt⟩ := prepare_ok s d lo hi
  cases d <;> simp only [lower, extra, base, id_eq] at lo hi cnt ⊢
  · have eq : u.vg.gpr .rcx = BitVec.ofNat 64 (((u.vg.gpr .rsi).toNat - 128) / 16) := by
      have h : u.vg.gpr .rcx = BitVec.ofNat 64 (u.vg.gpr .rcx).toNat := by simp
      rw [pre.len, h, cnt, Nat.add_zero, min_eq_left (by omega)]
    obtain ⟨t, b, et, st, k, c, _, hb, enough⟩ :=
      adjust256 u (by rw [pre.len]; exact lo) (by rw [pre.len]; exact hi) eq
    refine ⟨t, b, execBlock_append_of eu et, ⟨st.trans ?_, ?_, (k _ (by decide)).trans pre.src,
      (k _ (by decide)).trans pre.len, (k _ (by decide)).trans pre.zero⟩, c, hb, ?_⟩
    · rw [pre.state]; rfl
    · intro r hr
      exact (k r (fun e => hr (by simp [e]))).trans (pre.keep r hr)
    · rw [k .rsi (by decide), Nat.zero_add]; exact enough
  · refine ⟨u, (u.vg.gpr .rcx).toNat, ?_, pre, ?_, by omega, ?_⟩
    · simpa [adjust] using eu
    · simp
    · rw [pre.len]; omega

end Cursor

end rind.x86_64.chacha20poly1305asm.Interleave.Small

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed.prepare_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Indexed.prepare_ok

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Cursor.ready
