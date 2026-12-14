module
public import Rind.X86_64.ChaCha20Poly1305AvxLoops
public import Rind.X86_64.ChaCha20Poly1305TailRounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# Four-block SSE4.1 rounds

The inner branch is signed. It takes the first count through zero and
then exits at −1. Every subsequent visit runs just one double round.
Each exit hashes one more block without touching the ChaCha20 state.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

/-- One readable block apart from the SSE spill. -/
structure SseInput (g : State) (p : Addr) : Prop where
  rd : InRegions (g.rd ++ g.wr) p 16
  lo : Safe .sse g p
  hi : Safe .sse g (p + 8#64)

/-- The main loop and the four-block open tail spill different values,
but both produce the same rows as the seal's initial double rounds. -/
structure SseFrame (s : S) (j : Nat) (t : S) : Prop where
  xmm : t.vg.xmm = (initRoundsSseOut^[j] s.vg).xmm
  bp : t.vg.gpr .rbp = s.vg.gpr .rbp
  others : others t.vg = others s.vg
  wr : t.vg.wr = s.vg.wr
  lo : t.lo = s.lo
  mem : t.vg.mem = s.vg.mem ∨ ∃ x : BitVec 128, t.vg.mem = s.vg.mem.writeW (spillAt s.vg 80) x

namespace SseFrame

theorem initial (s : S) : SseFrame s 0 s := ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

variable {s t : S} {j : Nat} (h : SseFrame s j t)
include h

theorem rd : t.vg.rd = s.vg.rd := congrArg (fun x => x.2.2.2.2.2.1) h.others

theorem read (b : Addr) (hb : Safe .sse s.vg b) : t.vg.mem.readW b 64 = s.vg.mem.readW b 64 := by
  rcases h.mem with e | ⟨x, e⟩
  · rw [e]
  · rw [e, readW_writeW_disj _ _ _ x 64 hb]

theorem key {kp r0 r1 : Addr} (k : Key s kp r0 r1) : Key t kp r0 r1 := by
  refine ⟨h.bp.trans k.rbp, by rw [h.rd, h.wr]; exact k.rd0, by rw [h.rd, h.wr]; exact k.rd1,
    (h.read kp ?_).trans k.m0, (h.read _ ?_).trans k.m1⟩
  all_goals simp only [Safe, spillAt, k.rbp, show BitVec.ofInt 64 80 = 80#64 from rfl]; bv_omega

theorem input {b : Addr} (i : SseInput s.vg b) : SseInput t.vg b :=
  ⟨by rw [h.rd, h.wr]; exact i.rd, by simpa only [Safe, spillAt, h.bp] using i.lo,
    by simpa only [Safe, spillAt, h.bp] using i.hi⟩

theorem masks (hm : Masks s.vg) (hs : Spill s.vg) : Masks t.vg ∧ Spill t.vg := by
  have sy : t.vg.syms = s.vg.syms := congrArg (fun x => x.2.2.2.2.2.2.2) h.others
  constructor
  · rcases h.mem with e | ⟨x, e⟩
    · constructor <;> simp only [State.load128, sy, h.rd, h.wr, e] <;>
        first | exact hm.al8 | exact hm.al16 | exact hm.ld8 | exact hm.ld16
    · have m := masks_write hm hs x
      constructor <;> simp only [State.load128, sy, h.rd, h.wr, e] <;>
        first | exact m.al8 | exact m.al16 | exact m.ld8 | exact m.ld16
  · constructor <;> simp only [spillAt, h.bp, sy, h.rd, h.wr] <;>
      first | exact hs.al | exact hs.wr | exact hs.rd | exact hs.sep8 | exact hs.sep16

theorem next {b src r0 r1 : Addr} {a n : Nat} (i : SseInput s.vg b)
    (e : b = src + BitVec.ofNat 64 (16 * n)) {u : S}
    (ac : Acc u (step t b r0 r1 (hashed s src r0 r1 a n))) :
    Acc u (hashed s src r0 r1 a (n + 1)) := by
  refine ⟨ac.lt, ac.mod.trans ?_⟩
  rw [hashed_succ, ← e]
  unfold step
  rw [← block16_val, h.read _ i.lo, h.read _ i.hi, block16_val]
  exact (Nat.mod_modEq _ _).symm

theorem advance (u : S) (bp : u.vg.gpr .rbp = t.vg.gpr .rbp) (x y : BitVec 128) :
    SseFrame s (j + 1) (mix u { t with vg := { t.vg with
      xmm := quad diagV (quad colV t.vg.xmm)
      mem := (t.vg.mem.writeW (spillAt t.vg 80) x).writeW (spillAt t.vg 80) y } }) := by
  refine ⟨?_, bp.trans h.bp, h.others, h.wr, h.lo, .inr ⟨y, ?_⟩⟩
  · rw [Function.iterate_succ_apply']
    exact congrArg (fun v => quad diagV (quad colV v)) h.xmm
  · rcases h.mem with e | ⟨_, e⟩ <;> simp only [mix, spillAt, h.bp, e, writeW_writeW]

theorem scalar {u : S} {gs : List Reg} (f : Frame t u gs) (bp : Reg.rbp ∉ gs) (mem : u.vg.mem = t.vg.mem) : SseFrame s j u :=
  ⟨f.xmm.trans h.xmm, (f.gpr .rbp bp).trans h.bp, f.others.trans h.others, f.wr.trans h.wr,
    f.lo.trans h.lo, by rw [mem]; exact h.mem⟩

end SseFrame

namespace Sse

def fused (d : Bool) := if d then SealSse.mainRounds else OpenSse.mainLoopRounds
def extra (d : Bool) := if d then SealSse.mainRounds_1 else OpenSse.mainLoopRounds_1

def body (d : Bool) : Prog I :=
  let inner : Prog I := .loop (.block (fused d)) .ge
  if d then seqs [.block SealSse.align32, inner, .block (extra d)]
  else seqs [inner, .block (extra d)]

/-- The nested loops in both main paths, including seal's alignment directive. -/
def main (d : Bool) : Prog I := .loop (body d) .g

example : (innerLoops false sealSse).head? = some (main true) ∧
    (innerLoops false openSse).head? = some (main false) := ⟨rfl, rfl⟩

/-- The first seal batch has twelve blocks ready to hash, subsequent batches
and open have sixteen. The difference is the number of extra hashes. -/
structure Setup (d : Bool) (s : S) (r0 r1 : Addr) (b : Nat) : Prop where
  limit : b ≤ 8
  openCount : d = false → b = 4
  key : Key s (s.vg.gpr .rbp) r0 r1
  hr0 : r0.toNat < 2 ^ 60
  hr1 : r1.toNat < 2 ^ 60
  masks : Masks s.vg
  spill : Spill s.vg
  read : ∀ i < 20 - b, SseInput s.vg (s.vg.gpr (cursor d) + BitVec.ofNat 64 (16 * i))

/-- After j double rounds and q extra hashes. -/
private structure Inv (d : Bool) (s : S) (r0 r1 : Addr) (a b q j : Nat) (t : S) : Prop where
  frame : SseFrame s j t
  keep : ∀ r ∉ Reg.rcx :: counter d :: cursor d :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  ptr : t.vg.gpr (cursor d) = s.vg.gpr (cursor d) + BitVec.ofNat 64 (16 * (j + q))
  count : t.vg.gpr (counter d) = BitVec.ofNat 64 b - BitVec.ofNat 64 j
  outer : d = true → t.vg.gpr .rcx = BitVec.ofNat 64 (10 - b - q)
  acc : Acc t (hashed s (s.vg.gpr (cursor d)) r0 r1 a (j + q))

private theorem ge_dec (x : Addr) (b j : Nat) (hb : b ≤ 8) (hj : j < 10)
    (hx : x = BitVec.ofNat 64 b - BitVec.ofNat 64 j) :
    some ((x - 1).msb == subOverflow x 1 (x - 1)) = some (decide (j < b)) := by
  have table : ∀ i : Fin 19, let y := BitVec.ofNat 64 i.val - 9
                            ((y - 1).msb == subOverflow y 1 (y - 1)) = decide (9 < i.val) := by decide +kernel
  let i : Fin 19 := ⟨b + 9 - j, by omega⟩
  have eq : x = BitVec.ofNat 64 i.val - 9 := by
    have sum := congrArg (BitVec.ofNat 64) (show i.val + j = b + 9 by simp only [i]; omega)
    rw [BitVec.ofNat_add, BitVec.ofNat_add] at sum
    bv_omega
  simp only [eq, table i, show 9 < i.val ↔ j < b by simp only [i]; omega]

variable {d : Bool} {s : S} {r0 r1 : Addr} {a b q j : Nat} {t : S}

private theorem round (k : Setup d s r0 r1 b) (h : Inv d s r0 r1 a b q j t)
    (hj : j < 10) (hq : q < 10 - b) :
    ∃ u tr, Exec I (.block (fused d)) t tr u ∧
      I.eval .ge u = some (decide (j < b)) ∧ Inv d s r0 r1 a b q (j + 1) u := by
  have i : SseInput s.vg (t.vg.gpr (cursor d)) := by rw [h.ptr]; exact k.read _ (by omega)
  have it := h.frame.input i
  obtain ⟨hm, hs⟩ := h.frame.masks k.masks k.spill
  obtain ⟨v, tr, ev, ac, ptr, fv⟩ := sse_main_round d t _ _ _ (h.frame.key k.key)
    k.hr0 k.hr1 _ h.acc hm hs it.rd it.lo it.hi
  have cnt := (fv.gpr (counter d) (by cases d <;> decide)).trans h.count
  have bp : (decR v.vg (counter d)).gpr .rbp = t.vg.gpr .rbp := by
    rw [gpr_decR, ite_eq_right (by cases d <;> decide), fv.gpr _ (by cases d <;> decide)]
  refine ⟨_, tr, Exec.block ev, ge_dec _ _ _ k.limit hj cnt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.frame.advance { v with vg := decR v.vg (counter d) } bp (spillRow t.vg.xmm)
      (spillRow (quad colV t.vg.xmm))
  · intro r hr
    have ne := hr
    simp only [List.mem_cons, not_or] at ne
    change (decR v.vg (counter d)).gpr r = _
    rw [gpr_decR, ite_eq_right ne.2.1, fv.gpr _ (by simpa only [List.mem_cons, not_or] using ne.2.2)]
    exact h.keep r hr
  · change (decR v.vg (counter d)).gpr (cursor d) = _
    rw [gpr_decR, ite_eq_right (by cases d <;> decide), ptr, h.ptr, add_ofNat,
      show j + 1 + q = j + q + 1 by omega, Nat.mul_succ]
  · change (decR v.vg (counter d)).gpr (counter d) = _
    rw [gpr_decR, ite_eq_left rfl, cnt, BitVec.ofNat_add]
    bv_omega
  · rintro rfl
    exact (fv.gpr .rcx (by decide)).trans (h.outer rfl)
  · rw [show j + 1 + q = j + q + 1 by omega]
    have acc := h.frame.next i h.ptr ac
    cases d <;> exact ⟨acc.lt, acc.mod⟩

private def finishHash (d : Bool) (g : State) : State :=
  let g := g.setReg (cursor d) (g.gpr (cursor d) + 16)
  if d then decR g .rcx else
    let n := g.gpr .rcx
    arithFlags g (n - (-6)) (n.toNat < (-6#64).toNat) (subOverflow n (-6) (n - (-6)))

private theorem extra_eq (k : Setup d s r0 r1 b) (h : Inv d s r0 r1 a b q j t)
    (hj : j = b + q + 1) (hq : q < 10 - b) :
    ∃ u tr, Exec I (.block (extra d)) t tr u ∧
      I.eval .g u = some (decide (q + 1 < 10 - b)) ∧ Inv d s r0 r1 a b (q + 1) j u := by
  let o := m (cursor d) 0
  have addr : t.vg.ea o = t.vg.gpr (cursor d) := by simp [o, m, State.ea]
  have i : SseInput s.vg (t.vg.gpr (cursor d)) := by rw [h.ptr]; exact k.read _ (by omega)
  have rd := (h.frame.input i).rd
  obtain ⟨v, tr, ac, mem, f⟩ := hash_ok mul_multiplies t o (by cases d <;> decide) (by cases d <;> decide)
    (by rw [addr]; simpa using InRegions.sub rd 0 8 (by decide))
    (by rw [addr]; exact InRegions.sub rd 8 8 (by decide)) _ _ _ (h.frame.key k.key) k.hr0 k.hr1 _ h.acc
  rw [addr] at ac
  have av := h.frame.next i h.ptr ac
  let u : S := { v with vg := finishHash d v.vg }
  have run : ∃ w, execBlock I (extra d) t = some (u, w) := by
    cases d
    · have e : execBlock I [.lea .r8 (m .r8 16), .vg (.alu .cmp .rcx (.imm (-6)))] v = some (u, []) := rfl
      exact ⟨_, execBlock_append_of tr e⟩
    · have e : execBlock I [.lea .rdi (m .rdi 16), .dec .rcx] v = some (u, []) := rfl
      exact ⟨_, execBlock_append_of tr e⟩
  have fu : Frame t u (Reg.rcx :: cursor d :: hashClobbers) := by
    refine ⟨?_, by cases d <;> exact f.others, by cases d <;> exact f.wr, by cases d <;> exact f.xmm, f.lo⟩
    intro r hr
    rw [List.mem_cons, List.mem_cons, not_or, not_or] at hr
    cases d <;> simp only [u, finishHash, Bool.false_eq_true, ↓reduceIte, gpr_decR, hr.1, arithFlags,
      gpr_setFlags, gpr_setReg, hr.2.1, f.gpr _ hr.2.2]
  let z : Fin 10 := ⟨10 - b - (q + 1), by omega⟩
  have pos : decide (0 < z.val) = decide (q + 1 < 10 - b) := by simp [z]
  have sealCount : d = true → v.vg.gpr .rcx = BitVec.ofNat 64 z.val + 1 := by
    intro hd
    rw [f.gpr _ (by decide), h.outer hd, show 10 - b - q = z.val + 1 by simp only [z]; omega, BitVec.ofNat_add]
    rfl
  obtain ⟨w, e⟩ := run
  refine ⟨u, w, Exec.block e, ?_, h.frame.scalar fu (by cases d <;> decide) (by cases d <;> exact mem), ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [← pos]
    cases d
    · have count : v.vg.gpr .rcx = BitVec.ofNat 64 z.val - 6 := by
        have b4 := k.openCount rfl
        have sum := congrArg (BitVec.ofNat 64) (show z.val + j = 10 by simp only [z]; omega)
        rw [BitVec.ofNat_add] at sum
        rw [f.gpr _ (by decide), show t.vg.gpr .rcx = _ from h.count, b4]
        bv_omega
      let n := v.vg.gpr .rcx
      change some (!(n - (-6) == 0) && (n - (-6)).msb == subOverflow n (-6) (n - (-6))) = _
      unfold n
      rw [count]
      exact (by decide +kernel : ∀ i : Fin 10, let x := BitVec.ofNat 64 i.val - 6
        some (!(x - (-6) == 0) && (x - (-6)).msb == subOverflow x (-6) (x - (-6))) = some (decide (0 < i.val))) z
    · let n := v.vg.gpr .rcx
      change some (!(n - 1 == 0) && (n - 1).msb == subOverflow n 1 (n - 1)) = _
      unfold n
      rw [sealCount rfl]
      exact (by decide +kernel : ∀ i : Fin 10, let x := BitVec.ofNat 64 i.val + 1
        some (!(x - 1 == 0) && (x - 1).msb == subOverflow x 1 (x - 1)) = some (decide (0 < i.val))) z
  · intro r hr
    exact (fu.gpr r (by simp only [List.mem_cons, not_or] at hr ⊢; exact ⟨hr.1, hr.2.2⟩)).trans (h.keep r hr)
  · have ptr : u.vg.gpr (cursor d) = v.vg.gpr (cursor d) + 16#64 := by cases d <;> rfl
    rw [ptr]
    rw [f.gpr _ (by cases d <;> decide), h.ptr, add_ofNat, ← Nat.add_assoc, Nat.mul_succ]
  · cases d
    · exact (f.gpr .rcx (by decide)).trans h.count
    · exact (f.gpr .r8 (by decide)).trans h.count
  · rintro rfl
    change v.vg.gpr .rcx - 1 = _
    rw [sealCount rfl, BitVec.add_sub_cancel]
  · rw [← Nat.add_assoc]
    cases d <;> exact ⟨av.lt, av.mod⟩

/-- The first inner run stops just past zero. The following runs enter
with a negative counter and exit after one iteration. -/
private theorem inner (k : Setup d s r0 r1 b) (h : Inv d s r0 r1 a b q j t)
    (hq : q < 10 - b) (start : j = if q = 0 then 0 else b + q) :
    ∃ u tr, Exec I (.loop (.block (fused d)) .ge) t tr u ∧ Inv d s r0 r1 a b q (b + q + 1) u := by
  by_cases zero : q = 0
  · subst q
    simp only [ite_true, Nat.add_zero] at start ⊢
    subst j
    refine loop_exists (Inv d s r0 r1 a b 0) (b + 1) ?_ b 0 t (by omega) h
    intro j v hv hj
    obtain ⟨u, w, e, g, i⟩ := round k hv (by omega) hq
    exact ⟨u, w, e, by simpa using g, i⟩
  · rw [ite_eq_right zero] at start
    subst j
    obtain ⟨u, w, e, g, i⟩ := round k h (by omega) hq
    exact ⟨u, _, Exec.loopExit e (by simpa using g), i⟩

/-- Ten rounds on four blocks, hashing 192 bytes in the initial seal
batch and 256 bytes in open and subsequent seal batches. -/
theorem main_loop (k : Setup d s r0 r1 b) (acc : Acc s a)
    (count : s.vg.gpr (counter d) = BitVec.ofNat 64 b)
    (outer : d = true → s.vg.gpr .rcx = BitVec.ofNat 64 (10 - b)) :
    ∃ t tr, Exec I (main d) s tr t ∧ SseFrame s 10 t ∧
      (∀ r ∉ Reg.rcx :: counter d :: cursor d :: hashClobbers, t.vg.gpr r = s.vg.gpr r) ∧
      t.vg.gpr (cursor d) = s.vg.gpr (cursor d) + BitVec.ofNat 64 (16 * (20 - b)) ∧
      t.vg.gpr (counter d) = BitVec.ofNat 64 b - 10 ∧ (d = true → t.vg.gpr .rcx = 0) ∧
      Acc t (hashed s (s.vg.gpr (cursor d)) r0 r1 a (20 - b)) := by
  let inv := fun q => Inv d s r0 r1 a b q (if q = 0 then 0 else b + q)
  have init : inv 0 s := ⟨SseFrame.initial s, fun _ _ => rfl, by simp, by simpa using count, outer,
    by simpa [hashed, bytesAt] using acc⟩
  have hb := k.limit
  have run : ∀ q t, inv q t → q < 10 - b → ∃ u w, Exec I (body d) t w u ∧
      I.eval .g u = some (decide (q + 1 < 10 - b)) ∧ inv (q + 1) u := by
    intro q t h hq
    obtain ⟨v, _, e, hv⟩ := inner k h hq rfl
    obtain ⟨u, _, e', g, hu⟩ := extra_eq k hv rfl hq
    have out : inv (q + 1) u := by simpa only [inv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_assoc] using hu
    cases d
    · exact ⟨u, _, Exec.seq e e', g, out⟩
    · have al : execBlock I SealSse.align32 t = some (t, []) := rfl
      exact ⟨u, _, Exec.seq (Exec.block al) (Exec.seq e e'), g, out⟩
  obtain ⟨t, w, e, h⟩ := loop_exists inv (10 - b) run (9 - b) 0 s (by omega) init
  simp only [inv, ite_eq_right (by omega : 10 - b ≠ 0), show b + (10 - b) = 10 by omega] at h
  rw [show 20 - b = 10 + (10 - b) by omega]
  exact ⟨t, w, e, h.frame, h.keep, h.ptr, h.count, by simpa using h.outer, h.acc⟩

end Sse
end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Sse.main_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Sse.main_loop
