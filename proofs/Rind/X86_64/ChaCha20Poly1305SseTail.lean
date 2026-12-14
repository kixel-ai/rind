module
public import Rind.X86_64.ChaCha20Poly1305SseLoops
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305 OpenSse
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# The SSE4.1 open's 193–256 byte tail

Both loops hash at rsi + r8. The first runs ten double rounds, spilling
twice per half round. The second stops at the length rounded down to a
whole block. All those bytes are authenticated before the first store.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.SseTail

/-- The two loops and the calculation of the second limit. -/
def code : Prog I := seqs [.loop (.block tail256RoundsAndX1hash) (.vg .b),
  .block tail256RoundsAndX1hash_1, .loop (.block tail256Hash) (.vg .b)]

private structure Inv (s : S) (r0 r1 : Addr) (a j : Nat) (t : S) : Prop where
  frame : SseFrame s (min j 10) t
  keep : ∀ r ∉ Reg.rcx :: .r8 :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  offset : t.vg.gpr .r8 = BitVec.ofNat 64 (16 * j)
  acc : Acc t (hashed s (s.vg.gpr .rsi) r0 r1 a j)

private def advance (g : State) (limit : Addr) : State :=
  let n := g.gpr .r8 + 16
  arithFlags (g.setReg .r8 n) (n - limit) (n.toNat < limit.toNat) (subOverflow n limit (n - limit))

private theorem advance_ok (v : S) (n j : Nat) (hj : j < n) (hn : n ≤ 16)
    (off : v.vg.gpr .r8 = BitVec.ofNat 64 (16 * j)) :
    let g := advance v.vg (BitVec.ofNat 64 (16 * n))
    g.gpr .r8 = BitVec.ofNat 64 (16 * (j + 1)) ∧ g.cf = some (decide (j + 1 < n)) := by
  have e : v.vg.gpr .r8 + 16 = BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [off, Nat.mul_succ, BitVec.ofNat_add]
    rfl
  refine ⟨e, ?_⟩
  change some (decide ((v.vg.gpr .r8 + 16).toNat < (BitVec.ofNat 64 (16 * n)).toNat)) = _
  simp only [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (j + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64), Nat.mul_lt_mul_left (by decide : 0 < 16)]

private theorem hash (s : S) (r0 r1 : Addr) (k : Key s (s.vg.gpr .rbp) r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a j : Nat) (t : S) (h : Inv s r0 r1 a j t)
    (i : SseInput s.vg (s.vg.gpr .rsi + BitVec.ofNat 64 (16 * j))) :
    ∃ v w, execBlock I (addAt (mi .rsi .r8 0) ++ mul) t = some (v, w) ∧ Clear .sse t.vg w ∧
      Acc v (hashed s (s.vg.gpr .rsi) r0 r1 a (j + 1)) ∧ v.vg.mem = t.vg.mem ∧ Frame t v hashClobbers := by
  have addr : t.vg.ea (mi .rsi .r8 0) = s.vg.gpr .rsi + BitVec.ofNat 64 (16 * j) := by
    simp [mi, State.ea, h.keep .rsi (by decide), h.offset]
  have it := h.frame.input i
  obtain ⟨v, e, ac, mem, f⟩ := hash_ok mul_multiplies t (mi .rsi .r8 0) (by decide) (by decide)
    (by rw [addr]; simpa using InRegions.sub it.rd 0 8 (by decide))
    (by rw [addr]; exact InRegions.sub it.rd 8 8 (by decide)) _ _ _ (h.frame.key k) hr0 hr1 _ h.acc
  rw [addr] at e ac
  have clear := clear_sse _ _ it.lo it.hi
  rw [h.frame.bp] at clear
  exact ⟨v, _, e, clear, h.frame.next i rfl ac, mem, f⟩

/-- Masking off the low nibble rounds the byte count down to whole blocks. -/
theorem round_down (x : Addr) : x &&& (-16#64) = BitVec.ofNat 64 (16 * (x.toNat / 16)) := by
  have mask : x &&& (-16#64) = x >>> 4 <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h16 : (-16#64).getLsbD i = decide (4 ≤ i) := by interval_cases i <;> rfl
    rw [BitVec.getLsbD_and, h16, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 4 ≤ i
    · simp [h, hi, show 4 + (i - 4) = i by omega]
    · simp [h]
  rw [mask, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]

/-- Execute both loops up to feed-forward, authenticating every full block. -/
theorem correct (s : S) (r0 r1 : Addr) (k : Key s (s.vg.gpr .rbp) r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : Masks s.vg) (hs : Spill s.vg) (zero : s.vg.gpr .r8 = 0)
    (lo : 192 < (s.vg.gpr .rbx).toNat) (hi : (s.vg.gpr .rbx).toNat ≤ 256)
    (read : ∀ i < (s.vg.gpr .rbx).toNat / 16, SseInput s.vg (s.vg.gpr .rsi + BitVec.ofNat 64 (16 * i))) :
    let n := (s.vg.gpr .rbx).toNat / 16
    ∃ t tr, Exec I code s tr t ∧ SseFrame s 10 t ∧
      (∀ r ∉ Reg.rcx :: .r8 :: hashClobbers, t.vg.gpr r = s.vg.gpr r) ∧
      t.vg.gpr .r8 = BitVec.ofNat 64 (16 * n) ∧ t.vg.gpr .rcx = BitVec.ofNat 64 (16 * n) ∧
      Acc t (hashed s (s.vg.gpr .rsi) r0 r1 a n) := by
  intro n
  have hn : 12 ≤ n ∧ n ≤ 16 := by unfold n; omega
  have init : Inv s r0 r1 a 0 s :=
    ⟨SseFrame.initial s, fun _ _ => rfl, zero, by simpa [hashed, VG.Spec.Poly1305.bytesAt] using acc⟩
  have rounds : ∀ j t, Inv s r0 r1 a j t → j < 10 → ∃ u w, Exec I (.block tail256RoundsAndX1hash) t w u ∧
      I.eval (.vg .b) u = some (decide (j + 1 < 10)) ∧ Inv s r0 r1 a (j + 1) u := by
    intro j t h hj
    obtain ⟨v, w, e, clear, av, _, f⟩ := hash s _ _ k hr0 hr1 a j t h (read j (by omega))
    let u : S := { v with vg := advance v.vg 160 }
    have run : execBlock I [.vg (.alu .add .r8 (.imm 16)), .vg (.alu .cmp .r8 (.imm 160))] v =
        some (u, []) := rfl
    have ex := execBlock_append_of e run
    rw [List.append_nil] at ex
    obtain ⟨m, sp⟩ := h.frame.masks hm hs
    obtain ⟨_, ev⟩ := openSse_tail256_eq ex m sp clear
    obtain ⟨off, flag⟩ := advance_ok v 10 j hj (by decide) ((f.gpr _ (by decide)).trans h.offset)
    refine ⟨_, _, Exec.block ev, flag, ?_, ?_, off, ⟨av.lt, av.mod⟩⟩
    · have fr := h.frame.advance u (f.gpr .rbp (by decide)) (quad colV t.vg.xmm .xmm9)
        (quad diagV (quad colV t.vg.xmm) .xmm9)
      rw [min_eq_left (by omega : j ≤ 10)] at fr
      rw [min_eq_left (by omega : j + 1 ≤ 10)]
      exact fr
    · intro r hr
      have ne := hr
      rw [List.mem_cons, List.mem_cons, not_or, not_or] at ne
      change (advance v.vg 160).gpr r = _
      simp only [advance, arithFlags, gpr_setFlags, gpr_setReg, ne.2.1, ↓reduceIte, f.gpr _ ne.2.2, h.keep _ hr]
  obtain ⟨v, _, ev, hv⟩ := loop_exists (Inv s r0 r1 a) 10 rounds 9 0 s rfl init
  let m := v.vg.gpr .rbx &&& (-16#64)
  let u : S := { v with vg := (arithFlags (v.vg.setReg .rcx (v.vg.gpr .rbx)) m false false).setReg .rcx m }
  have reset : execBlock I tail256RoundsAndX1hash_1 v = some (u, []) := rfl
  have cnt : u.vg.gpr .rcx = BitVec.ofNat 64 (16 * n) := by
    change m = _
    rw [show m = _ from round_down _, hv.keep .rbx (by decide)]
  let inv := fun j t => Inv s r0 r1 a j t ∧ 10 ≤ j ∧ t.vg.gpr .rcx = BitVec.ofNat 64 (16 * n)
  have start : inv 10 u := by
    refine ⟨⟨hv.frame.scalar (gs := [.rcx]) ?_ (by decide) rfl, ?_, hv.offset, ⟨hv.acc.lt, hv.acc.mod⟩⟩,
      le_rfl, cnt⟩
    · exact ⟨fun r hr => by simp [u, arithFlags, show r ≠ .rcx by simpa using hr], rfl, rfl, rfl, rfl⟩
    · intro r hr
      have ne : r ≠ .rcx := fun e => hr (by simp [e])
      simp [u, arithFlags, ne, hv.keep _ hr]
  have rest : ∀ j t, inv j t → j < n → ∃ out w, Exec I (.block tail256Hash) t w out ∧
      I.eval (.vg .b) out = some (decide (j + 1 < n)) ∧ inv (j + 1) out := by
    rintro j t ⟨h, low, c⟩ hj
    obtain ⟨z, w, e, _, az, mem, f⟩ := hash s _ _ k hr0 hr1 a j t h (read j hj)
    let out : S := { z with vg := advance z.vg (z.vg.gpr .rcx) }
    have run : execBlock I [.vg (.alu .add .r8 (.imm 16)), .vg (.alu .cmp .r8 (.reg .rcx))] z =
        some (out, []) := rfl
    have cz := (f.gpr .rcx (by decide)).trans c
    have adv := advance_ok z n j hj hn.2 ((f.gpr _ (by decide)).trans h.offset)
    rw [← cz] at adv
    have fo : Frame t out (.r8 :: hashClobbers) := by
      refine ⟨?_, f.others, f.wr, f.xmm, f.lo⟩
      intro r hr
      rw [List.mem_cons, not_or] at hr
      simp only [out, advance, arithFlags, gpr_setFlags, gpr_setReg, hr.1, ↓reduceIte, f.gpr _ hr.2]
    refine ⟨out, _, Exec.block (execBlock_append_of e run), adv.2, ⟨?_, ?_, adv.1, ⟨az.lt, az.mod⟩⟩,
      by omega, cz⟩
    · rw [min_eq_right (by omega : 10 ≤ j + 1), ← min_eq_right low]
      exact h.frame.scalar fo (by decide) mem
    · intro r hr
      exact (fo.gpr r fun e => hr (List.mem_cons_of_mem _ e)).trans (h.keep _ hr)
  obtain ⟨out, _, eo, h, _, c⟩ := loop_exists inv n rest (n - 11) 10 u (by omega) start
  exact ⟨out, _, Exec.seq ev (Exec.seq (Exec.block reset) eo), by simpa [min_eq_right (by omega : 10 ≤ n)] using h.frame,
    h.keep, h.offset, c, h.acc⟩

end rind.x86_64.chacha20poly1305asm.Interleave.SseTail

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.SseTail.correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.SseTail.correct
