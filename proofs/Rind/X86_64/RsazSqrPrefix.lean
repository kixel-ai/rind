module
public import Rind.X86_64.RsazSqrSpec
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul (word320 pushes_other proTrace)
open Rind.X86_64.RsazSqr

namespace rind.x86_64.rsaz_sqr

/-- Aligned scratch base, after reserving the optional modulus copy. -/
def base (s : S) := sqrFrame (afterCopy (s.vg.gpr .rsp) (s.vg.gpr .rdx))

theorem frame_bounds {s : S} {n : Nat} {rest : List Region} (h : Pre s n rest) :
    (base s).toNat + 880 ≤ (s.vg.gpr .rsp).toNat ∧
    (s.vg.gpr .rsp).toNat ≤ (base s).toNat + 3247 ∧ (base s).toNat % 1024 = 0 := by
  have lo := h.lo
  have sp1 : (s.vg.gpr .rsp - 880#64).toNat = (s.vg.gpr .rsp).toNat - 880 := by bv_omega
  rw [base, sqrFrame_toNat, afterCopy]
  split
  · omega
  · rw [copyFrame_toNat (by omega)]
    omega

/-- Every limb outside the frame survives the stack changes. -/
theorem off_word {M M' : Mem} {X sp : Addr} (hX : X.toNat + 320 ≤ 2 ^ 64) (oX : Off X sp)
    (hMy : ∀ y : Addr, y.toNat + 3248 ≤ sp.toNat ∨ sp.toNat ≤ y.toNat → M y = M' y)
    (c : Nat) (c8 : c % 8 = 0) : word320 M X c = word320 M' X c := by
  unfold word320
  split
  · apply readW_congr; intro k hk
    apply hMy
    have : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    unfold Off at oX
    bv_omega
  · rfl

/-- The exact states bracketing the page test and first eight loads. -/
structure Prepared (s u : S) (n : Nat) (rest : List Region) : Prop where
  stages : ∃ a b, Saved s a (s.vg.gpr .rsp) n rest ∧
    Copied a b (s.vg.gpr .rsp) (s.vg.gpr .rdx) n rest ∧
    Loaded b u (afterCopy (s.vg.gpr .rsp) (s.vg.gpr .rdx)) (s.vg.gpr .rsi)
      (n + ((s.vg.gpr .rsp).toNat - (afterCopy (s.vg.gpr .rsp) (s.vg.gpr .rdx)).toNat)) rest
  input : ∀ i < 36, word320 u.vg.mem (s.vg.gpr .rsi) (8*i) = word320 s.vg.mem (s.vg.gpr .rsi) (8*i)
  modulus : ∀ i < 40, word320 u.vg.mem (modPtr (s.vg.gpr .rsp) (s.vg.gpr .rdx)) (8*i) =
    word320 s.vg.mem (s.vg.gpr .rdx) (8*i)
  wr : u.vg.wr = ⟨base s, n + ((s.vg.gpr .rsp).toNat - (base s).toNat)⟩ :: rest

theorem prefix_ok {s : S} {n : Nat} {rest : List Region} (h : Pre s n rest) :
    ∃ a b u, execBlock I prologue s = some (a, proTrace (s.vg.gpr .rsp)) ∧
      Exec I (.ite (.vg .e) (.block []) (.block copy)) a (branchLeaks (s.vg.gpr .rsp) (s.vg.gpr .rdx)) b ∧
      execBlock I setup b = some (u, setupLeaks (s.vg.gpr .rsi)) ∧ Prepared s u n rest := by
  have lo := h.lo
  obtain ⟨a, ea, p⟩ := prologue_case s _ n rest rfl h.wr (by omega) (by omega)
  have far : ∀ y : Addr, y.toNat + 3248 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
      a.vg.mem y = s.vg.mem y := by
    intro y hy
    rw [p.mem]
    exact pushes_other _ _ _ _ (by omega) (by omega)
  obtain ⟨b, eb, q⟩ := sqr_branch_ok s a _ n rest p lo h.rM h.hM (by
    intro c hc h1 h2
    rw [off_word h.hM h.oM far c hc, show c = 8 * (c / 8) by omega]
    exact h.zM _ (by omega) (by omega))
  obtain ⟨u, eu, l⟩ := sqr_setup_ok b _ (s.vg.gpr .rsi) _ rest q.rsp q.wr q.aligned
    ((q.gpr .rsi (by decide) (by decide)).trans p.rsi) (by rw [q.rd, p.rd]; exact h.rA) h.hA
  refine ⟨a, b, u, ea, eb, eu, ⟨a, b, p, q, l⟩, ?_, ?_, ?_⟩
  · intro i hi
    apply off_word h.hA h.oA _ _ (by omega)
    intro y hy
    have := q.sp2
    rw [l.mem, q.mem y (by omega), far y hy]
  · intro i hi
    rw [l.mem, q.nw _ (by omega) (by omega), off_word h.hM h.oM far _ (by omega)]
  · rw [l.wr, base]
    have := q.sp2'
    have := sqrFrame_toNat (afterCopy (s.vg.gpr .rsp) (s.vg.gpr .rdx))
    congr 2
    omega

end rind.x86_64.rsaz_sqr
