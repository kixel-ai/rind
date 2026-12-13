module
public import Rind.Aarch64.VpaesPreheat
@[expose] public section

/-! A core reads one public word, the round count. Its address comes
from x2. Once the count and the pointer are in x8 and x9, even the
loop invariant follows from the register-only taint check. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.aarch64.taint

namespace rind.aarch64.vpaes

/-- The four bytes of the public key-size field in AES_KEY. -/
def count (s : S) := s.vg.mem.read (s.vg.gpr .x2 + BitVec.ofNat 64 240) 4

/-- x2 points at the schedule. No other bytes of it need be public. -/
structure CorePublic (s u : S) : Prop where
  key : s.vg.gpr .x2 = u.vg.gpr .x2
  rounds : count s = count u
  table : s.vg.syms consts = u.vg.syms consts
  stack : s.vg.sp = u.vg.sp

private theorem read_rounds {s u : S} {t : List Leak}
    (he : Exec I (.block loadRounds) s t u) :
    t = [.addr (s.vg.gpr .x2 + 240)] ∧
    u.vg.gpr .x8 = (count s).setWidth 64 ∧ u.vg.gpr .x9 = s.vg.gpr .x2 ∧
    u.vg.sp = s.vg.sp ∧ u.vg.syms = s.vg.syms ∧
    ∀ r, r ≠ .x8 → r ≠ .x9 → u.vg.gpr r = s.vg.gpr r := by
  cases he with | block e =>
  by_cases h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2 + BitVec.ofNat 64 240) 4
  · rw [execBlock_acc, loadRounds] at e
    simp (config := { decide := true }) only [execAcc_cons, execAcc_nil, Rind.AArch64.exec,
      VG.AArch64.exec, VG.AArch64.addr, Size.bytes, VG.AArch64.State.load, gpr_write, rd_write,
      wr_write, mem_write, Rind.AArch64.addrs, VG.AArch64.addrs, h, Option.map_some,
      Option.bind_some, Option.some.injEq, Prod.mk.injEq, ↓reduceIte] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro r h8 h9
    simp [VG.AArch64.State.write, h8, h9]
  · simp (config := { decide := true }) [execBlock, I, Rind.AArch64.isa, loadRounds, Rind.AArch64.exec,
      VG.AArch64.exec, VG.AArch64.addr, Size.bytes, VG.AArch64.State.load, VG.AArch64.State.write, h] at e

def checkedCore (p : Prog I) : Prop :=
  ∃ tail, p = .seq (.block loadRounds) tail ∧
    ∀ keep : Bool, check [consts] tail ⟨if keep then 0x302 else 0x300, false⟩ =
      some ⟨if keep then 0xf02 else 0xf00, false⟩

/-- The public pointer and round count suffice for the one-block and
two-block forms in both directions. -/
theorem cores_checked :
    ∀ p ∈ [encryptOne, decryptOne, encryptPair, decryptPair], checkedCore p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> unfold checkedCore <;>
    refine ⟨_, rfl, ?_⟩ <;> intro keep <;> cases keep <;> decide +kernel

/-- If the caller also has a public output pointer, it stays public. -/
theorem core_agree {p : Prog I} (hp : checkedCore p) {s u s' u' : S} {t t' : List Leak}
    (h : CorePublic s u) (e : Exec I p s t s') (f : Exec I p u t' u')
    (keep : Bool) (out : keep → s.vg.gpr .x1 = u.vg.gpr .x1) :
    t = t' ∧ s'.vg.sp = u'.vg.sp ∧ (keep → s'.vg.gpr .x1 = u'.vg.gpr .x1) := by
  obtain ⟨tail, rfl, hc⟩ := hp
  cases e with | @seq _ _ _ a _ _ _ e₀ e₁ =>
  cases f with | @seq _ _ _ b _ _ _ f₀ f₁ =>
  obtain ⟨et, e8, e9, es, ey, er⟩ := read_rounds e₀
  obtain ⟨ft, f8, f9, fs, fy, fr⟩ := read_rounds f₀
  have hA : Agree [consts] ⟨if keep then 0x302 else 0x300, false⟩ a b := by
    refine ⟨?_, by simp, by rw [es, fs, h.stack], ?_⟩
    · intro r hr
      have hr' : r = .x8 ∨ r = .x9 ∨ (r = .x1 ∧ keep) := by
        cases keep <;> cases r <;> first | decide | contradiction
      rcases hr' with rfl | rfl | ⟨rfl, hk⟩
      · rw [e8, f8, h.rounds]
      · rw [e9, f9, h.key]
      · rw [er _ (by decide) (by decide), fr .x1 (by decide) (by decide), out hk]
    · intro n hn
      obtain rfl : n = consts := by simpa using hn
      rw [ey, fy, h.table]
  obtain ⟨ht, ha⟩ := check_sound (hc keep) hA e₁ f₁
  exact ⟨by rw [et, ft, h.key, ht], ha.2.2.1, fun hk => ha.1 .x1 (by rw [hk]; decide)⟩

theorem core_constant_time (p : Prog I) (hp : checkedCore p) :
    ConstantTime I (fun _ => True) CorePublic p :=
  fun _ _ _ _ _ _ _ _ h e f => (core_agree hp h e f false (by simp)).1

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.cores_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.cores_checked

/-- info: 'rind.aarch64.vpaes.core_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.core_constant_time
