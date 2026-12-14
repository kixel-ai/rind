module
public import Rind.Aarch64.VpaesPreheat
public import VerifiedGarbage.Proof.Framework.Mem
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

/-- The input and output may alias. Only the stack frame has to be
separate from the public count for the leakage proof. -/
def FrameSafe (s : S) :=
  Mem.Sep (s.vg.gpr .x2 + 240) 4 (s.vg.sp - 16) 16

structure Public (s u : S) : Prop extends CorePublic s u where
  input : s.vg.gpr .x0 = u.vg.gpr .x0
  output : s.vg.gpr .x1 = u.vg.gpr .x1

def save (s : S) :=
  (s.vg.mem.write (s.vg.sp - 16) 8 s.x29).write (s.vg.sp - 16 + 8) 8 (s.vg.gpr .x30)

private theorem start {s u : S} {t : List Leak} (h : FrameSafe s)
    (e : Exec I (.block [.stpFrame, .movFp, .ld1 1 .b16 .v7 .x0 false]) s t u) :
    t = [.addr (s.vg.sp - 16), .addr (s.vg.sp - 16 + 8), .addr (s.vg.gpr .x0)] ∧
    u.vg.sp = s.vg.sp - 16 ∧ u.vg.gpr = s.vg.gpr ∧ u.vg.syms = s.vg.syms ∧ count u = count s := by
  cases e with | block x =>
  simp only [execBlock, I, Rind.AArch64.isa, Rind.AArch64.exec, Rind.AArch64.ldVecs,
    Rind.AArch64.advance, VG.AArch64.State.store, VG.AArch64.State.load, Nat.reduceLeDiff, and_self, ↓reduceIte] at x
  repeat' first | simp only [Option.map_some, Option.bind_some, Option.bind_none, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at x | split_ifs at x | contradiction
  obtain ⟨rfl, rfl⟩ := x
  refine ⟨by simp [Rind.AArch64.addrs]; bv_omega, rfl, rfl, rfl, ?_⟩
  change (save s).read (s.vg.gpr .x2 + 240) 4 = _
  unfold save
  apply Mem.read_congr
  intro i hi
  have h₀ := h (s.vg.gpr .x2 + 240 + BitVec.ofNat 64 i)
    (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hi)
  rw [Mem.write_apply (by bv_omega), Mem.write_apply (by bv_omega)]

private theorem finish {s u : S} {t : List Leak}
    (e : Exec I (.block [.st1 1 .b16 .v0 .x1 false, .restoreFrame16]) s t u) :
    t = [.addr (s.vg.gpr .x1), .addr s.vg.sp, .addr (s.vg.sp + 8)] := by
  cases e with | block x =>
  simp only [execBlock, I, Rind.AArch64.isa, Rind.AArch64.exec, Rind.AArch64.stVecs,
    Rind.AArch64.advance, VG.AArch64.State.store, VG.AArch64.State.load, Nat.reduceLeDiff, and_self, ↓reduceIte] at x
  repeat' first | simp only [Option.map_some, Option.bind_some, Option.bind_none, Option.map_none,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at x | split_ifs at x | contradiction
  simpa [Rind.AArch64.addrs] using x.2.symm

private theorem direct {s u : S} {t : List Leak} {p : Prog I} {n : String}
    (e : Exec I (.call n p) s t u) :
    ∃ a, Exec I p a t u ∧ a.vg.gpr .x1 = s.vg.gpr .x1 ∧ a.vg.gpr .x2 = s.vg.gpr .x2 ∧
      a.vg.sp = s.vg.sp ∧ a.vg.syms = s.vg.syms ∧ count a = count s := by
  obtain ⟨a, f, g, sp, syms, mem⟩ := direct_call e
  have k := g .x2 (by decide) (by decide) (by decide)
  exact ⟨a, f, g .x1 (by decide) (by decide) (by decide), k, sp, syms, by rw [count, mem, k]; rfl⟩

private theorem ld_mem {g g' : VG.AArch64.State} {a : Addr} {r : VReg} {n : Nat}
    (h : Rind.AArch64.ldVecs g a r n = some g') : g'.mem = g.mem ∧ g'.gpr = g.gpr := by
  induction n generalizing g r a with
  | zero => simp only [Rind.AArch64.ldVecs, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [Rind.AArch64.ldVecs, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    exact ih (g := g.setV r v) h

-- The table loaders can advance x10 and x11, leaving the schedule address intact.
private def keepsCount : Ins → Bool
  | .adrOffset d .. | .ld1 _ _ _ d _ => d != .x2
  | .moviB .. => true
  | _ => false

private theorem reads {s u : S} {t : List Leak} {is : List Ins}
    (h : is.all keepsCount) (he : execBlock I is s = some (u, t)) : count u = count s := by
  induction is generalizing s t with
  | nil => simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at he; rw [he.1]
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [execBlock] at he
    cases e : Rind.AArch64.exec i s with
    | none => rw [e] at he; contradiction
    | some a =>
      rw [e] at he
      obtain ⟨⟨b, t'⟩, hb, eq⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, _⟩ := eq
      refine (ih h.2 hb).trans ?_
      have hi := h.1
      cases i <;> simp only [keepsCount, Bool.false_eq_true, bne_iff_ne] at hi
      case moviB =>
        simp only [Rind.AArch64.exec, Option.some.injEq] at e; subst e; rfl
      case adrOffset =>
        simp only [Rind.AArch64.exec, Option.some.injEq] at e; subst e
        simp [count, VG.AArch64.State.write, Ne.symm hi]
      case ld1 =>
        simp only [Rind.AArch64.exec] at e
        obtain ⟨_, e⟩ := ite_none e
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨hm, hr⟩ := ld_mem hg
        simp only [count, Rind.AArch64.advance]
        split <;> simp [VG.AArch64.State.write, Ne.symm hi, hm, hr]

private theorem warm {s u : S} {t : List Leak} {is : List Ins} (h : is.all keepsCount)
    (he : Exec I (.block is) s t u) : count u = count s := by
  cases he with | block e => exact reads h e

private theorem wrapper (dir : String) (is : List Ins) (p : Prog I) (a : Taint)
    (h : is.all keepsCount) (hc : check [consts] (.block is) ⟨6, false⟩ = some a)
    (h1 : a.pub .x1) (h2 : a.pub .x2) (hp : checkedCore p) :
    ConstantTime I FrameSafe Public (oneBlock dir is p) := by
  intro s u _ _ _ _ hs hu pub e f
  cases e with | seq e₀ e =>
  cases f with | seq f₀ f =>
  obtain ⟨et, es, eg, ey, ec⟩ := start hs e₀
  obtain ⟨ft, fs, fg, fy, fc⟩ := start hu f₀
  cases e with | seq e₁ e =>
  cases f with | seq f₁ f =>
  obtain ⟨b, eb, b1, b2, bs, bym, bc⟩ := direct e₁
  obtain ⟨c, fc', c1, c2, cs, cym, cc⟩ := direct f₁
  have ha : Agree [consts] ⟨6, false⟩ b c := by
    refine ⟨?_, by simp, by rw [bs, cs, es, fs, pub.stack], ?_⟩
    · intro r hr
      have hr' : r = .x1 ∨ r = .x2 := by cases r <;> first | decide | contradiction
      rcases hr' with rfl | rfl
      · rw [b1, c1, eg, fg, pub.output]
      · rw [b2, c2, eg, fg, pub.key]
    · intro n hn
      obtain rfl : n = consts := by simpa using hn
      rw [bym, cym, ey, fy, pub.table]
  obtain ⟨hw, hw'⟩ := check_sound hc ha eb fc'
  cases e with | seq e₂ e₃ =>
  cases f with | seq f₂ f₃ =>
  obtain ⟨d, ed, d1, d2, ds, dy, dc⟩ := direct e₂
  obtain ⟨g, fg', g1, g2, gs, gy, gc⟩ := direct f₂
  have hg : CorePublic d g :=
    ⟨by rw [d2, g2, hw'.1 _ h2],
     by rw [dc, gc, warm h eb, warm h fc', bc, cc, ec, fc, pub.rounds],
     by rw [dy, gy, hw'.2.2.2 _ (by simp)], by rw [ds, gs, hw'.2.2.1]⟩
  obtain ⟨ht, hsp, ho⟩ := core_agree hp hg ed fg' true (fun _ => by rw [d1, g1, hw'.1 _ h1])
  rw [et, ft, pub.stack, pub.input, hw, ht, finish e₃, finish f₃, hsp, ho rfl]

theorem encrypt_constant_time : ConstantTime I FrameSafe Public encrypt :=
  wrapper _ _ _ ⟨0x406, false⟩ (by decide) (by decide +kernel) (by decide) (by decide)
    (cores_checked _ (by simp))

theorem decrypt_constant_time : ConstantTime I FrameSafe Public decrypt :=
  wrapper _ _ _ ⟨0xc06, false⟩ (by decide) (by decide +kernel) (by decide) (by decide)
    (cores_checked _ (by simp))

/-- For either key setup, only x0, x1 and x2 (input address, bit
length and output address), the stack pointer and the table address
need to agree. Even the initial contents of the table may differ. -/
theorem setKey_constant_time (dec : Bool) :
    ConstantTime I (fun _ => True) (Agree [consts] ⟨7, false⟩) (setKey dec) := by
  apply constantTime_of_check (a' := ⟨0xf0f, false⟩)
  cases dec <;> decide +kernel

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.setKey_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.setKey_constant_time

/-- info: 'rind.aarch64.vpaes.cores_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.cores_checked

/-- info: 'rind.aarch64.vpaes.core_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.core_constant_time

/-- info: 'rind.aarch64.vpaes.encrypt_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.encrypt_constant_time

/-- info: 'rind.aarch64.vpaes.decrypt_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.decrypt_constant_time
