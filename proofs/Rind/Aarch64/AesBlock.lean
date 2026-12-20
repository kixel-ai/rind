module
public import Rind.Aarch64.AesGcm8x192Ops
public import Rind.Aarch64.Asm
public import Rind.Aarch64.Taint
public import Rind.Aes
public import RindIsa.AArch64.AesBlock
@[expose] public section

/-! The single-block AES and inverse schedule kernels, on the RindIsa programs checked against
the ELF objects. The functional proof includes the key loads, the last
round without MixColumns, and the final store. The instruction model still
needs the ArmPilot refinement, in particular for AESD and AESIMC. -/

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64.AesBlock rind.vale rind.aarch64.asm

namespace rind.aarch64.aesBlock

set_option maxRecDepth 16000

private def inverseByte (n : Nat) : Bool :=
  let b := BitVec.ofNat 8 n
  aesInvSbox b == invAffine (sboxTree (invAffine b)) &&
    aesMul 14 b == gfMul b 14 && aesMul 11 b == gfMul b 11 &&
    aesMul 13 b == gfMul b 13 && aesMul 9 b == gfMul b 9

private theorem inverse_checked : (List.range 256).all inverseByte = true := by decide +kernel

private theorem inverse_byte (b : BitVec 8) :
    aesInvSbox b = invSbox b ∧ aesMul 14 b = gfMul b 14 ∧ aesMul 11 b = gfMul b 11 ∧
    aesMul 13 b = gfMul b 13 ∧ aesMul 9 b = gfMul b 9 := by
  have h := List.all_eq_true.1 inverse_checked b.toNat (List.mem_range.2 b.isLt)
  simpa only [inverseByte, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq,
    invSbox_eq_invAffine, sbox_eq_tree, and_assoc] using h

private theorem aesd_eq (x : BitVec 128) :
    aesMapBytes aesInvSbox (aesInvShiftRows x) = invSubBytes (invShiftRows x) := by
  simp only [aesMapBytes, aesInvShiftRows, invShiftRows, invSubBytes, gcm8x192.ofVBytes_eq,
    gcm8x192.vbyte_eq, (inverse_byte _).1]

private theorem aesimc_eq (x : BitVec 128) : aesInvMixColumns x = invMixColumns x := by
  rw [invMixColumns_eq]
  simp only [aesInvMixColumns, aesMixWith, fips197InvMixColumns, gcm8x192.ofVBytes_eq,
    gcm8x192.vbyte_eq, (inverse_byte _).2.1, (inverse_byte _).2.2.1, (inverse_byte _).2.2.2.1,
    (inverse_byte _).2.2.2.2, Nat.mul_comm 4, Nat.add_comm _ (_ * 4)]

/-- The shared round expressions of the assembly and the Rust callers. -/
def last (dec : Bool) (x k : BitVec 128) : BitVec 128 :=
  if dec then invSubBytes (invShiftRows (x ^^^ k)) else shiftRows (subBytes (x ^^^ k))

def step (dec : Bool) (x k : BitVec 128) : BitVec 128 :=
  if dec then invMixColumns (last dec x k) else mixColumns (last dec x k)

def result (dec : Bool) (n : Nat) (x : BitVec 128) (rk : List (BitVec 128)) :=
  last dec ((rk.take (n - 1)).foldl (step dec) x) rk[n - 1]! ^^^ rk[n]!

private def Runs (is : List Ins) (s t : S) := ∃ tr, execBlock I is s = some (t, tr)

private theorem Runs.append {a b : List Ins} {s t u : S} (ha : Runs a s t) (hb : Runs b t u) :
    Runs (a ++ b) s u := by
  obtain ⟨_, h⟩ := ha
  obtain ⟨_, h'⟩ := hb
  exact ⟨_, execBlock_append_of h h'⟩

private theorem single {s t : S} {i : Ins} (h : Rind.AArch64.exec i s = some t) : Runs [i] s t := by
  unfold Runs
  rw [execBlock_acc, execAcc_cons, h, execAcc_nil]
  exact ⟨_, rfl⟩

private def put (s : S) (r : VReg) (v : BitVec 128) : S := { s with vg := s.vg.setV r v }

private theorem load (s : S) (r : VReg) (p : Reg) (i : Nat) (hi : i < 4096) (v : BitVec 128)
    (h : s.vg.load (s.vg.gpr p + BitVec.ofNat 64 (16 * i)) 16 = some v) :
    Runs [.vg (.ldrq r p (16 * i))] s (put s r v) := by
  apply single
  simp only [Rind.AArch64.exec, VG.AArch64.exec, addr, Nat.mul_mod_right, true_and,
    ite_eq_left (show 16 * i < 4096 * 16 by omega), Option.bind_some, h, Option.map_some, put]

private theorem aes (dec : Bool) (s : S) :
    Runs [roundOp dec] s (put s .v0 (last dec (s.vg.v .v0) (s.vg.v .v1))) := by
  apply single
  cases dec <;> simp only [roundOp, last, Bool.false_eq_true, ↓reduceIte, Rind.AArch64.exec,
    VG.AArch64.exec, VOp.eval, Option.map_some, gcm8x192.aese_eq, aesd_eq, put]

private theorem full (dec : Bool) (s : S) :
    Runs [roundOp dec, mix dec] s
      (put (put s .v0 (last dec (s.vg.v .v0) (s.vg.v .v1))) .v0 (step dec (s.vg.v .v0) (s.vg.v .v1))) := by
  apply Runs.append (a := [roundOp dec]) (b := [mix dec]) (aes dec s)
  apply single
  cases dec <;> simp [mix, step, put, Rind.AArch64.exec, VG.AArch64.exec, VOp.eval,
    gcm8x192.aesMixColumns_eq, aesimc_eq]

private def regs (s : S) (v : VReg → BitVec 128) : S := { s with vg := { s.vg with v := v } }

/-- Every scheduled key is a permitted load at its byte offset from x1. -/
def Keys (s : S) (rk : List (BitVec 128)) : Prop :=
  ∀ i < rk.length, s.vg.load (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!

private theorem rounds (dec : Bool) (s : S) (rk : List (BitVec 128)) (hk : Keys s rk)
    (n : Nat) (hn : n ≤ rk.length) (hb : n < 4096) :
    ∃ v, Runs (middle dec n) s (regs s v) ∧
      v .v0 = (rk.take n).foldl (step dec) (s.vg.v .v0) := by
  induction n with
  | zero => exact ⟨s.vg.v, ⟨[], rfl⟩, rfl⟩
  | succ i ih =>
    obtain ⟨v, h, hv⟩ := ih (by omega) (by omega)
    have k := load (regs s v) .v1 .x1 i (by omega) rk[i]! (hk i (by omega))
    let t := put (regs s v) .v1 rk[i]!
    let u := put (put t .v0 (last dec (t.vg.v .v0) (t.vg.v .v1))) .v0 (step dec (t.vg.v .v0) (t.vg.v .v1))
    have a : Runs _ (regs s v) u := k.append (full dec t)
    rw [middle]
    rw [List.take_add_one, List.getElem?_eq_getElem (show i < rk.length by omega),
      List.foldl_append, ← hv]
    refine ⟨u.vg.v, h.append a, ?_⟩
    simp only [u, t, put, v_setV, regs, ↓reduceIte, Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [ite_eq_right (by decide : VReg.v0 ≠ VReg.v1), getElem!_pos rk i (by omega)]

private theorem storeResult (s : S) (r : Reg) (hw : InRegions s.vg.wr (s.vg.gpr r) 16) :
    Runs [.vg (.strq .v0 r 0)] s
      { s with vg := setMem s.vg (s.vg.mem.write (s.vg.gpr r) 16 (s.vg.v .v0)) } := by
  apply single
  simp [Rind.AArch64.exec, VG.AArch64.exec, addr, store_of _ hw]

set_option maxHeartbeats 1200000 in
/-- The input and schedule may be arbitrary. Only the output block is
written, even when decryption reads and writes the same address. -/
theorem correct (dec : Bool) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (s : S) (x : BitVec 128) (rk : List (BitVec 128)) (hl : rk.length = n + 1)
    (hx : s.vg.load (s.vg.gpr .x0) 16 = some x) (hk : Keys s rk)
    (hw : InRegions s.vg.wr (s.vg.gpr (dest dec)) 16) :
    ∃ t tr, Exec I (prog dec n) s tr t ∧
      t.vg.mem = s.vg.mem.write (s.vg.gpr (dest dec)) 16 (result dec n x rk) := by
  have h := load s .v0 .x0 0 (by decide) x (by simpa using hx)
  obtain ⟨v, hm, hv⟩ := rounds dec (put s .v0 x) rk hk (n - 1) (by omega) (by omega)
  let a := regs (put s .v0 x) v
  have k := load a .v1 .x1 (n - 1) (by omega) rk[n - 1]! (hk _ (by omega))
  let b := put a .v1 rk[n - 1]!
  have e := aes dec b
  let c := put b .v0 (last dec (b.vg.v .v0) (b.vg.v .v1))
  have j := load c .v1 .x1 n (by omega) rk[n]! (hk n (by omega))
  let d := put c .v1 rk[n]!
  let y := d.vg.v .v0 ^^^ d.vg.v .v1
  have hx' : y = result dec n x rk := by
    change last dec (v .v0) rk[n - 1]! ^^^ rk[n]! = _
    rw [hv]; rfl
  have xor : Runs [.vg (.vop (.logic .eor .v0 .v0 .v1))] d (put d .v0 y) := single rfl
  let u := put d .v0 y
  have store := storeResult u (dest dec) hw
  obtain ⟨tr, ht⟩ := (h.append hm).append (k.append (e.append (j.append (xor.append store))))
  refine ⟨{ u with vg := setMem u.vg (u.vg.mem.write (u.vg.gpr (dest dec)) 16 (u.vg.v .v0)) },
    tr, Exec.block ht, ?_⟩
  rw [← hx']; rfl

open rind.aarch64.taint in
theorem constant_time (dec : Bool) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (fun _ => True) (Agree [] ⟨if dec then 3 else 7, false⟩) (prog dec n) := by
  apply constantTime_of_check (a' := ⟨if dec then 3 else 7, false⟩)
  rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel

/-! In-place KeyExpansionEIC. First collect all keys in distinct registers,
then write the equivalent inverse schedule in decryption order. -/

private theorem slot_ne {i j : Nat} (hi : i < 15) (hj : j < i) : slot j ≠ slot i := by
  have idx : ∀ k : Fin 15, (slot k.val).index = 16 + k.val := by decide +kernel
  intro eq
  have h := congrArg VReg.index eq
  rw [show (slot j).index = 16 + j from idx ⟨j, by omega⟩,
    show (slot i).index = 16 + i from idx ⟨i, hi⟩] at h
  omega

private theorem prepared (s : S) (rk : List (BitVec 128)) (n : Nat) (hn : n < 15)
    (hk : ∀ i ≤ n, s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!)
    (count : Nat) (hc : count ≤ n + 1) :
    ∃ v, Runs (prepare n count) s (regs s v) ∧ ∀ j < count, v (slot j) = invKey rk n j := by
  induction count with
  | zero => exact ⟨s.vg.v, ⟨[], rfl⟩, by simp⟩
  | succ i ih =>
    obtain ⟨v, run, hv⟩ := ih (by omega)
    have read := load (regs s v) (slot i) .x0 (n - i) (by omega) rk[n - i]! (hk _ (by omega))
    let t := put (regs s v) (slot i) rk[n - i]!
    have keep (j : Nat) (hj : j < i) : t.vg.v (slot j) = invKey rk n j := by
      simp only [t, put, v_setV, ite_eq_right (slot_ne (by omega) hj), regs, hv j hj]
    rw [prepare]
    split
    · rename_i outer
      rw [List.append_nil]
      refine ⟨t.vg.v, run.append read, ?_⟩
      intro j hj
      by_cases h : j = i
      · subst j
        rcases outer with h | h <;> subst i <;> simp [t, put, invKey]
        rintro rfl; rfl
      · exact keep j (by omega)
    · rename_i inner
      have imc : Runs [.vg (.vop (.aesimc (slot i) (slot i)))] t
          (put t (slot i) (invMixColumns rk[n - i]!)) := by
        apply single
        simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval, aesimc_eq, t, put]
      refine ⟨_, (run.append read).append imc, ?_⟩
      intro j hj
      by_cases h : j = i
      · subst j
        simp [invKey, show i ≠ 0 by omega, show i ≠ n by omega]
      · simp only [ite_eq_right (slot_ne (by omega) (show j < i by omega)), keep j (by omega)]

/-- The exact memory image after writing the first count round keys at p. -/
def writeKeys (m : Mem) (p : Addr) (keys : List (BitVec 128)) : Nat → Mem
  | 0 => m
  | i + 1 => (writeKeys m p keys i).write (p + BitVec.ofNat 64 (16 * i)) 16 keys[i]!

private theorem saved (s : S) (keys : List (BitVec 128)) (count : Nat) (hc : count ≤ 15)
    (hv : ∀ i < count, s.vg.v (slot i) = keys[i]!)
    (hw : ∀ i < count, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16) :
    Runs (save count) s
      { s with vg := setMem s.vg (writeKeys s.vg.mem (s.vg.gpr .x0) keys count) } := by
  induction count with
  | zero => exact ⟨[], rfl⟩
  | succ i ih =>
    rw [save]
    apply Runs.append (ih (by omega) (fun j hj => hv j (by omega)) (fun j hj => hw j (by omega)))
    apply single
    simp only [Rind.AArch64.exec, VG.AArch64.exec, addr, Nat.mul_mod_right, true_and,
      ite_eq_left (show 16 * i < 4096 * 16 by omega), Option.bind_some, gpr_setMem, v_setMem,
      hv i (by omega), VG.AArch64.State.store, wr_setMem, ite_eq_left (hw i (by omega)), writeKeys]
    rfl

/-- Every input schedule is converted in place, including both outer keys.
No other memory or general-purpose register changes. -/
theorem invert_correct (alg : Algorithm) (s : S) (rk : List (BitVec 128))
    (hk : ∀ i ≤ nr alg, s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!)
    (hw : ∀ i ≤ nr alg, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I (invert (nr alg)) s tr t ∧ t.vg.gpr = s.vg.gpr ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x0) (eqInvRoundKeys alg rk).reverse (nr alg + 1) := by
  have hn : nr alg < 15 := by cases alg <;> decide
  obtain ⟨v, run, hv⟩ := prepared s rk _ hn hk (nr alg + 1) le_rfl
  let keys := (List.range (nr alg + 1)).map fun i => v (slot i)
  have hkeys (i : Nat) (hi : i < nr alg + 1) : keys[i]! = v (slot i) := by
    rw [getElem!_pos keys i (by simp [keys, hi])]
    simp [keys]
  have he := invKeys_reverse alg rk keys (by simp [keys]) (fun i hi => (hkeys i hi).trans (hv i hi))
  obtain ⟨tr, ht⟩ := run.append (saved (regs s v) keys (nr alg + 1) (by omega)
    (fun i hi => (hkeys i hi).symm) (fun i hi => hw i (by omega)))
  rw [← he, List.reverse_reverse]
  exact ⟨_, tr, Exec.block ht, rfl, rfl⟩

open rind.aarch64.taint in
theorem invert_constant_time (alg : Algorithm) :
    ConstantTime I (fun _ => True) (Agree [] ⟨1, false⟩) (invert (nr alg)) := by
  apply constantTime_of_check (a' := ⟨1, false⟩)
  cases alg <;> decide +kernel

end rind.aarch64.aesBlock
