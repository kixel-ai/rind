import Rind.X86_64.PolyHashAdProof
import RindIsa.X86_64.ChaCha20Poly1305

open VG VG.X86_64 Rind.X86_64.ChaCha20Poly1305 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Poly1305's block step in rind's copies of aws-lc's x86_64 ChaCha20-Poly1305

The four programs of `RindIsa/X86_64/ChaCha20Poly1305.lean` keep the
Poly1305 accumulator in `(r10, r11, r12)` and `r` on the frame at `rbp`, and
hash a 16-byte block as `polyAdd o`, which adds the block at `o` and the bit
above it, then a multiply-and-reduce: `PolyHashAd.mul`, aws-lc's `poly_mul`,
which the SSE4.1 halves and some of the AVX2 halves' tails run, or
`polyMulx`, aws-lc's `poly_mul_mulx`, which the AVX2 halves run elsewhere.
`admin/chacha20poly1305-x86/generate` names each copy that is not spread
among ChaCha20's rounds.

`mulxOut` is what `polyMulx` leaves, and `limbs_mulxOut` shows it is
`reduce` (`Rind.Poly1305Limbs`) of the accumulator times `r`, exactly, as
`limbs_mulOut` shows of `PolyHashAd.mul`, for an accumulator below
`7 · 2^128` and halves of `r` below `2^60`, as clamping leaves them: the two
differ only in how they multiply, and reduce by the same instructions
(`limbs_reduceT`). `polyAdd_ok`, `polyMulx_ok`, and `PolyHashAd`'s `mul_ok`
run the parts on rind's model, and `hash_ok` and `hashx_ok` a block hashed
with either multiply: from an accumulator below `5 · 2^128` that is `a`
modulo `p`, one below `5 · 2^128` again that is RFC 8439's next, `(a + m +
2^128) · r` modulo `p` for `m` the block's bytes as a number (`reduce_block`).
-/

namespace rind.x86_64.chacha20poly1305asm

/-! ## `polyMulx` as numbers -/

/-- The product's four limbs `(t0, t1, t2, t3)` as `polyMulx` leaves them in
`(r13, r14, r15, r9)`: `r0 · h` in three words, then `r1 · h` added a word
up. -/
def mulxT (h0 h1 h2 r0 r1 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let t1a := mulHi r0 h0 + mulLo r0 h1
  let t2a := adcV (r0 * h2) (mulHi r0 h1) (carry (mulHi r0 h0) (mulLo r0 h1))
  let c3 := carry t1a (mulLo r1 h0)
  let t2b := adcV t2a (mulLo r1 h1) c3
  let f := mulHi r1 h1 + (BitVec.ofBool (carry3 t2a (mulLo r1 h1) c3)).setWidth 64
  (mulLo r0 h0, t1a + mulLo r1 h0, t2b + mulHi r1 h0, adcV f (r1 * h2) (carry t2b (mulHi r1 h0)))

/-- What `polyMulx` leaves in `(r10, r11, r12)`. -/
def mulxOut (h0 h1 h2 r0 r1 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  reduceT (mulxT h0 h1 h2 r0 r1)

/-- The arithmetic of `mulxT_toNat` over `Nat` variables, each a word's value. -/
theorem mulx_nat {P00 P01 P10 P11 Q0 Q1 lo00 hi00 lo01 hi01 lo10 hi10 lo11 hi11 t1a c1 t2a t1 c3 t2b c4 f t2 c5
      t3 : Nat}
    (hA : hi00 * 2 ^ 64 + lo00 = P00) (hB : hi01 * 2 ^ 64 + lo01 = P01) (hD : hi10 * 2 ^ 64 + lo10 = P10)
    (hF : hi11 * 2 ^ 64 + lo11 = P11) (bF : hi11 < 2 ^ 60) (bG : Q1 ≤ 6 * (2 ^ 60 - 1))
    (s1 : t1a + 2 ^ 64 * c1 = hi00 + lo01) (s2 : t2a = Q0 + hi01 + c1) (s3 : t1 + 2 ^ 64 * c3 = t1a + lo10)
    (s4 : t2b + 2 ^ 64 * c4 = t2a + lo11 + c3) (k4 : c4 ≤ 1) (s5 : f = hi11 + c4)
    (s6 : t2 + 2 ^ 64 * c5 = t2b + hi10) (k6 : c5 ≤ 1) (s7 : t3 = f + Q1 + c5) :
    lo00 + 2 ^ 64 * t1 + 2 ^ 128 * t2 + 2 ^ 192 * t3 =
      P00 + 2 ^ 64 * (P01 + P10) + 2 ^ 128 * (Q0 + P11) + 2 ^ 192 * Q1 ∧ t3 < 2 ^ 63 := by
  subst hA hB hD hF s2 s5 s7
  constructor <;> omega

/-- The four limbs are the product exactly. -/
theorem mulxT_toNat (h0 h1 h2 r0 r1 : BitVec 64) (hh2 : h2.toNat < 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) :
    (mulxT h0 h1 h2 r0 r1).1.toNat + 2 ^ 64 * (mulxT h0 h1 h2 r0 r1).2.1.toNat +
        2 ^ 128 * (mulxT h0 h1 h2 r0 r1).2.2.1.toNat + 2 ^ 192 * (mulxT h0 h1 h2 r0 r1).2.2.2.toNat =
      limbs h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat) ∧ (mulxT h0 h1 h2 r0 r1).2.2.2.toNat < 2 ^ 63 := by
  have e1 : limbs h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat) =
      r0.toNat * h0.toNat + 2 ^ 64 * (r0.toNat * h1.toNat + r1.toNat * h0.toNat) +
        2 ^ 128 * (r0.toNat * h2.toNat + r1.toNat * h1.toNat) + 2 ^ 192 * (r1.toNat * h2.toNat) := by
    unfold limbs; ring
  rw [e1]
  obtain ⟨eC, bC⟩ := mul_small r0 h2 hr0 hh2
  obtain ⟨eG, bG⟩ := mul_small r1 h2 hr1 hh2
  rw [← eC, ← eG] at *
  have bB := mulHi_lt r0 h1 hr0; have bF := mulHi_lt r1 h1 hr1
  simp only [mulxT]
  -- `r0 · h` in three limbs.
  have s1 := add_carry (mulHi r0 h0) (mulLo r0 h1)
  have k1 := carry_le (mulHi r0 h0) (mulLo r0 h1)
  have s2 := adcV_exact (r0 * h2) (mulHi r0 h1) (carry (mulHi r0 h0) (mulLo r0 h1)) (by omega)
  generalize mulHi r0 h0 + mulLo r0 h1 = t1a at s1 ⊢
  generalize adcV (r0 * h2) (mulHi r0 h1) (carry (mulHi r0 h0) (mulLo r0 h1)) = t2a at s2 ⊢
  generalize carry (mulHi r0 h0) (mulLo r0 h1) = c1 at s1 k1 s2
  -- `r1 · h0` and `r1 · h1` a word up.
  have s3 := add_carry t1a (mulLo r1 h0)
  have s4 := adc_carry t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0))
  have k4 := Bool.toNat_le (carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)))
  have s5 := addBit_exact (mulHi r1 h1) (carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0))) (by omega)
  generalize mulHi r1 h1 + (BitVec.ofBool (carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)))).setWidth 64 = f
    at s5 ⊢
  generalize carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)) = c4 at s4 k4 s5
  generalize adcV t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)) = t2b at s4 ⊢
  generalize carry t1a (mulLo r1 h0) = c3 at s3 s4
  have s6 := add_carry t2b (mulHi r1 h0)
  have k6 := carry_le t2b (mulHi r1 h0)
  have s7 := adcV_exact f (r1 * h2) (carry t2b (mulHi r1 h0)) (by omega)
  generalize adcV f (r1 * h2) (carry t2b (mulHi r1 h0)) = t3 at s7 ⊢
  generalize carry t2b (mulHi r1 h0) = c5 at s6 k6 s7
  exact mulx_nat (mul_toNat r0 h0) (mul_toNat r0 h1) (mul_toNat r1 h0) (mul_toNat r1 h1) bF bG
    s1 s2 s3 s4 k4 s5 s6 k6 s7

/-- `polyMulx` leaves `reduce` of the accumulator times `r`, exactly. -/
theorem limbs_mulxOut (h0 h1 h2 r0 r1 : BitVec 64) (hh2 : h2.toNat < 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) :
    let o := mulxOut h0 h1 h2 r0 r1
    limbs o.1 o.2.1 o.2.2 = reduce (limbs h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat)) := by
  obtain ⟨ht, h3⟩ := mulxT_toNat h0 h1 h2 r0 r1 hh2 hr0 hr1
  rw [← ht]
  exact limbs_reduceT _ h3

/-- A block added to an accumulator below `5 · 2^128`, then times `r` by
`polyMulx`: below `5 · 2^128` again, and the next accumulator modulo `p`, as
`acc_step` shows of `PolyHashAd.mul`. -/
theorem acc_stepx (h0 h1 h2 w0 w1 r0 r1 : BitVec 64) (a m : Nat) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) (hlt : limbs h0 h1 h2 < 5 * 2 ^ 128) (ha : limbs h0 h1 h2 % p = a % p)
    (hm : w0.toNat + 2 ^ 64 * w1.toNat = m) :
    let o := addT h0 h1 h2 w0 w1
    let o' := mulxOut o.1 o.2.1 o.2.2 r0 r1
    limbs o'.1 o'.2.1 o'.2.2 < 5 * 2 ^ 128 ∧
      limbs o'.1 o'.2.1 o'.2.2 % p = (a + m + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat) % p := by
  intro o o'
  obtain ⟨e1, b1⟩ := limbs_addT h0 h1 h2 w0 w1 hlt
  have e2 := limbs_mulxOut o.1 o.2.1 o.2.2 r0 r1 b1 hr0 hr1
  simp only at e2
  simp only [o', e2]
  have := w0.isLt; have := w1.isLt
  have e3 : limbs o.1 o.2.1 o.2.2 = limbs h0 h1 h2 + m + 2 ^ 128 := by rw [e1]; omega
  rw [e3]
  exact reduce_block _ _ _ _ hlt (by omega) (by omega) ha

/-! ## The parts on rind's model -/

theorem execMulx_reg (g : VG.X86_64.State) (hi lo r : Reg) :
    execMulx hi lo (.reg r) g =
      some ((g.setReg lo (mulLo (g.gpr .rdx) (g.gpr r))).setReg hi (mulHi (g.gpr .rdx) (g.gpr r))) := rfl

/-- `polyMulx`'s trace: `r`'s two words. -/
def mulxTrace (kp : Addr) : List Leak := [.addr kp, .addr (kp + 8#64)]

set_option maxHeartbeats 8000000 in
/-- `polyMulx` leaves `mulxOut` of the accumulator and `r` in `(r10, r11, r12)`. -/
theorem polyMulx_ok (s : S) (kp r0 r1 : BitVec 64) (k : Key s kp r0 r1) :
    let o := mulxOut (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) r0 r1
    ∃ s', execBlock I polyMulx s = some (s', mulxTrace kp) ∧
      s'.vg.gpr .r10 = o.1 ∧ s'.vg.gpr .r11 = o.2.1 ∧ s'.vg.gpr .r12 = o.2.2 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.rax, .rdx, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hrbp, hk0, hk1, hm0, hm1⟩ := k
  intro o
  apply ex_of_eq
  · rw [execBlock_acc]
    pha_run [polyMulx, Rind.X86_64.ChaCha20Poly1305.m, hrbp, hm0, hm1, execMulx_reg]
    rfl
  · rfl
  · pha_out

/-- The address 8 bytes past `[x + d]`, as `pha_run` leaves the displacements. -/
theorem ea8 (x : BitVec 64) (d : Int) :
    x + BitVec.ofNat 64 ((d + 8) % 18446744073709551616).toNat =
      x + BitVec.ofNat 64 (d % 18446744073709551616).toNat + 8#64 := by
  have e : ∀ z : Int, BitVec.ofNat 64 (z % 18446744073709551616).toNat = BitVec.ofInt 64 z := fun z => by
    rw [ofInt_lit]; rfl
  rw [e, e, BitVec.ofInt_add, BitVec.add_assoc]
  rfl

set_option maxHeartbeats 8000000 in
/-- `polyAdd o` adds the block at `o`, whose address no register it changes
enters, and the bit above it to the accumulator. -/
theorem polyAdd_ok (s : S) (o : MemOp) (hb : o.base ≠ .r10) (hi : o.index ≠ some .r10)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o) 8) (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o + 8#64) 8) :
    let w := addT (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.mem.readW (s.vg.ea o) 64)
      (s.vg.mem.readW (s.vg.ea o + 8#64) 64)
    ∃ s', execBlock I (polyAdd o) s = some (s', [.addr (s.vg.ea o), .addr (s.vg.ea o + 8#64)]) ∧
      s'.vg.gpr .r10 = w.1 ∧ s'.vg.gpr .r11 = w.2.1 ∧ s'.vg.gpr .r12 = w.2.2 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.r10, .r11, .r12] := by
  obtain ⟨b, i, sc, d⟩ := o
  simp only at hb hi
  cases i with
  | none =>
    simp only [State.ea, ofInt_lit, Int.reducePow] at h0 h1 ⊢
    apply ex_of_eq
    · rw [execBlock_acc]
      pha_run [polyAdd, State.ea, ea8, hb]
      rfl
    · rfl
    · pha_out
  | some i =>
    have hi' : i ≠ .r10 := fun h => hi (by rw [h])
    simp only [State.ea, ofInt_lit, Int.reducePow] at h0 h1 ⊢
    apply ex_of_eq
    · rw [execBlock_acc]
      pha_run [polyAdd, State.ea, ea8, hb, hi']
      rfl
    · rfl
    · pha_out

/-! ## A block hashed -/

/-- The accumulator `(r10, r11, r12)` of `s`: below `5 · 2^128`, and `a`
modulo `p`. -/
structure Acc (s : S) (a : Nat) : Prop where
  lt : limbs (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) < 5 * 2 ^ 128
  mod : limbs (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) % p = a % p

/-- The 16 bytes at `a` as the two words `polyAdd` reads. -/
theorem block16_val (M : Mem) (a : Addr) :
    (M.readW a 64).toNat + 2 ^ 64 * (M.readW (a + 8#64) 64).toNat = leNum (bytesAt M a 16) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, bytesAt_add, leNum_append, bytesAt_length, readW64_toNat,
    readW64_toNat]
  norm_num

/-- The registers hashing a block changes. -/
abbrev hashClobbers : List Reg := [.rax, .rdx, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- A block hashed by `PolyHashAd.mul`: RFC 8439's step of the accumulator
by the 16 bytes at `o`, with `r` at `kp`, which `rbp` points to. -/
theorem hash_ok (s : S) (o : MemOp) (hb : o.base ≠ .r10) (hi : o.index ≠ some .r10)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o) 8) (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o + 8#64) 8)
    (kp r0 r1 : BitVec 64) (k : Key s kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (a : Nat) (acc : Acc s a) :
    ∃ s', execBlock I (polyAdd o ++ Rind.X86_64.PolyHashAd.mul) s =
        some (s', [.addr (s.vg.ea o), .addr (s.vg.ea o + 8#64)] ++ mulTrace kp) ∧
      Acc s' ((a + leNum (bytesAt s.vg.mem (s.vg.ea o) 16) + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' hashClobbers := by
  obtain ⟨s₁, x₁, a10, a11, a12, m₁, f₁⟩ := polyAdd_ok s o hb hi h0 h1
  obtain ⟨s₂, x₂, b10, b11, b12, m₂, f₂⟩ := mul_ok s₁ kp r0 r1 (k.frame f₁ (by decide) m₁)
  obtain ⟨lt', acc'⟩ := acc_step _ _ _ _ _ r0 r1 a _ hr0 hr1 acc.lt acc.mod (block16_val _ _)
  rw [← a10, ← a11, ← a12, ← b10, ← b11, ← b12] at lt' acc'
  exact ⟨s₂, execBlock_append_of x₁ x₂, ⟨lt', acc'⟩, m₂.trans m₁,
    (f₁.mono (by decide)).trans (f₂.mono (by decide))⟩

/-- A block hashed by `polyMulx`, as `hash_ok` by `PolyHashAd.mul`. -/
theorem hashx_ok (s : S) (o : MemOp) (hb : o.base ≠ .r10) (hi : o.index ≠ some .r10)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o) 8) (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o + 8#64) 8)
    (kp r0 r1 : BitVec 64) (k : Key s kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (a : Nat) (acc : Acc s a) :
    ∃ s', execBlock I (polyAdd o ++ polyMulx) s =
        some (s', [.addr (s.vg.ea o), .addr (s.vg.ea o + 8#64)] ++ mulxTrace kp) ∧
      Acc s' ((a + leNum (bytesAt s.vg.mem (s.vg.ea o) 16) + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' hashClobbers := by
  obtain ⟨s₁, x₁, a10, a11, a12, m₁, f₁⟩ := polyAdd_ok s o hb hi h0 h1
  obtain ⟨s₂, x₂, b10, b11, b12, m₂, f₂⟩ := polyMulx_ok s₁ kp r0 r1 (k.frame f₁ (by decide) m₁)
  obtain ⟨lt', acc'⟩ := acc_stepx _ _ _ _ _ r0 r1 a _ hr0 hr1 acc.lt acc.mod (block16_val _ _)
  rw [← a10, ← a11, ← a12, ← b10, ← b11, ← b12] at lt' acc'
  exact ⟨s₂, execBlock_append_of x₁ x₂, ⟨lt', acc'⟩, m₂.trans m₁,
    (f₁.mono (by decide)).trans (f₂.mono (by decide))⟩

end rind.x86_64.chacha20poly1305asm

/-- info: 'rind.x86_64.chacha20poly1305asm.hash_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.hash_ok

/-- info: 'rind.x86_64.chacha20poly1305asm.hashx_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.hashx_ok
