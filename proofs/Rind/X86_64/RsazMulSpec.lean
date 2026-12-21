module
public import Rind.X86_64.Mul4xProof
public import Rind.X86_64.RsazMulBranch
public import Rind.X86_64.RsazMulEpilogue
@[expose] public section
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-- `p`'s 320 bytes lie off the 1024 bytes below `sp`, where the routine's frame lies. -/
def Off (p sp : Addr) : Prop := p.toNat + 320 + 1024 ≤ sp.toNat ∨ sp.toNat ≤ p.toNat

/-- Two arrays of 320 bytes apart. -/
def Sep (p q : Addr) : Prop := p.toNat + 320 ≤ q.toNat ∨ q.toNat + 320 ≤ p.toNat

/-- The product saves precisely the same registers as the generic multiplier. -/
theorem pushes_eq (M : Mem) (sp0 : Addr) (g : Reg → BitVec 64) :
    pushes M sp0 g = mul4x.pushes M sp0 g := by
  simp only [pushes, mul4x.pushes, mul4x.sub8_sub8, mul4x.sub_sub_8, Nat.reduceAdd]
  rfl

theorem pushes_other (M : Mem) (sp0 y : Addr) (g : Reg → BitVec 64) (hsp : 48 ≤ sp0.toNat)
    (hy : y.toNat + 48 < sp0.toNat ∨ sp0.toNat ≤ y.toNat) : pushes M sp0 g y = M y := by
  rw [pushes_eq]
  exact mul4x.pushes_byte M sp0 y g hsp (by bv_omega)

theorem pushes_saved' (M : Mem) (sp0 : Addr) (g : Reg → BitVec 64) (hsp : 48 ≤ sp0.toNat) :
    (pushes M sp0 g).readW (sp0 + 18446744073709551568#64) 64 = g .r15 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551576#64) 64 = g .r14 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551584#64) 64 = g .r13 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551592#64) 64 = g .r12 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551600#64) 64 = g .rbp ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551608#64) 64 = g .rbx := by
  rw [pushes_eq]
  simp only [show sp0 + 18446744073709551568#64 = sp0 - 48#64 by bv_omega,
    show sp0 + 18446744073709551576#64 = sp0 - 40#64 by bv_omega,
    show sp0 + 18446744073709551584#64 = sp0 - 32#64 by bv_omega,
    show sp0 + 18446744073709551592#64 = sp0 - 24#64 by bv_omega,
    show sp0 + 18446744073709551600#64 = sp0 - 16#64 by bv_omega,
    show sp0 + 18446744073709551608#64 = sp0 - 8#64 by bv_omega]
  exact mul4x.pushes_saved _ _ _ hsp

theorem limbs_congr {f g : Nat → BitVec 64} (n : Nat) (h : ∀ k, k < n → f (8 * k) = g (8 * k)) :
    limbs f n = limbs g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [limbs]; rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem chain_eq (M : Mem) (R : Addr) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 256) :
    ((((((((M.writeW R w0).writeW (R + 32#64) w1).writeW (R + 64#64) w2).writeW (R + 96#64) w3).writeW
      (R + 128#64) w4).writeW (R + 160#64) w5).writeW (R + 192#64) w6).writeW (R + 224#64) w7).writeW
        (R + 256#64) w8 = writesRev M R [w8, w7, w6, w5, w4, w3, w2, w1, w0] := by
  simp only [writesRev, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, ofNat_zero, add_zero']

/-- An array's words through the setup's two stores: the frame's, apart from it, and `r`'s last row, which is
the array or apart from it, its last four words zero. -/
theorem arr_keep (M M0 : Mem) (R F X : Addr) (hX : X.toNat + 320 ≤ 2 ^ 64) (hR : R.toNat + 320 ≤ 2 ^ 64)
    (hF : F.toNat + 32 ≤ 2 ^ 64) (sXF : X.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ X.toNat) (sRX : R = X ∨ Sep R X)
    (k2 : ∀ c, c % 8 = 0 → c < 320 → word320 M X c = word320 M0 X c)
    (z : ∀ c, c % 8 = 0 → 288 ≤ c → c < 320 → word320 M0 X c = 0) (c : Nat) (c8 : c % 8 = 0) :
    word320 ((M.writeW F 0#256).writeW (R + 288#64) 0#256) X c = word320 M0 X c := by
  by_cases c320 : c < 320
  · have hc : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    by_cases hd : R = X ∧ 288 ≤ c
    · obtain ⟨rfl, h288⟩ := hd
      rw [z c c8 h288 c320, word320, ite_eq_left c320]
      have e : R + BitVec.ofNat 64 c = R + 288#64 + BitVec.ofNat 64 (8 * ((c - 288) / 8)) := by
        rw [show (288#64 : BitVec 64) = BitVec.ofNat 64 288 from rfl, off_off]; congr 2; omega
      rw [e, readW_writeW256 _ _ _ _ (by omega)]
      simp [qword256]
    · rw [← k2 c c8 c320, word320, ite_eq_left c320, word320, ite_eq_left c320]
      rw [readW_writeW_disj _ _ _ _ _ ?_, readW_writeW_disj _ _ _ _ _ ?_]
      · simp only [Nat.reduceDiv]; unfold Sep at sRX; bv_omega
      · simp only [Nat.reduceDiv]; unfold Sep at sRX
        rcases sRX with rfl | sRX
        · have : c < 288 := Nat.lt_of_not_ge (fun h => hd ⟨rfl, h⟩)
          bv_omega
        · bv_omega
  · simp only [word320, c320, ite_false]

/-- What the routine requires: the stack's head region at `rsp`, with 1024 bytes below it above `lo`; `r` writable;
`a`, `b`, and `m` readable; each of the four 320 bytes long, off the frame; `r` is `a` or apart from it, likewise
`b`, and apart from `m`; their 36 limbs within the bounds and their last four words zero; `k` is `-m⁻¹ mod 2^29`;
and `a` times `b` small enough that the result's 36 limbs hold it. -/
structure Pre (s : S) (n : Nat) (rest : List Region) : Prop where
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest
  lo : s.lo.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat
  rR : ⟨s.vg.gpr .rdi, 320⟩ ∈ rest
  rA : ⟨s.vg.gpr .rsi, 320⟩ ∈ s.vg.rd ++ rest
  rB : ⟨s.vg.gpr .rdx, 320⟩ ∈ s.vg.rd ++ rest
  rM : ⟨s.vg.gpr .rcx, 320⟩ ∈ s.vg.rd ++ rest
  hR : (s.vg.gpr .rdi).toNat + 320 ≤ 2 ^ 64
  hA : (s.vg.gpr .rsi).toNat + 320 ≤ 2 ^ 64
  hB : (s.vg.gpr .rdx).toNat + 320 ≤ 2 ^ 64
  hM : (s.vg.gpr .rcx).toNat + 320 ≤ 2 ^ 64
  oR : Off (s.vg.gpr .rdi) (s.vg.gpr .rsp)
  oA : Off (s.vg.gpr .rsi) (s.vg.gpr .rsp)
  oB : Off (s.vg.gpr .rdx) (s.vg.gpr .rsp)
  oM : Off (s.vg.gpr .rcx) (s.vg.gpr .rsp)
  sA : s.vg.gpr .rdi = s.vg.gpr .rsi ∨ Sep (s.vg.gpr .rdi) (s.vg.gpr .rsi)
  sB : s.vg.gpr .rdi = s.vg.gpr .rdx ∨ Sep (s.vg.gpr .rdi) (s.vg.gpr .rdx)
  sM : Sep (s.vg.gpr .rdi) (s.vg.gpr .rcx)
  bA : ∀ k, k < 36 → (word320 s.vg.mem (s.vg.gpr .rsi) (8 * k)).toNat ≤ 671088640
  bB : ∀ k, k < 36 → (word320 s.vg.mem (s.vg.gpr .rdx) (8 * k)).toNat ≤ 671088640
  bM : ∀ k, k < 36 → (word320 s.vg.mem (s.vg.gpr .rcx) (8 * k)).toNat ≤ 536870911
  zA : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (s.vg.gpr .rsi) (8 * k) = 0
  zB : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (s.vg.gpr .rdx) (8 * k) = 0
  zM : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (s.vg.gpr .rcx) (8 * k) = 0
  hk : ((s.vg.gpr .r8).toNat * (word320 s.vg.mem (s.vg.gpr .rcx) 0).toNat + 1) % 2 ^ 29 = 0
  lt : limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36 +
    limbs (word320 s.vg.mem (s.vg.gpr .rcx)) 36 * 2 ^ 1044 < 2 ^ 2088

/-- What the routine ensures: `r`'s 36 limbs, each within `2^29 + 63` and its last four words zero, are `a` times
`b` plus a multiple of `m`, over `2^1044`; memory but `r` and the frame is as it was; the general registers but
`rax`, `rcx`, `rdx`, `rsi`, `rdi`, and `r9`–`r11` are as they were, the stack pointer and those the System V ABI
makes the callee save among them; and the regions and `lo` are as they were. -/
structure Post (s s' : S) : Prop where
  bnd : ∀ k, k < 36 → (word320 s'.vg.mem (s.vg.gpr .rdi) (8 * k)).toNat ≤ 536870975
  top : ∀ k, 36 ≤ k → k < 40 → word320 s'.vg.mem (s.vg.gpr .rdi) (8 * k) = 0
  val : ∃ Q, Q < 2 ^ 1044 ∧ limbs (word320 s'.vg.mem (s.vg.gpr .rdi)) 36 * 2 ^ 1044 =
    limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36 +
      limbs (word320 s.vg.mem (s.vg.gpr .rcx)) 36 * Q
  keeps : ∀ y, 320 ≤ (y - s.vg.gpr .rdi).toNat →
    y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat → s'.vg.mem y = s.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11] → s'.vg.gpr g = s.vg.gpr g
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  lo : s'.lo = s.lo

/-- The routine's trace, of its pointers and the stack pointer alone. -/
def traceOf (R a b m sp0 : Addr) : List Leak :=
  proTrace sp0 ++ (brTrace sp0 m ++ (setupTrace (bOf a b) (frame64 (sp2Of sp0 m)) R ++
    (loopTrace (bodyTrace (aOf a b) (nOf sp0 m) (bOf a b) (frame64 (sp2Of sp0 m))) 1 0 8 ++
      (trN R (frame64 (sp2Of sp0 m)) ++ epiTrace sp0))))

/-- The routine's trace from `s`. -/
def trace (s : S) : List Leak :=
  traceOf (s.vg.gpr .rdi) (s.vg.gpr .rsi) (s.vg.gpr .rdx) (s.vg.gpr .rcx) (s.vg.gpr .rsp)

end rind.x86_64.rsaz_mul
