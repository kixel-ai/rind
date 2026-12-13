module
public import Rind.X86_64.ChaCha20Poly1305Epilogue
public import Rind.X86_64.ChaCha20Poly1305Partial
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# The length block and tag of the x86_64 one pass

After the last Poly1305 multiply, the accumulator is below twice the
modulus. A single trial subtraction and three conditional moves reduce it.
Adding the second half of the one-time key to the low two limbs gives the
tag modulo 2^128.
-/

namespace rind.x86_64.chacha20poly1305asm.Finish

private abbrev p₀ : BitVec 64 := (-5 : BitVec 32).signExtend 64
private abbrev p₁ : BitVec 64 := (-1 : BitVec 32).signExtend 64

private def borrow (x y : BitVec 64) (b : Bool) := decide (x.toNat < y.toNat + b.toNat)
private def diff (x y : BitVec 64) (b : Bool) := x - y - (BitVec.ofBool b).setWidth 64

private theorem sub_word (x y : BitVec 64) (b : Bool) :
    x.toNat + 2 ^ 64 * (borrow x y b).toNat = (diff x y b).toNat + y.toNat + b.toNat := by
  have := x.isLt; have := y.isLt; have := Bool.toNat_le b
  rw [diff, BitVec.toNat_sub, BitVec.toNat_sub, ofBool_toNat, borrow]
  by_cases h : x.toNat < y.toNat + b.toNat <;> simp only [h, decide_true, decide_false, Bool.toNat_true,
    Bool.toNat_false] <;> omega

private def b₀ (x : BitVec 64) := decide (x.toNat < p₀.toNat)
private def b₁ (x y : BitVec 64) := borrow y p₁ (b₀ x)
private def below (x y z : BitVec 64) := borrow z 3 (b₁ x y)

private def reduced (x y z : BitVec 64) : BitVec 64 × BitVec 64 :=
  if below x y z then (x, y) else (x - p₀, diff y p₁ (b₀ x))

private def num (x y : BitVec 64) := x.toNat + 2 ^ 64 * y.toNat

/-- The last borrow chooses the original limbs precisely when the accumulator was below p. -/
private theorem reduced_val (x y z : BitVec 64) (hlt : limbs x y z < 5 * 2 ^ 128) :
    num (reduced x y z).1 (reduced x y z).2 = limbs x y z % p % 2 ^ 128 := by
  have s₀ := sub_word x p₀ false
  rw [show borrow x p₀ false = b₀ x from rfl, show diff x p₀ false = x - p₀ from BitVec.sub_zero _,
    Bool.toNat_false] at s₀
  have s₁ := sub_word y p₁ (b₀ x)
  have s₂ := sub_word z 3 (b₁ x y)
  rw [show borrow y p₁ (b₀ x) = b₁ x y from rfl] at s₁
  rw [show borrow z 3 (b₁ x y) = below x y z from rfl] at s₂
  have hs : limbs x y z + 2 ^ 192 * (below x y z).toNat =
      limbs (x - p₀) (diff y p₁ (b₀ x)) (diff z 3 (b₁ x y)) + p := by
    rw [show p₀.toNat = 2 ^ 64 - 5 by decide] at s₀
    rw [show p₁.toNat = 2 ^ 64 - 1 by decide] at s₁
    rw [show (3 : BitVec 64).toNat = 3 from rfl] at s₂
    unfold limbs p
    omega
  have low (a b c : BitVec 64) : limbs a b c % 2 ^ 128 = num a b := by
    have := a.isLt; have := b.isLt
    rw [limbs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; rfl
  unfold reduced
  split
  next h =>
    rw [h, Bool.toNat_true] at hs
    have small : limbs x y z < p := by
      have := (x - p₀).isLt; have := (diff y p₁ (b₀ x)).isLt; have := (diff z 3 (b₁ x y)).isLt
      unfold limbs at hs ⊢
      omega
    rw [Nat.mod_eq_of_lt small, low]
  next h =>
    rw [Bool.eq_false_iff.mpr h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs
    have small : limbs (x - p₀) (diff y p₁ (b₀ x)) (diff z 3 (b₁ x y)) < p := by
      unfold p at hs ⊢; omega
    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt small, low]

private theorem add_pad (x y s0 s1 : BitVec 64) :
    num (x + s0) (adcV y s1 (carry x s0)) = (num x y + num s0 s1) % 2 ^ 128 := by
  unfold num
  rw [adcV_toNat, carry_toNat, add_toNat]
  omega

private def lengths := Rind.X86_64.PolyHashAd.addAt (m .rbp 32) ++ Rind.X86_64.PolyHashAd.mul
private def finish := SealSse.doLengthBlock.drop lengths.length

private theorem trial (s : S) :
    let x := s.vg.gpr .r10
    let y := s.vg.gpr .r11
    let z := s.vg.gpr .r12
    ∃ t, execBlock I (finish.take 6) s = some (t, []) ∧
      t.vg.gpr .r13 = x ∧ t.vg.gpr .r14 = y ∧ t.vg.gpr .r10 = x - p₀ ∧
      t.vg.gpr .r11 = diff y p₁ (b₀ x) ∧ t.vg.cf = some (below x y z) ∧
      t.vg.mem = s.vg.mem ∧ Partial.Stack s t := by
  dsimp only
  apply ex_of_eq
  · rfl
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem selectLimbs (s : S) (b : Bool) (hc : s.vg.cf = some b) :
    ∃ t, execBlock I ((finish.drop 6).take 3) s = some (t, []) ∧
      t.vg.gpr .r10 = (if b then s.vg.gpr .r13 else s.vg.gpr .r10) ∧
      t.vg.gpr .r11 = (if b then s.vg.gpr .r14 else s.vg.gpr .r11) ∧
      t.vg.mem = s.vg.mem ∧ Partial.Stack s t := by
  cases b <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      change execAcc _ _ [.vg (.cmov .b .r10 (.reg .r13)), .vg (.cmov .b .r11 (.reg .r14)),
        .vg (.cmov .b .r12 (.reg .r15))] = _
      simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, execCmov, readSrc, VG.X86_64.eval,
        hc, cf_setReg, Option.map_some, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rfl
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)

private theorem pad (s : S) (kp : Addr) (bp : s.vg.gpr .rbp = kp)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (kp + 16#64) 8)
    (h1 : InRegions (s.vg.rd ++ s.vg.wr) (kp + 24#64) 8) :
    ∃ t, execBlock I (finish.drop 9) s = some (t, [.addr (kp + 16#64), .addr (kp + 24#64)]) ∧
      num (t.vg.gpr .r10) (t.vg.gpr .r11) =
        (num (s.vg.gpr .r10) (s.vg.gpr .r11) + leNum (bytesAt s.vg.mem (kp + 16#64) 16)) % 2 ^ 128 ∧
      t.vg.mem = s.vg.mem ∧ Partial.Stack s t := by
  apply ex_of_eq
  · rw [execBlock_acc]
    change execAcc _ _ [.vg (.alu .add .r10 (.mem (m .rbp 16))), .vg (.alu .adc .r11 (.mem (m .rbp 24)))] = _
    pha_run [m, bp]
    rfl
  · rfl
  · refine ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [← block16_val, BitVec.add_assoc kp 16#64 8#64]
    exact add_pad (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.mem.readW (kp + 16#64) 64)
      (s.vg.mem.readW (kp + 24#64) 64)

private theorem tag (s : S) (a : Nat) (acc : Acc s a) (kp : Addr) (bp : s.vg.gpr .rbp = kp)
    (slot : InRegions (s.vg.rd ++ s.vg.wr) kp 48) :
    ∃ t tr, execBlock I finish s = some (t, tr) ∧
      t.vg.gpr .r11 ++ t.vg.gpr .r10 =
        BitVec.ofNat 128 (a % p + leNum (bytesAt s.vg.mem (kp + 16#64) 16)) ∧
      t.vg.mem = s.vg.mem ∧ Partial.Stack s t := by
  obtain ⟨u, xu, e13, e14, e10, e11, flag, mu, fu⟩ := trial s
  obtain ⟨v, xv, v10, v11, mv, fv⟩ := selectLimbs u _ flag
  have f := fu.trans fv
  have rd : InRegions (v.vg.rd ++ v.vg.wr) kp 48 := by rw [f.rd, f.wr]; exact slot
  obtain ⟨t, xt, val, mt, ft⟩ := pad v kp (f.bp.trans bp) (InRegions.sub rd 16 8 (by decide))
    (InRegions.sub rd 24 8 (by decide))
  have e := reduced_val _ _ _ acc.lt
  rw [acc.mod] at e
  have sel : num (v.vg.gpr .r10) (v.vg.gpr .r11) = a % p % 2 ^ 128 := by
    rw [v10, v11, e13, e14, e10, e11, ← e]
    unfold reduced
    split <;> rfl
  rw [sel, mv, mu, Nat.mod_add_mod] at val
  rw [show finish = finish.take 6 ++ ((finish.drop 6).take 3 ++ finish.drop 9) from rfl]
  refine ⟨t, _, execBlock_append_of xu (execBlock_append_of xv xt), ?_, mt.trans (mv.trans mu), f.trans ft⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (t.vg.gpr .r10).isLt,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, ← val]
  unfold num
  omega

/-- The last multiply uses the byte counts saved on entry. The rest of the
block reads the pad and leaves the two tag words ready to return. -/
theorem lengthBlock (s : S) (kp r0 r1 : Addr) (key : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (slot : InRegions (s.vg.rd ++ s.vg.wr) kp 48) (a : Nat) (acc : Acc s a) :
    ∃ t tr, execBlock I SealSse.doLengthBlock s = some (t, tr) ∧
      t.vg.gpr .r11 ++ t.vg.gpr .r10 =
        BitVec.ofNat 128 ((a + leNum (bytesAt s.vg.mem (kp + 32#64) 16) + 2 ^ 128) *
          (r0.toNat + 2 ^ 64 * r1.toNat) % p + leNum (bytesAt s.vg.mem (kp + 16#64) 16)) ∧
      t.vg.mem = s.vg.mem ∧ Partial.Stack s t := by
  have ea : s.vg.ea (m .rbp 32) = kp + 32#64 := by rw [← key.rbp]; rfl
  obtain ⟨u, xu, au, mu, fu⟩ := hash_ok mul_multiplies s (m .rbp 32) (by decide) (by decide)
    (by rw [ea]; exact InRegions.sub slot 32 8 (by decide))
    (by rw [ea, BitVec.add_assoc]; exact InRegions.sub slot 40 8 (by decide)) kp r0 r1 key hr0 hr1 a acc
  rw [ea] at au
  have f : Partial.Stack s u := ⟨fu.gpr _ (by decide), fu.gpr _ (by decide), fu.wr, fu.others, fu.lo⟩
  obtain ⟨t, _, xt, eq, mt, ft⟩ := tag u _ au kp (f.bp.trans key.rbp) (by rw [f.rd, f.wr]; exact slot)
  rw [mu] at eq
  rw [show SealSse.doLengthBlock = lengths ++ finish from rfl]
  exact ⟨t, _, execBlock_append_of xu xt, eq, mt.trans mu, f.trans ft⟩

/-- The complete ciphertext, with the last bytes chosen before or after XOR
according to the direction. -/
def ciphertext (isSeal : Bool) (s : S) (n : Nat) (full : List VG.Byte) :=
  full ++ Partial.ciphertext isSeal (Partial.input s n) (Partial.output isSeal s n)

/-- The three stack slots needed after the full ciphertext blocks. -/
structure Slots (s : S) (kp r0 r1 : Addr) (key : List VG.Byte) (adLen ctLen : Nat) : Prop where
  r : Key s kp r0 r1
  lo : r0.toNat < 2 ^ 60
  hi : r1.toNat < 2 ^ 60
  readable : InRegions (s.vg.rd ++ s.vg.wr) kp 48
  clamped : r0.toNat + 2 ^ 64 * r1.toNat = clamp (leNum (key.take 16))
  pad : leNum (bytesAt s.vg.mem (kp + 16#64) 16) = leNum (key.drop 16)
  lengths : leNum (bytesAt s.vg.mem (kp + 32#64) 16) = adLen + 2 ^ 64 * ctLen

/-- Follow the right-associated sequence to its last four steps. -/
def lastFour : Prog I → Prog I
  | .seq a rest => match rest with
    | .seq _ (.seq _ (.block _)) => .seq a rest
    | _ => lastFour rest
  | p => p

/-- The final four steps of the generated program, starting at the byte test. -/
def code (isSeal avx2 : Bool) : Prog I :=
  lastFour (if avx2 then (if isSeal then sealAvx2 else openAvx2) else (if isSeal then sealSse else openSse))

/-- Both instruction sets share the test, partial block, length block and epilogue. -/
theorem code_eq (isSeal avx2 : Bool) : code isSeal avx2 =
    seqs [.block SealSse.tail16, .ite (.vg .e) (.block []) (Partial.body isSeal),
      .block SealSse.doLengthBlock, .block SealSse.epilogue] := by
  cases isSeal <;> cases avx2 <;> rfl

/-- The XOR is still in memory after releasing the stack. All other bytes
outside the released frame are unchanged, including the return address. -/
structure Returned (isSeal : Bool) (s out : S) (n : Nat) (rest : List Region) : Prop where
  bytes : bytesAt out.vg.mem (s.vg.gpr .rdi) n = Partial.output isSeal s n
  mem : ∀ x, 368 ≤ (x - s.vg.gpr .rsp).toNat → n ≤ (x - s.vg.gpr .rdi).toNat → out.vg.mem x = s.vg.mem x
  saved : Epilogue.Restored s out
  sp : out.vg.gpr .rsp = s.vg.gpr .rsp + 368#64
  wr : out.vg.wr = ⟨out.vg.gpr .rsp, 8⟩ :: rest
  rd : out.vg.rd = s.vg.rd
  lo : out.lo = s.lo
  mxcsr : out.vg.mxcsr = s.vg.mxcsr

private theorem returned {isSeal : Bool} {s t out : S} {n : Nat} {rest : List Region} (hn : n < 16)
    (sep : Mem.Sep (s.vg.gpr .rsp) 376 (s.vg.gpr .rdi) n)
    (mem : MemOut t.vg.mem s.vg.mem (s.vg.gpr .rdi) (Partial.output isSeal s n)) (stack : Partial.Stack s t)
    (rel : Epilogue.Released t rest 368 out) (saved : Epilogue.Restored t out) : Returned isSeal s out n rest := by
  have hl := Partial.output_length isSeal s n hn
  have keep (x : Addr) (hx : 368 ≤ (x - s.vg.gpr .rsp).toNat) : out.vg.mem x = t.vg.mem x :=
    rel.mem _ (by rw [stack.sp]; exact hx)
  have words (k : Nat) (hk : k + 8 ≤ 368) :
      t.vg.mem.readW (s.vg.gpr .rsp + BitVec.ofNat 64 k) 64 = s.vg.mem.readW (s.vg.gpr .rsp + BitVec.ofNat 64 k) 64 := by
    refine Mem.readW_congr (mem.agree _ _ ?_)
    intro i hi
    rw [hl]
    exact Nat.le_of_not_gt (sep _ (by bv_omega))
  refine ⟨?_, ?_, ?_, by rw [rel.sp, stack.sp], rel.wr, rel.rd.trans stack.rd, rel.lo.trans stack.lo,
    rel.mxcsr.trans (congrArg (fun x => x.2.2.2.2.1) stack.other)⟩
  · have agree : Agree out.vg.mem t.vg.mem (s.vg.gpr .rdi) n := by
      intro i hi
      exact keep _ (Nat.le_of_not_gt fun hx =>
        sep (s.vg.gpr .rdi + BitVec.ofNat 64 i) (by omega) (by bv_omega))
    have bytes := mem.bytes 0 n (by omega) (by omega)
    rw [bytesAt_agree agree]
    simpa [hl, List.take_of_length_le (show (Partial.output isSeal s n).length ≤ n by omega)] using bytes
  · intro x hx ho
    rw [keep x hx, mem, List.getElem?_eq_none (by omega), Option.getD_none]
  · obtain ⟨a, b, c, d, e, f⟩ := saved
    rw [stack.sp, words 320 (by decide)] at a
    rw [stack.sp, words 328 (by decide)] at b
    rw [stack.sp, words 336 (by decide)] at c
    rw [stack.sp, words 344 (by decide)] at d
    rw [stack.sp, words 352 (by decide)] at e
    rw [stack.sp, words 360 (by decide)] at f
    exact ⟨a, b, c, d, e, f⟩

/-- From the accumulator over AAD and whole ciphertext blocks, the byte loops
and final block leave RFC 8439's tag and write exactly the remaining XOR. -/
theorem correct (isSeal avx2 : Bool) (s : S) (n : Nat) (hn : n < 16) (hb : s.vg.gpr .rbx = BitVec.ofNat 64 n)
    (kp r0 r1 : Addr) (key aad full : List VG.Byte) (haad : aad.length < 2 ^ 64)
    (hct : full.length + n < 2 ^ 64) (blocks : full.length % 16 = 0)
    (slots : Slots s kp r0 r1 key aad.length (full.length + n)) (sep : Mem.Sep kp 48 (s.vg.gpr .rdi) n)
    (src : 0 < n → InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) n)
    (dst : 0 < n → InRegions s.vg.wr (s.vg.gpr .rdi) n) (mask : 0 < n → isSeal → Partial.MaskAt s n)
    (rest : List Region) (wr : s.vg.wr = ⟨s.vg.gpr .rsp, 376⟩ :: rest)
    (frame : Mem.Sep (s.vg.gpr .rsp) 376 (s.vg.gpr .rdi) n)
    (bound : (s.vg.gpr .rsp).toNat + 368 < 2 ^ 64)
    (acc : Acc s (padBlocks (r0.toNat + 2 ^ 64 * r1.toNat)
      (padBlocks (r0.toNat + 2 ^ 64 * r1.toNat) 0 aad) full)) :
    ∃ out tr, Exec I (code isSeal avx2) s tr out ∧
      (out.vg.gpr .rdx ++ out.vg.gpr .rax).toLEBytes =
        mac key (rind.spec.chacha20poly1305.macData aad (ciphertext isSeal s n full)) ∧
      Returned isSeal s out n rest := by
  have small : Mem.Sep kp 16 (s.vg.gpr .rdi) n := fun x hx => sep x (by omega)
  obtain ⟨u, _, xu, post⟩ := Partial.correct isSeal s n hn hb kp r0 r1
    (fun h => ⟨src h, dst h, slots.r, small, mask h, slots.lo, slots.hi⟩) _ acc
  have hl := Partial.output_length isSeal s n hn
  have ku := post.stack.key slots.r post.mem (by rw [hl]; exact small)
  have saved (k : Nat) (hk : k + 16 ≤ 48) :
      bytesAt u.vg.mem (kp + BitVec.ofNat 64 k) 16 = bytesAt s.vg.mem (kp + BitVec.ofNat 64 k) 16 := by
    refine bytesAt_agree (post.mem.agree _ _ ?_)
    intro i hi
    rw [hl]
    exact Nat.le_of_not_gt (sep _ (by bv_omega))
  obtain ⟨t, _, xt, eq, mt, ft⟩ := lengthBlock u kp r0 r1 ku slots.lo slots.hi
    (by rw [post.stack.rd, post.stack.wr]; exact slots.readable) _ post.acc
  have len : (ciphertext isSeal s n full).length = full.length + n := by
    unfold ciphertext Partial.ciphertext
    split <;> simp only [List.length_append, hl, Partial.input, bytesAt_length]
  have stack := post.stack.trans ft
  obtain ⟨out, _, ret, released, restored, lo, hi⟩ := Epilogue.correct t rest
    (by rw [stack.wr, stack.sp]; exact wr) (by rw [stack.sp]; exact bound)
  have run : ∃ tr, Exec I (code isSeal avx2) s tr out := by
    rw [code_eq]
    cases xu with
    | seq test branch => exact ⟨_, Exec.seq test (Exec.seq branch (Exec.seq (Exec.block xt) (Exec.block ret)))⟩
  obtain ⟨tr, run⟩ := run
  refine ⟨out, tr, run, ?_, returned hn frame (by rw [mt]; exact post.mem) stack released restored⟩
  rw [saved 32 (by decide), saved 16 (by decide), slots.pad, slots.lengths, slots.clamped] at eq
  rw [hi, lo, eq, mac_macData _ _ _ haad (by rw [len]; exact hct), len, ciphertext,
    padBlocks_append _ (full.length / 16) _ full _ (by omega)]

end rind.x86_64.chacha20poly1305asm.Finish

/-- info: 'rind.x86_64.chacha20poly1305asm.Finish.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Finish.correct
