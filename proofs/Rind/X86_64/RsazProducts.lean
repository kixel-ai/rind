module
public import Rind.X86_64.Abi.RsaMont
public import Rind.X86_64.RsazSqrProof
public import Rind.X86_64.RsazMulProof
public import Rind.X86_64.RsazNorm2RedProof
public import Rind.X86_64.RsazRed2NormProof
@[expose] public section

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.spec rind.x86_64.asm
open rind.x86_64.rsa.low.x86_64.rsaz rind.x86_64.rsazBinding
open rind.x86_64.rsaz_mul (word320 limbs_congr)

namespace rind.x86_64.rsaz

set_option exponentiation.threshold 2100
set_option maxHeartbeats 1000000

def digit (a : Red) (k : Nat) : BitVec 64 :=
  if h : k < 40 then (words a).get ⟨k,h⟩ else 0

def value (a : Red) := limbs (fun c => digit a (c / 8)) 36

def Padded (a : Red) := ∀ k, 36 ≤ k → k < 40 → digit a k = 0

def Valid (a : Red) := (∀ k < 36, (digit a k).toNat ≤ 536870975) ∧ Padded a

structure Modulus (f : Routines) (m : Nat) : Prop where
  eq : value f.m = m
  bound : ∀ k < 36, (digit f.m k).toNat ≤ 536870911
  pad : Padded f.m
  inv : (f.n0.val * (digit f.m 0).toNat + 1) % 2^29 = 0
  size : m < 2^1024
  odd : m % 2 = 1

theorem read_digit {M : Mem} {p : Addr} {a : Red} (h : memWords M p = words a)
    (k : Nat) (hk : k < 40) :
    M.readW (p + BitVec.ofNat 64 (8*k)) 64 = digit a k := by
  rw [digit, dite_eq_left hk]
  exact congrArg (fun w => Words.get w ⟨k,hk⟩) h

theorem read_word {M : Mem} {p : Addr} {a : Red} (h : memWords M p = words a)
    (k : Nat) (hk : k < 40) : word320 M p (8*k) = digit a k := by
  rw [word320, ite_eq_left (by omega), read_digit h k hk]

theorem read_value {M : Mem} {p : Addr} {a : Red} (h : memWords M p = words a) :
    limbs (word320 M p) 36 = value a := by
  apply limbs_congr
  intro k hk
  rw [read_word h k (by omega), Nat.mul_div_cancel_left _ (by decide)]

/-- One base-2^29 digit at a time, including the partial top digit. -/
theorem digits_value {a : Red} {x : Nat}
    (h : ∀ k < 36, (digit a k).toNat = x / 2^(29*k) % 2^29) (n : Nat) (hn : n ≤ 36) :
    limbs (fun c => digit a (c/8)) n = x % 2^(29*n) := by
  induction n with
  | zero => simp [limbs, Nat.mod_one]
  | succ n ih =>
    rw [limbs, ih (by omega), Nat.mul_div_cancel_left _ (by decide), h n hn, Nat.mul_succ, pow_add,
      ← Nat.mod_mul_right_div_self, mul_comm (_ / _), ← Nat.mod_mod_of_dvd x (dvd_mul_right _ _)]
    exact Nat.mod_add_div _ _

theorem norm_spec (t : Token) (z : Red) (a : Norm) :
    norm2red t z a ⦃ r => value r = wordsNat a.val ∧
      (∀ k < 36, (digit r k).toNat ≤ 536870911) ∧ Padded r ∧
      (digit r 0).toNat = wordsNat a.val % 2^29 ⦄ := by
  refine sysv_x86_64_call.rsamont (.rsazNorm2red t z a) _ ?_
  rintro s ⟨⟨hr,ha,sep,wr,rd⟩, hx⟩
  obtain ⟨u,ex,p⟩ := rsaz_norm2red.rsaz_1024_norm2red_avx2_correct s _ _ ⟨rfl,rfl,hr,ha,sep,wr,rd⟩
  refine ⟨_,u,ex,⟨⟨?_,p.rd,p.wr,p.lo⟩,p.keeps⟩,?_⟩
  · intro g hg; apply p.gpr; revert hg; cases g <;> decide
  intro r hout
  have dig (k : Nat) (hk : k < 40) :
      (digit r k).toNat = wordsNat a.val / 2^(29*k) % 2^29 := by
    rw [← read_digit hout k hk, p.out k hk, rsaz_norm2red.lb, BitVec.toNat_setWidth,
      BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hx, Nat.mod_eq_of_lt (show wordsNat a.val / 2^(29*k) % 2^29 < 2^64 by omega)]
  have lt : wordsNat a.val < 2^1024 := by rw [← hx]; exact BitVec.isLt _
  refine ⟨(digits_value (fun k hk => dig k (by omega)) 36 le_rfl).trans (Nat.mod_eq_of_lt (by omega)),
    fun k hk => ?_, fun k hk h40 => ?_, by simpa using dig 0 (by decide)⟩
  · rw [dig k (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [dig k h40, Nat.div_eq_of_lt (lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

theorem red_spec (t : Token) (z : Norm) (a : Red) (ha : Valid a) (hlt : value a < 2^1024) :
    red2norm t z a ⦃ r => wordsNat r.val = value a ⦄ := by
  refine sysv_x86_64_call.rsamont (.rsazRed2norm t z a) _ ?_
  rintro s ⟨⟨hr,hx,sep,wr,rd⟩, hin⟩
  obtain ⟨u,ex,p⟩ := rsaz_red2norm.rsaz_1024_red2norm_avx2_correct s _ _
    ⟨rfl,rfl,hr,hx,sep,wr,rd, fun k hk => by rw [read_digit hin k (by omega)]; exact lt_of_le_of_lt (ha.1 k hk) (by decide)⟩
  refine ⟨_,u,ex,⟨⟨?_,p.rd,p.wr,p.lo⟩,p.keeps⟩,?_⟩
  · intro g hg; apply p.gpr; revert hg; cases g <;> decide
  intro r hout
  have eq (n : Nat) (hn : n ≤ 36) : rsaz_red2norm.val s.vg.mem (s.vg.gpr .rsi) n =
      limbs (fun c => digit a (c/8)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rsaz_red2norm.val, limbs, ih (by omega), read_digit hin n (by omega), Nat.mul_div_cancel_left _ (by decide)]
  rw [← hout, p.out, eq 36 le_rfl]
  exact Nat.mod_eq_of_lt hlt

def Product (m : Nat) (a b r : Red) :=
  Valid r ∧ ∃ q < 2^1044, value r * 2^1044 = value a * value b + m * q

/-- Keep the actual quotient bound. Congruence alone would not justify
converting the final product with one to a 1024-bit integer. -/
theorem product_spec {f : Routines} {m : Nat} (hf : Modulus f m)
    (z a b : Red) (op : MulArgs)
    (ea : op.left z = a)
    (eb : op.right z = b)
    (ha : Valid a) (hb : Valid b) (hlt : value a * value b < m * 2^1044) :
    mulCall f z op ⦃ r => Product m a b r ⦄ := by
  refine sysv_x86_64_call.rsamont (.rsazMul f z op) _ ?_
  rintro s ⟨⟨lo,rest,wr,rr,inputs⟩,hr,hp,hq,hn,oR,oA,oB,oM,sA,sB,sM,x,y,n,inv⟩
  rw [ea] at x
  rw [eb] at y
  have small : value a * value b + m * 2^1044 < 2^2088 := by
    have := hf.size
    omega
  obtain ⟨u,ex,p⟩ := rsaz_mul.correct s 8 rest
    ⟨wr,lo,rr,inputs _ (by simp),inputs _ (by simp),inputs _ (by simp),hr,hp,hq,hn,oR,oA,oB,oM,sA,sB,sM,
      fun k hk => by rw [read_word x k (by omega)]; exact le_trans (ha.1 k hk) (by decide),
      fun k hk => by rw [read_word y k (by omega)]; exact le_trans (hb.1 k hk) (by decide),
      fun k hk => by rw [read_word n k (by omega)]; exact hf.bound k hk,
      fun k hk ht => by rw [read_word x k ht]; exact ha.2 k hk ht,
      fun k hk ht => by rw [read_word y k ht]; exact hb.2 k hk ht,
      fun k hk ht => by rw [read_word n k ht]; exact hf.pad k hk ht,
      by rw [inv, read_word n 0 (by decide)]; exact hf.inv,
      by rw [read_value x, read_value y, read_value n, hf.eq]; exact small⟩
  refine ⟨_,u,ex,⟨⟨?_,p.rd,p.wr,p.lo⟩,p.keeps⟩,?_⟩
  · intro g hg; apply p.gpr; revert hg; cases g <;> decide
  intro r out
  refine ⟨⟨fun k hk => ?_,fun k hk ht => ?_⟩,?_⟩
  · rw [← read_word out k (by omega)]; exact p.bnd k hk
  · rw [← read_word out k ht]; exact p.top k hk ht
  · have h := p.val
    rw [read_value out, read_value x, read_value y, read_value n, hf.eq] at h
    exact h

/-- The square writes only the live 36 words. The destination's four
padding words retain their pre-call zeroes, including in-place calls. -/
theorem square_spec {f : Routines} {m : Nat} (hf : Modulus f m)
    (z : Red) (src : Option Red) (c : I32) (hc : 0 < c.val)
    (hz : Padded z) (ha : Valid (src.getD z)) (hlt : value (src.getD z) < 2*m) :
    sqrCall f z src c ⦃ r => Valid r ∧ value r < 2*m ∧
      value r * (2^1044)^(2^c.val.toNat-1) ≡ value (src.getD z)^(2^c.val.toNat) [MOD m] ⦄ := by
  refine sysv_x86_64_call.rsamont (.rsazSqr f z src c hc) _ ?_
  rintro s ⟨⟨lo,rest,wr,rr,inputs⟩,hr,hp,hn,oR,oA,oM,sA,sM,hz',x,n,inv,cnt⟩
  have count : rsaz_sqr.count s = c.val.toNat := by
    rw [rsaz_sqr.count, cnt, BitVec.toNat_ofInt]
    have hb : c.val < 2^31 := by scalar_tac
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  obtain ⟨u,ex,p⟩ := rsaz_sqr.correct s 8 rest
    ⟨wr,lo,rr,inputs _ (by simp),inputs _ (by simp),hr,hp,hn,oR,oA,oM,sA,sM,
      fun k hk => by rw [read_word x k (by omega)]; exact ha.1 k hk,
      fun k hk => by rw [read_word n k (by omega)]; exact hf.bound k hk,
      fun k hk ht => by rw [read_word n k ht]; exact hf.pad k hk ht,
      by rw [inv, read_word n 0 (by decide)]; exact hf.inv,
      by unfold rsaz_sqr.num; rw [read_value x, read_value n, hf.eq]; exact hlt,
      by unfold rsaz_sqr.num; rw [read_value n, hf.eq]; exact hf.size, by omega⟩
  refine ⟨_,u,ex,⟨⟨?_,p.rd,p.wr,p.lo⟩,p.keeps⟩,?_⟩
  · intro g hg; apply p.gpr; revert hg; cases g <;> decide
  intro r out
  have h := And.intro p.small p.val
  unfold rsaz_sqr.num at h
  rw [read_value out, read_value n, hf.eq, read_value x, count] at h
  refine ⟨⟨fun k hk => ?_, fun k hk ht => ?_⟩, h⟩
  · rw [← read_word out k (by omega)]; exact p.bnd k hk
  · rw [← read_digit out k ht, ← hz k hk ht, ← read_digit hz' k ht]
    apply readW_congr
    intro j hj
    have : (BitVec.ofNat 64 (8*k)).toNat = 8*k := by rw [BitVec.toNat_ofNat]; omega
    have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
    unfold off at oR
    apply p.keeps <;> bv_omega

end rind.x86_64.rsaz
