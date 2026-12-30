module
public import Rind.X86_64.RsazBridge
public import Rind.X86_64.RsazSqrProof
public import Rind.X86_64.RsazMulProof
public import Rind.X86_64.RsazNorm2RedProof
public import Rind.X86_64.RsazRed2NormProof
@[expose] public section

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.spec rind.x86_64.asm rind.x86_64.sysv
open rind.x86_64.rsa.low.x86_64.rsaz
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
  refine sysv_x86_64_call.rsamont (.rsazNorm2red t z a) _ fun s e => ?_
  obtain ⟨mem, -, rd⟩ := e.ref (.tail _ (.head _))
  have hx := norm_held mem
  rw [bytes_length] at rd
  obtain ⟨ha, hr, wr, sep⟩ := pair e rfl rd (w := ⟨s.vg.gpr .rdi, 320⟩) (by simp [refMuts])
  obtain ⟨u,ex,p⟩ := rsaz_norm2red.rsaz_1024_norm2red_avx2_correct s _ _
    ⟨rfl,rfl,hr,ha,sep,wr,List.mem_append_left _ rd⟩
  refine ⟨_,u,ex,.of rfl ⟨rfl, rfl, rfl⟩ p.gpr (mxcsr.kept (by decide +kernel) ex) fun y hy => p.keeps y ?_,?_⟩
  · have := hy ⟨s.vg.gpr .rdi, 320⟩ (by simp [Operands.owned, refMuts])
    simp only [Region.Contains] at this
    omega
  intro r hout
  replace hout := words_held (contents_one hout).symm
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
  refine sysv_x86_64_call.rsamont (.rsazRed2norm t z a) _ fun s e => ?_
  obtain ⟨mem, -, rd⟩ := e.ref (.tail _ (.head _))
  have hin := words_held mem
  rw [bytes_length] at rd
  obtain ⟨hx, hr, wr, sep⟩ := pair e rfl rd (w := ⟨s.vg.gpr .rdi, 128⟩) (by simp [refMuts])
  change (s.vg.gpr .rsi).toNat + 320 ≤ _ at hx
  change (s.vg.gpr .rdi).toNat + 128 ≤ (s.vg.gpr .rsi).toNat ∨ (s.vg.gpr .rsi).toNat + 320 ≤ (s.vg.gpr .rdi).toNat at sep
  obtain ⟨u,ex,p⟩ := rsaz_red2norm.rsaz_1024_red2norm_avx2_correct s _ _
    ⟨rfl,rfl,hr,by omega,by omega,wr,List.mem_append_left _ rd, fun k hk => by rw [read_digit hin k (by omega)]; exact lt_of_le_of_lt (ha.1 k hk) (by decide)⟩
  refine ⟨_,u,ex,.of rfl ⟨rfl, rfl, rfl⟩ p.gpr (mxcsr.kept (by decide +kernel) ex) fun y hy => p.keeps y ?_,?_⟩
  · have := hy ⟨s.vg.gpr .rdi, 128⟩ (by simp [Operands.owned, refMuts])
    simp only [Region.Contains] at this
    omega
  intro r hout
  replace hout := norm_held (contents_one hout).symm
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
  have small : value a * value b + m * 2^1044 < 2^2088 := by
    have := hf.size
    omega
  have done {d : CallDesc Red} {s : S} (e : Entry d s) (h : Describes d z 1024)
      (x : (.rsi, .ref (bytes a)) ∈ d.args ∨ (.rsi, .rdi) ∈ d.same ∧ a = z)
      (y : (.rdx, .ref (bytes b)) ∈ d.args ∨ (.rdx, .rdi) ∈ d.same ∧ b = z)
      (hm : (.rcx, .ref (bytes f.m)) ∈ d.args) (inv : (.r8, .imm f.n0.bv) ∈ d.args) :
      ∃ t u, Exec I Rind.X86_64.RsazMul.prog s t u ∧ sysv.Frame d s u ∧
        ∀ r, d.Returned s.vg.gpr u.vg.mem r → Product m a b r := by
    have self := h.self (by decide) e
    have x := h.input (by decide) e x
    have y := h.input (by decide) e y
    obtain ⟨n, sM⟩ := h.reads (by decide) e hm
    have inv : (s.vg.gpr .r8).toNat = f.n0.val := congrArg BitVec.toNat (e.args _ inv)
    obtain ⟨u,ex,p⟩ := rsaz_mul.correct s 0 _
      ⟨h.wr (by decide) e,h.stack ▸ e.stack,.head _,x.mem,y.mem,n.mem,self.fin,x.fin,y.fin,n.fin,
        self.off,x.off,y.off,n.off,x.sep,y.sep,sM,
        fun k hk => by rw [read_word x.held k (by omega)]; exact le_trans (ha.1 k hk) (by decide),
        fun k hk => by rw [read_word y.held k (by omega)]; exact le_trans (hb.1 k hk) (by decide),
        fun k hk => by rw [read_word n.held k (by omega)]; exact hf.bound k hk,
        fun k hk ht => by rw [read_word x.held k ht]; exact ha.2 k hk ht,
        fun k hk ht => by rw [read_word y.held k ht]; exact hb.2 k hk ht,
        fun k hk ht => by rw [read_word n.held k ht]; exact hf.pad k hk ht,
        by rw [inv, read_word n.held 0 (by decide)]; exact hf.inv,
        by rw [read_value x.held, read_value y.held, read_value n.held, hf.eq]; exact small⟩
    refine ⟨_,u,ex,h.frame e p.gpr (mxcsr.kept (by decide +kernel) ex)
      (fun y hy far => p.keeps y hy (far.imp_left Nat.le_of_lt)),fun r out => ?_⟩
    rw [Operands.Returned, h.writes] at out
    replace out := words_held (contents_one out).symm
    refine ⟨⟨fun k hk => ?_,fun k hk ht => ?_⟩,?_⟩
    · rw [← read_word out k (by omega)]; exact p.bnd k hk
    · rw [← read_word out k ht]; exact p.top k hk ht
    · have h := p.val
      rw [read_value out, read_value x.held, read_value y.held, read_value n.held, hf.eq] at h
      exact h
  subst ea eb
  cases op with
  | separate a b =>
    exact sysv_x86_64_call.rsamont (.rsazMul f.token z a b f.m f.n0) _ fun s e =>
      done e ⟨.head _, fun _ => by simp [refMuts], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inl (by simp [MulArgs.left])) (.inl (by simp [MulArgs.right])) (by simp) (by simp)
  | byWord b =>
    exact sysv_x86_64_call.rsamont (.rsazMulBy f.token z b f.m f.n0) _ fun s e =>
      done e ⟨.head _, fun _ => by simp [refMuts], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inr (by simp [MulArgs.left])) (.inl (by simp [MulArgs.right])) (by simp) (by simp)
  | self =>
    exact sysv_x86_64_call.rsamont (.rsazMulSelf f.token z f.m f.n0) _ fun s e =>
      done e ⟨.head _, fun _ => by simp [refMuts], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inr (by simp [MulArgs.left])) (.inr (by simp [MulArgs.right])) (by simp) (by simp)

/-- The square writes only the live 36 words. The destination's four
padding words retain their pre-call zeroes, including in-place calls. -/
theorem square_spec {f : Routines} {m : Nat} (hf : Modulus f m)
    (z : Red) (src : Option Red) (c : I32) (hc : 0 < c.val)
    (hz : Padded z) (ha : Valid (src.getD z)) (hlt : value (src.getD z) < 2*m) :
    sqrCall f z src c ⦃ r => Valid r ∧ value r < 2*m ∧
      value r * (2^1044)^(2^c.val.toNat-1) ≡ value (src.getD z)^(2^c.val.toNat) [MOD m] ⦄ := by
  have done {d : CallDesc Red} {s : S} (e : Entry d s) (h : Describes d z 3248)
      (x : (.rsi, .ref (bytes (src.getD z))) ∈ d.args ∨ (.rsi, .rdi) ∈ d.same ∧ src.getD z = z)
      (hm : (.rdx, .ref (bytes f.m)) ∈ d.args) (inv : (.rcx, .imm f.n0.bv) ∈ d.args)
      (cnt : (.r8, .imm32 c.bv) ∈ d.args) :
      ∃ t u, Exec I Rind.X86_64.RsazSqr.prog s t u ∧ sysv.Frame d s u ∧ ∀ r, d.Returned s.vg.gpr u.vg.mem r →
        Valid r ∧ value r < 2*m ∧
          value r * (2^1044)^(2^c.val.toNat-1) ≡ value (src.getD z)^(2^c.val.toNat) [MOD m] := by
    have self := h.self (by decide) e
    have x := h.input (by decide) e x
    obtain ⟨n, sM⟩ := h.reads (by decide) e hm
    have inv : (s.vg.gpr .rcx).toNat = f.n0.val := congrArg BitVec.toNat (e.args _ inv)
    have count : rsaz_sqr.count s = c.val.toNat := by
      have held : (s.vg.gpr .r8).setWidth 32 = c.bv := e.args _ cnt
      have same : c.bv.toInt = c.val := rfl
      rw [rsaz_sqr.count, held]
      rw [BitVec.toInt_eq_toNat_cond] at same
      have := c.bv.isLt
      split at same <;> omega
    have off {p : Addr} {x : Red} (h : Reads s 3248 p x) : rsaz_sqr.Off p (s.vg.gpr .rsp) :=
      h.off.imp_left fun h => by omega
    obtain ⟨u,ex,p⟩ := rsaz_sqr.correct s 0 _
      ⟨h.wr (by decide) e,h.stack ▸ e.stack,.head _,x.mem,n.mem,self.fin,x.fin,n.fin,off self,off x,off n,x.sep,sM,
        fun k hk => by rw [read_word x.held k (by omega)]; exact ha.1 k hk,
        fun k hk => by rw [read_word n.held k (by omega)]; exact hf.bound k hk,
        fun k hk ht => by rw [read_word n.held k ht]; exact hf.pad k hk ht,
        by rw [inv, read_word n.held 0 (by decide)]; exact hf.inv,
        by unfold rsaz_sqr.num; rw [read_value x.held, read_value n.held, hf.eq]; exact hlt,
        by unfold rsaz_sqr.num; rw [read_value n.held, hf.eq]; exact hf.size, by omega⟩
    refine ⟨_,u,ex,h.frame e p.gpr (mxcsr.kept (by decide +kernel) ex)
      (fun y hy far => p.keeps y (by omega) (far.imp_left Nat.le_of_lt)),fun r out => ?_⟩
    rw [Operands.Returned, h.writes] at out
    replace out := words_held (contents_one out).symm
    have post := And.intro p.small p.val
    unfold rsaz_sqr.num at post
    rw [read_value out, read_value n.held, hf.eq, read_value x.held, count] at post
    refine ⟨⟨fun k hk => ?_, fun k hk ht => ?_⟩, post⟩
    · rw [← read_word out k (by omega)]; exact p.bnd k hk
    · rw [← read_digit out k ht, ← hz k hk ht, ← read_digit self.held k ht]
      apply readW_congr
      intro j hj
      have : (BitVec.ofNat 64 (8*k)).toNat = 8*k := by rw [BitVec.toNat_ofNat]; omega
      have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
      have fin := self.fin
      have far := self.off
      apply p.keeps <;> bv_omega
  cases src with
  | some a =>
    exact sysv_x86_64_call.rsamont (.rsazSqr f.token z a f.m f.n0 c hc) _ fun s e =>
      done e ⟨.head _, fun _ => by simp [refMuts], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inl (by simp)) (by simp) (by simp) (by simp)
  | none =>
    exact sysv_x86_64_call.rsamont (.rsazSqrBy f.token z f.m f.n0 c hc) _ fun s e =>
      done e ⟨.head _, fun _ => by simp [refMuts], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inr (by simp)) (by simp) (by simp) (by simp)

end rind.x86_64.rsaz
