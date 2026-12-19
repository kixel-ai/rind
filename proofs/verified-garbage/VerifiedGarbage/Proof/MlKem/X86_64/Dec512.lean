module

public import VerifiedGarbage.Impl.MlKem.X86_64.Dec512
public import VerifiedGarbage.Proof.MlKem.X86_64.Avx512
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDec
public import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.S4Zmm
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.MlKem.X86_64.Dec512
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-KEM on x86-64: K-PKE decryption with AVX-512
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Z

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Z
open VG.Spec.MlKem (Zq Poly)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR)
open VG.Spec.Sha3 (bytesAt)
open DecMul (cov_one)
open VG.Proof.MlKem.KPke (dotK foldK_succ)

/-! ## Fields of bits -/

/-- A field of `d` bits from bit `b` of a word `u` on, in `u` and the next one `v`. -/
theorem field_eq {X d b : Nat} {u v : BitVec 16} (hd : d ≤ 16) (hb : b < 16) (hu : u.toNat = X % 2 ^ 16)
    (hv : 16 < b + d → v.toNat = X / 2 ^ 16 % 2 ^ 16) :
    (u >>> b ||| v * BitVec.ofNat 16 (if 16 < b + d then 2 ^ (16 - b) else 0)).toNat % 2 ^ d = X / 2 ^ b % 2 ^ d := by
  apply Nat.eq_of_testBit_eq; intro i
  have hu' : ∀ i, i < 16 → u.getLsbD i = X.testBit i := fun i hi => by
    rw [BitVec.getLsbD, hu, Nat.testBit_mod_two_pow]; simp [hi]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases hi : i < d
  · simp only [hi, decide_true, Bool.true_and]
    change (u >>> b ||| _).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    by_cases h16 : 16 < b + d
    · rw [ite_eq_left h16, show BitVec.ofNat 16 (2 ^ (16 - b)) = BitVec.twoPow 16 (16 - b) from
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]), BitVec.mul_twoPow_eq_shiftLeft,
        BitVec.getLsbD_shiftLeft]
      by_cases h : b + i < 16
      · rw [hu' _ h]; simp [show i < 16 - b by omega]
      · have hv' : v.getLsbD (i - (16 - b)) = X.testBit (b + i) := by
          rw [BitVec.getLsbD, hv h16, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
            show 16 + (i - (16 - b)) = b + i by omega]
          simp [show i - (16 - b) < 16 by omega]
        rw [hv', BitVec.getLsbD_of_ge u _ (by omega)]
        simp [show i < 16 by omega, show ¬ i < 16 - b by omega]
    · rw [ite_eq_right h16, hu' _ (by omega)]
      simp
  · simp [hi]

/-- The rows of the fields (`frows`). -/
structure FldC (d o : Nat) (A B S M : XReg) (s : State) : Prop where
  ra : ∀ e < 32, s.zword A e = BitVec.ofNat 16 (o + d * e / 16)
  rb : ∀ e < 32, s.zword B e = BitVec.ofNat 16 ((o + d * e / 16 + 1) % 32)
  rs : ∀ e < 32, s.zword S e = BitVec.ofNat 16 (d * e % 16)
  rm : ∀ e < 32, s.zword M e = BitVec.ofNat 16 (if 16 < d * e % 16 + d then 2 ^ (16 - d * e % 16) else 0)
  reg : ∀ r ∈ [A, B, S, M], r ≠ .xmm0 ∧ r ≠ .xmm1

/-- The fields of the number `X`, whose words are those from word `o` on. -/
theorem fld_ok {d o X : Nat} {A B S M : XReg} {m : MemOp} {s : State} (hc : FldC d o A B S M s) (hd : 0 < d) (hd' : d ≤ 12)
    (ho : o + 2 * d ≤ 32) (hin : InRegions (s.rd ++ s.wr) (s.ea m) 64)
    (hX : ∀ j < 2 * d, (wordAt s.mem (s.ea m) (o + j)).toNat = X / 2 ^ (16 * j) % 2 ^ 16) :
    WP isa (.block (fld .xmm0 .xmm1 A B S M m)) s fun s' => Same [.xmm0, .xmm1] s s' ∧
      ∀ e < 32, (s'.zword .xmm0 e).toNat % 2 ^ d = X / 2 ^ (d * e) % 2 ^ d := by
  have hA := hc.reg A (by simp)
  have hB := hc.reg B (by simp)
  have hS := hc.reg S (by simp)
  have hM := hc.reg M (by simp)
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm1 m] : List Instr))).mpr (WP.mono (zload_ok hin) fun s1 u1 => ?_)
  refine wp_zop (upd_permw s1 .xmm0 A .xmm1) fun s2 u2 => wp_zop (upd_permw s2 .xmm1 B .xmm1) fun s3 u3 =>
    wp_zop (upd_srlv s3 .xmm0 .xmm0 S) fun s4 u4 => wp_zop (upd_mullw s4 .xmm1 .xmm1 M) fun s5 u5 =>
    wp_zop (upd_or s5 .xmm0 .xmm0 .xmm1) fun s6 u6 => WP.block_nil
      ⟨(((((u1.same.trans u2.same).trans u3.same).trans u4.same).trans u5.same).trans u6.same).mono (by decide), fun e he => ?_⟩
  have hde : d * e / 16 + 1 ≤ 2 * d := by
    have : d * e ≤ d * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hcr : 16 < d * e % 16 + d → d * e / 16 + 1 < 2 * d := fun h => by
    have : d * e + d ≤ d * 32 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  rw [u6.val e he, u5.other _ (by decide) e he, u5.val e he, u4.val e he, State.srlvWord, u4.other _ (by decide) e he, u4.other _ hM.1 e he,
    u3.other _ hM.2 e he, u2.other _ hM.1 e he, u1.other _ hM.2 e he, hc.rm e he, u3.other _ hS.2 e he, u2.other _ hS.1 e he,
    u1.other _ hS.2 e he, hc.rs e he, u3.other _ (by decide) e he, u2.val e he, u3.val e he, u1.other _ hA.2 e he, hc.ra e he,
    u2.other _ hB.1 e he, u1.other _ hB.2 e he, hc.rb e he, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (o + d * e / 16) % 2 ^ 16 % 32 = o + d * e / 16 by omega,
    show (o + d * e / 16 + 1) % 32 % 2 ^ 16 % 32 = (o + d * e / 16 + 1) % 32 by omega, u1.val _ (by omega), u2.other _ (by decide) _ (by omega), u1.val _ (by omega)]
  simp only [show d * e % 16 % 2 ^ 16 = d * e % 16 by omega, ite_eq_left (Nat.mod_lt (d * e) (show 0 < 16 by decide)), NttR.lo_mul]
  rw [field_eq (X := X / 2 ^ (16 * (d * e / 16))) (by omega) (Nat.mod_lt _ (by decide)) (hX _ (by omega)) fun h => ?_]
  · rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod]
  · rw [Nat.mod_eq_of_lt (show o + d * e / 16 + 1 < 32 by have := hcr h; omega), Nat.add_assoc, hX _ (hcr h), Nat.div_div_eq_div_mul, ← Nat.pow_add,
      Nat.mul_succ]

/-! ## Bytes -/

open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem (digits digits_chunk map_bytes_lt mod_pow_div_mod byteDecode_getElem)

/-- The number whose bytes are `B`. -/
abbrev num (B : List Byte) : Nat := digits 8 (B.map (·.toNat))

/-- A word of the bytes at `P`. -/
theorem word_num (m : Mem) (P : Addr) {k n : Nat} (h : k + 2 ≤ n) :
    (m.readW (P + BitVec.ofNat 64 k) 16).toNat = num (bytesAt m P n) / 2 ^ (8 * k) % 2 ^ 16 := by
  have e0 := byte_readW m (P + BitVec.ofNat 64 k) (w := 16) (k := 0) (by decide)
  have e1 := byte_readW m (P + BitVec.ofNat 64 k) (w := 16) (k := 1) (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e0 e1
  rw [show (16 : Nat) = 8 * 2 from rfl, digits_chunk (map_bytes_lt _), ← List.map_drop, ← List.map_take, VG.Proof.MlKem.bytesAt_slice m P h]
  change _ = digits 8 [(m (P + BitVec.ofNat 64 k + BitVec.ofNat 64 0)).toNat, (m (P + BitVec.ofNat 64 k + BitVec.ofNat 64 1)).toNat]
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← e0, ← e1, digits, digits, digits]
  generalize m.readW (P + BitVec.ofNat 64 k) (8 * 2) = x
  have := x.isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The words of a group of fields that starts at byte `q`, in those from `a` on. -/
theorem group_num {m : Mem} {P a : Addr} {n q o d : Nat} (ha : a + BitVec.ofNat 64 (2 * o) = P + BitVec.ofNat 64 q) (hn : q + 4 * d ≤ n) :
    ∀ j < 2 * d, (wordAt m a (o + j)).toNat = num (bytesAt m P n) / 2 ^ (8 * q) / 2 ^ (16 * j) % 2 ^ 16 := fun j hj => by
  rw [wordAt, wAddr, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, ha, BitVec.add_assoc, ← BitVec.ofNat_add, word_num m P (n := n) (by omega),
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (q + 2 * j) = 8 * q + 16 * j by omega]

/-- `ByteDecode_d` of the `32 d` bytes of `B` from `o` on. -/
theorem decode_get (d : Nat) (B : List Byte) (o : Nat) {i : Nat} (hi : i < 256) :
    (Spec.MlKem.byteDecode d ((B.drop o).take (32 * d)))[i]! =
      num B / 2 ^ (8 * o) / 2 ^ (d * i) % 2 ^ d % (if d < 12 then 2 ^ d else Spec.MlKem.q) := by
  have h : d * i + d ≤ 8 * (32 * d) := by
    have : d * (i + 1) ≤ d * 256 := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this; omega
  rw [byteDecode_getElem d _ hi, List.map_take, List.map_drop, ← digits_chunk (map_bytes_lt B), mod_pow_div_mod _ h]

theorem dd_get {d : Nat} (hd : d < 12) (B : List Byte) (o : Nat) {i : Nat} (hi : i < 256) :
    (Spec.MlKem.decodeDecompress d ((B.drop o).take (32 * d)))[i]! =
      Spec.MlKem.decompress d (num B / 2 ^ (8 * o) / 2 ^ (d * i) % 2 ^ d) := by
  have h := decode_get d B o hi
  rw [ite_eq_left hd, Nat.mod_mod, getElem!_pos _ i hi] at h
  rw [Spec.MlKem.decodeDecompress, getElem!_pos _ i hi, Vector.getElem_map, h]

theorem d12_get (B : List Byte) (o : Nat) {i : Nat} (hi : i < 256) :
    ((Spec.MlKem.decode12 ((B.drop o).take 384))[i]!).val = num B / 2 ^ (8 * o) / 2 ^ (12 * i) % 2 ^ 12 % 3329 := by
  have h := decode_get 12 B o hi
  rw [ite_eq_right (by decide), getElem!_pos _ i hi] at h
  rw [Spec.MlKem.decode12, getElem!_pos _ i hi, Vector.getElem_map]
  change _ % 3329 = _
  rw [show 384 = 32 * 12 from rfl, h]
  exact Nat.mod_mod _ _

/-! ## `u'` -/

/-- A coefficient of `u'`, from a word whose low `d` bits are its. -/
def uW (d : Nat) (x : BitVec 16) : BitVec 16 :=
  0 - (mulWordsSigned ((mulWordsSigned (x * BitVec.ofNat 16 (2 ^ (16 - d))) 6658#16).extractLsb' 16 16) 32768#16).extractLsb' 16 16

theorem uW_rep {d : Nat} (hd : d = 10 ∨ d = 11) {x : BitVec 16} : Rep 1 (uW d x) (Spec.MlKem.decompress d (x.toNat % 2 ^ d)) := by
  have hv : (Spec.MlKem.decompress d (x.toNat % 2 ^ d)).val = (2 * (3329 * (x.toNat % 2 ^ d)) + 2 ^ d) / (2 * 2 ^ d) % 3329 := rfl
  rw [Rep, hv, uW]
  clear hv
  have ht := W.toInt16 (x * BitVec.ofNat 16 (2 ^ (16 - d)))
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at ht
  generalize x * BitVec.ofNat 16 (2 ^ (16 - d)) = t at ht ⊢
  have h1 := W.toInt_hi (mulWordsSigned t 6658#16)
  rw [W.toInt_mulWordsSigned, show (6658#16).toInt = 6658 by decide] at h1
  generalize (mulWordsSigned t 6658#16).extractLsb' 16 16 = z at h1 ⊢
  have h2 := W.toInt_hi (mulWordsSigned z 32768#16)
  rw [W.toInt_mulWordsSigned, show (32768#16).toInt = -32768 by decide] at h2
  generalize (mulWordsSigned z 32768#16).extractLsb' 16 16 = w at h2 ⊢
  have hx := x.isLt
  rcases hd with rfl | rfl
  all_goals
    simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMod, Nat.reduceMul] at ht ⊢
    first | rw [show x.toNat * 64 % 65536 = 64 * (x.toNat % 1024) by omega] at ht | rw [show x.toNat * 32 % 65536 = 32 * (x.toNat % 2048) by omega] at ht
    have hY := Nat.mod_lt x.toNat (show 0 < 2048 by decide)
    have hY' := Nat.mod_lt x.toNat (show 0 < 1024 by decide)
    generalize x.toNat % _ = y at ht hY hY' ⊢
    have h0 : (0 : BitVec 16).toInt = 0 := rfl
    have hw : -32768 ≤ t.toInt ∧ t.toInt < 32768 := by split at ht <;> omega
    have h3 := W.toInt_sub16 (a := 0) (b := w) (by rw [h0]; omega) (by rw [h0]; omega)
    rw [h0, Int.zero_sub] at h3
    rw [h3]
    clear h3
    generalize hf : (2 * (3329 * y) + _) / _ = f
    have hf1 : f < 3329 := by omega
    have hf' : -w.toInt = f ∨ (-w.toInt = f - 3329 ∧ 0 < f) := by
      split at ht
      · left; omega
      · right; exact ⟨by omega, by omega⟩
    clear h1 h2 ht hf
    omega

/-! ## The rows -/

/-- The rows of `frows`. -/
abbrev FR (d o a b t m : Nat) : Prop := ∀ e < 32, rowW a e = BitVec.ofNat 16 (o + d * e / 16) ∧
  rowW b e = BitVec.ofNat 16 ((o + d * e / 16 + 1) % 32) ∧ rowW t e = BitVec.ofNat 16 (d * e % 16) ∧
  rowW m e = BitVec.ofNat 16 (if 16 < d * e % 16 + d then 2 ^ (16 - d * e % 16) else 0)

theorem fr_rows : FR 10 0 85 86 87 88 ∧ FR 11 0 90 91 92 93 ∧ FR 4 24 95 96 97 98 ∧ FR 5 22 100 101 102 103 ∧
    FR 12 0 105 106 107 108 ∧ FR 12 8 109 110 107 108 := by decide +kernel

theorem one_rows : ∀ e < 32, (rowW 89 e = 64#16 ∧ rowW 94 e = 32#16 ∧ rowW 111 e = 6658#16 ∧ rowW 112 e = 32768#16) ∧
    (rowW 113 e = 4095#16 ∧ rowW 114 e = 832#16 ∧ rowW 115 e = 2497#16 ∧ rowW 82 e = 1#16) ∧
    rowW 116 e = BitVec.ofNat 16 (e / 2 + 16 * (e % 2)) ∧ rowW 117 e = BitVec.ofNat 16 (2 ^ (e / 2)) := by decide +kernel

/-! ## The function -/

/-- The parameter set. -/
def PS (L : Kem) : Prop := (L.k = 3 ∧ L.du = 10 ∧ L.dv = 4) ∨ (L.k = 4 ∧ L.du = 11 ∧ L.dv = 5)

/-- The registers `decrypt` writes. -/
abbrev dcRegs : List Reg := [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11]

abbrev cxP (s : State) : Addr := s.gpr .rcx
abbrev ctB (L : Kem) (s : State) : List Byte := bytesAt s.mem (s.gpr .rdx) L.ctLen
abbrev skB (L : Kem) (s : State) : List Byte := bytesAt s.mem (s.gpr .rsi) (384 * L.k)

/-- Coefficient `i` of the polynomials of `u'`. -/
def uC (L : Kem) (s : State) (i : Nat) : Zq := Spec.MlKem.decompress L.du (num (ctB L s) / 2 ^ (L.du * i) % 2 ^ L.du)

abbrev DB (s₀ s : State) : Prop := Base dcRegs [⟨cxP s₀, kScr⟩] s₀ s

/-- The constants of `uStep`. -/
structure UC (d : Nat) (s : State) : Prop where
  f : FldC d 0 .xmm2 .xmm3 .xmm4 .xmm5 s
  c : ∀ e < 32, s.zword .xmm6 e = BitVec.ofNat 16 (2 ^ (16 - d)) ∧ s.zword .xmm7 e = 6658#16 ∧ s.zword .xmm8 e = 32768#16 ∧ s.zword .xmm9 e = 0

/-- After `i` groups of `u'`. -/
structure UI (L : Kem) (s₀ : State) (i : Nat) (s : State) : Prop extends Base dcRegs [⟨cxP s₀, kScr⟩] s₀ s where
  c : UC L.du s
  r8 : s.gpr .r8 = cxP s₀ + BitVec.ofNat 64 2048
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rdx : s.gpr .rdx = s₀.gpr .rdx + BitVec.ofNat 64 (4 * L.du * i)
  rcx : s.gpr .rcx = cxP s₀ + BitVec.ofNat 64 (64 * i)
  done : ∀ n < 32 * i, Rep 1 (wordAt s.mem (cxP s₀) n) (uC L s₀ n)

theorem UC.one {d : Nat} {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : UC d s) : UC d s' where
  f := ⟨fun e he => by rw [o.zw]; exact h.f.ra e he, fun e he => by rw [o.zw]; exact h.f.rb e he, fun e he => by rw [o.zw]; exact h.f.rs e he,
    fun e he => by rw [o.zw]; exact h.f.rm e he, h.f.reg⟩
  c e he := by rw [o.zw, o.zw, o.zw, o.zw]; exact h.c e he

theorem UI.r10 {L : Kem} {s₀ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : UI L s₀ i s) : UI L s₀ i s' where
  toBase := h.toBase.one o (by decide) (by decide)
  c := h.c.one o
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  done := by rw [o.mem]; exact h.done

/-- The words of `uStep`. -/
theorem uW_ok {d X : Nat} (hd : d = 10 ∨ d = 11) {s : State} (hc : UC d s) (hin : InRegions (s.rd ++ s.wr) (s.ea (at_ .rdx 0)) 64)
    (hX : ∀ j < 2 * d, (wordAt s.mem (s.ea (at_ .rdx 0)) (0 + j)).toNat = X / 2 ^ (16 * j) % 2 ^ 16) :
    WP isa (.block (fld .xmm0 .xmm1 .xmm2 .xmm3 .xmm4 .xmm5 (at_ .rdx 0) ++
      ([zb .vpmullw .xmm0 .xmm0 .xmm6, zb .vpmulhw .xmm0 .xmm0 .xmm7, zb .vpmulhw .xmm0 .xmm0 .xmm8, zb .vpsubw .xmm0 .xmm9 .xmm0] : List Instr)))
      s fun s' => Same [.xmm0, .xmm1] s s' ∧ ∀ e < 32, Rep 1 (s'.zword .xmm0 e) (Spec.MlKem.decompress d (X / 2 ^ (d * e) % 2 ^ d)) := by
  rw [WP.block_append_iff]
  refine WP.mono (fld_ok hc.f (by omega) (by omega) (by omega) hin hX) fun s1 ⟨h1, v1⟩ => ?_
  refine wp_zop (upd_mullw s1 .xmm0 .xmm0 .xmm6) fun s2 u2 => wp_zop (upd_mulhw s2 .xmm0 .xmm0 .xmm7) fun s3 u3 =>
    wp_zop (upd_mulhw s3 .xmm0 .xmm0 .xmm8) fun s4 u4 => wp_zop (upd_subw s4 .xmm0 .xmm9 .xmm0) fun s5 u5 => WP.block_nil
      ⟨((((h1.trans u2.same).trans u3.same).trans u4.same).trans u5.same).mono (by decide), fun e he => ?_⟩
  obtain ⟨c6, c7, c8, c9⟩ := hc.c e he
  rw [u5.val e he, u4.other _ (by decide) e he, u3.other _ (by decide) e he, u2.other _ (by decide) e he, h1.other _ (by decide) e he, c9,
    u4.val e he, u3.other .xmm8 (by decide) e he, u2.other _ (by decide) e he, h1.other _ (by decide) e he, c8,
    u3.val e he, u2.other .xmm7 (by decide) e he, h1.other _ (by decide) e he, c7, u2.val e he, h1.other .xmm6 (by decide) e he, c6, ← v1 e he, NttR.lo_mul]
  exact uW_rep hd

/-- What the proof needs of the lengths. -/
theorem PS.ct {L : Kem} (W : PS L) : L.ctLen = 32 * L.du * L.k + 32 * L.dv ∧ 1088 ≤ L.ctLen ∧ L.ctLen ≤ 1568 ∧ (L.k = 3 ∨ L.k = 4) ∧
    (L.du = 10 ∨ L.du = 11) ∧ (L.dv = 4 ∨ L.dv = 5) ∧ ∀ i < 8 * L.k, 4 * L.du * i + 64 ≤ L.ctLen := by
  rcases W with ⟨a, b, c⟩ | ⟨a, b, c⟩
  all_goals
    simp only [Kem.ctLen, Spec.MlKem.Params.ctLen, a, b, c]
    decide

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

theorem ct_frame {s : State} {rs : List Region} (hf : Frame rs s₀.mem s.mem) (hr : ∀ r ∈ rs, Region.Sub r ⟨cxP s₀, kScr⟩) :
    bytesAt s.mem (s₀.gpr .rdx) L.ctLen = ctB L s₀ := by
  have hct := W.ct
  exact bytesAt_frame hf (fun r h => hp.2.2.2.2.2.2.1.sub_right (hr r h)) (by omega)

theorem sk_frame {s : State} {rs : List Region} (hf : Frame rs s₀.mem s.mem) (hr : ∀ r ∈ rs, Region.Sub r ⟨cxP s₀, kScr⟩) :
    bytesAt s.mem (s₀.gpr .rsi) (384 * L.k) = skB L s₀ := by
  have hct := W.ct
  exact bytesAt_frame hf (fun r h => hp.2.2.2.2.2.1.sub_right (hr r h)) (by omega)

omit W in
/-- Part of the working space. -/
theorem in_cx {s : State} (h : DB s₀ s) {a : Addr} {o n : Nat} (ha : a = cxP s₀ + BitVec.ofNat 64 o) (ho : o + n ≤ kScr) (hn : 0 < n) :
    InRegions s.wr a n := by
  rw [ha, h.keep.2.2, hp.2.1]
  exact ⟨_, by simp, Offset.contains_base _ ho (by simp only [kScr] at ho; omega)⟩

theorem u_step {i : Nat} (hi : i < 8 * L.k) {s : State} (h : UI L s₀ i s) :
    WP isa (.block (uStep L.du)) s fun s' => UI L s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨_, hct, hct', hk, hdu, _, hb⟩ := W.ct
  have hb := hb i hi
  have ea : s.ea (at_ .rdx 0) = s₀.gpr .rdx + BitVec.ofNat 64 (4 * L.du * i) := by rw [ea_at, add_ofNat_zero, h.rdx]
  have hX := group_num (m := s.mem) (P := s₀.gpr .rdx) (a := s.ea (at_ .rdx 0)) (n := L.ctLen) (q := 4 * L.du * i) (o := 0) (d := L.du)
    (by rw [ea]; exact add_ofNat_zero _) (by omega)
  rw [ct_frame hp W h.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h] at hX
  rw [show uStep L.du = (fld .xmm0 .xmm1 .xmm2 .xmm3 .xmm4 .xmm5 (at_ .rdx 0) ++
      ([zb .vpmullw .xmm0 .xmm0 .xmm6, zb .vpmulhw .xmm0 .xmm0 .xmm7, zb .vpmulhw .xmm0 .xmm0 .xmm8, zb .vpsubw .xmm0 .xmm9 .xmm0] : List Instr)) ++
      (([.vmovdqu32Store (at_ .rcx 0) .xmm0] : List Instr) ++
        ([.alu .add .rdx (.imm (BitVec.ofNat 32 (4 * L.du))), .alu .add .rcx (.imm 64)] : List Instr)) from rfl, WP.block_append_iff]
  refine WP.mono (uW_ok hdu h.c ?_ hX) fun s1 ⟨h1, v1⟩ => ?_
  · rw [ea, h.keep.2.1, hp.1]
    exact ⟨_, List.mem_append_left _ (by simp), Offset.contains_base _ hb (by omega)⟩
  have ec : s1.ea (at_ .rcx 0) = cxP s₀ + BitVec.ofNat 64 (64 * i) := by rw [ea_at, add_ofNat_zero, h1.gpr, h.rcx]
  have b1 := h.toBase.same h1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zstore_ok (in_cx hp b1 ec (by simp only [kScr]; omega) (by decide))) fun s2 e2 => ?_
  rw [ec] at e2
  have g2 : s2.gpr = s.gpr := by rw [e2]; exact h1.gpr
  have z2 : ∀ r e, s2.zword r e = s1.zword r e := fun r e => by rw [e2]; rfl
  have m2 : s2.mem = s.mem.writeW (cxP s₀ + BitVec.ofNat 64 (64 * i)) (s1.zmm .xmm0) := by rw [e2, ← h1.mem]
  have b2 : DB s₀ s2 := {
    keep := by rw [e2]; exact b1.keep
    frame := by
      rw [m2]
      exact h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by simp only [kScr]; omega) (by omega))
    r9 := by rw [e2]; exact b1.r9
    q := fun e he => by rw [z2]; exact b1.q e he }
  have c2 : UC L.du s2 := by
    have k : ∀ r, r ∉ [XReg.xmm0, .xmm1] → ∀ e < 32, s2.zword r e = s.zword r e := fun r hr e he => by rw [z2, h1.other r hr e he]
    exact ⟨⟨fun e he => by rw [k _ (by decide) e he]; exact h.c.f.ra e he, fun e he => by rw [k _ (by decide) e he]; exact h.c.f.rb e he,
      fun e he => by rw [k _ (by decide) e he]; exact h.c.f.rs e he, fun e he => by rw [k _ (by decide) e he]; exact h.c.f.rm e he, h.c.f.reg⟩,
      fun e he => by rw [k _ (by decide) e he, k _ (by decide) e he, k _ (by decide) e he, k _ (by decide) e he]; exact h.c.c e he⟩
  have d2 : ∀ n < 32 * (i + 1), Rep 1 (wordAt s2.mem (cxP s₀) n) (uC L s₀ n) := fun n hn => by
    rw [m2, wordAt_write512 _ _ (by omega) _ (by omega)]
    split
    · rename_i hni
      rw [zmm_word _ _ (by omega)]
      have := v1 (n % 32) (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (4 * L.du * i) = L.du * (32 * i) by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm _ L.du, Nat.mul_assoc], ← Nat.mul_add, show 32 * i + n % 32 = n by omega] at this
      exact this
    · exact h.done n (by omega)
  clear e2 m2 v1
  refine WP.mono (add2_ok s2 .rdx .rcx (c := 4 * L.du) (c' := 64) (by omega) (by decide)) fun s4 ⟨s3, o3, o4⟩ => ⟨?_, by
    rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), g2]⟩
  exact {
    toBase := (b2.one o3 (by decide) (by decide)).one o4 (by decide) (by decide)
    c := (c2.one o3).one o4
    r8 := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), g2]; exact h.r8
    rdi := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), g2]; exact h.rdi
    rdx := by rw [o4.keep.gpr (by decide), o3.val, g2, h.rdx]; exact ptr_step ..
    rcx := by rw [o4.val, o3.keep.gpr (by decide), g2, h.rcx]; exact ptr_step ..
    done := by rw [o4.mem, o3.mem]; exact d2 }

end

theorem upd_xor (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vpxord d a b).exec s) d fun e => s.zword a e ^^^ s.zword b e :=
  upd_bin .vpxord (f := (· ^^^ ·)) (fun a b i _ => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [ZBinOp.sse, XBinOp.eval, word, hj]) s d a b

/-- The registers of `UC`. -/
abbrev ucRegs : List XReg := [.xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9]

theorem uRows_ok {d : Nat} (hd : d = 10 ∨ d = 11) {s : State} (h9 : s.gpr .r9 = s.syms zTbl) :
    WP isa (.block (uRows d)) s fun s' => Same ucRegs s s' ∧ UC d s' := by
  obtain ⟨o, ho, e⟩ : ∃ o, (FR d 0 o (o + 1) (o + 2) (o + 3) ∧ o ≤ 90 ∧ ∀ e < 32, rowW (o + 4) e = BitVec.ofNat 16 (2 ^ (16 - d))) ∧ uRows d =
      ([(.xmm2, o), (.xmm3, o + 1), (.xmm4, o + 2), (.xmm5, o + 3), (.xmm6, o + 4), (.xmm7, 111), (.xmm8, 112)] : List (XReg × Nat)).map
        (fun p => zrow p.1 p.2) ++ ([zb .vpxord .xmm9 .xmm9 .xmm9] : List Instr) := by
    rcases hd with rfl | rfl
    · exact ⟨85, ⟨fr_rows.1, by decide, fun e he => (one_rows e he).1.1⟩, rfl⟩
    · exact ⟨90, ⟨fr_rows.2.1, by decide, fun e he => (one_rows e he).1.2.1⟩, rfl⟩
  rw [e, WP.block_append_iff]
  refine WP.mono (zrows_ok _ (by simp only [List.map_cons, List.map_nil]; decide) (fun p hp => ?_) h9) fun s1 ⟨u1, v1⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      first | exact Nat.lt_of_le_of_lt (Nat.add_le_add_right ho.2.1 _) (by decide) | exact Nat.lt_of_le_of_lt ho.2.1 (by decide) | decide
  refine wp_zop (upd_xor s1 .xmm9 .xmm9 .xmm9) fun s2 u2 => WP.block_nil ⟨(u1.trans u2.same).mono (by simp only [List.map_cons, List.map_nil]; decide), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v1
  obtain ⟨v2, v3, v4, v5, v6, v7, v8⟩ := v1
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, by decide⟩, fun e he => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [u2.other _ (by decide) e he, v2 e he, (ho.1 e he).1]
  · rw [u2.other _ (by decide) e he, v3 e he, (ho.1 e he).2.1]
  · rw [u2.other _ (by decide) e he, v4 e he, (ho.1 e he).2.2.1]
  · rw [u2.other _ (by decide) e he, v5 e he, (ho.1 e he).2.2.2]
  · rw [u2.other _ (by decide) e he, v6 e he, ho.2.2 e he]
  · rw [u2.other _ (by decide) e he, v7 e he, (one_rows e he).1.2.2.1]
  · rw [u2.other _ (by decide) e he, v8 e he, (one_rows e he).1.2.2.2]
  · rw [u2.val e he, BitVec.xor_self]; rfl

theorem u_start {L : Kem} {s₀ : State} (hd : L.du = 10 ∨ L.du = 11) :
    WP isa (.block (pro ++ ([.mov .r8 (.reg .rcx), .alu .add .r8 (.imm 2048)] : List Instr) ++ uRows L.du)) s₀ (UI L s₀ 0) := by
  refine WP.block_append_iff.mpr (WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩)
  have o1 : One .r9 (s₀.syms zTbl) s₀ (s₀.setReg .r9 (s₀.syms zTbl)) := one_of ..
  generalize s₀.setReg .r9 (s₀.syms zTbl) = s1 at o1
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow .xmm15 0] : List Instr))).mpr
    (WP.mono (ztbl_ok (by decide) (by rw [o1.val, o1.syms])) fun s2 u2 =>
      (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s2 .r8 .rcx) fun s3 o3 =>
        WP.mono (add_ok s3 .r8 (c := 2048) (by decide)) fun s4 o4 => WP.mono (uRows_ok hd ?_) fun s5 ⟨u5, c5⟩ => ?_))
  · rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), u2.gpr, o1.val, o4.syms, o3.syms, u2.syms, o1.syms]
  have g : ∀ r, r ≠ .r9 → r ≠ .r8 → s5.gpr r = s₀.gpr r := fun r h9 h8 => by
    rw [u5.gpr, o4.keep.gpr (by simpa using h8), o3.keep.gpr (by simpa using h8), u2.gpr, o1.keep.gpr (by simpa using h9)]
  exact {
    keep := ⟨fun r hr => g r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)), by
      rw [u5.rd, o4.keep.2.1, o3.keep.2.1, u2.rd, o1.keep.2.1], by rw [u5.wr, o4.keep.2.2, o3.keep.2.2, u2.wr, o1.keep.2.2]⟩
    frame := by rw [u5.mem, o4.mem, o3.mem, u2.mem, o1.mem]; exact Frame.refl _ _
    r9 := by rw [u5.gpr, o4.keep.gpr (by decide), o3.keep.gpr (by decide), u2.gpr, o1.val, u5.syms, o4.syms, o3.syms, u2.syms, o1.syms]
    q := fun e he => by rw [u5.other _ (by decide) e he, o4.zw, o3.zw, u2.val e he]; exact (const_rows.1 e he).1
    c := c5
    r8 := by rw [u5.gpr, o4.val, o3.val, u2.gpr, o1.keep.gpr (by decide)]
    rdi := g _ (by decide) (by decide)
    rdx := by rw [g _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero]
    rcx := by rw [g _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero]
    done := fun _ h => absurd h (Nat.not_lt_zero _) }

/-! ## The transforms of `u'` -/

theorem uC_get (L : Kem) (s : State) (hd : L.du < 12) (j : Nat) {e : Nat} (he : e < 256) :
    (VG.Proof.MlKem.KPke.dcU L.p (ctB L s) j)[e]! = uC L s (256 * j + e) := by
  rw [VG.Proof.MlKem.KPke.dcU, dd_get hd _ _ he, uC, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (32 * L.p.du * j) + L.p.du * e = L.du * (256 * j + e) by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm _ L.p.du, Nat.mul_assoc, ← Nat.mul_add]]

/-- `NTT(u'[j])`. -/
abbrev uH (L : Kem) (s : State) (j : Nat) : Poly := VG.Spec.MlKem.ntt (VG.Proof.MlKem.KPke.dcU L.p (ctB L s) j)

/-- After `j` transforms. -/
structure TI (L : Kem) (s₀ : State) (j : Nat) (s : State) : Prop extends Base dcRegs [⟨cxP s₀, kScr⟩] s₀ s where
  r8 : s.gpr .r8 = cxP s₀ + BitVec.ofNat 64 2048
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rdx : s.gpr .rdx = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k)
  rcx : s.gpr .rcx = cxP s₀ + BitVec.ofNat 64 (512 * j)
  r11 : s.gpr .r11 = cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j)
  words : ∀ n < 256 * L.k, Rep 1 (wordAt s.mem (cxP s₀) n) (uC L s₀ n)
  fac : ∀ j' < j, Fac s.mem (cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j')) (uH L s₀ j')

theorem TI.r10 {L : Kem} {s₀ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : TI L s₀ i s) : TI L s₀ i s' where
  toBase := h.toBase.one o (by decide) (by decide)
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  words := by rw [o.mem]; exact h.words
  fac := by rw [o.mem]; exact h.fac

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

omit hp W in
/-- Words before the part of the working space that a block writes. -/
theorem words_keep {m m' : Mem} {p : Addr} {o : Nat} (hf : Frame [pR (p + BitVec.ofNat 64 o)] m m') (ho : 2048 ≤ o) (ho' : o ≤ 16384) {i : Nat}
    (hi : i < 1024) : wordAt m' p i = wordAt m p i :=
  hf.readW (r := ⟨p, 2048⟩) (Offset.contains_base p (by omega) (by omega)) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint p ho (by omega)) (by decide)

theorem t_step {j : Nat} (hj : j < L.k) {s : State} (h : TI L s₀ j s) :
    WP isa (.block (nttG .rcx .r11 ++ ([.alu .add .rcx (.imm 512), .alu .add .r11 (.imm 1024)] : List Instr))) s fun s' =>
      TI L s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨_, hct, hct', hk, hdu, _, hb⟩ := W.ct
  rw [WP.block_append_iff]
  refine WP.mono (nttG_ok (F := VG.Proof.MlKem.KPke.dcU L.p (ctB L s₀) j) h.r9 h.q ?_ ?_ fun i hi => ?_) fun s1 ⟨F, K⟩ => ?_
  · rw [h.rcx, h.keep.2.2, h.keep.2.1, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, kScr⟩) (by simp) (Offset.contains_base _ (by simp only [kScr]; omega) (by omega)))
  · rw [h.r11, h.keep.2.2, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, kScr⟩) (by simp) (Offset.contains_base _ (by simp only [kScr]; omega) (by omega)))
  · rw [h.rcx, show 512 * j = 2 * (256 * j) by omega, wordAt_off, uC_get L s₀ (by omega) j hi]
    exact h.words _ (by omega)
  rw [h.r11] at F K
  have b1 := h.toBase.kept K ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by simp only [kScr]; omega)⟩
  refine WP.mono (add2_ok s1 .rcx .r11 (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]⟩
  exact {
    toBase := (b1.one o2 (by decide) (by decide)).one o3 (by decide) (by decide)
    r8 := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.r8
    rdi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdi
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdx
    rcx := by rw [o3.keep.gpr (by decide), o2.val, K.gpr, h.rcx]; exact ptr_step ..
    r11 := by rw [o3.val, o2.keep.gpr (by decide), K.gpr, h.r11, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_succ]
    words := fun n hn => by rw [o3.mem, o2.mem, words_keep K.frame (by omega) (by omega) (by omega)]; exact h.words n hn
    fac := fun j' hj' => by
      rw [o3.mem, o2.mem]
      by_cases e : j' = j
      · subst e; exact F
      · exact (h.fac j' (by omega)).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega) (by omega) (by omega) }

end

/-! ## The product with `ŝ` -/

theorem near12 {w : BitVec 16} {x : Zq} {v : Nat} (hw : w.toNat % 4096 = v) (hx : x.val = v % 3329) :
    Near ((w &&& 4095#16) - 3329#16) x := by
  have h1 : (w &&& 4095#16).toNat = v := by
    rw [BitVec.toNat_and, show (4095#16).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hw
  have h2 : (w &&& 4095#16).toInt = v := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), h1]
  have h3 := W.toInt_sub16 (a := w &&& 4095#16) (b := 3329#16) (by rw [h2, show (3329#16).toInt = 3329 by decide]; omega)
    (by rw [h2, show (3329#16).toInt = 3329 by decide]; omega)
  rw [h2, show (3329#16).toInt = 3329 by decide] at h3
  rw [Near, h3, hx]
  omega

/-- The constants of the row. -/
structure SC (s : State) : Prop where
  f0 : FldC 12 0 .xmm5 .xmm6 .xmm9 .xmm10 s
  f1 : FldC 12 8 .xmm7 .xmm8 .xmm9 .xmm10 s
  m : ∀ e < 32, s.zword .xmm11 e = 4095#16
  q : ∀ e < 32, s.zword .xmm15 e = 3329#16

theorem SC.of {s s' : State} (h : SC s) (hv : ∀ r, r ∉ tmps → ∀ e < 32, s'.zword r e = s.zword r e) : SC s' := by
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, h.f0.reg⟩, ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_, h.f1.reg⟩, fun e he => ?_, fun e he => ?_⟩
  all_goals rw [hv _ (by decide) e he]
  exacts [h.f0.ra e he, h.f0.rb e he, h.f0.rs e he, h.f0.rm e he, h.f1.ra e he, h.f1.rb e he, h.f1.rs e he, h.f1.rm e he, h.m e he, h.q e he]

/-- The last of `sLd`. -/
theorem sEnd_ok {s : State} (hc : SC s) :
    WP isa (.block [zb .vpandq .xmm0 .xmm0 .xmm11, zb .vpsubw .xmm0 .xmm0 .xmm15]) s fun s' => Same [.xmm0] s s' ∧
      ∀ e < 32, s'.zword .xmm0 e = (s.zword .xmm0 e &&& 4095#16) - 3329#16 :=
  wp_zop (upd_and s .xmm0 .xmm0 .xmm11) fun s1 u1 => wp_zop (upd_subw s1 .xmm0 .xmm0 .xmm15) fun s2 u2 => WP.block_nil
    ⟨(u1.same.trans u2.same).mono (by decide), fun e he => by
      rw [u2.val e he, u1.val e he, u1.other _ (by decide) e he, hc.m e he, hc.q e he]⟩

theorem tmps01 : ∀ r ∈ [XReg.xmm0, .xmm1], r ∈ tmps := by decide

theorem sLd_ok {B : List Byte} {P : Addr} {n j b : Nat} (hb : b < 8) (hn : 384 * j + 384 ≤ n) (hn0 : 400 ≤ n) (hn' : n ≤ 1536) {s : State} (hc : SC s)
    (hB : bytesAt s.mem P n = B) (hd : s.gpr .rdx = P + BitVec.ofNat 64 (48 * b)) (hin : Covers [⟨P, n⟩] (s.rd ++ s.wr)) :
    LdOk (sLd j) (dcS B j) b s := fun s1 h1 => by
  have hc1 := hc.of h1.other
  have hN : ∀ {w : BitVec 16} {e : Nat}, e < 32 → w.toNat % 2 ^ 12 = num B / 2 ^ (8 * (384 * j + 48 * b)) / 2 ^ (12 * e) % 2 ^ 12 →
      Near ((w &&& 4095#16) - 3329#16) (dcS B j)[32 * b + e]! := fun {w e} he hw => by
    refine near12 hw ?_
    rw [dcS, d12_get _ _ (by omega), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add,
      show 8 * (384 * j) + 12 * (32 * b + e) = 8 * (384 * j + 48 * b) + 12 * e by omega]
  rw [sLd, WP.block_append_iff]
  split
  · rename_i h0
    subst h0
    have ea : s1.ea (at_ .rdx 0) = P + BitVec.ofNat 64 (48 * b) := by rw [ea_at, add_ofNat_zero, h1.gpr, hd]
    have hX := group_num (m := s1.mem) (P := P) (a := s1.ea (at_ .rdx 0)) (n := n) (q := 384 * 0 + 48 * b) (o := 0) (d := 12)
      (by rw [ea, Nat.mul_zero, Nat.zero_add]; exact add_ofNat_zero _) (by omega)
    rw [h1.mem, hB, ← h1.mem] at hX
    refine WP.mono (fld_ok hc1.f0 (by decide) (by decide) (by decide) ?_ hX) fun s2 ⟨h2, v2⟩ =>
      WP.mono (sEnd_ok (hc1.of fun r hr => h2.other r fun h => hr (tmps01 r h))) fun s3 ⟨h3, v3⟩ =>
        ⟨(h2.trans h3).mono (by decide), fun e he => by rw [v3 e he]; exact hN he (v2 e he)⟩
    rw [ea, h1.rd, h1.wr]
    exact hin _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
  · rename_i h0
    have ea : s1.ea (at_ .rdx (384 * j - 16)) = P + BitVec.ofNat 64 (384 * j - 16 + 48 * b) := by
      rw [ea_at, h1.gpr, hd, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    have hX := group_num (m := s1.mem) (P := P) (a := s1.ea (at_ .rdx (384 * j - 16))) (n := n) (q := 384 * j + 48 * b) (o := 8) (d := 12)
      (by rw [ea, BitVec.add_assoc, ← BitVec.ofNat_add, show 384 * j - 16 + 48 * b + 2 * 8 = 384 * j + 48 * b by omega]) (by omega)
    rw [h1.mem, hB, ← h1.mem] at hX
    refine WP.mono (fld_ok hc1.f1 (by decide) (by decide) (by decide) ?_ hX) fun s2 ⟨h2, v2⟩ =>
      WP.mono (sEnd_ok (hc1.of fun r hr => h2.other r fun h => hr (tmps01 r h))) fun s3 ⟨h3, v3⟩ =>
        ⟨(h2.trans h3).mono (by decide), fun e he => by rw [v3 e he]; exact hN he (v2 e he)⟩
    rw [ea, h1.rd, h1.wr]
    exact hin _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩

theorem dotK_acc (f g : Nat → Poly) (k : Nat) : Acc f g (dotK f g) k :=
  ⟨rfl, fun _ _ => foldK_succ zero_add_poly ..⟩

theorem sRows_ok {s : State} (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16) :
    WP isa (.block sRows) s fun s' => Same [.xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm13, .xmm14] s s' ∧ SC s' ∧ SumC s' := by
  rw [show sRows = ([(.xmm5, 105), (.xmm6, 106), (.xmm7, 109), (.xmm8, 110), (.xmm9, 107), (.xmm10, 108), (.xmm11, 113), (.xmm13, 83),
    (.xmm14, 84)] : List (XReg × Nat)).map (fun p => zrow p.1 p.2) from rfl]
  refine WP.mono (zrows_ok _ (by decide) (by decide) h9) fun s1 ⟨u1, v1⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v1
  obtain ⟨v5, v6, v7, v8, v9, v10, v11, v13, v14⟩ := v1
  obtain ⟨_, _, _, _, r0, r1⟩ := fr_rows
  refine ⟨u1, ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, by decide⟩, ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_, by decide⟩, fun e he => ?_, fun e he => ?_⟩, ⟨fun e he => ?_, fun d hd => ?_⟩⟩
  · rw [v5 e he, (r0 e he).1]
  · rw [v6 e he, (r0 e he).2.1]
  · rw [v9 e he, (r0 e he).2.2.1]
  · rw [v10 e he, (r0 e he).2.2.2]
  · rw [v7 e he, (r1 e he).1]
  · rw [v8 e he, (r1 e he).2.1]
  · rw [v9 e he, (r1 e he).2.2.1]
  · rw [v10 e he, (r1 e he).2.2.2]
  · rw [v11 e he, (one_rows e he).2.1.1]
  · rw [u1.other _ (by decide) e he]; exact hq e he
  · rw [v13 e he]; exact (const_rows.1 e he).2
  · rw [v14 _ (by omega), v14 _ (by omega)]; exact const_rows.2 d hd

/-- `ŝ^⊺ ∘ NTT(u')`. -/
abbrev wH (L : Kem) (s : State) : Poly := dotK (dcS (skB L s)) (uH L s) L.k

/-- The place of `w`. -/
abbrev wP (L : Kem) (s : State) : Addr := cxP s + BitVec.ofNat 64 (2048 + 1024 * L.k)

/-- After the product. -/
structure WI (L : Kem) (s₀ s : State) : Prop extends Base dcRegs [⟨cxP s₀, kScr⟩] s₀ s where
  rdi : s.gpr .rdi = wP L s₀
  r10 : s.gpr .r10 = s₀.gpr .rdi
  r11 : s.gpr .r11 = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k)
  words : ∀ i < 256, Rep 1 (wordAt s.mem (wP L s₀) i) (wH L s₀)[i]!

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

theorem row12_ok {s : State} (h : Base dcRegs [⟨cxP s₀, kScr⟩] s₀ s) (hc : SC s) (hs : SumC s) (h8 : s.gpr .r8 = cxP s₀ + BitVec.ofNat 64 2048)
    (hdi : s.gpr .rdi = wP L s₀) (hdx : s.gpr .rdx = s₀.gpr .rsi) (h10 : s.gpr .r10 = s₀.gpr .rdi)
    (h11 : s.gpr .r11 = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k))
    (hf : ∀ j < L.k, Fac s.mem (cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j)) (uH L s₀ j)) :
    WP isa (row12 L.k) s (WI L s₀) := by
  obtain ⟨_, hct, hct', hk, hdu, _, hb⟩ := W.ct
  have h8' : ∀ j, s.gpr .r8 + BitVec.ofNat 64 (1024 * j) = cxP s₀ + BitVec.ofNat 64 (2048 + 1024 * j) := fun j => by
    rw [h8, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsw : Region.Sub (pR (wP L s₀)) ⟨cxP s₀, kScr⟩ := Offset.sub_base _ (by simp only [kScr]; omega)
  refine WP.mono (rowLoop_ok (ld := sLd) (f := dcS (skB L s₀)) (g := uH L s₀) (D := fun b => s₀.gpr .rsi + BitVec.ofNat 64 (48 * b))
    (by omega) (by omega) (dotK_acc _ _ _) (by rw [hdx, Nat.mul_zero, add_ofNat_zero]) hs (fun j hj => by rw [h8']; exact hf j hj)
    (fun j hj => by rw [h8', hdi]; exact Offset.disjoint _ (by omega) (by omega) (by omega)) ?_ ?_ (fun b hb u r j hj => ?_) fun b _ u hu => ?_)
    fun s1 r => ?_
  · rw [h8, h.keep.2.2, h.keep.2.1, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, kScr⟩) (by simp) (Offset.contains_base _ (by simp only [kScr]; omega) (by omega)))
  · rw [hdi, h.keep.2.2, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, kScr⟩) (by simp) (Offset.contains_base _ (by simp only [kScr]; omega) (by omega)))
  · refine sLd_ok (P := s₀.gpr .rsi) (n := 384 * L.k) hb (by omega) (by omega) (by omega) (hc.of r.vec) ?_ r.rdx ?_
    · refine sk_frame hp W (h.frame.trans (r.frame.sub fun r hr => ?_)) fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h
      rw [List.mem_singleton.mp hr, hdi]; exact ⟨_, List.mem_singleton_self _, hsw⟩
    · rw [r.keep.2.1, h.keep.2.1, hp.1]
      have := Offset.contains_base (s₀.gpr .rsi) (n := 384 * L.k) (d := 0) (k := 384 * L.k) (by omega) (by omega)
      rw [add_ofNat_zero] at this
      exact cov_one (R := ⟨s₀.gpr .rsi, 384 * L.k⟩) (by simp) this
  · have := add_ok u .rdx (c := 48) (by decide)
    rw [hu, ptr_step] at this
    exact this
  · have hfr := r.frame
    have hd := r.done
    rw [hdi] at hfr hd
    exact {
      keep := (h.keep.trans r.keep).mono (by decide)
      frame := h.frame.trans (hfr.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, hsw⟩)
      r9 := by rw [r.keep.gpr (by decide), r.syms]; exact h.r9
      q := fun e he => by rw [r.vec _ (by decide) e he]; exact h.q e he
      rdi := by rw [r.keep.gpr (by decide)]; exact hdi
      r10 := by rw [r.keep.gpr (by decide)]; exact h10
      r11 := by rw [r.keep.gpr (by decide)]; exact h11
      words := fun i hi => hd i (by omega) }

end

/-! ## `w` -/

def moutV (b : Nat) (m : Regs) : List M × Regs := ([.cadd (m.at b) (m.at 8), .st b (m.at b)], m)

/-- `nttInvW` after its loads. -/
def invW : List M := (mpieces regs0 (minvL ++ [mkeep [.row .xmm14 82]] ++ (List.range 8).map moutV)).1

/-- Word `e` of row `j` of its output. -/
def outV' (j e : Nat) : E := bif Nat.blt j 8 then .o (32 * j + e) else .junk

theorem invW_run : outOk outV' (init.run invR invW) = true := by lit_decide
theorem invW_all : invW.all M.ok = true := by lit_decide
theorem invW_fn (p : Reg) : nttInvW p = load8 p ++ invW.flatMap (M.code p) := by kernel_rfl

theorem nttInvW_ok {F : Poly} {s : State} {p : Reg} (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16)
    (hw : Covers [pR (s.gpr p)] s.wr) (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) F[i]!) :
    WP isa (.block (nttInvW p)) s fun s' =>
      (∀ i < 256, (wordAt s'.mem (s.gpr p) i).toNat = ((VG.Spec.MlKem.nttInv F)[i]!).val) ∧ Kept (s.gpr p) s s' := by
  rw [invW_fn, nttInv_eq_nttInvL]
  have hp : Covers [⟨s.gpr p, 512⟩] (s.rd ++ s.wr) := ((Covers.of_sub fun r hr => ⟨_, List.mem_singleton_self _, 0, by
    rw [List.mem_singleton.mp hr, BitVec.add_zero], by rw [List.mem_singleton.mp hr]; exact (by decide : 0 + 512 ≤ 1024)⟩).trans hw).right
  refine WP.mono (body_ok (inv_ok F) invW_all invW_run h9 hq hp hw hF) fun s' ⟨h, k1, k2, k3, k4, k5, k6⟩ =>
    ⟨fun i hi => ?_, k1, k2, k3, k4, k5, k6⟩
  have h0 := h (i / 32) (by omega) (i % 32) (by omega)
  rw [outV', Nat.blt_eq.mpr (show i / 32 < 8 by omega), show 32 * (i / 32) + i % 32 = i by omega] at h0
  have h0 : _ = _ := h0
  rw [h0, κ_inv, map_mul_get _ _ hi]

/-! ## `m` -/

open VG.Proof.MlKem.X86_64.S4 (ZUpd ZUpd.setZ wp_zshuf wp_zbin)
open VG.Proof.Sha3.X86_64 (WP.cons)

theorem zupd_same {s s' : State} {d : XReg} {v : Nat → BitVec 128} (h : ZUpd s s' d v) : Same [d] s s' :=
  ⟨fun r hr e he => by rw [State.zword, State.zword, h.other r (by simpa using hr) _ (by omega)], h.gpr, h.mem, h.rd, h.wr, h.syms⟩

theorem bit_psrldq (a : BitVec 128) {i : Nat} : (XShiftOp.eval .psrldq a 8).getLsbD i = a.getLsbD (64 + i) := by
  change (a >>> 64).getLsbD i = _
  rw [BitVec.getLsbD_ushiftRight]

theorem bit_psrlq (a : BitVec 128) {i : Nat} (hi : i < 32) : (XShiftOp.eval .psrlq a 32).getLsbD i = a.getLsbD (32 + i) := by
  change ((qword a 1 >>> 32) ++ (qword a 0 >>> 32)).getLsbD i = _
  rw [BitVec.getLsbD_append, ite_eq_left (by omega), BitVec.getLsbD_ushiftRight, qword, BitVec.getLsbD_extractLsb']
  simp [show 32 + i < 64 by omega]

theorem bit_por (a b : BitVec 128) (i : Nat) : (XBinOp.eval .por a b).getLsbD i = (a.getLsbD i || b.getLsbD i) :=
  BitVec.getLsbD_or

/-- The doublewords of `xmm0` ORed, in its first one. -/
theorem orAll_ok (s : State) : WP isa (.block orAll) s fun s' => Same [.xmm0, .xmm1] s s' ∧
    ∀ i < 32, (s'.zlane .xmm0 0).getLsbD i = (List.range 16).any fun j => (s.zdword .xmm0 j).getLsbD i := by
  refine wp_zshuf fun s1 u1 => wp_zbin fun s2 u2 => wp_zshuf fun s3 u3 => wp_zbin fun s4 u4 =>
    WP.cons rfl ?_
  have u5 := ZUpd.setZ s4 .xmm1 fun l => XShiftOp.psrldq.eval (s4.zlane .xmm0 l) 8
  change WP isa _ (s4.setZ .xmm1 (XShiftOp.psrldq.eval (s4.zlane .xmm0 0) 8) (XShiftOp.psrldq.eval (s4.zlane .xmm0 1) 8)
    (XShiftOp.psrldq.eval (s4.zlane .xmm0 2) 8) (XShiftOp.psrldq.eval (s4.zlane .xmm0 3) 8)) _
  generalize s4.setZ .xmm1 _ _ _ _ = s5 at u5 ⊢
  refine wp_zbin fun s6 u6 => WP.cons rfl ?_
  have u7 := ZUpd.setZ s6 .xmm1 fun l => XShiftOp.psrlq.eval (s6.zlane .xmm0 l) 32
  change WP isa _ (s6.setZ .xmm1 (XShiftOp.psrlq.eval (s6.zlane .xmm0 0) 32) (XShiftOp.psrlq.eval (s6.zlane .xmm0 1) 32)
    (XShiftOp.psrlq.eval (s6.zlane .xmm0 2) 32) (XShiftOp.psrlq.eval (s6.zlane .xmm0 3) 32)) _
  generalize s6.setZ .xmm1 _ _ _ _ = s7 at u7 ⊢
  refine wp_zbin fun s8 u8 => WP.block_nil ⟨(((((((zupd_same u1).trans (zupd_same u2)).trans (zupd_same u3)).trans (zupd_same u4)).trans
    (zupd_same u5)).trans (zupd_same u6)).trans ((zupd_same u7).trans (zupd_same u8))).mono (by decide), fun i hi => ?_⟩
  have s4v : ∀ l < 4, ∀ n, (s4.zlane .xmm0 l).getLsbD n =
      ((s2.zlane .xmm0 l).getLsbD n || (s2.zlane .xmm0 (if l = 0 then 1 else if l = 1 then 0 else if l = 2 then 3 else 2)).getLsbD n) :=
    fun l hl n => by
      rw [u4.val l hl, ZBinOp.sse, bit_por, u3.other _ (by decide) l hl, u3.val l hl, shuf4Lanes_eq]
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl
  have s2v : ∀ l < 4, ∀ n, (s2.zlane .xmm0 l).getLsbD n =
      ((s.zlane .xmm0 l).getLsbD n || (s.zlane .xmm0 (if l = 0 then 2 else if l = 1 then 3 else if l = 2 then 0 else 1)).getLsbD n) :=
    fun l hl n => by
      rw [u2.val l hl, ZBinOp.sse, bit_por, u1.other _ (by decide) l hl, u1.val l hl, shuf4Lanes_eq]
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl
  have b0 : ∀ n, (s4.zlane .xmm0 0).getLsbD n = ((s.zlane .xmm0 0).getLsbD n || (s.zlane .xmm0 2).getLsbD n ||
      ((s.zlane .xmm0 1).getLsbD n || (s.zlane .xmm0 3).getLsbD n)) := fun n => by
    rw [s4v 0 (by decide), s2v 0 (by decide), ite_eq_left rfl, ite_eq_left rfl, s2v 1 (by decide)]; rfl
  have b6 : ∀ n, (s6.zlane .xmm0 0).getLsbD n = ((s4.zlane .xmm0 0).getLsbD n || (s4.zlane .xmm0 0).getLsbD (64 + n)) := fun n => by
    rw [u6.val 0 (by decide), ZBinOp.sse, bit_por, u5.other _ (by decide) 0 (by decide), u5.val 0 (by decide), bit_psrldq]
  rw [u8.val 0 (by decide), ZBinOp.sse, bit_por, u7.other _ (by decide) 0 (by decide), u7.val 0 (by decide), bit_psrlq _ hi, b6, b6, b0, b0, b0, b0]
  have hd : ∀ l q, (dword (s.zlane .xmm0 l) q).getLsbD i = (s.zlane .xmm0 l).getLsbD (32 * q + i) := fun l q => by
    rw [dword, BitVec.getLsbD_extractLsb']; simp [hi]
  simp only [List.range_succ, List.range_zero, List.any_append, List.any_cons, List.any_nil, State.zdword, hd, List.nil_append, Nat.reduceDiv,
    Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Bool.or_false]
  rw [show 64 + (32 + i) = 96 + i by omega]
  ac_rfl

/-- The word of `mBits` for a canonical coefficient. -/
theorem one_bit {x : BitVec 16} {v : Zq} (h : x.toNat = v.val) :
    ((832#16 - x) &&& (x - 2497#16)).msb = decide (Spec.MlKem.compress 1 v = 1) := by
  have hv : Spec.MlKem.compress 1 v = (2 * (2 ^ 1 * v.val) + 3329) / (2 * 3329) % 2 ^ 1 := rfl
  have hlt : v.val < 3329 := v.isLt
  rw [hv, BitVec.msb_and, BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h,
    ← Bool.decide_and]
  exact decide_eq_decide.mpr (by omega)

theorem sub_can {a b : BitVec 16} {x y : Zq} (ha : a.toNat = x.val) (hb : b.toNat = y.val) : (W.caddW (a - b)).toNat = (x - y).val := by
  have hx : x.val < 3329 := x.isLt
  have hy : y.val < 3329 := y.isLt
  have h1 : a.toInt = x.val := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), ha]
  have h2 : b.toInt = y.val := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), hb]
  have h3 := W.toInt_sub16 (a := a) (b := b) (by omega) (by omega)
  refine cadd_rep ⟨by omega, by omega, ?_⟩
  have hv : (x - y).val = (3329 - y.val + x.val) % 3329 := rfl
  rw [hv, h3, h1, h2]
  omega

/-- The constants of `mStep`. -/
structure MC (d : Nat) (s : State) : Prop where
  f : FldC d (32 - 2 * d) .xmm5 .xmm6 .xmm7 .xmm8 s
  c9 : ∀ e < 32, s.zword .xmm9 e = BitVec.ofNat 16 ((3329 * (e % 2 ^ d) + 2 ^ (d - 1)) / 2 ^ d)
  c : ∀ e < 32, s.zword .xmm10 e = 832#16 ∧ s.zword .xmm11 e = 2497#16 ∧ s.zword .xmm14 e = 1#16 ∧ s.zword .xmm15 e = 3329#16
  i : ∀ e < 32, s.zword .xmm12 e = BitVec.ofNat 16 (e / 2 + 16 * (e % 2)) ∧ s.zword .xmm13 e = BitVec.ofNat 16 (2 ^ (e / 2))

theorem mBits_ok {d : Nat} {s : State} (hc : MC d s) {v w : Nat → Zq} (hv : ∀ e < 32, (s.zword .xmm0 e).toNat = (v e).val)
    (hw : ∀ e < 32, (wordAt s.mem (s.gpr .rdi) e).toNat = (w e).val) (hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 64) :
    WP isa (.block mBits) s fun s' => Same [.xmm0, .xmm1] s s' ∧ ∀ e < 32, ∀ t < 16,
      (s'.zword .xmm0 e).getLsbD t = (decide (t = e / 2) && decide (Spec.MlKem.compress 1 (v (e / 2 + 16 * (e % 2)) - w (e / 2 + 16 * (e % 2))) = 1)) := by
  have ea : s.ea (at_ .rdi 0) = s.gpr .rdi := by rw [ea_at, add_ofNat_zero]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm1 (at_ .rdi 0)] : List Instr))).mpr
    (WP.mono (zload_ok (by rw [ea]; exact hin)) fun s1 u1 => ?_)
  refine wp_zop (upd_subw s1 .xmm0 .xmm0 .xmm1) fun s2 u2 => ?_
  have k2 : ∀ r, r ≠ XReg.xmm0 → r ≠ .xmm1 → ∀ e < 32, s2.zword r e = s.zword r e := fun r h0 h1 e he => by
    rw [u2.other r h0 e he, u1.other r h1 e he]
  refine (WP.block_append_iff (M := isa) (l₁ := ([zb .vpmulhw .xmm1 .xmm0 .xmm14, zb .vpandq .xmm1 .xmm1 .xmm15, zb .vpaddw .xmm0 .xmm0 .xmm1] : List Instr))).mpr
    (WP.mono (cadd_ok (by decide) (by decide) (fun e he => by rw [k2 _ (by decide) (by decide) e he]; exact (hc.c e he).2.2.1)
      (fun e he => by rw [k2 _ (by decide) (by decide) e he]; exact (hc.c e he).2.2.2)) fun s3 ⟨u3, v3⟩ => ?_)
  have k3 : ∀ r, r ≠ XReg.xmm0 → r ≠ .xmm1 → ∀ e < 32, s3.zword r e = s.zword r e := fun r h0 h1 e he => by
    rw [u3.other r (by simp [h0, h1]) e he, k2 r h0 h1 e he]
  have v3 : ∀ e < 32, (s3.zword .xmm0 e).toNat = (v e - w e).val := fun e he => by
    rw [v3 e he, u2.val e he, u1.other _ (by decide) e he, u1.val e he, ea]; exact sub_can (hv e he) (hw e he)
  refine wp_zop (upd_subw s3 .xmm1 .xmm10 .xmm0) fun s4 u4 => wp_zop (upd_subw s4 .xmm0 .xmm0 .xmm11) fun s5 u5 =>
    wp_zop (upd_and s5 .xmm0 .xmm0 .xmm1) fun s6 u6 => wp_zop (upd_mulhw s6 .xmm0 .xmm0 .xmm14) fun s7 u7 =>
    wp_zop (upd_permw s7 .xmm0 .xmm12 .xmm0) fun s8 u8 => wp_zop (upd_and s8 .xmm0 .xmm0 .xmm13) fun s9 u9 => WP.block_nil
      ⟨((((((((u1.same.trans u2.same).trans u3).trans u4.same).trans u5.same).trans u6.same).trans u7.same).trans u8.same).trans u9.same).mono (by decide),
        fun e he t ht => ?_⟩
  have v7 : ∀ e < 32, ∀ t < 16, (s7.zword .xmm0 e).getLsbD t = decide (Spec.MlKem.compress 1 (v e - w e) = 1) := fun e he t ht => by
    rw [u7.val e he, u6.other .xmm14 (by decide) e he, u5.other .xmm14 (by decide) e he, u4.other .xmm14 (by decide) e he, k3 _ (by decide) (by decide) e he,
      (hc.c e he).2.2.1, hi_one, BitVec.getLsbD_sshiftRight, u6.val e he, u5.val e he, u5.other _ (by decide) e he, u4.val e he,
      u4.other .xmm0 (by decide) e he, u4.other .xmm11 (by decide) e he, k3 .xmm11 (by decide) (by decide) e he, k3 .xmm10 (by decide) (by decide) e he,
      (hc.c e he).1, (hc.c e he).2.1, ← one_bit (v3 e he), BitVec.and_comm (832#16 - _)]
    generalize s3.zword .xmm0 e - 2497#16 &&& (832#16 - s3.zword .xmm0 e) = y
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [Nat.reduceLeDiff, Nat.min_def]
    by_cases h : t = 0
    · subst h; simp
    · simp [show ¬ 16 ≤ t by omega, show ¬ 15 + t < 16 by omega]
  have k7 : ∀ r, r ≠ XReg.xmm0 → r ≠ .xmm1 → ∀ e < 32, s7.zword r e = s.zword r e := fun r h0 h1 e he => by
    rw [u7.other r h0 e he, u6.other r h0 e he, u5.other r h0 e he, u4.other r h1 e he, k3 r h0 h1 e he]
  rw [u9.val e he, u8.val e he, u8.other _ (by decide) e he, k7 _ (by decide) (by decide) e he, k7 _ (by decide) (by decide) e he,
    (hc.i e he).1, (hc.i e he).2, BitVec.toNat_ofNat, show (e / 2 + 16 * (e % 2)) % 2 ^ 16 % 32 = e / 2 + 16 * (e % 2) by omega,
    BitVec.getLsbD_and, v7 _ (by omega) t ht, Bool.and_comm, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  simp [ht, eq_comm]

theorem dBits_ok {d X : Nat} (hd : d = 4 ∨ d = 5) {s : State} (hc : MC d s) {m : MemOp} (hin : InRegions (s.rd ++ s.wr) (s.ea m) 64)
    (hX : ∀ j < 2 * d, (wordAt s.mem (s.ea m) (32 - 2 * d + j)).toNat = X / 2 ^ (16 * j) % 2 ^ 16) :
    WP isa (.block (fld .xmm0 .xmm1 .xmm5 .xmm6 .xmm7 .xmm8 m ++ ([pw .xmm0 .xmm0 .xmm9] : List Instr))) s fun s' => Same [.xmm0, .xmm1] s s' ∧
      ∀ e < 32, (s'.zword .xmm0 e).toNat = (Spec.MlKem.decompress d (X / 2 ^ (d * e) % 2 ^ d)).val := by
  rw [WP.block_append_iff]
  refine WP.mono (fld_ok hc.f (by omega) (by omega) (by omega) hin hX) fun s1 ⟨h1, v1⟩ =>
    wp_zop (upd_permw s1 .xmm0 .xmm0 .xmm9) fun s2 u2 => WP.block_nil ⟨(h1.trans u2.same).mono (by decide), fun e he => ?_⟩
  have hv : (Spec.MlKem.decompress d (X / 2 ^ (d * e) % 2 ^ d)).val = (2 * (3329 * (X / 2 ^ (d * e) % 2 ^ d)) + 2 ^ d) / (2 * 2 ^ d) % 3329 := rfl
  rw [hv, ← v1 e he, u2.val e he, h1.other _ (by decide) _ (Nat.mod_lt _ (by decide)), hc.c9 _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat]
  clear hv
  generalize (s1.zword .xmm0 e).toNat = x
  rcases hd with rfl | rfl
  all_goals
    simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul]
    first | rw [show x % 32 % 16 = x % 16 by omega] | rw [Nat.mod_mod]
    have h := Nat.mod_lt x (show 0 < 16 by decide)
    have h' := Nat.mod_lt x (show 0 < 32 by decide)
    generalize x % _ = y at h h' ⊢
    omega

/-- Coefficient `i` of `v'`. -/
def vC (L : Kem) (s : State) (i : Nat) : Zq :=
  Spec.MlKem.decompress L.dv (num (ctB L s) / 2 ^ (8 * (32 * L.du * L.k + 4 * L.dv * (i / 32))) / 2 ^ (L.dv * (i % 32)) % 2 ^ L.dv)

theorem vC_get (L : Kem) (s : State) (hd : L.dv < 12) {i : Nat} (hi : i < 256) : (VG.Proof.MlKem.KPke.dcV L.p (ctB L s))[i]! = vC L s i := by
  have e : L.dv * i = 8 * (4 * L.dv * (i / 32)) + L.dv * (i % 32) := by
    have : L.dv * i = L.dv * (32 * (i / 32) + i % 32) := by rw [Nat.div_add_mod]
    rw [this, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm L.dv 32]
  rw [VG.Proof.MlKem.KPke.dcV, dd_get hd _ _ hi, vC, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add, e, Nat.mul_add 8, Nat.add_assoc]

/-- The polynomial that `m` is compressed from. -/
abbrev mF (L : Kem) (s : State) : Poly := Spec.MlKem.sub (VG.Proof.MlKem.KPke.dcV L.p (ctB L s)) (VG.Spec.MlKem.nttInv (wH L s))

/-- Bit `i` of `m`. -/
abbrev mB (L : Kem) (s : State) (i : Nat) : Bool := decide (Spec.MlKem.compress 1 (mF L s)[i]! = 1)

theorem MC.of {d : Nat} {s s' : State} (h : MC d s) (hv : ∀ r, r ∉ [XReg.xmm0, .xmm1] → ∀ e < 32, s'.zword r e = s.zword r e) : MC d s' := by
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, h.f.reg⟩, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [hv _ (by decide) e he]; exact h.f.ra e he
  · rw [hv _ (by decide) e he]; exact h.f.rb e he
  · rw [hv _ (by decide) e he]; exact h.f.rs e he
  · rw [hv _ (by decide) e he]; exact h.f.rm e he
  · rw [hv _ (by decide) e he]; exact h.c9 e he
  · rw [hv _ (by decide) e he, hv _ (by decide) e he, hv _ (by decide) e he, hv _ (by decide) e he]; exact h.c e he
  · rw [hv _ (by decide) e he, hv _ (by decide) e he]; exact h.i e he

/-- The 32 bits of `m` from the coefficients of `v'` and `w`. -/
theorem mWord_ok {d X : Nat} (hd : d = 4 ∨ d = 5) {s : State} (hc : MC d s) {m : MemOp} (hin : InRegions (s.rd ++ s.wr) (s.ea m) 64)
    (hX : ∀ j < 2 * d, (wordAt s.mem (s.ea m) (32 - 2 * d + j)).toNat = X / 2 ^ (16 * j) % 2 ^ 16) {w : Nat → Zq}
    (hw : ∀ e < 32, (wordAt s.mem (s.gpr .rdi) e).toNat = (w e).val) (hin' : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 64) :
    WP isa (.block (fld .xmm0 .xmm1 .xmm5 .xmm6 .xmm7 .xmm8 m ++ ([pw .xmm0 .xmm0 .xmm9] : List Instr) ++ mBits ++ orAll)) s fun s' =>
      Same [.xmm0, .xmm1] s s' ∧ ∀ i < 32, (s'.zlane .xmm0 0).getLsbD i =
        decide (Spec.MlKem.compress 1 (Spec.MlKem.decompress d (X / 2 ^ (d * i) % 2 ^ d) - w i) = 1) := by
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (dBits_ok hd hc hin hX) fun s1 ⟨h1, v1⟩ => ?_
  refine WP.mono (mBits_ok (hc.of h1.other) (w := w) v1 (by rw [h1.mem, h1.gpr]; exact hw) (by rw [h1.rd, h1.wr, h1.gpr]; exact hin'))
    fun s2 ⟨h2, v2⟩ => WP.mono (orAll_ok s2) fun s3 ⟨h3, v3⟩ => ⟨((h1.trans h2).trans h3).mono (by decide), fun i hi => ?_⟩
  have hj : ∀ j < 16, (s2.zdword .xmm0 j).getLsbD i = (decide (i % 16 = j) &&
      decide (Spec.MlKem.compress 1 (Spec.MlKem.decompress d (X / 2 ^ (d * i) % 2 ^ d) - w i) = 1)) := fun j hj => by
    have a := v2 (2 * j + i / 16) (by omega) (i % 16) (Nat.mod_lt _ (by decide))
    rw [zdword_word, show (2 * j + i / 16) / 2 = j by omega, show (2 * j + i / 16) % 2 = i / 16 by omega, BitVec.getLsbD_extractLsb',
      Nat.div_add_mod] at a
    simp only [Nat.mod_lt i (show 0 < 16 by decide), decide_true, Bool.true_and] at a
    rw [a]
    by_cases h : i % 16 = j
    · subst h; rw [Nat.mod_add_div]
    · simp [h]
  rw [v3 i hi, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, h, h'⟩
    rw [hj j (List.mem_range.mp h), Bool.and_eq_true] at h'
    exact h'.2
  · exact fun h => ⟨i % 16, List.mem_range.mpr (Nat.mod_lt _ (by decide)), by rw [hj _ (Nat.mod_lt _ (by decide)), h, decide_eq_true rfl]; rfl⟩

/-- After `i` groups of `m`, from `σ`, where `w` is done. -/
structure MI (L : Kem) (s₀ σ : State) (i : Nat) (s : State) : Prop where
  keep : Keep dcRegs s₀ s
  frame : Frame [⟨s₀.gpr .rdi, 32⟩] σ.mem s.mem
  c : MC L.dv s
  rdi : s.gpr .rdi = wP L s₀ + BitVec.ofNat 64 (64 * i)
  r10 : s.gpr .r10 = s₀.gpr .rdi + BitVec.ofNat 64 (4 * i)
  r11 : s.gpr .r11 = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k + 4 * L.dv * i)
  done : ∀ i' < i, ∀ t < 32, (s.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (4 * i')) 32).getLsbD t = mB L s₀ (32 * i' + t)

theorem MC.one {d : Nat} {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : MC d s) : MC d s' :=
  h.of fun r _ e _ => o.zw r e

theorem MI.rcx {L : Kem} {s₀ σ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .rcx v s s') (h : MI L s₀ σ i s) : MI L s₀ σ i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  frame := by rw [o.mem]; exact h.frame
  c := h.c.one o
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  r10 := by rw [o.keep.gpr (by decide)]; exact h.r10
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  done := by rw [o.mem]; exact h.done

/-- The store of `mStep`. -/
theorem mSt_ok {s : State} (h : InRegions s.wr (s.gpr .r10) 4) :
    WP isa (.block [.movqR .rax .xmm0, .store32 (at_ .r10 0) .rax]) s fun s' =>
      ∃ s1, One .rax ((s.xmm .xmm0).extractLsb' 0 64) s s1 ∧
        s' = { s1 with mem := s.mem.writeW (s.gpr .r10) (((s.xmm .xmm0).extractLsb' 0 64).setWidth 32) } := by
  have o := one_of s .rax ((s.xmm .xmm0).extractLsb' 0 64)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, ?_, WP.block_nil ⟨_, o, rfl⟩⟩⟩
  have e : (s.setReg .rax ((s.xmm .xmm0).extractLsb' 0 64)).ea (at_ .r10 0) = s.gpr .r10 := by
    rw [ea_at, add_ofNat_zero, o.keep.gpr (by decide)]
  simp only [exec, State.store32, e, o.val]
  exact ifp (show InRegions (s.setReg .rax _).wr _ 4 from h) _ _

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

theorem m_step {σ : State} (hf : Frame [⟨cxP s₀, kScr⟩] s₀.mem σ.mem)
    (hw : ∀ i < 256, (wordAt σ.mem (wP L s₀) i).toNat = ((VG.Spec.MlKem.nttInv (wH L s₀))[i]!).val) {i : Nat} (hi : i < 8) {s : State}
    (h : MI L s₀ σ i s) : WP isa (.block (mStep L.dv)) s fun s' => MI L s₀ σ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  obtain ⟨hct0, hct, hct', hk, hdu, hdv, _⟩ := W.ct
  have hdk : 960 ≤ 32 * L.du * L.k ∧ 32 * L.du * L.k ≤ 1408 := by
    rcases W with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rw [a, b] <;> decide
  have hq : 32 * L.du * L.k + 4 * L.dv * i + 4 * L.dv ≤ L.ctLen := by
    rcases hdv with e | e <;> rw [hct0, e] <;> omega
  have ea : s.ea { base := .r11, disp := (4 * L.dv : Int) - 64 } = s₀.gpr .rdx + BitVec.ofNat 64 (32 * L.du * L.k + 4 * L.dv * i + 4 * L.dv - 64) := by
    simp only [State.ea, h.r11]
    rw [BitVec.add_assoc, show 32 * L.du * L.k + 4 * L.dv * i = (32 * L.du * L.k + 4 * L.dv * i + 4 * L.dv - 64) + (64 - 4 * L.dv) by omega, BitVec.ofNat_add,
      BitVec.add_assoc]
    rcases hdv with e | e <;> rw [e] <;> simp
  have hX := group_num (m := s.mem) (P := s₀.gpr .rdx) (a := s.ea { base := .r11, disp := (4 * L.dv : Int) - 64 }) (n := L.ctLen)
    (q := 32 * L.du * L.k + 4 * L.dv * i) (o := 32 - 2 * L.dv) (d := L.dv)
    (by rw [ea, BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg _ (congrArg _ (by omega))) hq
  obtain ⟨hrd, hwr, dm1, dm2, dm3, _⟩ := id hp
  rw [bytesAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dm2.symm) (by omega),
    ct_frame hp W hf fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h] at hX
  have hsw : Region.Sub (pR (wP L s₀)) ⟨cxP s₀, kScr⟩ := Offset.sub_base _ (by simp only [kScr]; omega)
  rw [show mStep L.dv = (fld .xmm0 .xmm1 .xmm5 .xmm6 .xmm7 .xmm8 { base := .r11, disp := (4 * L.dv : Int) - 64 } ++
      ([pw .xmm0 .xmm0 .xmm9] : List Instr) ++ mBits ++ orAll) ++ (([.movqR .rax .xmm0, .store32 (at_ .r10 0) .rax] : List Instr) ++
        (([.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * L.dv))), .alu .add .rdi (.imm 64)] : List Instr) ++
          ([.alu .add .r10 (.imm 4)] : List Instr))) from by simp only [mStep, List.append_assoc]; rfl, WP.block_append_iff]
  refine WP.mono (mWord_ok hdv h.c ?_ hX (w := fun e => (VG.Spec.MlKem.nttInv (wH L s₀))[32 * i + e]!) (fun e he => ?_) ?_) fun s1 ⟨h1, v1⟩ => ?_
  · rw [ea, h.keep.2.1, hrd]
    exact ⟨⟨s₀.gpr .rdx, L.ctLen⟩, List.mem_append_left _ (by simp), Offset.contains_base _ (by omega) (by omega)⟩
  · rw [h.rdi, show 64 * i = 2 * (32 * i) by omega, wordAt_off,
      wordAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact (dm3.sub_right hsw).symm) (by omega)]
    exact hw _ (by omega)
  · rw [h.rdi, h.keep.2.1, h.keep.2.2, hwr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨⟨cxP s₀, kScr⟩, by simp, Offset.contains_base _ (by simp only [kScr]; omega) (by omega)⟩
  have hm : (⟨s₀.gpr .rdi, 32⟩ : Region).Contains (s₀.gpr .rdi + BitVec.ofNat 64 (4 * i)) 4 := Offset.contains_base _ (by omega) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (mSt_ok (by rw [h1.wr, h.keep.2.2, hwr, h1.gpr, h.r10]; exact ⟨_, List.mem_cons_self .., hm⟩)) fun s3 ⟨s2, o2, e3⟩ => ?_
  rw [h1.gpr, h1.mem, h.r10] at e3
  have g3 : s3.gpr = s2.gpr := by rw [e3]
  have m3 : s3.mem = s.mem.writeW (s₀.gpr .rdi + BitVec.ofNat 64 (4 * i)) (((s1.xmm .xmm0).extractLsb' 0 64).setWidth 32) := by rw [e3]
  have k3 : Keep [.rax] s s3 := by
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · rw [g3, o2.keep.gpr hr, h1.gpr]
    · rw [e3]; exact o2.keep.2.1.trans h1.rd
    · rw [e3]; exact o2.keep.2.2.trans h1.wr
  have c3 : MC L.dv s3 := h.c.of fun r hr e he => by
    rw [← h1.other r hr e he, ← o2.zw r e, e3]; rfl
  clear e3
  have hx : ∀ t < 32, (((s1.xmm .xmm0).extractLsb' 0 64).setWidth 32).getLsbD t = mB L s₀ (32 * i + t) := fun t ht => by
    have a : (s1.xmm .xmm0).getLsbD t = _ := v1 t ht
    rw [mB, mF, sub_get _ _ (by rw [n_eq]; omega), vC_get L s₀ (by omega) (by omega), vC, show (32 * i + t) / 32 = i by omega, show (32 * i + t) % 32 = t by omega, ← a,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    simp [ht, show t < 64 by omega]
  rw [WP.block_append_iff]
  refine WP.mono (add2_ok s3 .r11 .rdi (c := 4 * L.dv) (c' := 64) (by omega) (by decide)) fun s5 ⟨s4, o4, o5⟩ =>
    WP.mono (add_ok s5 .r10 (c := 4) (by decide)) fun s6 o6 => ⟨?_, by
      rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), k3.gpr (by decide)]⟩
  have m6 : s6.mem = s3.mem := by rw [o6.mem, o5.mem, o4.mem]
  exact {
    keep := ((((h.keep.trans k3).trans o4.keep).trans o5.keep).trans o6.keep).mono (by decide)
    frame := by rw [m6, m3]; exact h.frame.writeW (List.mem_singleton_self _) _ hm
    c := ((c3.one o4).one o5).one o6
    rdi := by rw [o6.keep.gpr (by decide), o5.val, o4.keep.gpr (by decide), k3.gpr (by decide), h.rdi]; exact ptr_step ..
    r10 := by rw [o6.val, o5.keep.gpr (by decide), o4.keep.gpr (by decide), k3.gpr (by decide), h.r10]; exact ptr_step ..
    r11 := by
      rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.val, k3.gpr (by decide), h.r11, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_succ]
    done := fun i' hi' t ht => by
      rw [m6, m3]
      by_cases e : i' = i
      · subst e; rw [Mem.readW_writeW_self32]; exact hx t ht
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)]
        exact h.done i' (by omega) t ht }

end

/-- The registers of `MC`. -/
abbrev mcRegs : List XReg := [.xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14]

theorem d_rows : ∀ e < 32, rowW 99 e = BitVec.ofNat 16 ((3329 * (e % 2 ^ 4) + 2 ^ (4 - 1)) / 2 ^ 4) ∧
    rowW 104 e = BitVec.ofNat 16 ((3329 * (e % 2 ^ 5) + 2 ^ (5 - 1)) / 2 ^ 5) := by decide +kernel

theorem mRows_ok {d : Nat} (hd : d = 4 ∨ d = 5) {s : State} (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16) :
    WP isa (.block (mRows d)) s fun s' => Same mcRegs s s' ∧ MC d s' := by
  obtain ⟨o, ho, e⟩ : ∃ o, (FR d (32 - 2 * d) o (o + 1) (o + 2) (o + 3) ∧ o ≤ 100 ∧
      ∀ e < 32, rowW (o + 4) e = BitVec.ofNat 16 ((3329 * (e % 2 ^ d) + 2 ^ (d - 1)) / 2 ^ d)) ∧ mRows d =
      ([(.xmm5, o), (.xmm6, o + 1), (.xmm7, o + 2), (.xmm8, o + 3), (.xmm9, o + 4), (.xmm10, 114), (.xmm11, 115), (.xmm12, 116), (.xmm13, 117),
        (.xmm14, 82)] : List (XReg × Nat)).map (fun p => zrow p.1 p.2) := by
    rcases hd with rfl | rfl
    · exact ⟨95, ⟨fr_rows.2.2.1, by decide, fun e he => (d_rows e he).1⟩, rfl⟩
    · exact ⟨100, ⟨fr_rows.2.2.2.1, by decide, fun e he => (d_rows e he).2⟩, rfl⟩
  rw [e]
  refine WP.mono (zrows_ok _ (by simp only [List.map_cons, List.map_nil]; decide) (fun p hp => ?_) h9) fun s1 ⟨u1, v1⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      first | exact Nat.lt_of_le_of_lt (Nat.add_le_add_right ho.2.1 _) (by decide) | exact Nat.lt_of_le_of_lt ho.2.1 (by decide) | decide
  refine ⟨u1.mono (by simp only [List.map_cons, List.map_nil]; decide), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v1
  obtain ⟨v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩ := v1
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, by decide⟩, fun e he => ?_, fun e he => ⟨?_, ?_, ?_, ?_⟩, fun e he => ⟨?_, ?_⟩⟩
  · rw [v5 e he, (ho.1 e he).1]
  · rw [v6 e he, (ho.1 e he).2.1]
  · rw [v7 e he, (ho.1 e he).2.2.1]
  · rw [v8 e he, (ho.1 e he).2.2.2]
  · rw [v9 e he, ho.2.2 e he]
  · rw [v10 e he, (one_rows e he).2.1.2.1]
  · rw [v11 e he, (one_rows e he).2.1.2.2.1]
  · rw [v14 e he, (one_rows e he).2.1.2.2.2]
  · rw [u1.other _ (by simp only [List.map_cons, List.map_nil]; decide) e he]; exact hq e he
  · rw [v12 e he, (one_rows e he).2.2.1]
  · rw [v13 e he, (one_rows e he).2.2.2]

/-- `m`, from its bits. -/
theorem m_bytes {m : Mem} {p : Addr} {F : Poly}
    (h : ∀ i < 8, ∀ t < 32, (m.readW (p + BitVec.ofNat 64 (4 * i)) 32).getLsbD t = decide (Spec.MlKem.compress 1 F[32 * i + t]! = 1)) :
    bytesAt m p 32 = Spec.MlKem.compressEncode 1 F := by
  have hF : ∀ a ∈ (F.map (Spec.MlKem.compress 1)).toList, a < 2 ^ 1 := fun a ha => by
    rw [Vector.toList_map] at ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ (by decide)
  refine bytesAt_eq! (byteEncode_length 1 _) fun k hk => ?_
  rw [Spec.MlKem.compressEncode, byteEncode_getElem (by decide) hF (by omega)]
  have b := byte_readW m (p + BitVec.ofNat 64 (4 * (k / 4))) (w := 32) (k := k % 4) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k / 4) + k % 4 = k by omega] at b
  rw [← b]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', h _ (by omega) _ (by omega), BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, digits_bit (by decide) hF, Nat.div_one, Nat.mod_one, Nat.pow_zero, Nat.div_one, show 32 * (k / 4) + (8 * (k % 4) + j) = 8 * k + j by omega]
  have hn : 8 * k + j < 256 := by omega
  have e : (F.map (Spec.MlKem.compress 1)).toList.getD (8 * k + j) 0 = Spec.MlKem.compress 1 F[8 * k + j]! := by
    rw [List.getD_eq_getElem?_getD, Vector.toList_map, List.getElem?_map, List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hn),
      getElem!_pos F _ hn]
    simp
  have h2 : Spec.MlKem.compress 1 F[8 * k + j]! < 2 := Nat.mod_lt _ (by decide)
  rw [e, Nat.mod_eq_of_lt h2]

section
variable {L : Kem} {s₀ : State} (hp : (kpkeDecK L).pre s₀) (W : PS L)
include hp W

theorem wp_dec : WP isa (decrypt L.k L.du L.dv) s₀ fun s' => gprPreserved s₀ s' ∧ (kpkeDecK L).post s₀ s' := by
  obtain ⟨_, _, _, hk, hdu, hdv, _⟩ := W.ct
  refine WP.seq (WP.mono (u_start hdu) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (UI L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => u_step hp W hi h) h1) fun s2 h2 => ?_)
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rcx (.imm (BitVec.ofNat 32 (512 * L.k)))] : List Instr))).mpr
    (WP.mono (sub_ok s2 .rcx (c := 512 * L.k) (by omega)) fun s3 o3 => WP.mono (mov_ok s3 .r11 .r8) fun s4 o4 => ?_))
  have h4 : TI L s₀ 0 s4 := {
    toBase := (h2.toBase.one o3 (by decide) (by decide)).one o4 (by decide) (by decide)
    r8 := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide)]; exact h2.r8
    rdi := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide)]; exact h2.rdi
    rdx := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), h2.rdx, ← Nat.mul_assoc, Nat.mul_right_comm 4 L.du 8]
    rcx := by rw [o4.keep.gpr (by decide), o3.val, h2.rcx, ← Nat.mul_assoc, Nat.mul_zero, add_ofNat_zero]; exact BitVec.add_sub_cancel ..
    r11 := by rw [o4.val, o3.keep.gpr (by decide)]; exact h2.r8
    words := fun n hn => by rw [o4.mem, o3.mem]; exact h2.done n (by omega)
    fac := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (TI L s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => t_step hp W hi h) h4) fun s5 h5 => ?_)
  refine WP.seq (WP.block_append_iff.mpr (WP.mono (sRows_ok h5.r9 h5.q) fun s6 ⟨u6, c6, m6⟩ => ?_))
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r10 (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s6 .r10 .rdi) fun s7 o7 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .r11)] : List Instr))).mpr (WP.mono (mov_ok s7 .rdi .r11) fun s8 o8 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rdx)] : List Instr))).mpr (WP.mono (mov_ok s8 .r11 .rdx) fun s9 o9 =>
    WP.mono (mov_ok s9 .rdx .rsi) fun s10 o10 => ?_)))
  have z : ∀ r e, s10.zword r e = s6.zword r e := fun r e => by rw [o10.zw, o9.zw, o8.zw, o7.zw]
  refine WP.seq (WP.mono (row12_ok hp W ((((h5.toBase.same u6 (by decide)).one o7 (by decide) (by decide)).one o8 (by decide) (by decide)).one o9
    (by decide) (by decide) |>.one o10 (by decide) (by decide)) (c6.of fun r _ e _ => z r e)
    ⟨fun e he => by rw [z]; exact m6.c13 e he, fun d hd => by rw [z, z]; exact m6.c14 d hd⟩ ?_ ?_ ?_ ?_ ?_ ?_) fun s11 h11 => ?_)
  · rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), u6.gpr]; exact h5.r8
  · rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.val, o7.keep.gpr (by decide), u6.gpr]; exact h5.r11
  · rw [o10.val, o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.keep.gpr (by decide), u6.gpr]; exact h5.keep.gpr (by decide)
  · rw [o10.keep.gpr (by decide), o9.keep.gpr (by decide), o8.keep.gpr (by decide), o7.val, u6.gpr]; exact h5.rdi
  · rw [o10.keep.gpr (by decide), o9.val, o8.keep.gpr (by decide), o7.keep.gpr (by decide), u6.gpr]; exact h5.rdx
  · rw [o10.mem, o9.mem, o8.mem, o7.mem, u6.mem]; exact h5.fac
  have hsw : Region.Sub (pR (wP L s₀)) ⟨cxP s₀, kScr⟩ := Offset.sub_base _ (by simp only [kScr]; omega)
  refine WP.seq (WP.mono (nttInvW_ok (F := wH L s₀) h11.r9 h11.q ?_ (by rw [h11.rdi]; exact h11.words)) fun s12 ⟨w12, K12⟩ => ?_)
  · rw [h11.rdi, h11.keep.2.2, hp.2.1]
    exact (cov_one (R := ⟨cxP s₀, kScr⟩) (by simp) (Offset.contains_base _ (by simp only [kScr]; omega) (by omega)))
  rw [h11.rdi] at w12 K12
  have b12 := h11.toBase.kept K12 ⟨_, List.mem_singleton_self _, hsw⟩
  refine WP.seq (WP.mono (mRows_ok hdv b12.r9 b12.q) fun s13 ⟨u13, c13⟩ => ?_)
  have h13 : MI L s₀ s13 0 s13 := {
    keep := (b12.same u13 (by decide)).keep
    frame := Frame.refl _ _
    c := c13
    rdi := by rw [u13.gpr, K12.gpr, h11.rdi, Nat.mul_zero, add_ofNat_zero]
    r10 := by rw [u13.gpr, K12.gpr, h11.r10, Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [u13.gpr, K12.gpr, h11.r11, Nat.mul_zero, Nat.add_zero]
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  have f13 : Frame [⟨cxP s₀, kScr⟩] s₀.mem s13.mem := by rw [u13.mem]; exact b12.frame
  refine WP.seq (WP.mono (rcxLoop_ok (by decide) (by decide) (MI L s₀ s13) (fun _ _ _ _ o h => h.rcx o)
    (fun i hi s h => m_step hp W f13 (by rw [u13.mem]; exact w12) hi h) h13) fun s14 h14 => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => h14.keep.gpr ?_, ?_⟩, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (h14.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
      (f13.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    · rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.1
    · rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.2.2.2.1
  · change bytesAt s14.mem _ _ = _
    rw [VG.Proof.MlKem.KPke.kpkeDecrypt_eq]
    exact m_bytes h14.done

end

end VG.Proof.MlKem.X86_64.Z
