module
public import Rind.X86_64.RsazSqrCols
public import Rind.X86_64.RsazSqrTail
@[expose] public section

/-!
# The square's passes on the stack

Pass `i` reads and rewrites 68 columns from `F + 8 * i`, the doubled rows
at `F + 576` and the input at `A`. `Room` holds what stays fixed across
the passes; `Ready` holds what one pass leaves for the next: the columns'
bounds and weighted sum so far, the doubled rows, the input, and the
registers that walk the window.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz Finset
open rind.x86_64.rsaz_mul (writesRev writesRev_other limbs_congr mrow word320)

namespace rind.x86_64.rsaz_sqr

theorem limbs_add (w : Nat → BitVec 64) (a : Nat) :
    ∀ b, limbs w (a + b) = limbs w a + 2 ^ (29 * a) * limbs (fun o => w (8 * a + o)) b
  | 0 => by simp [limbs]
  | b + 1 => by
    rw [← Nat.add_assoc, limbs, limbs_add w a b, limbs, Nat.mul_add 8 a b, Nat.mul_add 29 a b, pow_add]
    ring

set_option exponentiation.threshold 2000 in
/-- A pass's window of 68 columns from `i`: the columns outside it keep their words. -/
theorem window_val (W W' z gw : Nat → BitVec 64) (i P : Nat) (hi : i ≤ 4)
    (hz : ∀ o, z o = W' (8 * i + o)) (hg : ∀ o, gw o = W (8 * i + o))
    (same : ∀ c < 72, (c < i ∨ i + 68 ≤ c) → W' (8 * c) = W (8 * c))
    (h : 2 ^ (29 * i) * limbs z 68 = 2 ^ (29 * i) * limbs gw 68 + P) :
    limbs W' 72 = limbs W 72 + P := by
  have split (V : Nat → BitVec 64) : limbs V 72 = limbs V i + 2 ^ (29 * i) *
      (limbs (fun o => V (8 * i + o)) 68 + 2 ^ (29 * 68) * limbs (fun o => V (8 * i + (8 * 68 + o))) (4 - i)) := by
    rw [show 72 = i + (68 + (4 - i)) by omega, limbs_add, limbs_add]
  have ez : limbs (fun o => W' (8 * i + o)) 68 = limbs z 68 := limbs_congr 68 fun k _ => (hz _).symm
  have eg : limbs (fun o => W (8 * i + o)) 68 = limbs gw 68 := limbs_congr 68 fun k _ => (hg _).symm
  have lo : limbs W' i = limbs W i := limbs_congr i fun k hk => same k (by omega) (Or.inl hk)
  have hi' : limbs (fun o => W' (8 * i + (8 * 68 + o))) (4 - i) = limbs (fun o => W (8 * i + (8 * 68 + o))) (4 - i) :=
    limbs_congr _ fun k hk => by
      have := same (i + 68 + k) (by omega) (Or.inr (by omega))
      rwa [show 8 * (i + 68 + k) = 8 * i + (8 * 68 + 8 * k) by ring] at this
  rw [split W', split W, ez, eg, lo, hi', Nat.mul_add, Nat.mul_add, h]
  ring

/-- A read outside a run of 32-byte stores sees the memory before them. -/
theorem writesRev_readW_other (M : Mem) (p y : Addr) (ws : List (BitVec 256)) (hp : 32 * ws.length < 2 ^ 64)
    (h : ∀ k < 8, 32 * ws.length ≤ (y + BitVec.ofNat 64 k - p).toNat) :
    (writesRev M p ws).readW y 64 = M.readW y 64 :=
  readW_congr _ _ _ _ fun k hk => writesRev_other M p _ ws hp (h k (by omega))

/-- `writesRev_readW_other` for a pass's 17 stores, the stores named by the memory they leave. -/
theorem readW_of_writesRev {M M' : Mem} {p y : Addr} {ws : List (BitVec 256)} (hm : M' = writesRev M p ws)
    (hl : ws.length = 17) (h : ∀ k < 8, 32 * 17 ≤ (y + BitVec.ofNat 64 k - p).toNat) : M'.readW y 64 = M.readW y 64 := by
  subst hm
  exact writesRev_readW_other M p y ws (by omega) (by rw [hl]; exact h)

theorem byte_of_writesRev {M M' : Mem} {p y : Addr} {ws : List (BitVec 256)} (hm : M' = writesRev M p ws)
    (hl : ws.length = 17) (h : 32 * 17 ≤ (y - p).toNat) : M' y = M y := by
  subst hm
  exact writesRev_other M p y ws (by omega) (by rw [hl]; exact h)

/-- A loaded row's lanes are the input's words. -/
theorem mrow_lane (s : S) (A : Addr) (k j : Nat) (hk : k < 9) (hj : j < 4) :
    qword256 (mrow s A k) j = s.vg.mem.readW (A + BitVec.ofNat 64 (32 * k + 8 * j)) 64 := by
  rw [row_words s A k hk, pack]
  have e (n : Nat) (hn : n < 36) : word320 s.vg.mem A (8 * n) = s.vg.mem.readW (A + BitVec.ofNat 64 (8 * n)) 64 := by
    rw [word320, ite_eq_left (by omega)]
  interval_cases j
  · rw [q256_0, e _ (by omega)]; congr 3; omega
  · rw [q256_1, e _ (by omega)]; congr 3; omega
  · rw [q256_2, e _ (by omega)]; congr 3; omega
  · rw [q256_3, e _ (by omega)]; congr 3; omega

/-- What the passes keep fixed: the frame `F` (1024-aligned, apart from the
input `A`), the regions, the input's words `aw` and their bounds. -/
structure Room (s0 : S) (A F : Addr) (aw : Nat → BitVec 64) : Prop where
  hF : F.toNat + 1024 ≤ 2 ^ 64
  aF : F.toNat % 1024 = 0
  hA : A.toNat + 320 ≤ 2 ^ 64
  sep : A.toNat + 320 ≤ F.toNat ∨ F.toNat + 832 ≤ A.toNat
  rA : InRegions (s0.vg.rd ++ s0.vg.wr) A 320
  wF : InRegions s0.vg.wr F 832
  bA : ∀ c, c % 8 = 0 → c < 288 → (aw c).toNat ≤ 536870975
  rsi : s0.vg.gpr .rsi = A + 128#64

namespace Room

variable {s0 : S} {A F : Addr} {aw : Nat → BitVec 64} (room : Room s0 A F aw)
include room

theorem toNat_F (c : Nat) (hc : c < 1024) : (F + BitVec.ofNat 64 c).toNat = F.toNat + c := by
  have := room.hF
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

theorem toNat_A (c : Nat) (hc : c < 320) : (A + BitVec.ofNat 64 c).toNat = A.toNat + c := by
  have := room.hA
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

theorem aligned : ∀ c, c % 32 = 0 → c < 1024 → (F + BitVec.ofNat 64 c).toNat % 32 = 0 := by
  intro c h1 h2
  rw [room.toNat_F c (by omega)]
  have := room.aF
  omega

theorem sFA : Apart32 F A 832 288 := by
  have := room.hF; have := room.hA; have := room.sep
  exact apart32_of F A 832 288 (by omega) (by omega) (by omega)

theorem sGA (i : Nat) (hi : i ≤ 3) : Apart32 (F + BitVec.ofNat 64 (8 * i)) A 544 288 := by
  have := room.hF; have := room.hA; have := room.sep; have := room.toNat_F (8 * i) (by omega)
  exact apart32_of _ _ 544 288 (by omega) (by omega) (by omega)

theorem sGP (i : Nat) (hi : i ≤ 3) :
    Apart32 (F + BitVec.ofNat 64 (8 * i)) (A + BitVec.ofNat 64 (8 * i)) 544 264 := by
  have := room.hF; have := room.hA; have := room.sep
  have := room.toNat_F (8 * i) (by omega); have := room.toNat_A (8 * i) (by omega)
  exact apart32_of _ _ 544 264 (by omega) (by omega) (by omega)

theorem sGD (i : Nat) (hi : i ≤ 3) : Apart32 (F + BitVec.ofNat 64 (8 * i)) (F + 576#64) 544 256 := by
  have := room.hF; have := room.toNat_F (8 * i) (by omega); have := room.toNat_F 576 (by omega)
  exact apart32_of _ _ 544 256 (by omega) (by omega) (by omega)

theorem rA32 : ∀ c, c + 32 ≤ 288 → InRegions (s0.vg.rd ++ s0.vg.wr) (A + BitVec.ofNat 64 c) 32 :=
  fun _ h => inRegions_sub room.rA (by omega)

theorem rA8 : ∀ c, c + 8 ≤ 288 → InRegions (s0.vg.rd ++ s0.vg.wr) (A + BitVec.ofNat 64 c) 8 :=
  fun _ h => inRegions_sub room.rA (by omega)

theorem rP8 (i : Nat) (hi : i ≤ 3) :
    ∀ c, c + 8 ≤ 264 → InRegions (s0.vg.rd ++ s0.vg.wr) (A + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 c) 8 :=
  fun _ h => by rw [off_off]; exact inRegions_sub room.rA (by omega)

theorem wF' : ∀ c, c + 32 ≤ 832 → InRegions s0.vg.wr (F + BitVec.ofNat 64 c) 32 :=
  fun _ h => inRegions_sub room.wF (by omega)

theorem rF : ∀ c, c + 32 ≤ 832 → InRegions (s0.vg.rd ++ s0.vg.wr) (F + BitVec.ofNat 64 c) 32 := by
  intro c h
  obtain ⟨r, hr, hc⟩ := room.wF' c h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem rF8 : ∀ c, c + 8 ≤ 832 → InRegions (s0.vg.rd ++ s0.vg.wr) (F + BitVec.ofNat 64 c) 8 := by
  intro c h
  obtain ⟨r, hr, hc⟩ := (inRegions_sub room.wF (by omega) : InRegions s0.vg.wr (F + BitVec.ofNat 64 c) 8)
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem rD : ∀ c, c + 32 ≤ 256 → InRegions (s0.vg.rd ++ s0.vg.wr) (F + 576#64 + BitVec.ofNat 64 c) 32 :=
  fun c h => by rw [off_off]; exact room.rF _ (by omega)

theorem rG (i : Nat) (hi : i ≤ 3) :
    ∀ c, c + 32 ≤ 544 → InRegions (s0.vg.rd ++ s0.vg.wr) (F + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 c) 32 :=
  fun c h => by rw [off_off]; exact room.rF _ (by omega)

theorem wG (i : Nat) (hi : i ≤ 3) :
    ∀ c, c + 32 ≤ 544 → InRegions s0.vg.wr (F + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 c) 32 :=
  fun c h => by rw [off_off]; exact room.wF' _ (by omega)

/-- The input's words lie outside pass `i`'s window. -/
theorem input_out (i : Nat) (hi : i ≤ 3) (c : Nat) (hc : c + 8 ≤ 288) :
    ∀ k < 8, 32 * 17 ≤ (A + BitVec.ofNat 64 c + BitVec.ofNat 64 k - (F + BitVec.ofNat 64 (8 * i))).toNat := by
  intro k hk
  have := room.hF; have := room.hA; have := room.sep
  have := room.toNat_F (8 * i) (by omega)
  have e : A + BitVec.ofNat 64 c + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (c + k) := off_off A c k
  have := room.toNat_A (c + k) (by omega)
  rw [e]
  bv_omega

/-- The doubled rows lie above pass `i`'s window. -/
theorem dbl_out (i : Nat) (hi : i ≤ 3) (c : Nat) (hc : c < 256) :
    ∀ k < 8, 32 * 17 ≤ (F + BitVec.ofNat 64 (576 + c) + BitVec.ofNat 64 k - (F + BitVec.ofNat 64 (8 * i))).toNat := by
  intro k hk
  have := room.hF
  have := room.toNat_F (8 * i) (by omega)
  have := room.toNat_F (576 + c + k) (by omega)
  rw [off_off]
  bv_omega

/-- A column outside pass `i`'s window lies outside its stores. -/
theorem col_out (i : Nat) (hi : i ≤ 3) (c : Nat) (hc : c < 72) (h : c < i ∨ i + 68 ≤ c) :
    ∀ k < 8, 32 * 17 ≤ (F + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 k - (F + BitVec.ofNat 64 (8 * i))).toNat := by
  intro k hk
  have := room.hF
  have := room.toNat_F (8 * i) (by omega)
  have := room.toNat_F (8 * c + k) (by omega)
  rw [off_off]
  bv_omega

/-- Bytes past the frame lie outside pass `i`'s window. -/
theorem far_out (i : Nat) (hi : i ≤ 3) (y : Addr) (hy : 832 ≤ (y - F).toNat) :
    32 * 17 ≤ (y - (F + BitVec.ofNat 64 (8 * i))).toNat := by
  have := room.hF
  have := room.toNat_F (8 * i) (by omega)
  bv_omega

end Room

/-- The state before pass `i`'s first limb: the columns so far on the stack,
with bounds `bnd`, the doubled rows above them, and the input untouched. -/
structure Ready (s0 s : S) (A F : Addr) (aw : Nat → BitVec 64) (i : Nat) (bnd : Nat → Nat) : Prop where
  r9 : s.vg.gpr .r9 = F + 704#64
  rbx : s.vg.gpr .rbx = F + BitVec.ofNat 64 (192 + 8 * i)
  r12 : s.vg.gpr .r12 = F + BitVec.ofNat 64 (448 + 8 * i)
  r15 : s.vg.gpr .r15 = A + BitVec.ofNat 64 (128 + 8 * i)
  r14 : s.vg.gpr .r14 = BitVec.ofNat 64 (4 - i)
  zf : s.vg.zf = some (decide (i = 4))
  gpr : ∀ r, r ∉ [.r9, .rbx, .r12, .r14, .r15] → s.vg.gpr r = s0.vg.gpr r
  x10 : ∀ j < 4, qword256 (s.vg.ymm .xmm10) j = aw (8 * i)
  x15 : s.vg.xmm .xmm15 = s0.vg.xmm .xmm15
  h15 : s.vg.ymmHi .xmm15 = s0.vg.ymmHi .xmm15
  input : ∀ c, c % 8 = 0 → c + 8 ≤ 288 → s.vg.mem.readW (A + BitVec.ofNat 64 c) 64 = aw c
  dbl : ∀ c, c % 8 = 0 → c < 256 → s.vg.mem.readW (F + BitVec.ofNat 64 (576 + c)) 64 = aw (32 + c) + aw (32 + c)
  bnd : ∀ c < 72, (s.vg.mem.readW (F + BitVec.ofNat 64 (8 * c)) 64).toNat ≤ bnd c
  val : limbs (fun o => s.vg.mem.readW (F + BitVec.ofNat 64 o) 64) 72 = ∑ j ∈ range i, pass aw j 9
  keep : ∀ y : Addr, 832 ≤ (y - F).toNat → s.vg.mem y = s0.vg.mem y
  rd : s.vg.rd = s0.vg.rd
  wr : s.vg.wr = s0.vg.wr
  lo : s.lo = s0.lo
  /-- Column 0 holds `a₀²`: pass 0 alone writes it. -/
  c0 : (s.vg.mem.readW (F + BitVec.ofNat 64 0) 64).toNat = (aw 0).toNat * (aw 0).toNat
  /-- Column 31's bound keeps its product with `a₀` apart, as the reduction's `column31_lt` needs. -/
  c31 : (s.vg.mem.readW (F + BitVec.ofNat 64 248) 64).toNat ≤
    2 * ((aw 0).toNat * 536870975) + (8 * i - 2) * 288230443797450625

/-- Each pass after the first adds four products of at most `2 B²` to column 31. -/
theorem c31_step {x y a : Nat} (i : Nat) (h : x ≤ y + 8 * 288230443797450625)
    (r : y ≤ 2 * (a * 536870975) + (8 * i - 2) * 288230443797450625) (hi : 1 ≤ i) :
    x ≤ 2 * (a * 536870975) + (8 * (i + 1) - 2) * 288230443797450625 := by
  omega

end rind.x86_64.rsaz_sqr
