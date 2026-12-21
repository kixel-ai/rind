module
public import Rind.X86_64.RsazMulRound
public import Rind.X86_64.RsazMulCopy
@[expose] public section
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-! ## The loop -/

/-- Word `c` of the 320-byte array at `p`, zero past it. -/
def word320 (M : Mem) (p : Addr) (c : Nat) : BitVec 64 := if c < 320 then M.readW (p + BitVec.ofNat 64 c) 64 else 0

/-- The frame's words. -/
def fwOf (s : S) (F : Addr) (c : Nat) : BitVec 64 := s.vg.mem.readW (F + BitVec.ofNat 64 c) 64

theorem Bnd0.congr {Y : XReg → Nat → BitVec 64} {g : Reg → BitVec 64} {f f' : Nat → BitVec 64} (h : Bnd0 Y g f)
    (h8 : f' 8 = f 8) (h16 : f' 16 = f 16) (h24 : f' 24 = f 24) : Bnd0 Y g f' :=
  { h with bf_8 := h8 ▸ h.bf_8, bf_16 := h16 ▸ h.bf_16, bf_24 := h24 ▸ h.bf_24 }

theorem V0_congr {Y : XReg → Nat → BitVec 64} {g : Reg → BitVec 64} {f f' : Nat → BitVec 64}
    (h8 : f' 8 = f 8) (h16 : f' 16 = f 16) (h24 : f' 24 = f 24) : V0 Y g f' = V0 Y g f := by
  simp only [V0, h8, h16, h24]

/-- What the loop keeps: the arrays `a` (`A`), `m` (`N`), and `b` (`Bp`), readable, within their limbs' bounds,
their last four words zero, and apart from the frame `F`, the head of the writable regions. -/
structure Ctx (s₃ : S) (A N Bp F : Addr) (nF : Nat) (rest : List Region) : Prop where
  wr : s₃.vg.wr = ⟨F, nF⟩ :: rest
  n32 : 32 ≤ nF
  hF : F.toNat + 32 ≤ 2 ^ 64
  hA : A.toNat + 320 ≤ 2 ^ 64
  hN : N.toNat + 320 ≤ 2 ^ 64
  hB : Bp.toNat + 320 ≤ 2 ^ 64
  sA : A.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ A.toNat
  sN : N.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ N.toNat
  sB : Bp.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ Bp.toNat
  rA : InRegions (s₃.vg.rd ++ s₃.vg.wr) A 320
  rN : InRegions (s₃.vg.rd ++ s₃.vg.wr) N 320
  rB : InRegions (s₃.vg.rd ++ s₃.vg.wr) Bp 320
  bA : ∀ c, c % 8 = 0 → (word320 s₃.vg.mem A c).toNat ≤ 671088640
  bN : ∀ c, c % 8 = 0 → (word320 s₃.vg.mem N c).toNat ≤ 536870911
  bB : ∀ c, c % 8 = 0 → (word320 s₃.vg.mem Bp c).toNat ≤ 671088640
  za : ∀ c, c % 8 = 0 → 288 ≤ c → word320 s₃.vg.mem A c = 0
  zn : ∀ c, c % 8 = 0 → 288 ≤ c → word320 s₃.vg.mem N c = 0
  hk : ((s₃.vg.gpr .r8).toNat * (word320 s₃.vg.mem N 0).toNat + 1) % 2 ^ 29 = 0

/-- The loop's invariant after `t` rounds: the accumulator, at the frame and in `r9`, `ymm1`–`ymm8`, and
`ymm12`'s low lane, within `Bnd0`, is `a` times `b`'s first `4t` limbs plus a multiple of `m`, over `2^(116t)`. -/
structure Inv (s₃ s : S) (A N Bp F : Addr) (t : Nat) : Prop where
  rsi : s.vg.gpr .rsi = A + 128#64
  rcx : s.vg.gpr .rcx = N + 128#64
  r13 : s.vg.gpr .r13 = Bp + BitVec.ofNat 64 (32 * t)
  rsp : s.vg.gpr .rsp = F
  r14 : s.vg.gpr .r14 = BitVec.ofNat 64 (9 - t)
  gpr : ∀ g, g ∉ [.rax, .rbx, .rdx, .r9, .r10, .r11, .r12, .r13, .r14] → s.vg.gpr g = s₃.vg.gpr g
  mem : ∀ y, 32 ≤ (y - F).toNat → s.vg.mem y = s₃.vg.mem y
  l14 : ∀ i, i < 4 → lanes s.vg .xmm14 i = 0
  l15 : ∀ i, i < 4 → lanes s.vg .xmm15 i = 0x1fffffff
  l10 : ∀ i, i < 4 → lanes s.vg .xmm10 i = word320 s₃.vg.mem Bp (32 * t)
  rbx : s.vg.gpr .rbx = word320 s₃.vg.mem Bp (32 * t)
  bnd : Bnd0 (lanes s.vg) s.vg.gpr (fwOf s F)
  r9 : s.vg.gpr .r9 = lanes s.vg .xmm12 0 + fwOf s F 0
  l12 : ∀ i, 1 ≤ i → i < 4 → lanes s.vg .xmm12 i = 0
  val : ∃ Q, Q < 2 ^ (116 * t) ∧ V0 (lanes s.vg) s.vg.gpr (fwOf s F) * 2 ^ (116 * t) =
    limbs (word320 s₃.vg.mem A) 36 * limbs (word320 s₃.vg.mem Bp) (4 * t) + limbs (word320 s₃.vg.mem N) 36 * Q
  rd : s.vg.rd = s₃.vg.rd
  wr : s.vg.wr = s₃.vg.wr
  lo : s.lo = s₃.lo

/-- A round's trace. -/
def bodyTrace (A N Bp F : Addr) (t : Nat) : List Leak :=
  let Bk := Bp + BitVec.ofNat 64 (32 * t)
  tr0 A N Bk F ++ tr1 A N Bk F ++ tr2 A N Bk F ++ tr3 A N Bk F

/-- A word of an array apart from the frame, read from memory that agrees with `s₃`'s outside it. -/
theorem read_keep {s₃ : S} {M : Mem} {F p : Addr} (hm : ∀ y, 32 ≤ (y - F).toNat → M y = s₃.vg.mem y)
    (hp : p.toNat + 320 ≤ 2 ^ 64) (hF : F.toNat + 32 ≤ 2 ^ 64) (sp : p.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ p.toNat)
    (c : Nat) (hc : c + 8 ≤ 320) :
    M.readW (p + BitVec.ofNat 64 c) 64 = word320 s₃.vg.mem p c := by
  rw [word320, ite_eq_left (by omega)]
  apply readW_congr; intro k hk
  apply hm
  have : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem in_sub {rs : List Region} {p : Addr} {n : Nat} (h : InRegions rs p n) (c k : Nat) (hk : c + k ≤ n)
    (hp : p.toNat + n ≤ 2 ^ 64) (hk0 : 0 < k := by norm_num) : InRegions rs (p + BitVec.ofNat 64 c) k := by
  obtain ⟨r, hr, hl⟩ := h; refine ⟨r, hr, ?_⟩
  unfold Region.Contains at hl ⊢
  have : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem in_sub0 {rs : List Region} {p : Addr} {n : Nat} (h : InRegions rs p n) (k : Nat) (hk : k ≤ n) :
    InRegions rs p k := by
  obtain ⟨r, hr, hl⟩ := h; exact ⟨r, hr, by unfold Region.Contains at hl ⊢; omega⟩

theorem add_ofNat2 (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem eval_ne' {s : S} {z : Bool} (h : s.vg.zf = some z) : I.eval (Rind.X86_64.Cond.vg .ne) s = some (!z) := by
  simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, h, Option.map_some]

theorem limbs_step (w : Nat → BitVec 64) (t : Nat) :
    limbs w (4 * (t + 1)) = limbs w (4 * t) + ((w (32 * t + 0)).toNat + (w (32 * t + 8)).toNat * 2 ^ 29 +
      (w (32 * t + 16)).toNat * 2 ^ 58 + (w (32 * t + 24)).toNat * 2 ^ 87) * 2 ^ (116 * t) := by
  have e : 4 * (t + 1) = 4 * t + 1 + 1 + 1 + 1 := by ring
  rw [e]; simp only [limbs]
  have e0 : 8 * (4 * t) = 32 * t + 0 := by ring
  have e1 : 8 * (4 * t + 1) = 32 * t + 8 := by ring
  have e2 : 8 * (4 * t + 1 + 1) = 32 * t + 16 := by ring
  have e3 : 8 * (4 * t + 1 + 1 + 1) = 32 * t + 24 := by ring
  have p1 : 29 * (4 * t + 1) = 116 * t + 29 := by ring
  have p2 : 29 * (4 * t + 1 + 1) = 116 * t + 58 := by ring
  have p3 : 29 * (4 * t + 1 + 1 + 1) = 116 * t + 87 := by ring
  have p0 : 29 * (4 * t) = 116 * t := by ring
  rw [e0, e1, e2, e3, p0, p1, p2, p3, pow_add, pow_add, pow_add]; ring

set_option maxHeartbeats 4000000 in
theorem step_ok (s₃ s : S) (A N Bp F : Addr) (nF : Nat) (rest : List Region) (ctx : Ctx s₃ A N Bp F nF rest)
    (t : Nat) (ht : t < 9) (hI : Inv s₃ s A N Bp F t) :
    ∃ s', Exec I (.block Rind.X86_64.RsazMul.body) s (bodyTrace A N Bp F t) s' ∧
      I.eval (.vg .ne) s' = some (!decide (t + 1 = 9)) ∧ Inv s₃ s' A N Bp F (t + 1) := by
  have rk := fun p => read_keep (s₃ := s₃) (M := s.vg.mem) (F := F) (p := p) hI.mem
  have hrg : s.vg.rd ++ s.vg.wr = s₃.vg.rd ++ s₃.vg.wr := by rw [hI.rd, hI.wr]
  have hwF : InRegions s.vg.wr F 32 := ⟨⟨F, nF⟩, by rw [hI.wr, ctx.wr]; simp, by simp [Region.Contains]; exact ctx.n32⟩
  have hrF : InRegions (s.vg.rd ++ s.vg.wr) F 32 := by
    obtain ⟨r, hr, hl⟩ := hwF; exact ⟨r, List.mem_append_right _ hr, hl⟩
  have hb32 : 32 * t + 32 + 8 ≤ 320 := by omega
  obtain ⟨s', v, hx, hm, hb', h9, h12_1, h12_2, h12_3, h10_0, h10_1, h10_2, h10_3, hrbx', hr13', hr14', hzf, hfr,
      hx14, hh14, hx15, hh15, hrd, hwr, hlo, Q', hQ', hV⟩ :=
    round_ok s A N (Bp + BitVec.ofNat 64 (32 * t)) F (word320 s₃.vg.mem A) (word320 s₃.vg.mem N)
      (fun c => word320 s₃.vg.mem Bp (32 * t + c)) (fwOf s F) hI.rsi hI.rcx hI.r13 hI.rsp
      (fun c _ h => rk A ctx.hA ctx.hF ctx.sA c h) (by simpa using rk A ctx.hA ctx.hF ctx.sA 0 (by norm_num))
      (fun c _ h => rk N ctx.hN ctx.hF ctx.sN c h) (by simpa using rk N ctx.hN ctx.hF ctx.sN 0 (by norm_num))
      (fun c _ h => by rw [add_ofNat2]; exact rk Bp ctx.hB ctx.hF ctx.sB _ (by omega))
      (rk Bp ctx.hB ctx.hF ctx.sB (32 * t) (by omega))
      (fun _ _ => rfl) (by simp [fwOf])
      (fun c h => by rw [hrg]; exact in_sub ctx.rA c 32 h ctx.hA)
      (fun c h => by rw [hrg]; exact in_sub ctx.rA c 8 h ctx.hA)
      (by rw [hrg]; exact in_sub0 ctx.rA 8 (by norm_num))
      (fun c h => by rw [hrg]; exact in_sub ctx.rN c 32 h ctx.hN)
      (fun c h => by rw [hrg]; exact in_sub ctx.rN c 8 h ctx.hN)
      (by rw [hrg]; exact in_sub0 ctx.rN 8 (by norm_num))
      (fun c h => by rw [hrg, add_ofNat2]; exact in_sub ctx.rB _ 8 (by omega) ctx.hB)
      (by rw [hrg]; exact in_sub ctx.rB _ 8 (by omega) ctx.hB)
      (fun c h => in_sub hrF c 8 h ctx.hF) (in_sub0 hrF 8 (by norm_num)) hwF
      (hI.l14 0 (by norm_num)) (hI.l14 1 (by norm_num)) (hI.l14 2 (by norm_num)) (hI.l14 3 (by norm_num))
      (hI.l15 0 (by norm_num)) (hI.l15 1 (by norm_num)) (hI.l15 2 (by norm_num)) (hI.l15 3 (by norm_num))
      (hI.l10 0 (by norm_num)) (hI.l10 1 (by norm_num)) (hI.l10 2 (by norm_num)) (hI.l10 3 (by norm_num)) hI.rbx
      ctx.bA ctx.bN (fun c hc => ctx.bB _ (by omega)) hI.bnd
      (ctx.za _ (by norm_num) (by norm_num)) (ctx.za _ (by norm_num) (by norm_num)) (ctx.za _ (by norm_num) (by norm_num)) (ctx.za _ (by norm_num) (by norm_num))
      (ctx.zn _ (by norm_num) (by norm_num)) (ctx.zn _ (by norm_num) (by norm_num)) (ctx.zn _ (by norm_num) (by norm_num)) (ctx.zn _ (by norm_num) (by norm_num))
      (by rw [hI.gpr .r8 (by simp)]; exact ctx.hk)
      (fun v c _ h => read_keep (fun y hy => by rw [writeW_other _ _ _ _ (by simpa using hy)]; exact hI.mem y hy)
        ctx.hN ctx.hF ctx.sN c h)
      (9 - t) hI.r14 (by omega) (by omega)
  have fw' : ∀ k, k < 4 → fwOf s' F (8 * k) = qword256 v k := by
    intro k hk; simp only [fwOf, hm]; exact readW_writeW256 _ _ _ k hk
  have fw0 : fwOf s' F 0 = qword256 v 0 := by simpa using fw' 0 (by norm_num)
  have fw8 : fwOf s' F 8 = qword256 v (8 / 8) := by simpa using fw' 1 (by norm_num)
  have fw16 : fwOf s' F 16 = qword256 v (16 / 8) := by simpa using fw' 2 (by norm_num)
  have fw24 : fwOf s' F 24 = qword256 v (24 / 8) := by simpa using fw' 3 (by norm_num)
  have e32 : 32 * (t + 1) = 32 * t + 32 := by ring
  refine ⟨s', Exec.block hx, ?_, ?_⟩
  · rw [eval_ne' hzf]; simp only [Option.some.injEq, Bool.not_inj_iff, decide_eq_decide]; omega
  obtain ⟨Q, hQ, hV0⟩ := hI.val
  have hp : 2 ^ (116 * (t + 1)) = 2 ^ 116 * 2 ^ (116 * t) := by rw [mul_add, mul_one, pow_add]; ring
  exact {
    rsi := (hfr .rsi (by simp)).trans hI.rsi
    rcx := (hfr .rcx (by simp)).trans hI.rcx
    r13 := by
      rw [hr13', add_ofNat2, ← e32]
    rsp := (hfr .rsp (by simp)).trans hI.rsp
    r14 := by rw [hr14', Nat.sub_sub]
    gpr := fun g hg => (hfr g hg).trans (hI.gpr g hg)
    mem := fun y hy => by rw [hm, writeW_other _ _ _ _ (by simpa using hy)]; exact hI.mem y hy
    l14 := fun i hi => by rw [lane_keep hx14 hh14]; exact hI.l14 i hi
    l15 := fun i hi => by rw [lane_keep hx15 hh15]; exact hI.l15 i hi
    l10 := fun i hi => by rw [e32]; interval_cases i; exacts [h10_0, h10_1, h10_2, h10_3]
    rbx := by rw [e32]; exact hrbx'
    bnd := hb'.congr fw8 fw16 fw24
    r9 := by rw [h9, fw0]
    l12 := fun i h1 h4 => by interval_cases i; exacts [h12_1, h12_2, h12_3]
    val := by
      refine ⟨Q + Q' * 2 ^ (116 * t), ?_, ?_⟩
      · rw [hp]
        have h1 := Nat.mul_le_mul_right (2 ^ (116 * t)) (Nat.succ_le_of_lt hQ')
        rw [Nat.succ_mul] at h1
        nlinarith
      · rw [V0_congr (f := fun c => qword256 v (c / 8)) (f' := fwOf s' F) fw8 fw16 fw24, hp, limbs_step]
        linear_combination (2 ^ (116 * t)) * hV + hV0
    rd := hrd.trans hI.rd
    wr := hwr.trans hI.wr
    lo := hlo.trans hI.lo }

end rind.x86_64.rsaz_mul
