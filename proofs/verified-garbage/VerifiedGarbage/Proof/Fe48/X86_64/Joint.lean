module

public import VerifiedGarbage.Proof.Weierstrass.OddComb
public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointInvariant
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointGenerator
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointPrepFields
public import VerifiedGarbage.Proof.Weierstrass.FastNaf
public import VerifiedGarbage.Proof.Weierstrass.Joint
public import VerifiedGarbage.Proof.Weierstrass.X86_64.RegFieldTiming
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointMul
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-!
# The joint multiplication on x86-64 with AVX512_IFMA: what P-384 and P-521 share

Single instructions on vectors of four quadwords, the sign of a digit, what the accumulator stands for, and
what the loop over two scalars' digits needs of the code before it.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb (sgn)
open VG.Impl.Fe48.X86_64
open VG.Impl.Mont.X86_64 (sc)
open VG.Impl.Weierstrass.X86_64 (Joint.Cfg)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy qword256_lanes qword_lane256 qword256_low qword256_bcast gpr_setVy vi vi_vreg)
open VG.Proof.Poly1305.X86_64.Avx2 (mod2_lt qword256_perm sel4 sel4_lt qword_and qword_psrlq qword_psllq qword_paddq qw qw_lane qw_vpblendd qw_vmovq qw_vpermq)
open VG.Proof.X25519.X86_64.Ifma (qword_psubq qword_xor)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

variable {m : Nat} [NeZero m] {C : Curve}

/-! ## Single instructions -/

theorem v_inj {a b : Nat} (ha : a < 32) (hb : b < 32) : v a = v b ↔ a = b :=
  ⟨fun h => by have := congrArg vi h; rwa [vi_vreg a ha, vi_vreg b hb] at this, fun h => h ▸ rfl⟩

/-- A step that writes only register `d`, whose quadwords are `f`. -/
structure Q1 (d : Nat) (f : Nat → BitVec 64) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  new : ∀ k < 4, qv t (v d) k = f k
  old : ∀ r < 32, r ≠ d → ∀ k, qv t (v r) k = qv s (v r) k

theorem q1_set {d : Nat} (hd : d < 32) {f : Nat → BitVec 64} {s : State} {x : BitVec 256} (h : ∀ k < 4, qword256 x k = f k) :
    Q1 d f s (s.setVy (v d) x) := by
  refine ⟨funext fun r => gpr_setVy .., mem_setVy .., ?_, ?_, fun k hk => ?_, fun r hr hrd k => ?_⟩
  · cases v d <;> rfl
  · cases v d <;> rfl
  · rw [qv_setVy, ite_eq_left rfl, h k hk]
  · rw [qv_setVy, ite_eq_right fun h => hrd ((v_inj hr hd).1 h)]

theorem q1_wp {i : Instr} {is : List Instr} {s t : State} {Q : State → Prop} {d : Nat} {f : Nat → BitVec 64} (e : exec i s = some t)
    (h : Q1 d f s t) (k : ∀ t, Q1 d f s t → WP isa (.block is) t Q) : WP isa (.block (i :: is)) s Q :=
  WP.block_cons_iff.2 ⟨t, e, k t h⟩

section
variable {s : State} {d a b : Nat} {is : List Instr} {Q : State → Prop}

theorem wbl (hd : d < 32) (k : ∀ t, Q1 d (fun k => (qv s (v b) k &&& qv s (v a) k) ||| (~~~qv s (v b) k &&& qv s (v d) k)) s t →
    WP isa (.block is) t Q) : WP isa (.block (bl d a b :: is)) s Q :=
  q1_wp rfl (q1_set hd fun _ hk => qword256_ternD8 _ _ _ hk) k

theorem wpan (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k &&& qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (pan d a b :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [EBinOp.sse, XBinOp.eval]; rw [qword_and, qword_lane256, qword_lane256]; rfl) k

theorem wxor (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k ^^^ qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.eop (.bin .vpxorq (v d) (v a) (v b)) :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [EBinOp.sse, XBinOp.eval]; rw [qword_xor, qword_lane256, qword_lane256]; rfl) k

theorem wpsb (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k - qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (psb d a b :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [EBinOp.sse]; rw [qword_psubq _ _ (mod2_lt k), qword_lane256, qword_lane256]; rfl) k

theorem wpad (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k + qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (pad d a b :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [EBinOp.sse]; rw [qword_paddq _ _ (mod2_lt k), qword_lane256, qword_lane256]; rfl) k

theorem wshr (hd : d < 32) {n : BitVec 8} (hn : n.toNat < 64) (k : ∀ t, Q1 d (fun k => qv s (v a) k >>> n.toNat) s t → WP isa (.block is) t Q) :
    WP isa (.block (.eop (.shift .vpsrlq (v d) (v a) n) :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [ZShiftOp.sse]; rw [qword_psrlq _ hn (mod2_lt k), qword_lane256]; rfl) k

theorem wshl (hd : d < 32) {n : BitVec 8} (hn : n.toNat < 64) (k : ∀ t, Q1 d (fun k => qv s (v a) k <<< n.toNat) s t → WP isa (.block is) t Q) :
    WP isa (.block (.eop (.shift .vpsllq (v d) (v a) n) :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [ZShiftOp.sse]; rw [qword_psllq _ hn (mod2_lt k), qword_lane256]; rfl) k

theorem wprm (hd : d < 32) {i0 i1 i2 i3 : Nat} (k : ∀ t, Q1 d (fun k => qv s (v a) (sel4 (BitVec.ofNat 8 (i0 + 4 * i1 + 16 * i2 + 64 * i3)).toNat k)) s t →
    WP isa (.block is) t Q) : WP isa (.block (prm d a i0 i1 i2 i3 :: is)) s Q :=
  q1_wp rfl (q1_set hd fun _ hk => qword256_perm _ _ hk) k

theorem wmovq (hd : d < 32) {r : Reg} (k : ∀ t, Q1 d (fun k => if k = 0 then s.gpr r else 0) s t → WP isa (.block is) t Q) :
    WP isa (.block (.eop (.vmovq (v d) r) :: is)) s Q :=
  q1_wp rfl (q1_set hd fun _ hk => qword256_low _ hk) k

theorem wbcast (hd : d < 32) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8)
    (k : ∀ t, Q1 d (fun _ => s.mem.readW (s.ea m) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.evBroadcastLoad (v d) m :: is)) s Q :=
  q1_wp (by simp only [exec, State.load64, hr, ite_true, Option.map_some]) (q1_set hd fun _ hk => qword256_bcast _ hk) k

theorem wld (hd : d < 32) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32)
    (k : ∀ t, Q1 d (fun k => s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * k)) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.evLoad (v d) m :: is)) s Q :=
  q1_wp (t := s.setVy (v d) (s.mem.readW (s.ea m) 256)) (by simp only [exec, State.load256, hr, ite_true, Option.map_some]) (q1_set hd fun k hk => by
    have := readW_extract s.mem (s.ea m) (w := 256) (k := 8 * k) (n := 8) (by omega)
    rw [← Nat.mul_assoc] at this
    exact this) k

end

/-! ## Single instructions of AVX2 -/

section
variable {s : State} {d a b : Nat} {is : List Instr} {Q : State → Prop}

theorem v_lo (hd : d < 16) : v d = .lo (yr d) := by
  have : ∀ d < 16, v d = .lo (yr d) := by decide
  exact this d hd

theorem q1v (hd : d < 16) {f : Nat → BitVec 64} (g : Nat → BitVec 128) (h : ∀ k < 4, qword (g (k / 2)) (k % 2) = f k) :
    Q1 d f s (s.setV .l256 (yr d) (g 0) (g 1)) := by
  rw [setV_lo, ← v_lo hd]
  exact q1_set (by omega) fun k hk => (qword256_two g hk).trans (h k hk)

theorem ql (ha : a < 16) {k : Nat} (hk : k < 4) : qword (s.lane (yr a) (k / 2)) (k % 2) = qv s (v a) k := by
  rw [v_lo ha]; exact qv_lane s _ hk

theorem qw_lo (r : XReg) (t : State) {k : Nat} (hk : k < 4) : qw t r k = qv t (.lo r) k := by
  rw [← qw_lane]; exact qv_lane t r hk

theorem vpan (hd : d < 16) (ha : a < 16) (hb : b < 16) (k : ∀ t, Q1 d (fun k => qv s (v a) k &&& qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vbin .vpand .l256 (yr d) (yr a) (yr b)) :: is)) s Q :=
  q1_wp rfl (q1v hd (fun i => XBinOp.eval .pand (s.lane (yr a) i) (s.lane (yr b) i)) fun k hk => by
    simp only [XBinOp.eval]; rw [qword_and, ql ha hk, ql hb hk]) k

theorem vxor (hd : d < 16) (ha : a < 16) (hb : b < 16) (k : ∀ t, Q1 d (fun k => qv s (v a) k ^^^ qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vbin .vpxor .l256 (yr d) (yr a) (yr b)) :: is)) s Q :=
  q1_wp rfl (q1v hd (fun i => XBinOp.eval .pxor (s.lane (yr a) i) (s.lane (yr b) i)) fun k hk => by
    simp only [XBinOp.eval]; rw [qword_xor, ql ha hk, ql hb hk]) k

theorem vpsb (hd : d < 16) (ha : a < 16) (hb : b < 16) (k : ∀ t, Q1 d (fun k => qv s (v a) k - qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vbin .vpsubq .l256 (yr d) (yr a) (yr b)) :: is)) s Q :=
  q1_wp rfl (q1v hd (fun i => XBinOp.eval .psubq (s.lane (yr a) i) (s.lane (yr b) i)) fun k hk => by
    rw [qword_psubq _ _ (mod2_lt k), ql ha hk, ql hb hk]) k

theorem vpad (hd : d < 16) (ha : a < 16) (hb : b < 16) (k : ∀ t, Q1 d (fun k => qv s (v a) k + qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vbin .vpaddq .l256 (yr d) (yr a) (yr b)) :: is)) s Q :=
  q1_wp rfl (q1v hd (fun i => XBinOp.eval .paddq (s.lane (yr a) i) (s.lane (yr b) i)) fun k hk => by
    rw [qword_paddq _ _ (mod2_lt k), ql ha hk, ql hb hk]) k

theorem vshr (hd : d < 16) (ha : a < 16) {n : BitVec 8} (hn : n.toNat < 64) (k : ∀ t, Q1 d (fun k => qv s (v a) k >>> n.toNat) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vshift .psrlq .l256 (yr d) (yr a) n) :: is)) s Q := by
  refine q1_wp (d := d) (f := fun k => qv s (v a) k >>> n.toNat) rfl ?_ k
  simp only [VOp.exec]
  refine q1v hd (fun i => XShiftOp.eval .psrlq (s.lane (yr a) i) n) fun k hk => ?_
  rw [qword_psrlq _ hn (mod2_lt k), ql ha hk]

theorem vshl (hd : d < 16) (ha : a < 16) {n : BitVec 8} (hn : n.toNat < 64) (k : ∀ t, Q1 d (fun k => qv s (v a) k <<< n.toNat) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vshift .psllq .l256 (yr d) (yr a) n) :: is)) s Q := by
  refine q1_wp (d := d) (f := fun k => qv s (v a) k <<< n.toNat) rfl ?_ k
  simp only [VOp.exec]
  refine q1v hd (fun i => XShiftOp.eval .psllq (s.lane (yr a) i) n) fun k hk => ?_
  rw [qword_psllq _ hn (mod2_lt k), ql ha hk]

theorem vmql (hd : d < 16) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8)
    (k : ∀ t, Q1 d (fun k => if k = 0 then s.mem.readW (s.ea m) 64 else 0) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vmovqLoad (yr d) m :: is)) s Q := by
  have e : exec (.vmovqLoad (yr d) m) s = some (s.setV .l128 (yr d) ((0 : BitVec 64) ++ s.mem.readW (s.ea m) 64) 0) := by
    simp only [exec, State.load64, hr, ite_true, Option.map_some]
  generalize s.mem.readW (s.ea m) 64 = q at e k
  refine q1_wp (f := fun k => if k = 0 then q else 0) e ?_ k
  rw [setV_lo128, ← v_lo hd]
  have z : (0 : BitVec 128) ++ ((0 : BitVec 64) ++ q) = (0 : BitVec 192) ++ q := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_append]
  exact q1_set (by omega) fun k hk => (congrArg (qword256 · k) z).trans (qword256_low q hk)

theorem vbcq (hd : d < 16) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8)
    (k : ∀ t, Q1 d (fun _ => s.mem.readW (s.ea m) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vpbroadcastqLoad (yr d) m :: is)) s Q := by
  have e : exec (.vpbroadcastqLoad (yr d) m) s = some (s.setV .l256 (yr d) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64)) := by
    simp only [exec, State.load64, hr, ite_true, Option.map_some]
  generalize s.mem.readW (s.ea m) 64 = q at e k
  refine q1_wp (f := fun _ => q) e (q1v hd (fun _ => q ++ q) fun k hk => ?_) k
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;>
    simp only [qword, Nat.reduceMod, Nat.mul_zero, Nat.mul_one, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

theorem vprm (hd : d < 16) (ha : a < 16) {n : BitVec 8} (k : ∀ t, Q1 d (fun k => qv s (v a) (sel4 n.toNat k)) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vpermq (yr d) (yr a) n) :: is)) s Q := by
  refine q1_wp rfl ?_ k
  have q := fun k hk => qw_vpermq s (yr d) (yr a) (yr d) n (k := k) hk
  simp only [VOp.exec] at q ⊢
  rw [setV_lo, ← v_lo hd] at q ⊢
  refine q1_set (by omega) fun k hk => ?_
  have q := q k hk
  simp only [ite_true] at q
  rw [qw_lo _ _ hk, qw_lo _ _ (sel4_lt _ _), ← v_lo hd, ← v_lo ha, qv_setVy, ite_eq_left rfl] at q
  exact q

theorem vbl (hd : d < 16) (ha : a < 16) (hb : b < 16) {n : BitVec 8} {m : Nat} (hn : blendQ n.toNat = some m)
    (k : ∀ t, Q1 d (fun k => if m.testBit k then qv s (v b) k else qv s (v a) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vpblendd .l256 (yr d) (yr a) (yr b) n) :: is)) s Q := by
  refine q1_wp rfl ?_ k
  have q := fun k hk => qw_vpblendd s (yr d) (yr a) (yr b) (yr d) n (k := k) hk
  simp only [VOp.exec] at q ⊢
  rw [setV_lo] at q ⊢
  rw [← v_lo hd] at q ⊢
  refine q1_set (by omega) fun k hk => ?_
  have q := q k hk
  simp only [ite_true] at q
  rw [blendQ_ok hn _ _ hk] at q
  rw [qw_lo _ _ hk, qw_lo _ _ hk, qw_lo _ _ hk, ← v_lo hd, ← v_lo ha, ← v_lo hb, qv_setVy, ite_eq_left rfl] at q
  exact q

theorem vmvq (hd : d < 16) {r : Reg} (k : ∀ t, Q1 d (fun k => if k = 0 then s.gpr r else 0) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop (.vmovq (yr d) r) :: is)) s Q := by
  have e : (VOp.vmovq (yr d) r).exec s = s.setVy (v d) ((0 : BitVec 128) ++ ((0 : BitVec 64) ++ s.gpr r)) := by
    rw [v_lo hd, ← setV_lo]; rfl
  refine q1_wp (congrArg some e) (q1_set (by omega) fun k hk => ?_) k
  have q := qw_vmovq s (yr d) (yr d) r hk
  rw [ite_eq_left rfl, qw_lo _ _ hk, e, ← v_lo hd, qv_setVy, ite_eq_left rfl] at q
  exact q

theorem vld (hd : d < 16) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32)
    (k : ∀ t, Q1 d (fun k => s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * k)) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.vmovdquLoad .l256 (yr d) m :: is)) s Q := by
  refine q1_wp (t := s.setV .l256 (yr d) ((s.mem.readW (s.ea m) 256).extractLsb' 0 128) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128))
    (by simp only [exec, State.load256, hr, ite_true, Option.map_some]) ?_ k
  rw [setV_lo, ← v_lo hd]
  refine q1_set (by omega) fun k hk => ?_
  have e : (s.mem.readW (s.ea m) 256).extractLsb' 128 128 ++ (s.mem.readW (s.ea m) 256).extractLsb' 0 128 = s.mem.readW (s.ea m) 256 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_append]
    by_cases h : j < 128
    · simp [h]
    · simp [h, show 128 + (j - 128) = j by omega, show j - 128 < 128 by omega]
  rw [e]
  have := readW_extract s.mem (s.ea m) (w := 256) (k := 8 * k) (n := 8) (by omega)
  rw [← Nat.mul_assoc] at this
  exact this

end

theorem ea_at (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d := by
  simp only [State.ea, at_, BitVec.ofInt_natCast]

/-- The sign of an entry's `y`, as `r9` has it. -/
def sg (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

theorem toInt48 {x : BitVec 64} (h : x.toNat < 2 ^ 48) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem sg_int {x : BitVec 64} (h : x.toNat < 2 ^ 48) (b : Bool) : ((x ^^^ sg b) - sg b).toInt = if b then -(x.toNat : Int) else x.toNat := by
  cases b with
  | false => simp only [sg, Bool.false_eq_true, ite_false]; rw [← toInt48 h]; congr 1; simp
  | true =>
    simp only [sg, ite_true]
    rw [show (x ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = -x by rw [BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]; congr 1, ← toInt48 h, BitVec.toInt_neg]
    have := toInt48 h
    rw [this]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ofI_zero {m : Nat} [NeZero m] : ofI m 0 = 0 := by rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, ofI_natCast]; rfl

/-- The accumulator, if it is set: `r15` says so. -/
abbrev Acc3 (m : Nat) := Option (Fin m × Fin m × Fin m)

/-- `r15`, and the coordinates in the vectors. -/
def flg : Acc3 m → BitVec 64
  | none => 0
  | some _ => 1

def tr : Acc3 m → Fin m × Fin m × Fin m
  | none => (0, 0, 0)
  | some a => a

/-- `(X, Y, Z)`, as `add` adds `(x, y)` to it. -/
def add3 (x y : Fin m) (a : Fin m × Fin m × Fin m) : Fin m × Fin m × Fin m :=
  let h := x * (a.2.2 * a.2.2) - a.1
  let r := 2 * (y * a.2.2 * (a.2.2 * a.2.2)) - 2 * a.2.1
  let X := r * r - 4 * h * h * h - 8 * a.1 * h * h
  (X, r * (4 * a.1 * h * h - X) - 8 * a.2.1 * h * h * h, 2 * a.2.2 * h)

def accAdd (x y : Fin m) : Acc3 m → Acc3 m
  | none => some (x, y, 1)
  | some a => some (add3 x y a)

/-- The accumulator after a doubling. -/
def accDbl : Acc3 m → Acc3 m
  | none => none
  | some (X, Y, Z) =>
    let X' := 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y
    some (X', 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y, 4 * Y * Z)

theorem sign_val {w : Nat} (hw : w = 8 ∨ w = 16) (x : BitVec 64) (hx : x.toNat < 2 ^ w) :
    (x ^^^ (0 - x >>> (w - 1))) - (0 - x >>> (w - 1)) &&& BitVec.ofNat 64 (2 ^ w - 1) =
      BitVec.ofNat 64 (if x.toNat < 2 ^ (w - 1) then x.toNat else 2 ^ w - x.toNat) ∧
      0 - x >>> (w - 1) = sg (decide (2 ^ (w - 1) ≤ x.toNat)) := by
  have e (d : Nat) (hd : d < 2) (h : x.toNat / 2 ^ (w - 1) = d) : x >>> (w - 1) = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, BitVec.toNat_ofNat]; omega
  by_cases h : x.toNat < 2 ^ (w - 1)
  · rw [e 0 (by decide) (Nat.div_eq_of_lt h), ite_eq_left h, show decide (2 ^ (w - 1) ≤ x.toNat) = false from decide_eq_false (by omega)]
    refine ⟨?_, rfl⟩
    rw [show (0 : BitVec 64) - BitVec.ofNat 64 0 = 0 by decide, show (x ^^^ (0 : BitVec 64)) - 0 = x by simp]
    apply BitVec.eq_of_toNat_eq
    rcases hw with rfl | rfl <;>
      (rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]; omega)
  · have hd : x.toNat / 2 ^ (w - 1) = 1 := by rcases hw with rfl | rfl <;> omega
    rw [e 1 (by decide) hd, ite_eq_right h, show decide (2 ^ (w - 1) ≤ x.toNat) = true from decide_eq_true (by omega)]
    refine ⟨?_, rfl⟩
    rw [show (0 : BitVec 64) - BitVec.ofNat 64 1 = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    have ha : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := rfl
    rcases hw with rfl | rfl <;>
      (rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_sub, BitVec.toNat_not, ha]; omega)

/-- A digit's magnitude and sign. -/
theorem signMag_ok {w : Nat} (hw : w = 8 ∨ w = 16) (s : State) (hx : (s.gpr .r8).toNat < 2 ^ w) :
    WP isa (.block (signMag w)) s fun t =>
      ((t.gpr .r8 = BitVec.ofNat 64 (if (s.gpr .r8).toNat < 2 ^ (w - 1) then (s.gpr .r8).toNat else 2 ^ w - (s.gpr .r8).toNat) ∧
        t.gpr .r9 = sg (decide (2 ^ (w - 1) ≤ (s.gpr .r8).toNat))) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .r8, .r9] s t := by
  obtain ⟨h1, h2⟩ := sign_val hw (s.gpr .r8) hx
  rw [← h1, ← h2]
  clear h1 h2
  have z : (0 : BitVec 32).setWidth 64 = 0 := rfl
  rcases hw with rfl | rfl
  · refine wpk _ ?_ rfl
    unfold signMag
    have e : (BitVec.ofNat 32 (2 ^ 8 - 1)).signExtend 64 = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
    xrun [e, z]
  · refine wpk _ ?_ rfl
    unfold signMag
    have e : (BitVec.ofNat 32 (2 ^ 16 - 1)).signExtend 64 = BitVec.ofNat 64 (2 ^ 16 - 1) := by decide
    xrun [e, z]



/-- The generator's table of odd multiples at `T`: readable, and outside the working space. -/
def GTab (c : Joint.Cfg) (base T : Addr) (size : Nat) (s : State) : Prop :=
  InRegions (s.rd ++ s.wr) T (16 * c.K.M.n * ((jointGTop c + 1) / 2)) ∧
    ∀ d, d < 16 * c.K.M.n * ((jointGTop c + 1) / 2) → size ≤ ofs base (T + BitVec.ofNat 64 d)

/-- What the fallback needs, and the generator's table: the fields only read, whose values are `E`, and both scalars' digits. -/
structure JIn (c : Joint.Cfg) (base T : Addr) (size u v : Nat) {G : Point C} (Q : Point C)
    (row : JointGeneratorRow c.K.M.n C G (jointGTop c)) (E : Nat → Fe C) (s : State) : Prop where
  field : VG.Proof.Weierstrass.X86_64.Inv c.K.M base size C.p (· ∈ nafSlots c.K) (winRo c.K) E s
  input : JointWindowInput c C base T size u v Q row s
  gtab : GTab c base T size s

/-- The places `W` are apart from it. -/
structure JApart (c : Joint.Cfg) (size : Nat) (W : List (Nat × Nat)) : Prop where
  live : ∀ x ∈ winRo c.K, (∀ w ∈ W, x + 8 * c.K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) ∧ x + 8 * c.K.M.n ≤ size
  mo : ∀ w ∈ W, c.K.M.mo + 8 * c.K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ c.K.M.mo
  bits : ∀ r ∈ [(c.K.bits, 64 * c.K.M.n + 1), (c.gBits, jointGLen c)], (∀ w ∈ W, r.1 + r.2 ≤ w.1 ∨ w.1 + w.2 ≤ r.1) ∧ r.1 + r.2 ≤ size
  sz : ∀ w ∈ W, w.1 + w.2 ≤ size

section
variable {c : Joint.Cfg} {base T : Addr} {size u v : Nat} {G Q : Point C} {row : JointGeneratorRow c.K.M.n C G (jointGTop c)} {E : Nat → Fe C}

theorem JIn.unch {W : List (Nat × Nat)} (hW : JApart c size W) {s t : State} (h : JIn c base T size u v Q row E s) (st : Scr t base size)
    (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) (hu : Unch base W s.mem t.mem) (hs : t.syms = s.syms) : JIn c base T size u v Q row E t := by
  have hnw := h.field.scr.nowrap
  have hi := Inv.of_unch h.field st hu (fun x hx => (hW.live x hx).2) (fun x hx => (hW.live x hx).1) hW.mo
  have ro (x : Nat) (hx : x ∈ winRo c.K) : tmv C c.K.M.n base t x = tmv C c.K.M.n base s x := (hi.val x hx).trans (h.field.val x hx).symm
  have hbits (d l : Nat) (ho : (d, l) ∈ [(c.K.bits, 64 * c.K.M.n + 1), (c.gBits, jointGLen c)]) (j : Nat)
      (hj : j < l) : t.mem (off base (d + j)) = s.mem (off base (d + j)) := by
    obtain ⟨h1, h2⟩ := hW.bits _ ho
    dsimp only at h1 h2
    exact hu.byte (fun w hw => by have := h1 w hw; omega) (by omega)
  refine ⟨hi, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by rw [hrd, hwr]; exact h.gtab.1, h.gtab.2⟩⟩
  · rw [ro _ (by simp [winRo]), ro _ (by simp [winRo]), ro _ (by simp [winRo])]
    exact h.input.point
  · rw [ro _ (by simp [winRo])]
    exact h.input.affine
  · rw [ro _ (by simp [winRo])]
    exact h.input.zero
  · intro j hj
    rw [hbits c.K.bits _ (by simp) j hj]
    exact h.input.peer j hj
  · intro j hj
    rw [hbits c.gBits _ (by simp) j hj]
    exact h.input.generator j hj
  · intro a ha hb ho
    refine (h.input.external a ha hb ho).keep_of_mem hs hrd hwr fun z hz' => ?_
    exact hu z fun w hw => by have := hW.sz w hw; omega

theorem JApart.append {W W' : List (Nat × Nat)} (h : JApart c size W) (h' : JApart c size W') : JApart c size (W ++ W') where
  live x hx := ⟨fun w hw => (List.mem_append.1 hw).elim ((h.live x hx).1 w) ((h'.live x hx).1 w), (h.live x hx).2⟩
  mo w hw := (List.mem_append.1 hw).elim (h.mo w) (h'.mo w)
  bits r hr := ⟨fun w hw => (List.mem_append.1 hw).elim ((h.bits r hr).1 w) ((h'.bits r hr).1 w), (h.bits r hr).2⟩
  sz w hw := (List.mem_append.1 hw).elim (h.sz w) (h'.sz w)

end

/-- The accumulator after digit `j` of `Q`'s scalar. -/
def qNext (Tq : Nat → Fin m × Fin m) (v j : Nat) (acc : Acc3 m) : Acc3 m :=
  if FastNaf.byte 5 v j = 0 then acc
  else accAdd (Tq ((FastNaf.magnitude 5 v j + 1) / 2)).1 (sgn (FastNaf.negative 5 v j) (Tq ((FastNaf.magnitude 5 v j + 1) / 2)).2) acc

/-- The generator's odd multiples, from its table. -/
def gTab (m : Nat) [NeZero m] (c : Joint.Cfg) {G : Point C} (row : JointGeneratorRow c.K.M.n C G (jointGTop c)) (a : Nat) : Fin m × Fin m :=
  (toM m (2 ^ (64 * c.K.M.n)) (row.x a), toM m (2 ^ (64 * c.K.M.n)) (row.y a))

/-- The accumulator after digit `j` of the generator's scalar, of width `gw`. -/
def gNext (gw : Nat) (Tg : Nat → Fin m × Fin m) (u j : Nat) (acc : Acc3 m) : Acc3 m :=
  if FastNaf.magnitude gw u j = 0 then acc
  else accAdd (Tg (FastNaf.magnitude gw u j)).1 (sgn (FastNaf.negative gw u j) (Tg (FastNaf.magnitude gw u j)).2) acc

/-- The accumulator after digit `j` of both scalars. -/
def stepAcc (gw : Nat) (Tg Tq : Nat → Fin m × Fin m) (u v j : Nat) (acc : Acc3 m) : Acc3 m := gNext gw Tg u j (qNext Tq v j (accDbl acc))

/-- The accumulator before digit `j - 1` of both scalars, of `N` digits. -/
def accN (N gw : Nat) (Tg Tq : Nat → Fin m × Fin m) (u v j : Nat) : Acc3 m :=
  if j < N then stepAcc gw Tg Tq u v j (accN N gw Tg Tq u v (j + 1)) else none
termination_by N - j

theorem accN_top {N gw : Nat} (Tg Tq : Nat → Fin m × Fin m) (u v : Nat) : accN N gw Tg Tq u v N = none := by
  rw [accN, ite_eq_right (Nat.lt_irrefl N)]

theorem accN_step {N gw : Nat} (Tg Tq : Nat → Fin m × Fin m) (u v : Nat) {j : Nat} (hj : j < N) :
    stepAcc gw Tg Tq u v j (accN N gw Tg Tq u v (j + 1)) = accN N gw Tg Tq u v j := by
  rw [accN.eq_def N gw Tg Tq u v j, ite_eq_left hj]

theorem sgn_mul (b : Bool) (y r : Fin m) : sgn b y * r = sgn b (y * r) := by
  unfold sgn; cases b
  · rfl
  · simp only [ite_true]; grind -lia

/-! ### The accumulator's point -/

/-- What the accumulator stands for: `none` is no point yet, and one whose `Z` is zero stays so. -/
def AccPt (acc : Acc3 C.p) (A : Point C) : Prop :=
  match acc with
  | none => A = .infinity
  | some a => a.2.2 = 0 ∨ InvJ C a.1 a.2.1 a.2.2 A

/-- A sum of points by the formula of distinct ones: where they are not, `Z'` is zero. -/
theorem add_pt' {C : Curve} (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {A B : Point C} {X Y Z x y X' Y' Z' h r : Fe C} (hA : onCurve C A = true)
    (hB : onCurve C B = true) (hI : Z = 0 ∨ InvJ C X Y Z A) (hE : InvJ C x y 1 B) (hh : h = x * (Z * Z) - X)
    (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y) (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h)
    (h2' : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) : Z' = 0 ∨ InvJ C X' Y' Z' (Spec.Weierstrass.add A B) := by
  by_cases hz : Z = 0
  · left; subst h3 hz; grind -lia
  replace hI := hI.resolve_left hz
  cases B with
  | infinity => exact absurd ((hE.z_zero_iff hC).mpr rfl) hC.one_ne_zero
  | affine x2 y2 =>
  obtain ⟨ex2, ey2⟩ := hE.affine_coords hC
  obtain rfl : x = x2 := by rw [ex2]; grind
  obtain rfl : y = y2 := by rw [ey2]; grind
  by_cases hne : A = .affine x y
  · left
    subst hne
    obtain ⟨e, -⟩ := hI.affine_coords hC
    subst h3 hh e; grind -lia
  · refine Or.inr ((hI.madd hC ha hA hB hz hne).rescale hC h2 hC.one_ne_zero ?_ ?_ ?_)
    all_goals simp only [maddJF]; subst h1 h2' h3 hh hr; grind -lia

theorem z_dbl {C : Curve} {Y Z : Fe C} (h : Z = 0) : 4 * Y * Z = 0 := by subst h; grind -lia

theorem accPt_dbl (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {acc : Acc3 C.p} {A : Point C} (hA : onCurve C A = true) (h : AccPt acc A) :
    AccPt (accDbl acc) (Spec.Weierstrass.add A A) := by
  cases acc with
  | none => obtain rfl : A = .infinity := h; rfl
  | some a =>
    obtain ⟨X, Y, Z⟩ := a
    rcases h with h | h
    · exact Or.inl (z_dbl (C := C) h)
    · exact Or.inr (dbl_pt hC ha h2 hA h rfl rfl rfl)

theorem accPt_add (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {acc : Acc3 C.p} {A B : Point C} {x y : Fe C} (hA : onCurve C A = true)
    (hB : onCurve C B = true) (h : AccPt acc A) (hE : InvJ C x y 1 B) : AccPt (accAdd x y acc) (Spec.Weierstrass.add A B) := by
  cases acc with
  | none =>
    have hi : A = .infinity := h
    have e : Spec.Weierstrass.add A B = B := by rw [hi]; cases B <;> rfl
    have h1 : AccPt (accAdd x y none) B := by unfold accAdd AccPt; exact Or.inr hE
    exact (congrArg (AccPt (accAdd x y none)) e).mpr h1
  | some a =>
    have h : a.2.2 = 0 ∨ InvJ C a.1 a.2.1 a.2.2 A := h
    have := add_pt' (C := C) hC ha h2 hA hB h hE rfl rfl rfl rfl rfl
    exact this

theorem sgn_pt {b : Bool} {x y : Fe C} {B : Point C} (h : InvJ C x y 1 B) : InvJ C x (sgn b y) 1 (if b then negPt B else B) := by
  cases b
  · exact h
  · exact h.negY

theorem point_zero {P : Point C} {w k j : Nat} (h : FastNaf.magnitude w k j = 0) : FastNaf.point C P w k j = .infinity := by
  have h0 : Spec.Weierstrass.mul 0 P = .infinity := by rw [Spec.Weierstrass.mul]; rfl
  rw [FastNaf.point, h, h0]
  split <;> rfl

/-- `Tq` are the odd multiples of `Q`. -/
def QPts (Tq : Nat → Fe C × Fe C) (Q : Point C) : Prop := ∀ i, 1 ≤ i → i ≤ 8 → InvJ C (Tq i).1 (Tq i).2 1 (mul (2 * i - 1) Q)

theorem accPt_qNext (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {Tq : Nat → Fe C × Fe C} {v : Nat} {Q A : Point C} (hT : QPts Tq Q)
    (hQ : onCurve C Q = true) (hA : onCurve C A = true) {acc : Acc3 C.p} (hacc : AccPt acc A) (j : Nat) :
    AccPt (qNext Tq v j acc) (Spec.Weierstrass.add A (FastNaf.point C Q 5 v j)) := by
  unfold qNext
  split
  · rename_i hz
    rw [point_zero ((FastNaf.byte_zero_iff 5 v j).mp hz), add_infinity]
    exact hacc
  · rename_i hz
    have hmag : FastNaf.magnitude 5 v j ≠ 0 := fun he => hz ((FastNaf.byte_zero_iff 5 v j).mpr he)
    have hl := FastNaf.magnitude_le (Or.inl rfl) v j
    have ho := (FastNaf.magnitude_odd_or_zero 5 v j).resolve_left hmag
    have ht := hT ((FastNaf.magnitude 5 v j + 1) / 2) (by omega) (by omega)
    rw [show 2 * ((FastNaf.magnitude 5 v j + 1) / 2) - 1 = FastNaf.magnitude 5 v j by omega] at ht
    exact accPt_add hC ha h2 hA (FastNaf.onCurve_point hC hQ 5 v j) hacc (sgn_pt ht)

theorem gmag_le {c : Joint.Cfg} (hg : c.gw = 7 ∨ c.gw = 9) (u j : Nat) : FastNaf.magnitude c.gw u j ≤ jointGTop c := by
  unfold jointGTop
  rcases hg with h | h
  · rw [h, ite_eq_right FastNaf.ne_7_9]; exact FastNaf.magnitude_le (Or.inr rfl) u j
  · rw [h, ite_eq_left rfl]
    have e9 : FastNaf.magnitude 9 u j = FastNaf9.magnitude u j := by simp only [FastNaf.magnitude, FastNaf.ne_9_7, ↓reduceIte]
    rw [e9]; exact FastNaf9.magnitude_le u j

/-- `Tg` are the odd multiples of `G` up to `H`. -/
def GPts (Tg : Nat → Fe C × Fe C) (G : Point C) (H : Nat) : Prop := ∀ a, 1 ≤ a → a ≤ H → a % 2 = 1 → InvJ C (Tg a).1 (Tg a).2 1 (mul a G)

theorem accPt_gNext (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {gw H : Nat} {Tg : Nat → Fe C × Fe C} {G A : Point C} (hT : GPts Tg G H)
    (hg : ∀ k j, FastNaf.magnitude gw k j ≤ H) (hG : onCurve C G = true) (hA : onCurve C A = true) {acc : Acc3 C.p}
    (hacc : AccPt acc A) (u j : Nat) : AccPt (gNext gw Tg u j acc) (Spec.Weierstrass.add A (FastNaf.point C G gw u j)) := by
  unfold gNext
  split
  · rename_i hz
    rw [point_zero hz, add_infinity]
    exact hacc
  · rename_i hz
    exact accPt_add hC ha h2 hA (FastNaf.onCurve_point hC hG gw u j) hacc (sgn_pt (hT (FastNaf.magnitude gw u j) (by omega_using [hz]) (hg u j)
      ((FastNaf.magnitude_odd_or_zero gw u j).resolve_left hz)))

theorem accN_pt (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {gw H : Nat} {G Q : Point C}
    {Tg Tq : Nat → Fe C × Fe C} {u v : Nat} (hg : ∀ k j, FastNaf.magnitude gw k j ≤ H) (hTg : GPts Tg G H) (hT : QPts Tq Q) (hG : onCurve C G = true) (hQ : onCurve C Q = true) {B N : Nat}
    (hN : N = B + 1) (hu : u < 2 ^ B) (hv : v < 2 ^ B) : ∀ k ≤ N, AccPt (accN N gw Tg Tq u v (N - k)) (jointPoint G Q u v (N - k) gw)
  | 0, _ => by
    rw [Nat.sub_zero, accN_top, hN, jointPoint_topB G Q hu hv gw]; rfl
  | k + 1, hk => by
    have ih := accN_pt hC ha h2 hg hTg hT hG hQ hN hu hv k (by omega_using [hk])
    have hA := jointPoint_curve hC hG hQ u v (N - k) gw
    obtain ⟨j, hj⟩ : ∃ j, j = N - (k + 1) := ⟨_, rfl⟩
    rw [← hj]
    rw [show N - k = j + 1 by omega_using [hk, hj]] at ih hA
    have h1 := accPt_qNext hC ha h2 (v := v) hT hQ (hC.onCurve_add hA hA) (accPt_dbl hC ha h2 hA ih) j
    have h3 := accPt_gNext hC ha h2 hTg hg hG (hC.onCurve_add (hC.onCurve_add hA hA) (FastNaf.onCurve_point hC hQ 5 v j)) h1 u j
    rw [jointPoint_step hC hG hQ u v j gw] at h3
    rw [← accN_step Tg Tq u v (by omega_using [hk, hj])]
    exact h3

/-- What is left of an accumulator whose `Z` is not zero. -/
theorem accPt_out (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {acc : Acc3 C.p} {A : Point C} (h : AccPt acc A) (hz : 2 * (tr acc).2.2 ≠ 0) :
    InvJ C (4 * (tr acc).1) (8 * (tr acc).2.1) (2 * (tr acc).2.2) A := by
  cases acc with
  | none => exact absurd (show (2 : Fe C) * 0 = 0 by grind) hz
  | some a =>
    obtain ⟨X, Y, Z⟩ := a
    exact InvJ2 hC h2 (Or.resolve_left h fun h0 => hz (by
      have h0 : Z = 0 := h0
      show 2 * Z = 0
      rw [h0]; grind -lia))

theorem gTab_pts {c : Joint.Cfg} {G : Point C} (row : JointGeneratorRow c.K.M.n C G (jointGTop c)) : GPts (gTab C.p c row) G (jointGTop c) := row.point

theorem ctr_ok (s : State) {N : Nat} (hN : N < 2 ^ 31) :
    WP isa (.block [.alu32 .xor .r15 (.reg .r15), .mov32 .rbx (.imm (BitVec.ofNat 32 N))]) s fun t =>
      ((t.gpr .r15 = 0 ∧ t.gpr .rbx = BitVec.ofNat 64 N) ∧ t.mem = s.mem) ∧ KeepRegs [.r15, .rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The affine coordinates of a point. -/
def xyOf : Point C → Fe C × Fe C
  | .infinity => (0, 0)
  | .affine x y => (x, y)

/-- The coordinates of `Q`'s odd multiples. -/
def qTab (Q : Point C) (i : Nat) : Fe C × Fe C := xyOf (mul (2 * i - 1) Q)

theorem xyOf_inv (hC : Law C) {x y : Fe C} {A : Point C} (h : InvJ C x y 1 A) (h1 : (1 : Fe C) ≠ 0) :
    x = (xyOf A).1 ∧ y = (xyOf A).2 ∧ A ≠ .infinity := by
  cases A with
  | infinity => exact absurd ((h.z_zero_iff hC).mpr rfl) h1
  | affine a b =>
    have e := h.affine_coords hC
    refine ⟨?_, ?_, nofun⟩
    · have := e.1; show x = a; grind
    · have := e.2; show y = b; grind

/-- What the code starts from. -/
structure JSt (c : Joint.Cfg) (base T : Addr) (size srcU srcV u v : Nat) {G : Point C} (row : JointGeneratorRow c.K.M.n C G (jointGTop c))
    (E : Nat → Fe C) (s : State) : Prop where
  field : Weierstrass.X86_64.Inv c.K.M base size C.p (· ∈ nafSlots c.K) (winRo c.K) E s
  gen : JointGenerator c C base T size row s
  u : wordsVal s.mem base srcU c.K.M.n = u
  v : wordsVal s.mem base srcV c.K.M.n = v
  gtab : GTab c base T size s

/-- `Q`, whose coordinates `E` gives. -/
structure JPt {C : Curve} (c : Joint.Cfg) (E : Nat → Fe C) (Q : Point C) : Prop where
  rep : Rep C (E c.K.P.x) (E c.K.P.y) (E c.K.P.z) Q
  inv : InvJ C (E c.K.P.x) (E c.K.P.y) (E c.K.P.z) Q
  one : E c.K.P.z = 1
  zero : E c.K.zero = 0

/-- `[u]G + [v]Q` in `R`. -/
structure JFin {C : Curve} (c : Joint.Cfg) (base : Addr) (size : Nat) (A : Point C) (t : State) : Prop where
  scr : Scr t base size
  x : wordsVal t.mem base c.K.R.x c.K.M.n < C.p
  z : wordsVal t.mem base c.K.R.z c.K.M.n < C.p
  point : InvJ C (tmv C c.K.M.n base t c.K.R.x) (tmv C c.K.M.n base t c.K.R.y) (tmv C c.K.M.n base t c.K.R.z) A

/-- A part of the code: constant time from registers that agree, where each run leaves `F`. -/
theorem rel_stage {rs : List Reg} {c : Prog isa} (hc : RegCT rs c) {I F : State → Prop}
    (hr : ∀ s t, I s → I t → ∀ r ∈ rs, s.gpr r = t.gpr r) (hw : ∀ s, I s → WP isa c s F) :
    RelCT isa (fun s t => I s ∧ I t) c (fun s t => F s ∧ F t) :=
  (RelCT.wp (Q := fun _ _ => True) (fun _ _ _ _ _ _ h es et => ⟨hc _ _ _ _ _ _ trivial trivial (Taint.agree_ofRegs (hr _ _ h.1 h.2)) es et, trivial⟩)
    (fun s t h => ⟨hw s h.1, hw t h.2⟩)).mono (fun _ _ h => h) (fun _ _ h => h.2)

/-! ## Loops over digits -/

/-- A loop over digits: `I j` before digit `j - 1`. -/
theorem dloop_ok {step : Prog isa} {N : Nat} {I : Nat → State → Prop} (hN : 0 < N)
    (h : ∀ j < N, ∀ s, I (j + 1) s → WP isa step s fun t => I j t ∧ t.zf = some (decide (j = 0))) {s : State} (hs : I N s) :
    WP isa (.loop step .ne) s (I 0) := by
  refine WP.loop (M := isa) (fun n (t : State) => n ≤ N ∧ 1 ≤ n ∧ I n t) (fun n t ⟨hn, h1, hI⟩ => ?_) N s ⟨Nat.le_refl N, hN, hs⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  refine WP.mono (h j (by omega) t hI) fun t' ⟨I', z⟩ => ?_
  by_cases h0 : j = 0
  · subst h0
    exact Or.inl ⟨by simp only [eval, z]; rfl, I'⟩
  · exact Or.inr ⟨by simp only [eval, z, h0]; rfl, j, by omega, by omega, by omega, I'⟩

/-- In two runs. -/
theorem dloop_relCT {step : Prog isa} {N : Nat} {I : Nat → State → Prop} (hN : 0 < N)
    (h : ∀ j < N, RelCT isa (fun s t => I (j + 1) s ∧ I (j + 1) t) step
      (fun s t => (I j s ∧ s.zf = some (decide (j = 0))) ∧ I j t ∧ t.zf = some (decide (j = 0)))) :
    RelCT isa (fun s t => I N s ∧ I N t) (.loop step .ne) (fun s t => I 0 s ∧ I 0 t) := by
  let R := fun (j : Nat) (s t : State) => 1 ≤ j ∧ j ≤ N ∧ I j s ∧ I j t
  have hs : ∀ j, RelCT isa (R j) step (fun s t => eval .ne s = eval .ne t ∧ (eval .ne s = some false → I 0 s ∧ I 0 t) ∧
      (eval .ne s = some true → ∃ n < j, R n s t)) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ N
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine (h i (by omega)).mono (P' := R (i + 1)) (fun _ _ h => h.2.2) ?_
      intro s t ⟨⟨is, sz⟩, it, tz⟩
      have se : eval .ne s = some (!decide (i = 0)) := by change s.zf.map (!·) = _; rw [sz]; rfl
      have te : eval .ne t = some (!decide (i = 0)) := by change t.zf.map (!·) = _; rw [tz]; rfl
      by_cases hz : i = 0
      · subst hz
        exact ⟨se.trans te.symm, fun _ => ⟨is, it⟩, fun e => by rw [se] at e; cases e⟩
      · refine ⟨se.trans te.symm, fun e => ?_, fun _ => ⟨i, by omega, by omega, by omega, is, it⟩⟩
        rw [se, decide_eq_false hz] at e; cases e
    · exact RelCT.of_false (fun _ _ h => hj ⟨h.1, h.2.1⟩)
  exact (RelCT.loop R hs N).mono (fun _ _ h => ⟨hN, Nat.le_refl N, h⟩) (fun _ _ h => h)

/-- A digit read, and what is done if it is not zero, in two runs. -/
theorem pass_relCT {rd bd : Prog isa} {I R F : State → Prop} (hr : RelCT isa (fun s t => I s ∧ I t) rd fun s t => R s ∧ R t)
    (hz : ∀ s t, R s → R t → s.zf = t.zf) (hb : RelCT isa (fun s t => R s ∧ R t) bd fun _ _ => True)
    (hw : ∀ s, I s → WP isa (.seq rd (.ite .e (.block []) bd)) s F) :
    RelCT isa (fun s t => I s ∧ I t) (.seq rd (.ite .e (.block []) bd)) fun s t => F s ∧ F t := by
  have tr : RelCT isa (fun s t => I s ∧ I t) (.seq rd (.ite .e (.block []) bd)) fun _ _ => True :=
    RelCT.seq hr (RelCT.ite (fun s t h => hz s t h.1 h.2) (RelCT.block_nil fun _ _ _ => trivial) (hb.mono (fun _ _ h => h.1) fun _ _ h => h))
  exact (tr.wp (fun s t h => ⟨hw s h.1, hw t h.2⟩)).mono (fun _ _ h => h) (fun _ _ h => h.2)

end VG.Proof.Fe48.X86_64
