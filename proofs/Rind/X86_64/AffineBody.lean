module
public import Rind.X86_64.AffineSetup
@[expose] public section

/-! The straight-line mixed addition between the masks and the selection.
Execution is total on all inputs. Interpreting the result requires reduced
Montgomery coordinates, just as in the Rust caller. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.spec

set_option maxHeartbeats 500000
set_option maxRecDepth 4000

def middle (adx : Bool) : List (Prog I) :=
  [.block diffX, subFromCall adx, .block (cubeZ adx), mulCall adx,
   .block (resultZ adx), mulCall adx, .block (scaleY adx), mulCall adx,
   .block diffY, subFromCall adx, .block (squareX adx), sqrCall adx,
   .block (squareY adx), sqrCall adx, .block (cubeX adx), mulCall adx,
   .block (scaleX adx), mulCall adx, .block twice, subCall adx,
   .block resultX, subFromCall adx, .block delta, subCall adx,
   .block (productY adx), mulCall adx, .block (productDelta adx), mulCall adx,
   .block resultY, subFromCall adx]

def compute (adx : Bool) (x y z u v : Words) : Words × Words × Words :=
  let mul := product adx
  let sq := Cross.output adx
  let zz := sq z
  let h := (mul u zz).sub x
  let zzz := mul z zz
  let r := (mul v zzz).sub y
  let hh := sq h
  let hhh := mul hh h
  let w := mul x hh
  let rx := ((sq r).sub w.double).sub hhh
  (rx, (mul r (w.sub rx)).sub (mul y hhh), mul z h)

def initial (adx : Bool) (v : Slots) :=
  let zz := Cross.output adx (v 12)
  put (put v 1 zz) 0 (product adx (v 13) zz)

def coords (v : Slots) := (v 7, v 8, v 9)

theorem middle_ok (adx : Bool) {c : Context} {s : S} (v : Slots)
    (h : Active c (initial adx v) false s) (tab : Table c)
    (px : prepared s (initial adx v 0)) :
    ∃ t w, Steps s t (middle adx) ∧ Active c w false t ∧ t.vg.xmm = s.vg.xmm ∧
      coords w = compute adx (v 10) (v 11) (v 12) (v 13) (v 14) ∧
      w 10 = v 10 ∧ w 11 = v 11 ∧ w 12 = v 12 ∧ w 13 = v 13 ∧ w 14 = v 14 := by
  obtain ⟨_,e1,h1,x1,_⟩ := diff_site adx h px .h
  obtain ⟨_,e2,h2,x2,_⟩ := mul_site adx h1 tab .cube
  obtain ⟨_,e3,h3,x3,_⟩ := mul_site adx h2 tab .z
  obtain ⟨_,e4,h4,x4,p4⟩ := mul_site adx h3 tab .y
  obtain ⟨_,e5,h5,x5,_⟩ := diff_site adx h4 p4 .r
  obtain ⟨_,e6,h6,x6⟩ := sqr_site adx h5 tab .x
  obtain ⟨_,e7,h7,x7⟩ := sqr_site adx h6 tab .y
  obtain ⟨_,e8,h8,x8,_⟩ := mul_site adx h7 tab .hhh
  obtain ⟨_,e9,h9,x9,p9⟩ := mul_site adx h8 tab .w
  obtain ⟨_,e10,h10,x10,p10⟩ := twice_site adx h9 p9
  obtain ⟨_,e11,h11,x11,p11⟩ := diff_site adx h10 p10 .x
  obtain ⟨_,e12,h12,x12⟩ := delta_site adx h11 tab p11
  obtain ⟨_,e13,h13,x13,p13⟩ := mul_site adx h12 tab .diff
  obtain ⟨t,e14,h14,x14,_⟩ := diff_site adx h13 p13 .y
  refine ⟨t,_,?_,h14,?_,?_⟩
  · intro p u run
    exact e1 <| e2 <| e3 <| e4 <| e5 <| e6 <| e7 <| e8 <| e9 <| e10 <| e11 <| e12 <| e13 <| e14 run
  · rw [x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1]
  · simp only [coords, compute, initial, put, Nat.reduceEqDiff, ↓reduceIte, and_self]

def Encodes (x : Words) (a : F) := x.val = enc a

namespace Encodes
variable {x y : Words} {a b : F}

theorem lt (h : Encodes x a) : x.val < p256 := by rw [show x.val = enc a from h]; exact enc_lt _

theorem mul (h : Encodes x a) (k : Encodes y b) (adx : Bool) : Encodes (product adx x y) (a*b) := by
  have r := Row.product_val adx x y h.lt k.lt
  rw [show x.val = enc a from h, show y.val = enc b from k, enc_mul] at r
  exact r

theorem sq (h : Encodes x a) (adx : Bool) : Encodes (Cross.output adx x) (a^2) := by
  have r := Cross.output_val adx x h.lt
  rw [show x.val = enc a from h, enc_mul, ← pow_two] at r
  exact r

theorem sub (h : Encodes x a) (k : Encodes y b) : Encodes (x.sub y) (a-b) := by
  have r := x.sub_val y h.lt k.lt
  rw [show x.val = enc a from h, show y.val = enc b from k, enc_sub] at r
  exact r

theorem double (h : Encodes x a) : Encodes x.double (2*a) := by
  have r := x.double_val h.lt
  rw [show x.val = enc a from h, enc_double] at r
  exact r

end Encodes

def values (p : Words × Words × Words) := (p.1.val, p.2.1.val, p.2.2.val)

theorem compute_val (adx : Bool) {x y z u v : Words} {a : XYZ} {b d : F}
    (hx : Encodes x a.x) (hy : Encodes y a.y) (hz : Encodes z a.z) (hu : Encodes u b) (hv : Encodes v d) :
    values (compute adx x y z u v) = encode (body a b d) := by
  have zz := hz.sq adx
  have h := (hu.mul zz adx).sub hx
  have r := (hv.mul (hz.mul zz adx) adx).sub hy
  have hh := h.sq adx
  have hhh := hh.mul h adx
  have w := hx.mul hh adx
  have rx := ((r.sq adx).sub w.double).sub hhh
  simp only [values, compute, encode, body, Prod.mk.injEq]
  exact ⟨rx, (r.mul (w.sub rx) adx).sub (hy.mul hhh adx), hz.mul h adx⟩

end rind.x86_64.affine
