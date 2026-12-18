module
public import Rind.Curve448Clamp
public import Rind.Loop
public import Rind.Der.Keys
public import Rind.PanicFree
import all Aeneas.Std.Core.Cmp
public import Rind.Curve448Base
public import Rind.X86_64.Curve448Points
public import Rind.X86_64.Dispatch
public import Rind.X86_64.CtEqual
public import Rind.X86_64.S2nBignum
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curves
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

namespace rind.x86_64
namespace X448

open rind.x86_64.curve448 rind.x86_64.curve448.Field
open rind.x86_64.p448.low.p448

private def flag (b : Bool) : U8 := if b then 1#u8 else 0#u8

private theorem swap (a b : Field) (c : Bool) :
    mid.x448.swap_if a b (flag c) ⦃ r => r = if c then (b, a) else (a, b) ⦄ := by
  unfold mid.x448.swap_if
  have hc : (flag c).val ≤ 1 := by cases c <;> decide
  step with Field.select_spec a b _ hc as ⟨x, hx⟩
  step with Field.select_spec b a _ hc as ⟨y, hy⟩
  cases c <;> simp [hx, hy, flag]

private abbrev State := Field × Field × Field × Field × U8
private abbrev Bits := core.iter.adapters.rev.Rev (core.ops.range.Range I32)
private abbrev Bytes := core.iter.adapters.rev.Rev (core.slice.iter.Iter U8)

/-- Finishing the remaining bits from this state gives the original answer.
At the last bit the stored swap flag is necessarily zero. -/
private def Inv (u : Field) (k : Nat) (answer : ZMod p448) (n : Nat) (s : State) : Prop :=
  let (x, z, y, w, sw) := s
  FeTight x ∧ FeTight z ∧ FeTight y ∧ FeTight w ∧
    ∃ b, sw = flag b ∧ (n = 0 → b = false) ∧
      x448LadderLoop (feVal u) k n (feVal x) (feVal z) (feVal y) (feVal w) b = answer

private theorem bit_step (u : Field) (hu : FeTight u) (k : Nat) (ans : ZMod p448)
    (low : k.testBit 0 = false) (n : Nat) (byte : U8) (it next : Bits) (i : I32)
    (hit : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) it = ok (some i, next))
    (hs : (do let v ← Shared0U8.Insts.CoreOpsBitShrI32U8.shr byte i
              ok (v &&& 1#u8)) = ok (flag (k.testBit n)))
    (x z y w : Field) (sw : U8) (h : Inv u k ans (n+1) (x,z,y,w,sw)) :
    mid.x448.PrivateKey.multiply_loop0_loop0.body u byte it x z y w sw ⦃ r =>
      ∃ s, r = .cont (next, s) ∧ Inv u k ans n s ⦄ := by
  obtain ⟨hx,hz,hy,hw,b,rfl,_,hans⟩ := h
  cases hr : Shared0U8.Insts.CoreOpsBitShrI32U8.shr byte i with
  | div => simp [hr] at hs
  | vis e f => simp [hr] at hs
  | ret v =>
    have hb : v &&& 1#u8 = flag (k.testBit n) := by simpa [hr] using hs
    have hxor : flag b ^^^ flag (k.testBit n) = flag (xor b (k.testBit n)) := by
      cases b <;> cases k.testBit n <;> decide
    unfold mid.x448.PrivateKey.multiply_loop0_loop0.body
    simp only [hit, bind_ok, lift]
    change Shared0U8.Insts.CoreOpsBitShrI32U8.shr byte i = ok v at hr
    have hshr : Shared0U8.Insts.CoreOpsBitShrI32U8.shr byte i ⦃ r => r = v ⦄ := by simp [hr]
    step with hshr as ⟨v', hv'⟩
    simp only [hv', hb, hxor]
    step with swap x y (xor b (k.testBit n)) as ⟨x1,y1,hxy⟩
    step with swap z w (xor b (k.testBit n)) as ⟨z1,w1,hzw⟩
    have ht : FeTight x1 ∧ FeTight z1 ∧ FeTight y1 ∧ FeTight w1 := by
      split at hxy <;> simp_all only [↓reduceIte, Prod.mk.injEq] <;> grind
    obtain ⟨hx1,hz1,hy1,hw1⟩ := ht
    step with Field.add_spec x1 z1 hx1 hz1 as ⟨a,ha,va⟩
    step with Loose.square_spec a ha as ⟨aa,haa,vaa⟩
    step with Field.sub_spec x1 z1 hx1 hz1 as ⟨d,hd,vd⟩
    step with Loose.square_spec d hd as ⟨dd,hdd,vdd⟩
    step with Field.sub_spec aa dd haa hdd as ⟨e,he,ve⟩
    step with Field.sub_spec y1 w1 hy1 hw1 as ⟨f,hf,vf⟩
    step with Loose.mul_spec f a hf ha as ⟨da,hda,vda⟩
    step with Field.add_spec y1 w1 hy1 hw1 as ⟨g,hg,vg⟩
    step with Loose.mul_spec g d hg hd as ⟨cb,hcb,vcb⟩
    step with Field.add_spec da cb hda hcb as ⟨p,hp,vp⟩
    step with Loose.square_spec p hp as ⟨y2,hy2,vy2⟩
    step with Field.sub_spec da cb hda hcb as ⟨q,hq,vq⟩
    step with Loose.square_spec q hq as ⟨qq,hqq,vqq⟩
    step with Field.mul_spec u qq hu hqq as ⟨w2,hw2,vw2⟩
    step with Field.mul_spec aa dd haa hdd as ⟨x2,hx2,vx2⟩
    step with Field.add_a24_spec aa e haa he as ⟨r,hr',vr⟩
    step with Loose.mul_spec e r he hr' as ⟨z2,hz2,vz2⟩
    refine ⟨_, rfl, hx2,hz2,hy2,hw2,_,rfl,fun hn => hn ▸ low, ?_⟩
    rw [x448LadderLoop] at hans
    cases hc : xor b (k.testBit n) <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hxy hzw hans <;>
      simpa only [vx2,vz2,vy2,vw2,vqq,vr,vp,vq,vda,vcb,vf,vg,ve,vaa,vdd,va,vd,
        hxy.1,hxy.2,hzw.1,hzw.2,x448Step,pow_two] using hans

private abbrev bitIter (n : Nat) (hn : n ≤ 8) : Bits :=
  ⟨⟨0#i32, IScalar.ofIntCore n (by simp [IScalarTy.numBits]; omega)⟩⟩

private theorem next_bit (i : Nat) (hi : i < 8) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) (bitIter (i+1) hi) =
      ok (some (bitIter i (by omega)).iter.end, bitIter i (by omega)) := by
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepI32, core.iter.range.IScalarStep, core.iter.range.IScalarStep.backward_checked,
    liftFun2, core.cmp.impls.PartialOrdI32.lt, bitIter]

private theorem read_bit (byte : U8) (i : Nat) (hi : i < 8) :
    (do let v ← Shared0U8.Insts.CoreOpsBitShrI32U8.shr byte (bitIter i (by omega)).iter.end
        ok (v &&& 1#u8)) = ok (flag (byte.val.testBit i)) := by
  have hv : (bitIter i (by omega)).iter.end.val = i := by simp
  simp only [Shared0U8.Insts.CoreOpsBitShrI32U8.shr, HShiftRight.hShiftRight,
    UScalar.shiftRight_IScalar, hv, Int.natCast_nonneg, ↓reduceIte, IScalar.toNat,
    Int.toNat_natCast, UScalar.shiftRight, UScalarTy.numBits, hi, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  change (byte.bv >>> i).toNat &&& 1 = (flag (byte.val.testBit i)).val
  rw [BitVec.toNat_ushiftRight, Nat.and_one_is_mod]
  change (byte.val >>> i) % 2 = _
  simp only [flag, Nat.testBit]
  split <;> simp_all

private theorem byte_loop (u : Field) (hu : FeTight u) (k : Nat) (ans : ZMod p448)
    (low : k.testBit 0 = false) (n : Nat) (byte : U8)
    (hbyte : ∀ i < 8, byte.val.testBit i = k.testBit (n+i))
    (x z y w : Field) (sw : U8) (h : Inv u k ans (n+8) (x,z,y,w,sw)) :
    mid.x448.PrivateKey.multiply_loop0_loop0 (bitIter 8 (by decide)) u x z y w sw byte
      ⦃ s => Inv u k ans n s ⦄ := by
  unfold mid.x448.PrivateKey.multiply_loop0_loop0
  apply loop.spec_decr_nat (fun s => s.1.iter.end.val.toNat)
    (fun s => ∃ i, ∃ hi : i ≤ 8, s.1 = bitIter i hi ∧ Inv u k ans (n+i) s.2)
  · rintro ⟨it,x,z,y,w,sw⟩ ⟨i,hi,rfl,h⟩
    cases i with
    | zero =>
      unfold mid.x448.PrivateKey.multiply_loop0_loop0.body
      simpa [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
        core.iter.range.StepI32, core.iter.range.IScalarStep, core.iter.range.IScalarStep.backward_checked,
        liftFun2, core.cmp.impls.PartialOrdI32.lt, bitIter] using h
    | succ i =>
      have hs := read_bit byte i hi
      rw [hbyte i hi] at hs
      apply WP.spec_mono (bit_step u hu k ans low (n+i) byte _ _ _ (next_bit i hi) hs x z y w sw h)
      rintro _ ⟨s,rfl,hs⟩
      exact ⟨⟨i,by omega,rfl,hs⟩,by simp⟩
  · exact ⟨8,by decide,rfl,h⟩

private theorem ladder (u : Field) (hu : FeTight u) (k : Nat) (ans : ZMod p448)
    (low : k.testBit 0 = false) (bs : Slice U8) (hk : leNat bs.val = k)
    (x z y w : Field) (sw : U8) (h : Inv u k ans (8 * bs.length) (x,z,y,w,sw)) :
    mid.x448.PrivateKey.multiply_loop0 ⟨⟨bs,0⟩⟩ u x z y w sw ⦃ a b =>
      FeTight a ∧ FeTight b ∧ feVal a * (feVal b)⁻¹ = ans ⦄ := by
  unfold mid.x448.PrivateKey.multiply_loop0
  apply loop.spec_decr_nat (fun s => s.1.iter.slice.val.length)
    (fun s => s.1.iter.i = 0 ∧ s.1.iter.slice.val <+: bs.val ∧
      Inv u k ans (8 * s.1.iter.slice.val.length) s.2)
  · rintro ⟨⟨⟨sl,j⟩⟩,x,z,y,w,sw⟩ ⟨hj,hpre,h⟩
    simp only at hj hpre h ⊢
    subst j
    unfold mid.x448.PrivateKey.multiply_loop0.body
    simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next_back]
    by_cases hl : 0 < sl.val.length
    · simp only [hl, ↓reduceDIte, bind_ok, core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default]
      let n := sl.val.length - 1
      have hn : n < sl.val.length := by unfold n; omega
      have hb : ∀ i < 8, sl[n].val.testBit i = k.testBit (8*n+i) := by
        intro i hi
        rw [← hk, rind.Loop.leNat_testBit, show (8*n+i)/8 = n by omega,
          show (8*n+i)%8 = i by omega, getElem!_pos _ _ (by have := hpre.length_le; omega),
          ← hpre.getElem hn, Slice.getElem_Nat_eq _ _ hn]
      rw [show 8 * sl.val.length = 8*n+8 by omega] at h
      have loop_spec := byte_loop u hu k ans low (8*n) _ hb x z y w sw h
      change mid.x448.PrivateKey.multiply_loop0_loop0 ⟨⟨0#i32, 8#i32⟩⟩ u x z y w sw sl[n]
        ⦃ s => Inv u k ans (8*n) s ⦄ at loop_spec
      step with loop_spec as ⟨a,b,c,d,t,hs⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Slice.from_val]
        exact (List.take_prefix _ _).trans hpre
      · simpa [Slice.from_val, n] using hs
      · simp [Slice.from_val]; omega
    · have hz : sl.val.length = 0 := by omega
      rw [hz, Nat.mul_zero] at h
      obtain ⟨hx,hz',_,_,b,_,hb,hans⟩ := h
      rw [hb rfl, x448LadderLoop] at hans
      simp [hl, hx, hz']
      exact hans
  · exact ⟨rfl,List.prefix_refl _,h⟩

private theorem clamped_spec (k : mid.x448.PrivateKey) :
    mid.x448.PrivateKey.clamped k ⦃ b => leNat b.val = curve448Clamp (leNat k.val) ⦄ := by
  unfold mid.x448.PrivateKey.clamped
  simp only [lift]
  step as ⟨i,hi⟩
  step as ⟨a,ha⟩
  step as ⟨j,hj⟩
  step as ⟨b,hb⟩
  have hk : k.val.length = 56 := k.property
  have h0 : i = k.val[0]! := by rw [hi, ← getElem!_pos k.val 0 (by omega)]
  have h55 : j = k.val[55]! := by
    rw [hj, ← getElem!_pos a.val 55 (by rw [a.property]; scalar_tac), ha, Std.Array.set_val_eq,
        getElem!_pos _ 55 (by simp [hk]), List.getElem_set_ne (by scalar_tac),
        ← getElem!_pos k.val 55 (by omega)]
  rw [hb, Std.Array.set_val_eq, ha, Std.Array.set_val_eq, h0, h55,
        show (0#usize).val = 0 by rfl, show (55#usize).val = 55 by rfl, clamp_bytes56_leNat]

@[step]
theorem multiply_spec (k : mid.x448.PrivateKey) (u : Field) (hu : FeTight u) :
    mid.x448.PrivateKey.multiply k u ⦃ r =>
      leNat r.val = rfcx448 (leNat k.val) (feVal u).val ⦄ := by
  unfold mid.x448.PrivateKey.multiply
  step with clamped_spec k as ⟨b,hc⟩
  step with Field.small_spec 1#u16 as ⟨one,ht,ho⟩
  simp only [Nat.cast_one] at ho
  let c := curve448Clamp (leNat k.val)
  let ans := x448LadderLoop (feVal u) c 448 1 0 (feVal u) 1 false
  have hinit : Inv u c ans (8 * b.to_slice.length)
      (one,fiat_p448_tight_field_element.ZERO,u,one,0#u8) := by
    refine ⟨ht,feTight_ZERO,hu,ht,false,rfl,fun _ => rfl,?_⟩
    rw [ho, feVal_ZERO, show b.to_slice.length = 56 by simp]
  simp only [lift, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  step with ladder u hu c ans (curve448Clamp_low_bit _) b.to_slice (by simpa using hc)
    _ _ _ _ _ hinit as ⟨x,z,hx,hz,hans⟩
  step with Field.invert_spec z hz as ⟨iz,hiz,viz⟩
  step with Field.mul_spec x iz hx hiz as ⟨p,hp,vp⟩
  step with Field.encode_spec p hp as ⟨r,_,vr,hr⟩
  rw [vp,viz,hans] at vr
  rw [rfcx448, ZMod.natCast_zmod_val, ← vr,
      ZMod.val_natCast, Nat.mod_eq_of_lt hr]

/-- The cached field element represents the original RFC 7748 bytes. -/
def Cached (pk : mid.x448.PublicKey) : Prop :=
  FeTight pk.u ∧ feVal pk.u = (leNat pk.bytes.val : ZMod p448)

theorem from_array_spec (h : Runs) (bytes : Std.Array U8 56#usize) :
    mid.x448.PublicKey.from_array bytes ⦃ pk => pk.bytes = bytes ∧ Cached pk ⦄ := by
  unfold mid.x448.PublicKey.from_array
  step with new_public_spec h
  step with Field.decode_spec bytes as ⟨u, hu, hv⟩
  refine ⟨rfl, ?_⟩
  exact ⟨hu, hv⟩

@[step]
theorem diffie_hellman_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (k : mid.x448.PrivateKey) (peer : mid.x448.PublicKey) (hc : Cached peer) :
    mid.x448.PrivateKey.diffie_hellman k peer ⦃ r =>
      if rfcx448 (leNat k.val) (leNat peer.bytes.val) = 0 then r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok s ∧ leNat s.val = rfcx448 (leNat k.val) (leNat peer.bytes.val) ⦄ := by
  unfold mid.x448.PrivateKey.diffie_hellman
  step with new_secret_spec h
  obtain ⟨hu, vu⟩ := hc
  step with multiply_spec k peer.u hu as ⟨s,hs⟩
  simp only [vu,rfcx448,ZMod.natCast_zmod_val] at hs
  simp only [lift, bind_ok]
  step with ct_equal_spec held s.to_slice (Array.repeat 56#usize 0#u8).to_slice as ⟨eq,he⟩
  have hz : leNat (Array.repeat 56#usize 0#u8).val = 0 := rind.spec.curve448.leNat_replicate_zero 56
  have iffzero : s.val = (Array.repeat 56#usize 0#u8).val ↔ leNat s.val = 0 :=
    ⟨fun e => e ▸ hz, fun e => leNat_inj _ _ (by simp) (e.trans hz.symm)⟩
  simp only [he, Array.val_to_slice, decide_eq_true_eq, iffzero, rfcx448, ← hs]
  split <;> simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]

@[step]
theorem try_from_slice_spec (h : Runs) (b : Slice U8) :
    mid.x448.PublicKey.try_from_slice b ⦃ r =>
      if b.length = 56 then ∃ k, r = .Ok k ∧ Cached k ∧ leNat k.bytes.val = leNat b.val
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold mid.x448.PublicKey.try_from_slice
  step with core.array.TryFromArrayCopySlice.try_from.step 56#usize core.marker.CopyU8 b as ⟨r, hr⟩
  cases r with
  | Ok a =>
    have hv : a.val = b.val := hr.1
    have hl : b.length = 56 := by rw [Slice.length, ← hv]; exact a.property
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hl, ↓reduceIte, bind_ok]
    step with from_array_spec h a as ⟨pk, hb, hc⟩
    exact ⟨pk, rfl, hc, by rw [hb, hv]⟩
  | Err e =>
    have hl : b.length ≠ 56 := hr
    simp [hl, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      mid.x448.PublicKey.try_from_slice.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]

@[step]
theorem from_bytes_spec (h : Runs) (b : Slice U8) :
    mid.x448.PrivateKey.from_bytes b ⦃ r =>
      if b.length = 56 then ∃ k, r = .Ok k ∧ leNat k.val = leNat b.val
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold mid.x448.PrivateKey.from_bytes
  step with new_secret_spec h
  step with core.array.TryFromArrayCopySlice.try_from.step 56#usize core.marker.CopyU8 b as ⟨r, hr⟩
  cases r with
  | Ok a =>
    have hv : a.val = b.val := hr.1
    have hl : b.length = 56 := by rw [Slice.length, ← hv]; exact a.property
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hl, hv, low.ct.into_secret]
  | Err e =>
    have hl : b.length ≠ 56 := hr
    simp [hl, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      mid.x448.PrivateKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]

@[step]
theorem public_key_spec (h : Runs) (k : mid.x448.PrivateKey) :
    mid.x448.PrivateKey.public_key k ⦃ pk => leNat pk.bytes.val = rfcx448 (leNat k.val) 5 ⦄ := by
  unfold mid.x448.PrivateKey.public_key low.ct.into_public
  step with new_secret_spec h
  step with clamped_spec k as ⟨s,hs⟩
  step with curve448.Points.x448_base_mul_spec s as ⟨x,y,z,hpoint⟩
  obtain ⟨hx,hy,_,hz,hxv,hyv⟩ := hpoint
  step with Field.invert_spec x hx as ⟨ix,hix,vix⟩
  step with Field.mul_spec y ix hy hix as ⟨q,hq,vq⟩
  step with Field.loose_spec q hq as ⟨l,hl,ht⟩
  step with Loose.square_spec l ht as ⟨u,hu,vu⟩
  step with Field.encode_spec u hu as ⟨pk,_,vp,hp⟩
  step with from_array_spec h pk as ⟨key, hb, _⟩
  rw [hb]
  rw [vu, hl, vq, vix, ← div_eq_mul_inv, ← sq] at vp
  rw [rind.curve448_group.x448_base, ← hs, ← hxv, ← hyv, div_div_div_cancel_right₀ hz,
    ← vp, ZMod.val_natCast, Nat.mod_eq_of_lt hp]

@[step]
theorem as_bytes_spec (pk : mid.x448.PublicKey) :
    mid.x448.PublicKey.as_bytes pk ⦃ b => leNat b.val = leNat pk.bytes.val ⦄ := by
  exact (WP.spec_ok _).mpr rfl

abbrev x448Base (d : Nat) := rfcx448 d 5

theorem encode_public_spec (h : Runs) (k : mid.x448.PrivateKey) (algorithm : high.agreement.Algorithm) :
    high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        b.length = 56 ∧ leNat b.val = x448Base (leNat k.val) ⦄ ⦄ := by
  unfold high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref low.generic.zeroise.ZeroableRef.new
  step as ⟨pk, hpk⟩
  step as ⟨a, ha⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 56 := by simp
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x, hx⟩
  step as ⟨b, hb, hbl⟩
  have ha56 : (a.val).length = 56 := a.property
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  refine ⟨by rw [hbl, hlen], ?_⟩
  have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by omega)
  rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
  simp only [ha56, Nat.zero_add, List.take_zero, List.nil_append] at this
  simp only [List.drop_zero, Nat.sub_zero, this, ha, hpk]

def Peer (peer : high.agreement.PublicKey) (u : Nat) : Prop :=
  ∃ pk, peer.point = .X448 pk ∧ Cached pk ∧ leNat pk.bytes.val = u

theorem agree_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (k : mid.x448.PrivateKey)
    (peer : high.agreement.PublicKey) (u : Nat) (hp : Peer peer u) :
    high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      if rfcx448 (leNat k.val) u = 0 then r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok (.X448 s) ∧ leNat s.val = rfcx448 (leNat k.val) u ⦄ := by
  obtain ⟨pk, he, hc, rfl⟩ := hp
  unfold high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.agree
  simp only [he, core.result.Result.Insts.CoreOpsTry.branch]
  step with diffie_hellman_spec h held k pk hc as ⟨r, hr⟩
  split_ifs at hr ⊢
  · subst hr; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨sec, rfl, hs⟩ := hr
    simp [hs]

theorem random_spec (h : Runs) (r : core.result.Result Unit getrandom.error.Error)
    (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 56#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.random ⦃ key =>
      match (generalizing := false) r with
      | .Ok _ => ∃ k, key = core.result.Result.Ok k ∧ leNat k.val = leNat out.val
      | .Err _ => key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  have hout : out.length = 56 := getrandom.fill_length hfill
  unfold high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.random mid.x448.PrivateKey.new_random
    mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill low.ct.into_secret
  rcases r with _ | e <;> simp only [Array.to_slice_mut, lift] <;> step <;> rw [hfill]
  · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
    have hfrom : ((Array.repeat 56#usize 0#u8).from_slice out).val = out.val := by
      simp [Array.from_slice, hout]
    simp [hfrom]
  · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem load_scalar_spec (h : Runs) (algorithm : high.agreement.Algorithm) (b : Slice U8) :
    high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Scalar b) ⦃ r =>
      if b.length = 56 then ∃ k pk, r = .Ok (k, pk) ∧ leNat k.val = leNat b.val ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
          b.length = 56 ∧ leNat b.val = x448Base (leNat k.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.load
  step with from_bytes_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, rfl, hk⟩ := hr
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    simp only
    step with encode_public_spec h k algorithm as ⟨pk, hpk⟩
    exact ⟨k, pk, rfl, hk, hpk⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- RFC 8410, including the optional RFC 5958 public-key check. -/
private theorem load_pkcs8_spec (h : Runs) (der : Slice U8) :
    high.agreement.x448_from_pkcs8 .X448 der ⦃ _ => True ⦄ := by
  unfold high.agreement.x448_from_pkcs8 high.asn1.oid.id_X448 high.pkcs8.decode_curve
  step with new_secret_spec h
  step with rind.der.id_X448_spec as ⟨o, _⟩
  step with rind.der.decode_curve_spec der _ as ⟨r⟩
  rcases r with ⟨scalar, pub⟩ | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    step with from_bytes_spec h scalar as ⟨r, _⟩
    rcases r with k | e
    · simp only [bind_ok]
      step with encode_public_spec h k .X448 as ⟨pk, hpk⟩
      cases pub with
      | none => simp
      | some bytes =>
        step with hpk as ⟨s, _⟩
        step with public_bytes_ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) rfl rfl bytes s as ⟨b, _⟩
        cases b <;> simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp [resultOfDer, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end X448
open X448

/-- `key` is an X448 key whose scalar is `d`, holding its public key: the
u-coordinate of `d` times the base point, as RFC 7748's 56 little-endian
bytes. -/
def x448Key (d : Nat) (key : high.agreement.PrivateKey) : Prop :=
  ∃ k : high.agreement.Keyed high.agreement.X448Curve mid.x448.PrivateKey, key.«private» = .X448 k ∧
    leNat k.key.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref key.«public» ⦃ b =>
      b.length = 56 ∧ leNat b.val = x448Base d ⦄

/-- A key and its public key, as `Keyed::private_key` keeps them, is an
`x448Key`. -/
theorem x448_private_key_spec (k : mid.x448.PrivateKey) (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      b.length = 56 ∧ leNat b.val = x448Base (leNat k.val) ⦄) :
    high.agreement.Keyed.private_key high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey k pk ⦃ key =>
      x448Key (leNat k.val) key ⦄ := by
  simp only [high.agreement.Keyed.private_key, high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.wrap,
    bind_ok, WP.spec_ok]
  exact ⟨{ key := k, ops := () }, rfl, rfl, hpk⟩

/-- A generated X448 key's scalar is the 56 bytes the random source drew,
read little-endian, and a failed draw is refused. The draw itself is outside
the functional spec. -/
theorem x448_generate (h : Runs) (r : core.result.Result Unit getrandom.error.Error)
    (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 56#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate high.agreement.X448 ⦃ key =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key', key = core.result.Result.Ok key' ∧ x448Key (leNat out.val) key'
      | .Err _ => key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.agreement.PrivateKey.generate high.agreement.X448 high.agreement.Algorithm.generate
    high.agreement.Keyed.generate
  step with random_spec h r out hfill as ⟨key, hkey⟩
  rcases r with _ | _ <;> simp only at hkey
  · obtain ⟨k, rfl, hk⟩ := hkey
    simp only
    step with encode_public_spec h k .X448 as ⟨pk, hpk⟩
    step with x448_private_key_spec k pk hpk as ⟨key', hkey'⟩
    exact ⟨key', rfl, hk ▸ hkey'⟩
  · simp [hkey]

/-- An X448 key loaded from its scalar is refused unless it is 56 bytes, and
otherwise is those bytes, read little-endian, as `x448_generate`'s is the
random source's. -/
theorem x448_from_scalar (h : Runs) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar high.agreement.X448 b ⦃ key =>
      if b.length = 56 then ∃ key', key = core.result.Result.Ok key' ∧ x448Key (leNat b.val) key'
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.X448 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  step with load_scalar_spec h .X448 b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, pk, rfl, hk, hpk⟩ := hr
    simp only
    step with x448_private_key_spec k pk hpk as ⟨key', hkey'⟩
    exact ⟨key', rfl, hk ▸ hkey'⟩
  · subst hr
    simp

theorem x448_from_scalar_panic_free (h : Runs) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar high.agreement.X448 b) :=
  .of_spec (x448_from_scalar h b)

theorem x448_pkcs8_panic_free (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.X448 der) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.agreement.PrivateKey.from_pkcs8 high.agreement.X448 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  apply WP.spec_bind (X448.load_pkcs8_spec h der)
  intro r _
  rcases r with ⟨k, pk⟩ | e <;> simp [high.agreement.Keyed.private_key,
    high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.wrap]

/-- An X448 key's public key: the u-coordinate of its scalar times the base
point, as RFC 7748's 56 little-endian bytes, which `x448_generate` and
`x448_from_scalar` show every key holds. -/
theorem x448_public_key (key : high.agreement.PrivateKey) (d : Nat) (hkey : x448Key d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      b.length = 56 ∧ leNat b.val = x448Base d ⦄ := by
  obtain ⟨_, _, _, hpk⟩ := hkey
  simpa [high.agreement.PrivateKey.public_key] using hpk

/-- X448 consumes the cached coordinate, rejecting all-zero output. -/
theorem x448_agree (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X448Curve mid.x448.PrivateKey) (hk : key.«private» = .X448 k)
    (peer : high.agreement.PublicKey) (u : Nat) (hp : X448.Peer peer u) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      if rfcx448 (leNat k.key.val) u = 0 then r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok (.X448 s) ∧ leNat s.val = rfcx448 (leNat k.key.val) u ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_spec h held k.key peer u hp as ⟨r, hr⟩
  split_ifs at hr ⊢ <;> first
    | (subst hr; simp)
    | (obtain ⟨s, rfl, hs⟩ := hr; simp [hs])

theorem x448_agree_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X448Curve mid.x448.PrivateKey) (hk : key.«private» = .X448 k)
    (peer : high.agreement.PublicKey) (u : Nat) (hp : X448.Peer peer u) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (x448_agree h held key k hk peer u hp)

/-- The shared secret's bytes are the ones `x448_agree` states. -/
theorem x448_shared_secret (s : mid.x448.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.X448 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

/-- Agreement result, including exact rejection causes, for the HPKE transcript. -/
def x448Agreement (d : Nat) (peer : List U8)
    (r : core.result.Result high.agreement.Secret error.Error) : Prop :=
  if peer.length = 56 then
    if rfcx448 d (leNat peer) = 0 then r = .Err (.KeyRejected .SmallOrder)
    else ∃ s, r = .Ok (.X448 s) ∧ leNat s.val = rfcx448 d (leNat peer)
  else r = .Err (.KeyRejected .WrongLength)

end rind.x86_64
