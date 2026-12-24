module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
public import Rind.Argon2.TraversalSpec
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.Loop

namespace Rind.Argon2
open rind.argon2 rind.argon2.low.generic.argon2

/-- RFC 9106 §3.4.1.2 increments word six, then applies G with a zero
block twice. The kernel is still a parameter of the memory model. -/
theorem next_addresses_spec (g : low.Argon2Kernel) (input : Argon2Block) :
    mid.argon2.next_addresses g input ⦃ addresses counted =>
      counted = input.set 6#usize (add input.val[6]! 1#u64) ∧
      addresses = low.argon2G g (Std.Array.repeat 128#usize 0#u64)
        (low.argon2G g (Std.Array.repeat 128#usize 0#u64) counted) ⦄ := by
  unfold mid.argon2.next_addresses
  step as ⟨word, hw⟩
  simp only [lift, bind_ok]
  step as ⟨updated, hu⟩
  simp only [low.generic.argon2.Argon2Kernel.g, g.correct, low.argon2G, Argon2Block.ZERO, bind_ok, WP.spec_ok]
  rw [hu, hw, ← getElem!_pos input.val]
  exact ⟨rfl, rfl⟩

abbrev Streams := Std.Array Argon2Block 4#usize

/-- Before word i, the counter is ceil(i/128). At a boundary the old
address block is dead, since the next access will generate a new one. -/
def Ready (geometry : mid.argon2.Geometry) (g : low.Argon2Kernel)
    (pass slice lane index : Nat) (input addresses : Argon2Block) : Prop :=
  input = addressInput geometry pass slice lane ((index + 127) / 128) ∧
    (index % 128 ≠ 0 →
      addresses = addressBlock (low.argon2G g) geometry pass slice lane (index / 128 + 1))

def InSync (geometry : mid.argon2.Geometry) (g : low.Argon2Kernel)
    (pass slice group stop cursor index : Nat) (inputs addresses : Streams) : Prop :=
  ∀ l, group ≤ l → l < stop →
    Ready geometry g pass slice l (if l < cursor then index + 1 else index)
      inputs.val[l - group]! addresses.val[l - group]!

private theorem advance (geometry : mid.argon2.Geometry) (g : low.Argon2Kernel)
    (pass slice lane n : Nat) :
    mid.argon2.next_addresses g (addressInput geometry pass slice lane n) ⦃ addresses input =>
      input = addressInput geometry pass slice lane (n + 1) ∧
      addresses = addressBlock (low.argon2G g) geometry pass slice lane (n + 1) ⦄ := by
  apply WP.spec_mono (next_addresses_spec g _)
  rintro ⟨a, x⟩ ⟨hx, ha⟩
  have h : add (asWord n) 1#u64 = asWord (n + 1) := by
    simp only [add, asWord, BitVec.ofNat_add]
    rfl
  have hi : x = addressInput geometry pass slice lane (n + 1) := by
    rw [hx]
    change (addressInput geometry pass slice lane n).set 6#usize (add (asWord n) 1#u64) = _
    rw [h]
    rfl
  exact ⟨hi, by rw [ha, hi]; rfl⟩

private theorem cast_word {ty : UScalarTy} (x : UScalar ty) :
    UScalar.cast .U64 x = asWord x.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

private def Starting (geometry : mid.argon2.Geometry) (g : low.Argon2Kernel)
    (pass slice group stop cursor first : Nat) (inputs addresses : Streams) : Prop :=
  ∀ l, group ≤ l → l < stop →
    if l < cursor then
      Ready geometry g pass slice l first inputs.val[l - group]! addresses.val[l - group]!
    else inputs.val[l - group]! = Argon2Block.ZERO

private theorem start_lane {geometry : mid.argon2.Geometry} {g : low.Argon2Kernel}
    {pass slice group stop cursor first : Nat} {inputs addresses : Streams}
    (h : Starting geometry g pass slice group stop cursor first inputs addresses)
    (hc : group ≤ cursor) {i : Usize} (hi : i.val = cursor - group) (hi4 : i.val < 4)
    (input : Argon2Block) (a : Streams)
    (ha : ∀ j, j ≠ i.val → a.val[j]! = addresses.val[j]!)
    (hr : Ready geometry g pass slice cursor first input a.val[i.val]!) :
    Starting geometry g pass slice group stop (cursor + 1) first (inputs.set i input) a := by
  intro l hl hlt
  rw [Array.set_val_eq]
  by_cases he : l = cursor
  · subst l
    rw [ite_eq_left (by omega), ← hi, getElem!_set_self _ _ _ (by simp; omega)]
    exact hr
  · rw [getElem!_set_ne _ _ _ _ (by omega), ha _ (by omega)]
    simpa only [show l < cursor + 1 ↔ l < cursor by omega] using h l hl hlt

/-- Initialization writes the six public words from the rounded geometry.
Slice zero also generates the first address block, since it skips two seeds. -/
theorem fill_streams_spec (geometry : mid.argon2.Geometry)
    (htotal : geometry.lanes.val * geometry.lane_len.val < wordBase)
    (g : low.Argon2Kernel) (pass : U32) (slice : Usize) (group stop : U32) (independent : Bool)
    (first : Usize) (hfirst : first.val < 128)
    (hgroup : group.val ≤ stop.val) (hwidth : stop.val ≤ group.val + 4) :
    let zero := Argon2Block.ZERO
    let empty := Std.Array.make 4#usize [zero, zero, zero, zero]
    mid.argon2.Geometry.fill_segments_loop0 ⟨group, stop⟩ geometry g pass slice group independent
      empty empty first ⦃ r => r.1 = geometry ∧ (independent = true →
        InSync geometry g pass.val slice.val group.val stop.val group.val first.val r.2.1 r.2.2) ⦄ := by
  intro zero empty
  unfold mid.argon2.Geometry.fill_segments_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => group.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧ x.1.end = stop ∧
      (independent = true → Starting geometry g pass.val slice.val group.val stop.val x.1.start.val
        first.val x.2.1 x.2.2))
  · rintro ⟨iter1, inputs1, addresses1⟩ ⟨h1, h2, h3, hinit⟩
    simp only at h1 h2 h3 hinit
    unfold mid.argon2.Geometry.fill_segments_loop0.body
    by_cases hlt : iter1.start.val < iter1.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec iter1 hlt as ⟨o, iter', ho, hs, he⟩
      subst ho
      simp only
      have he' : iter'.end.val = iter1.end.val := by rw [he]
      have hend : iter1.end.val = stop.val := by rw [h3]
      have hstop : iter'.end = stop := he.trans h3
      split
      · rename_i hind
        specialize hinit hind
        step as ⟨offset, hoffset⟩
        step as ⟨stream, hstream⟩
        have hidx : stream.val = iter1.start.val - group.val := by rw [hstream]; scalar_tac
        have hs4 : stream.val < 4 := by omega
        step with Array.index_mut_usize_spec inputs1 stream (by simp; omega)
          as ⟨input, back, hinput, hback⟩
        have hz : input = Argon2Block.ZERO := by
          rw [hinput, ← getElem!_pos inputs1.val, hidx]
          simpa using hinit iter1.start.val h1 (by omega)
        step as ⟨s, back1, _, hslen, hb⟩
        step as ⟨wpass, hp⟩
        step as ⟨wlane, hlane⟩
        step as ⟨wslice, hslice⟩
        step as ⟨lanes, hlanes⟩
        have hl : lanes.val = geometry.lanes.val := by rw [hlanes]; scalar_tac
        step as ⟨total, htotal'⟩
        step as ⟨wtotal, hm⟩
        step as ⟨wpasses, ht⟩
        step as ⟨wtype, hy⟩
        step as ⟨s1, hs1⟩
        step as ⟨s2, hs2⟩
        have hstart : back1 s2 = addressInput geometry pass.val slice.val iter1.start.val 0 := by
          apply Std.Array.ext
          rw [hb, hz, hs2, hs1, Array.val_to_slice, Array.make_val, hp, hlane, hslice, hm, ht, hy]
          simp only [cast_word, htotal', hl, mid.argon2.ARGON2ID, Argon2Block.ZERO]
          rfl
        split
        · rename_i hne
          have hn : first.val ≠ 0 := by scalar_tac
          step with Array.index_mut_usize_spec (back (back1 s2)) stream (by simp; omega)
            as ⟨input2, back2, hin, hb2⟩
          rw [hin, ← getElem!_pos (back (back1 s2)).val, hback, Array.set_val_eq,
            getElem!_set_self _ _ _ (by simp; omega), hstart]
          step with advance geometry g pass.val slice.val iter1.start.val 0
            as ⟨fresh, input3, hcount, ha⟩
          step with Array.update_spec addresses1 stream fresh (by simp; omega) as ⟨a, haup⟩
          refine ⟨by omega, by omega, hstop, ?_, by omega⟩
          intro _
          have hset : back2 input3 = inputs1.set stream input3 := by
            rw [hb2, hback]
            apply Std.Array.ext
            simp only [Array.set_val_eq, List.set_set]
          rw [hs, hset, haup]
          apply start_lane hinit h1 hidx hs4
          · intro j hj
            rw [Array.set_val_eq, getElem!_set_ne _ _ _ _ (Ne.symm hj)]
          · rw [Array.set_val_eq, getElem!_set_self _ _ _ (by simp; omega)]
            rw [Ready, show (first.val + 127) / 128 = 1 by omega, Nat.div_eq_of_lt hfirst]
            exact ⟨hcount, fun _ => ha⟩
        · rename_i heq
          have hf : first.val = 0 := by scalar_tac
          simp only [WP.spec_ok]
          refine ⟨by omega, by omega, hstop, ?_, by omega⟩
          intro _
          rw [hs, hback]
          exact start_lane hinit h1 hidx hs4 _ _ (fun _ _ => rfl) (by simp [Ready, hf, hstart])
      · rename_i hdep
        simp only [WP.spec_ok]
        exact ⟨by omega, by omega, hstop, fun h => False.elim (hdep h), by omega⟩
    · step with core.iter.range.IteratorRange.next_U32_none_spec iter1 (by omega) as ⟨o, iter', ho, _⟩
      subst ho
      simp only [WP.spec_ok]
      refine ⟨trivial, fun hind l hl hlt' => ?_⟩
      have he : iter1.end.val = stop.val := by rw [h3]
      simpa only [ite_eq_left (show l < iter1.start.val by omega), ite_eq_right (show ¬ l < group.val by omega)]
        using hinit hind l hl hlt'
  · refine ⟨le_rfl, hgroup, rfl, fun _ l hl hlt => ?_⟩
    rw [ite_eq_right (by simp; omega)]
    have hi : l - group.val < 4 := by omega
    generalize l - group.val = k at hi ⊢
    interval_cases k <;> rfl

/-- Refresh exactly at multiples of 128. Earlier lanes have consumed this
index and later lanes still have their previous counters and address blocks. -/
theorem refresh_spec {geometry : mid.argon2.Geometry} {g : low.Argon2Kernel}
    {pass slice group stop lane index : Nat} {inputs addresses : Streams}
    (h : InSync geometry g pass slice group stop lane index inputs addresses)
    (hg : group ≤ lane) (hl : lane < stop)
    {stream word : Usize} (hs : stream.val = lane - group) (hs4 : stream.val < 4)
    (hw : word.val = index % 128) :
    (if word = 0#usize then do
        let (input, back) ← inputs.index_mut_usize stream
        let (fresh, counted) ← mid.argon2.next_addresses g input
        let a ← addresses.update stream fresh
        ok (back counted, a)
      else ok (inputs, addresses)) ⦃ r =>
        InSync geometry g pass slice group stop (lane + 1) index r.1 r.2 ∧
        r.2.val[stream.val]! = addressBlock (low.argon2G g) geometry pass slice lane
          (index / 128 + 1) ⦄ := by
  have hr := h lane hg hl
  rw [ite_eq_right (by omega), ← hs] at hr
  obtain ⟨hin, haddr⟩ := hr
  have later (l : Nat) (hlg : group ≤ l) (hlt : l < stop) (hne : l ≠ lane) :
      Ready geometry g pass slice l (if l < lane + 1 then index + 1 else index)
        inputs.val[l - group]! addresses.val[l - group]! := by
    simpa only [show l < lane + 1 ↔ l < lane by omega] using h l hlg hlt
  have hc : (index + 1 + 127) / 128 = index / 128 + 1 := by omega
  split
  · rename_i he
    have hz : index % 128 = 0 := by rw [← hw, he]; rfl
    step with Array.index_mut_usize_spec inputs stream (by simp; omega) as ⟨input, back, hi, hb⟩
    rw [hi, ← getElem!_pos inputs.val, hin, show (index + 127) / 128 = index / 128 by omega]
    step with advance geometry g pass slice lane (index / 128) as ⟨fresh, counted, hcount, ha⟩
    step with Array.update_spec addresses stream fresh (by simp; omega) as ⟨a, hup⟩
    rw [hb, hup]
    constructor
    · intro l hlg hlt
      rw [Array.set_val_eq, Array.set_val_eq]
      by_cases heq : l = lane
      · subst l
        rw [← hs, getElem!_set_self _ _ _ (by simp; omega), getElem!_set_self _ _ _ (by simp; omega),
          ite_eq_left (by omega), Ready, hc]
        rw [show (index + 1) / 128 = index / 128 by omega]
        exact ⟨hcount, fun _ => ha⟩
      · rw [getElem!_set_ne _ _ _ _ (by omega), getElem!_set_ne _ _ _ _ (by omega)]
        exact later l hlg hlt heq
    · rw [Array.set_val_eq, getElem!_set_self _ _ _ (by simp; omega), ha]
  · rename_i he
    have hn : index % 128 ≠ 0 := fun h => he (UScalar.eq_of_val_eq (by rw [hw, h]; rfl))
    simp only [WP.spec_ok]
    refine ⟨fun l hlg hlt => ?_, haddr hn⟩
    by_cases heq : l = lane
    · subst l
      rw [ite_eq_left (by omega), ← hs, Ready, hc]
      refine ⟨by rwa [show (index + 127) / 128 = index / 128 + 1 by omega] at hin, fun h => ?_⟩
      rw [show (index + 1) / 128 = index / 128 by omega]
      exact haddr hn
    · exact later l hlg hlt heq

end Rind.Argon2
