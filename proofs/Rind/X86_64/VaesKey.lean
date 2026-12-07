module
public import Rind.X86_64.VaesKeyModel
public import Rind.X86_64.GhashAvx512
public import Rind.X86_64.GcmInitAvx512
@[expose] public section

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.simd rind.vale

/-!
# Binding the Rust VAES key table to both assembly initializers

The key argument consists of two native words, high first. `key` in the
assembly proofs decodes that order. The AVX2 initializer writes twelve
blocks and leaves the other four at their initial zero. The AVX-512
initializer writes all sixteen. The Rust model's view of these blocks
supplies the descending powers and the ascending PCLMULQDQ table.
-/

namespace rind.x86_64

open low.x86_64.aes_gcm_vaes
open gcm_init_avx2 (key pw_spec getLsbD_read)

private theorem read_halves (m : Mem) (a : Addr) :
    m.readW a 128 = m.readW (a + 8) 64 ++ m.readW a 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Mem.readW, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  rw [getLsbD_read _ _ _ _ (by omega)]
  by_cases h : i < 64
  · simp only [h, ite_true, decide_true, Bool.true_and]
    rw [getLsbD_read _ _ _ _ (by omega)]
  · simp only [h, ite_false, show i - 64 < 64 by omega, decide_true, Bool.true_and]
    rw [getLsbD_read _ _ _ _ (by omega), BitVec.add_assoc]
    have ha : (8 : BitVec 64) + BitVec.ofNat 64 ((i - 64) / 8) = BitVec.ofNat 64 (i / 8) := by
      bv_omega
    rw [ha, show (i - 64) % 8 = i % 8 by omega]

/-- Both initializers read the Rust key words in their high-first order. -/
theorem key_of_words (s : Rind.X86_64.State) (h : BitVec 128)
    (hh : s.vg.mem.readW (s.vg.gpr .rsi) 64 = hi h)
    (hl : s.vg.mem.readW (s.vg.gpr .rsi + 8) 64 = lo h) : key s = h := by
  rw [key, read_halves, hh, hl, swap, lo_append, hi_append]
  exact (BitVec.eq_extractLsb'_append_extractLsb' h 64 (by decide)).symm

/-- The AVX2 initializer produces every block of the Rust model's table. -/
theorem avx2_init_refines (s : Rind.X86_64.State) (h : U128)
    (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (pre : gcm_init_avx2.Pre s) (hk : key s = h.bv)
    (hz : ∀ i : Fin 16, 12 ≤ i.val →
      s.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 128 = 0) :
    ∃ trace out, Exec Rind.X86_64.isa Rind.X86_64.GcmInitAvx2.prog s trace out ∧
      ∀ i : Fin 16, out.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 128 =
        (VaesKernel.new h (.Avx2 t)).htable i := by
  obtain ⟨trace, out, e, post⟩ := gcm_init_avx2.gcm_init_vpclmulqdq_avx2_correct.1 s pre
  refine ⟨trace, out, e, ?_⟩
  have hp (i : Nat) (hi : i < 8) :
      out.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i)) 128 =
        gcm_init_avx2.pw h.bv (8 - i) := by
    apply toPoly_inj
    rw [post.pow _ hi, hk, pw_spec _ _ (by omega)]
  intro i
  change _ = avx2Block h.bv i
  by_cases hi : i.val < 8
  · rw [avx2Block, ite_eq_left hi, hp _ hi]
  by_cases hj : i.val < 12
  · let j := 2 * (i.val - 8)
    have hj₀ : j < 8 := by omega
    have hj₁ : j + 1 < 8 := by omega
    have hk' (k : Nat) (hki : k < 8) : gcm_init_avx2.karaBlock k < 8 := by
      interval_cases k <;> decide
    have a0 : BitVec.ofNat 64 (16 * i.val) = BitVec.ofNat 64 (128 + 8 * j) := by
      congr 1
      omega
    have a1 : BitVec.ofNat 64 (16 * i.val) + 8 = BitVec.ofNat 64 (128 + 8 * (j + 1)) := by
      bv_omega
    rw [avx2Block, ite_eq_right hi, ite_eq_left hj, read_halves, BitVec.add_assoc, a1, a0,
      post.kara _ hj₁, post.kara _ hj₀, hp _ (hk' _ hj₁), hp _ (hk' _ hj₀)]
    exact (BitVec.xor_append).symm
  · rw [avx2Block, ite_eq_right hi, ite_eq_right hj, ← hz i (by omega)]
    have hm : out.vg.mem.read (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 16 =
        s.vg.mem.read (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 16 := by
      apply rind.x86_64.asm.read_congr
      intro offset hoffset
      apply post.mem
      have hi₁₆ := i.isLt
      bv_omega
    unfold Mem.readW
    rw [hm]

/-- The AVX-512 initializer produces every block of the Rust model's table. -/
theorem avx512_init_refines (s : Rind.X86_64.State) (h : U128)
    (t : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (pre : gcm_init_avx512.Pre s) (hk : key s = h.bv) :
    ∃ trace out, Exec Rind.X86_64.isa Rind.X86_64.GcmInitAvx512.prog s trace out ∧
      ∀ i : Fin 16, out.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 128 =
        (VaesKernel.new h (.Avx512 t)).htable i := by
  obtain ⟨trace, out, e, post⟩ := gcm_init_avx512.gcm_init_vpclmulqdq_avx512_correct.1 s pre
  refine ⟨trace, out, e, ?_⟩
  intro i
  apply toPoly_inj
  change _ = toPoly (gcm_init_avx512.pz h.bv (16 - i.val))
  rw [post.pow _ i.isLt, hk, gcm_init_avx512.pz_spec _ _ (by have := i.isLt; omega)]

local notation "P" => Polynomial (ZMod 2)

/-- Powers in the view Rust takes of the initialized table. -/
def DescendingPowers (H : P) (n : Nat) (s : Slice (BitVec 128)) : Prop :=
  s.val.length = n ∧ ∀ i < n,
    toPoly s.val[i]! = shiftKey1 128 gf128ModulusLowTerms (gPower H (n - i))

theorem avx2_powers (h : U128) (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm) :
    ∃ s, VaesKernel.powers (VaesKernel.new h (.Avx2 t)) = ok s ∧ DescendingPowers (toPoly h.bv) 8 s := by
  refine ⟨_, rfl, by simp [VaesKernel.new], ?_⟩
  intro i hi
  change toPoly ((List.ofFn fun j : Fin 8 => avx2Block h.bv ⟨j.val, by omega⟩)[i]!) = _
  rw [getElem!_pos _ i (by simpa using hi), List.getElem_ofFn, avx2Block, ite_eq_left hi]
  exact pw_spec h.bv (8 - i) (by omega)

theorem avx512_powers (h : U128) (t : low.x86_64.cpu.HaveAvx512ForAesGcm) :
    ∃ s, VaesKernel.powers (VaesKernel.new h (.Avx512 t)) = ok s ∧ DescendingPowers (toPoly h.bv) 16 s := by
  refine ⟨_, rfl, by simp [VaesKernel.new], ?_⟩
  intro i hi
  change toPoly ((List.ofFn (avx512Block h.bv))[i]!) = _
  rw [getElem!_pos _ i (by simpa using hi), List.getElem_ofFn]
  exact gcm_init_avx512.pz_spec _ _ (by omega)

/-- The PCLMULQDQ table takes the lowest eight powers from either initializer. -/
theorem clmul_from_powers_spec (H : P) (n : Nat) (s : Slice (BitVec 128))
    (hw : low.x86_64.cpu.HaveAesHardware) (hn : 8 ≤ n) (hs : DescendingPowers H n s) :
    ∃ t, low.x86_64.ghash.ClmulTable.from_powers s hw = ok t ∧ TableFor H t := by
  obtain ⟨hlen, hp⟩ := hs
  refine ⟨_, rfl, ?_⟩
  intro i hi
  have hrev : i < s.val.reverse.length := by simp only [List.length_reverse, hlen]; omega
  have hidx : s.val.length - 1 - i < s.val.length := by omega
  let p := List.ofFn fun j : Fin 8 => s.val.reverse[j.val]!
  have hpi : i < p.length := by simpa [p] using hi
  change toPoly p[i]! = _ ∧ (p.map (fun x => swap x ^^^ x))[i]! = swap p[i]! ^^^ p[i]!
  constructor
  · rw [getElem!_pos _ i hpi]
    simp only [p, List.getElem_ofFn]
    rw [getElem!_pos _ i hrev, List.getElem_reverse, ← getElem!_pos s.val (s.val.length - 1 - i) hidx, hp _ (by omega)]
    have he : n - (s.val.length - 1 - i) = i + 1 := by rw [hlen]; omega
    rw [he]
  · rw [getElem!_pos _ i (by simpa using hpi), getElem!_pos _ i hpi, List.getElem_map]

/-- The AVX-512 constructor supplies both tables used by rind's fallback paths. -/
theorem avx512_new_tables (h : U128) (hw : low.x86_64.cpu.HaveAesHardware)
    (token : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (zen5 : Bool) (vg : Option low.x86_64.aes_gcm_vg.LazyVgKey)
    (hzen : low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5 token = ok zen5)
    (hvg : core.bool.Bool.then
      low.x86_64.ghash.GhashTableAvx512.new.closure.Insts.CoreOpsFunctionFnOnceTupleLazyVgKey
      zen5 token = ok vg) :
    ∃ t, low.x86_64.ghash.GhashTableAvx512.new h hw token = ok t ∧
      Avx512Powers (toPoly h.bv) t ∧ TableFor (toPoly h.bv) t.clmul ∧
      t.zen5 = zen5 ∧ t.vg = vg ∧ t.vaes = VaesKernel.new h (.Avx512 token) := by
  obtain ⟨s, hp, hs⟩ := avx512_powers h token
  obtain ⟨clmul, hc, htable⟩ := clmul_from_powers_spec _ _ _ hw (by decide) hs
  refine ⟨{ clmul, vaes := VaesKernel.new h (.Avx512 token), vg, zen5, token }, ?_, ⟨s, hp, hs⟩, htable, rfl, rfl,
    rfl⟩
  simp only [low.x86_64.ghash.GhashTableAvx512.new, VaesKernel.avx512, bind_ok, hp, hc, hzen, hvg]

/-- The AVX2 constructor supplies the PCLMULQDQ powers and the key layout
Vale requires for short opens. -/
theorem avx2_new_tables (h : U128) (hw : low.x86_64.cpu.HaveAesHardware)
    (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm) (movbe : low.x86_64.cpu.HaveAvxMovbeForAesGcm)
    (hhw : low.x86_64.cpu.HaveAesHardware.check = ok (some hw))
    (h512 : low.x86_64.cpu.HaveAvx512ForAesGcm.check = ok none)
    (h2 : low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = ok (some token))
    (hm : low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe token = ok movbe) :
    ∃ t v, low.x86_64.ghash.GhashTable.new h = ok (.VaesAvx2 t (VaesKernel.new h (.Avx2 token)) v) ∧
      TableFor (toPoly h.bv) t ∧ hkeysReqsPub v.hkeys.val h.bv := by
  obtain ⟨s, hp, hs⟩ := avx2_powers h token
  obtain ⟨⟨p, px⟩, hc, htable⟩ := clmul_from_powers_spec _ _ _ hw (by decide) hs
  have he : p = Std.Array.make 8#usize (ghashPowers h.bv) (by simp [ghashPowers]) := by
    apply Std.Array.ext
    rw [Std.Array.make_val]
    apply List.ext_getElem (by simp [ghashPowers])
    intro i hi hj
    have hi8 : i < 8 := by simpa using hi
    rw [← getElem!_pos p.val i hi, ← getElem!_pos (ghashPowers h.bv) i hj]
    apply toPoly_inj
    exact (htable i hi8).1.trans (ghashPowers_spec h.bv i hi8).symm
  subst p
  let v : low.x86_64.aes_gcm_avx.AvxKernel :=
    { hkeys := Std.Array.make 8#usize (valeHkeys h.bv (ghashPowers h.bv)) (by simp [valeHkeys]), token := movbe }
  have hv : low.x86_64.aes_gcm_avx.AvxKernel.new _ h movbe = ok v :=
    kernel_new_eq h (ghashPowers h.bv) (by simp [ghashPowers]) px movbe
  refine ⟨_, v, ?_, htable, valeHkeys_spec h.bv⟩
  simp only [low.x86_64.ghash.GhashTable.new, hhw, h512, h2, VaesKernel.avx2, hp, hc, hm, bind_ok, hv]

end rind.x86_64
