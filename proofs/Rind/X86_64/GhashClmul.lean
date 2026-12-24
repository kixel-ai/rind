module
public import Rind.X86_64.Ghash
public import Rind.GhashSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# The key's powers in rind's PCLMULQDQ tables

`TableFor H t` says that `t` holds the powers H^8 to H which
`ghash::hash_blocks` multiplies by. One table does, `clmulPowers`, which
`ClmulTable::new` builds (`HashBlocksBridge`) and a VAES kernel's table
contains (`VaesKey`).
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.x86_64
open rind.x86_64.aes

/-- Powers of the GHASH key `H`, H^8 down to H, each shifted as Vale's
`shift_key_1` does. -/
def TableFor (H : P) (t : low.x86_64.ghash.Clmul) : Prop :=
  ∀ i < 8, toPoly (decodeKeyBlock t.val[7 - i]!) = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))

/-- `PSHUFB` by `BYTESWAP` reverses the bytes. -/
theorem shuffle_byteswap (v : BitVec 128) :
    core.core_arch.x86.ssse3._mm_shuffle_epi8 v 0x00010203_04050607_08090a0b_0c0d0e0f#128 =
      ok (reverseBytesQuad32 v) := by
  simp only [core.core_arch.x86.ssse3._mm_shuffle_epi8]
  congr 1

/-- `clmulPowers h` holds `h`'s powers. -/
theorem tableFor_clmulPowers (h : BitVec 128) : TableFor (toPoly h) (clmulPowers h) := by
  intro i hi
  have e : (ghashPowers h).reverse[7 - i]! = (ghashPowers h)[i]! := by
    interval_cases i <;> simp [ghashPowers]
  have hi' : 7 - i < (ghashPowers h).reverse.length := by simp [ghashPowers]; omega
  rw [clmulPowers, Std.Array.make_val, getElem!_pos _ _ (by simpa using hi'), List.getElem_map,
    decode_store, ← getElem!_pos (ghashPowers h).reverse (7 - i) hi', e]
  exact ghashPowers_spec h i hi

/-- The one table of `h`'s powers is `clmulPowers h`. -/
theorem tableFor_eq (h : BitVec 128) (t : low.x86_64.ghash.Clmul) (ht : TableFor (toPoly h) t) :
    t = clmulPowers h := by
  have hc := tableFor_clmulPowers h
  apply Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi8 : i < 8 := by simpa using hi
  rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hj]
  apply Function.LeftInverse.injective (f := decodeKeyBlock) store_decode
  apply toPoly_inj
  have e : 7 - (7 - i) = i := by omega
  have h1 := ht (7 - i) (by omega)
  have h2 := hc (7 - i) (by omega)
  rw [e] at h1 h2
  exact h1.trans h2.symm

/-- The eight powers a VAES kernel's table holds for the PCLMULQDQ path, on either width. -/
def low.x86_64.aes_gcm_vaes.VaesKernel.lowPowers (self : low.x86_64.aes_gcm_vaes.VaesKernel) :
    low.x86_64.ghash.Clmul :=
  let half : Fin 8 → Fin 16 := match self.width with
    | .Avx2 _ => fun i => ⟨i.val, by omega⟩
    | .Avx512 _ => fun i => ⟨8 + i.val, by omega⟩
  Array.make 8#usize (List.ofFn fun i => self.htable.val[half i]) (by simp)

/-- The generated split borrows the first half on AVX2 and the last on AVX-512. -/
theorem low_powers_eq (v : low.x86_64.aes_gcm_vaes.VaesKernel) :
    v.low_powers = ok v.lowPowers := by
  rcases v with ⟨t, w⟩
  obtain ⟨l, hl, rfl⟩ : ∃ l h, t = Std.Array.make _ l h :=
    ⟨t.val, t.property, Std.Array.ext _ _ (by simp [Std.Array.make_val])⟩
  match l, hl with
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p], _ =>
    cases w <;> simp [low.x86_64.aes_gcm_vaes.VaesKernel.low_powers,
      low.x86_64.aes_gcm_vaes.VaesKernel.halves, low.x86_64.aes_gcm_vaes.VaesKernel.lowPowers,
      low.x86_64.ghash.Clmul.new,
      core.slice.Slice.as_chunks, Std.Array.index_usize, Slice.index_usize,
      lift, Std.Array.make_val, Slice.length, List.ofFn_succ] <;> rfl

end rind.x86_64

