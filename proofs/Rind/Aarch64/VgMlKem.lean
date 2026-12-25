module
public import Rind.Aarch64.MlKemLayout
public import Rind.MlKemSample
@[expose] public section

/-!
# pyca/verified-garbage's ML-KEM-768 behind `low::aarch64::mlkem768_vg`

What rind asks of it, in SymCrypt's FIPS 203. `Rind.Aarch64.VgMlKemAudit` proves it from the release build's words.
-/

open Aeneas Aeneas.Std Result Spec Spec.MLKEM rind.spec.mlkem rind.aarch64.mlkem
open scoped Spec.Notations
namespace rind.aarch64

/-- The key check is FIPS 203's (section 7.2). An encapsulation given the key's hash, or none, that returns a result
returns `Encaps_internal`'s, and every sample of the key's matrix finished. Without a result it promises nothing: rind
falls back to its own arithmetic. -/
structure MlKem768Vg : Prop where
  check_ek (vg : low.aarch64.mlkem768_vg.Encaps) (ek : Std.Array U8 1184#usize) (E : 𝔹 (384 * k .ML_KEM_768 + 32))
      (hE : ek.val.map (·.bv) = E.toList) :
    low.aarch64.mlkem768_vg.Encaps.check_ek vg ek ⦃ b => b = Encaps.KeyCheck .ML_KEM_768 E ⦄
  encaps (vg : low.aarch64.mlkem768_vg.Encaps) (ek : Std.Array U8 1184#usize) (h : Option (Std.Array U8 32#usize))
      (m : Std.Array U8 32#usize) (E : 𝔹 (384 * k .ML_KEM_768 + 32)) (M : 𝔹 32) (hE : ek.val.map (·.bv) = E.toList)
      (hM : m.val.map (·.bv) = M.toList) (hh : ∀ h', h = some h' → h'.val.map (·.bv) = (MLKEM.H E).toList) :
    low.aarch64.mlkem768_vg.Encaps.encaps vg ek h m ⦃ r => ∀ K c, r = some (K, c) →
      K.val.map (·.bv) = (Encaps_internal .ML_KEM_768 E M).1.toList ∧
        c.val.map (·.bv) = (Encaps_internal .ML_KEM_768 E M).2.toList ∧
        ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
          Halts (slice E (384 * k .ML_KEM_768) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList ⦄

/-- For a rank-3 matrix, the only one pyca/verified-garbage handles, its routines do what FIPS 203 says
(`rind.aarch64.runsMlKemVg`). -/
def RunsMlKemVg (k : ℕ) : Prop := k = 3 → MlKem768Vg

namespace MlKemLayout

/-- What rind asks of pyca/verified-garbage's encapsulation, for a rank-3 matrix alone: its CPU probe, the SHA3
instructions' own on Apple's cores, answers, and its routines do what FIPS 203 says. -/
def EncapsProbe (k : ℕ) : Prop :=
  (k = 3 → ∃ o, low.aarch64.cpu.HaveSha3.check_fast = ok o) ∧ RunsMlKemVg k

theorem encaps_check (h : EncapsProbe 3) : ∃ o, low.aarch64.mlkem768_vg.Encaps.check = ok o :=
  encaps_check_eq ▸ h.1 rfl

theorem encaps_runs (h : EncapsProbe 3) : MlKem768Vg := h.2 rfl

theorem encapsProbe_of_ne {k : ℕ} (h : k ≠ 3) : EncapsProbe k := ⟨fun h3 => absurd h3 h, fun h3 => absurd h3 h⟩

end MlKemLayout
end rind.aarch64
