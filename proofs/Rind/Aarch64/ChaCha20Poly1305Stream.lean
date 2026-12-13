module
public import Rind.Aarch64.ChaCha20Poly1305OpenTail
public import Rind.VgChaCha20
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec rind.spec.chacha20stream

/-! The aarch64 tails consume the RFC 8439 key stream in vector registers. -/

namespace rind.aarch64.chacha20poly1305asm

/-- Vector register `n`, below 32. -/
def vr (n : Nat) : VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18,
   .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31][n]!

/-- `s` holds block `i`'s rows, `y`, in `v<i>`, `v<5 + i>`, `v<10 + i>`, and `v<15 + i>`. -/
def RowsAt (s : S) (i : Nat) (y : List chacha20.Word) : Prop :=
  Rows s (vr i) (vr (5 + i)) (vr (10 + i)) (vr (15 + i)) y

/-- Blocks `b` to `b + nb - 1` of the key stream in rows, at most five of
them, are `KS` of it from block `b` on, up to `len` bytes. -/
theorem KS_rows (x : List chacha20.Word) (hx : x.length = 16) (s : S) (N b nb len : Nat) (hN : b + nb ≤ N)
    (hnb : nb ≤ 5) (hlen : len ≤ 64 * (b + nb))
    (hr : ∀ i < nb, RowsAt s i (keyBlock (bump x (b + i + 1)))) :
    KS (ksOf x N) s.vg (64 * b) len := by
  intro q hq
  obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < 4 ∧ q = 4 * i + k := ⟨q / 4, q % 4, by omega, by omega⟩
  have hi : i < nb := by omega
  rw [show 64 * b + 16 * (4 * i + k) = 64 * (b + i) + 16 * k by ring, ksOf_chunk x hx N _ k (by omega) hk]
  obtain ⟨h0, h1, h2, h3⟩ := hr i hi
  congr 1
  have hi5 : i < 5 := by omega
  interval_cases i <;> interval_cases k <;> simp_all [vr, ksRegs, row_eq_spec]

end rind.aarch64.chacha20poly1305asm
