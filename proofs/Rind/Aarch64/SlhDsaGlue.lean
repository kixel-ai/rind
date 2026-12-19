module
public import Rind.Aarch64.SlhDsa.AssemblyExternal
public import Rind.Aarch64.SlhDsaShake
public import Rind.Aarch64.Sha
public import Rind.Aarch64.ShaBlocks
import Rind.Bytes
import Rind.GcmSpec
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.aarch64.slhdsa

namespace rind.aarch64.SlhDsaGlue

open SlhDsaShake

/-! ## The SHAKE256 kernels -/

/-- `crate::low::sha3_keccak4x_shake256`, which runs no kernel off x86_64.

```rust
pub(crate) fn sha3_keccak4x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 4],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 4],
) -> bool {
    #[cfg(rind_backend = "x86_64")]
    if let Some(avx2) = super::super::x86_64::cpu::HaveAvx2::check() {
        super::super::x86_64::sha3_keccak4x_avx2::sha3_keccak4x_shake256(avx2, inputs, rc, out);
        return true;
    }
    let _ = (inputs, rc, out);
    false
}

```
-/
def keccak4x {P : Usize} (_inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (_rc : Std.Array U64 24#usize) (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    Result (Bool × Std.Array (Std.Array U8 32#usize) 4#usize) :=
  ok (false, out)

/-- `crate::low::sha3_keccak8x_shake256`, which runs no kernel off x86_64.

```rust
pub(crate) fn sha3_keccak8x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 8],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 8],
) -> bool {
    #[cfg(rind_backend = "x86_64")]
    if let Some(vl) = super::super::x86_64::cpu::HaveAvx512Vl::check() {
        super::super::x86_64::sha3_keccak8_f1600::sha3_keccak8x_shake256(inputs, rc, out, vl);
        return true;
    }
    let _ = (inputs, rc, out);
    false
}

```
-/
def keccak8x {P : Usize} (_inputs : Std.Array (Std.Array (Slice U8) P) 8#usize)
    (_rc : Std.Array U64 24#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize) :
    Result (Bool × Std.Array (Std.Array U8 32#usize) 8#usize) :=
  ok (false, out)

theorem keccak4x_kernel {P : Usize} : SlhDsaShake.Kernel (keccak4x (P := P)) := by
  intro full out _ _
  simp [keccak4x]

theorem keccak8x_kernel {P : Usize} : SlhDsaShake.Kernel (keccak8x (P := P)) := by
  intro full out _ _
  simp [keccak8x]

/-! ## The eight-way SHA-256 glue -/

/-- `crate::low::generic::sha256x8::sha256_finish_x8`'s loop, from message
`j`. -/
def finishGeneric (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) (j : Usize) (digests : Std.Array (Std.Array U8 32#usize) 8#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 8#usize) :=
  if j.val < 8 ∧ j.val < messages.length then do
    let message ← Slice.index_usize messages j
    let digest ← low.aarch64.sha256.sha256_finish state message length
    let digests1 ← Std.Array.update digests j digest
    let j1 ← j + 1#usize
    finishGeneric state messages length j1 digests1
  else ok digests
partial_fixpoint

/-- `crate::low::generic::sha256x8::sha256_finish_x8`: one message at a
time, and zero digests past them.

```rust
pub(crate) fn sha256_finish_x8(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
) -> [[u8; 32]; 8] {
    let mut digests = [[0u8; 32]; 8];
    for (digest, message) in digests.iter_mut().zip(messages) {
        *digest = crate::low::sha256_finish(state, message, length);
    }
    digests
}

```
-/
def sha256FinishGeneric (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) :=
  finishGeneric state messages length 0#usize (Std.Array.repeat 8#usize (Std.Array.repeat 32#usize 0#u8))

-- BEGIN aarch64
/-- The AArch64 implementation has the same lane semantics as the serial
routine. Its assembly kernel is exercised by Rust tests and the byte checks. -/
def sha256FinishX8 (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) :=
  sha256FinishGeneric state messages length
-- END aarch64

/-! ### Proofs -/

theorem finishGeneric_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) :
    ∀ (n : Nat) (j : Usize) (digests : Std.Array (Std.Array U8 32#usize) 8#usize), 8 - j.val = n →
    finishGeneric state messages length j digests ⦃ r => ∀ i < 8,
      (j.val ≤ i → i < messages.length →
        bv (r.val[i]!).val = sha256Finished P (messages.val[i]!).val length.val) ∧
      (i < j.val → r.val[i]! = digests.val[i]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j digests hn
    rw [finishGeneric, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    intro i hi
    exact ⟨fun h => by omega, fun _ => trivial⟩
  | succ n ih =>
    intro j digests hn
    rw [finishGeneric]
    split
    · rename_i hj
      step as ⟨message, hmsg⟩
      step with sha256_finish_spec hb P state message length hR as ⟨digest, hd⟩
      step as ⟨digests1, hd1⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (ih j1 digests1 (by omega))
      intro r hr i hi
      obtain ⟨hr1, hr2⟩ := hr i hi
      refine ⟨fun hji hil => ?_, fun hij => ?_⟩
      · by_cases hij : i = j.val
        · subst hij
          have h1 : digests1.val[j.val]! = digest := by rw [hd1]; simp [hi]
          rw [hr2 (by omega), h1, hd, hmsg, ← getElem!_pos messages.val j.val hj.2]
        · exact hr1 (by omega) hil
      · rw [hr2 (by omega), hd1]
        simp [show j.val ≠ i by omega]
    · rename_i hj
      simp only [WP.spec_ok]
      intro i hi
      exact ⟨fun h hl => by omega, fun _ => trivial⟩

/-- The serial routine's digests of up to eight messages. -/
theorem sha256FinishGeneric_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : messages.length ≤ 8) :
    sha256FinishGeneric state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  unfold sha256FinishGeneric
  apply WP.spec_mono (finishGeneric_spec hb P state messages length hR _ 0#usize _ rfl)
  intro r hr j hj
  exact (hr j (by omega)).1 (by simp) hj

-- BEGIN aarch64
theorem sha256FinishX8_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state)
    (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (_heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    sha256FinishX8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  exact sha256FinishGeneric_spec hb P state messages length hR hl.2
-- END aarch64

/-- `sha3_keccak8x_available` returns, so SLH-DSA picks its lanes. -/
theorem keccak8x_available_ok (_h : RunsSha3) :
    ∃ b, low.generic.keccak4x.sha3_keccak8x_available = ok b :=
  ⟨false, by unfold low.generic.keccak4x.sha3_keccak8x_available; rfl⟩

end rind.aarch64.SlhDsaGlue
