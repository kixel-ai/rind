module
public import Rind.Aarch64.SlhDsa.AssemblyExternal
public import Rind.Aarch64.SlhDsaShake
-- BEGIN aarch64
public import Rind.Aarch64.Generated.Sha256x4
-- END aarch64
public import Rind.Aarch64.Sha
public import Rind.Aarch64.ShaBlocks
import Rind.Bytes
import Rind.GcmSpec
@[expose] public section

-- BEGIN aarch64
/-! SLH-DSA's multilane glue on aarch64, which Aeneas cannot translate: the
SHAKE256 kernels `shake256_xn` batches lanes with, which run nothing off
x86_64, and `sha256_finish_x8`, eight SHA-256 hashes continuing one chaining
value, four lanes at a time with the SHA-256 instructions. Each is modelled
by a checked semantic contract, and the four-lane block's machine proof
computes each lane's hash.
The translation calls these models through `SlhDsa.FunsExternal`. -/

-- END aarch64
open Aeneas Aeneas.Std Result rind.spec rind.aarch64.slhdsa rind.vale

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

theorem keccak4x_kernel (_h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak4x (P := P)) := by
  intro full out _ _
  simp [keccak4x]

theorem keccak8x_kernel (_h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak8x (P := P)) := by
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
/-- A pass over the whole blocks or the padded tails. -/
def compressPass (c : low.aarch64.cpu.HaveCryptoExt) (states : sha256x4.States)
    (b : Std.Array (Slice U8) 4#usize) : Result sha256x4.States := do
  let n := (b.val[0]!).length
  massert (n % 64 = 0 ∧ (b.val[1]!).length = n ∧ (b.val[2]!).length = n ∧ (b.val[3]!).length = n)
  if n = 0 then ok states
  else low.aarch64.sha256x8.compress_x4 c states (b.val[0]!) (b.val[1]!) (b.val[2]!) (b.val[3]!)

/-- Two passes followed by big-endian serialization of each lane.

```rust
fn finish_x4(
    state: &[u32; 8],
    whole: [&[u8]; WIDTH],
    padded: [&[u8]; WIDTH],
    token: HaveCryptoExt,
) -> [[u8; 32]; WIDTH] {
    let mut states = [*state; WIDTH];
    for [b0, b1, b2, b3] in [whole, padded] {
        let len = b0.len();
        assert!(len.is_multiple_of(64) && [b1, b2, b3].iter().all(|b| b.len() == len));
        if len != 0 {
            // SAFETY: All four lengths are equal, nonzero multiples of 64.
            unsafe { compress_x4(token, &mut states, b0, b1, b2, b3) }
        }
    }
    states.map(|state| crate::low::sha256_digest(&state))
}

```
-/
def finishX4 (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 8#usize)
    (whole padded : Std.Array (Slice U8) 4#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 4#usize) := do
  let first ← compressPass c (Std.Array.repeat 4#usize state) whole
  let last ← compressPass c first padded
  let d0 ← low.generic.blockwise.sha256_digest (last.val[0]!)
  let d1 ← low.generic.blockwise.sha256_digest (last.val[1]!)
  let d2 ← low.generic.blockwise.sha256_digest (last.val[2]!)
  let d3 ← low.generic.blockwise.sha256_digest (last.val[3]!)
  ok (Std.Array.from [d0,d1,d2,d3] rfl)

/-- `finish_group`'s `pad` of a lane's rest after `whole`, into fresh zeroed
blocks. -/
def padLane (lane : Slice U8) (whole : Usize) (length : Std.Array U8 8#usize) : Result (Slice U8) := do
  let rest ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := whole } lane
  let (padded, _) ← low.generic.blockwise.pad rest length
    (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8))
  ok padded

/-- `finish_group`: the four lanes' digests, each split where the first
lane's whole blocks end and its rest padded.

```rust
fn finish_group(
    state: &[u32; 8],
    lanes: [&[u8]; WIDTH],
    length: [u8; 8],
    token: HaveCryptoExt,
) -> [[u8; 32]; WIDTH] {
    let (whole, _) = split_tail::<64, 8>(lanes[0]);
    let whole = whole.len();
    let mut last = [[[0u8; 64]; 2]; WIDTH];
    let mut padded = [&[][..]; WIDTH];
    for ((padded, last), lane) in padded.iter_mut().zip(&mut last).zip(lanes) {
        *padded = pad(&lane[whole..], length, last);
    }
    finish_x4(state, lanes.map(|lane| &lane[..whole]), padded, token)
}

```
-/
def finishGroup (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 8#usize) (lanes : Std.Array (Slice U8) 4#usize)
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 4#usize) := do
  let (whole, _) ← low.generic.blockwise.split_tail 64#usize 8#usize (lanes.val[0]!)
  let p0 ← padLane (lanes.val[0]!) (Slice.len whole) length
  let p1 ← padLane (lanes.val[1]!) (Slice.len whole) length
  let p2 ← padLane (lanes.val[2]!) (Slice.len whole) length
  let p3 ← padLane (lanes.val[3]!) (Slice.len whole) length
  if ∀ j < 4, whole.length ≤ (lanes.val[j]!).length then
    finishX4 c state
      (Std.Array.from (lanes.val.map fun l => Slice.from (l.val.take whole.length) (by
        have := l.property; simp only [List.length_take]; omega)) (by simp))
      (Std.Array.from [p0, p1, p2, p3] rfl)
  else fail .panic

/-- `finish`'s loop body: a chunk of one to four messages' digests over
`digests`, the serial routine's up to `SERIAL` messages and otherwise
`finish_group`'s, the lanes past the chunk hashing its last again. -/
def chunkDigests (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 8#usize) (group : Slice (Slice U8))
    (length : Std.Array U8 8#usize) (digests : Std.Array (Std.Array U8 32#usize) 4#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 4#usize) :=
  if h : group.length ≤ 2 then do
    let serial ← sha256FinishGeneric state group length
    ok (Std.Array.from (serial.val.take group.length ++ digests.val.drop group.length) (by
      have h1 : serial.val.length = 8 := serial.property
      have h2 : digests.val.length = 4 := digests.property
      rw [List.length_append, List.length_take, List.length_drop, h1, h2]
      show _ = 4
      simp only [Slice.length] at h ⊢
      omega))
  else
    finishGroup c state
      (Std.Array.from ((List.range 4).map fun j => group.val[min j (group.length - 1)]!) (by simp))
      length

/-- `finish`: one to eight messages of one length, four lanes at a time. The
assertion leaves at most two chunks of `WIDTH`, one for each half of the
digests.

```rust
const WIDTH: usize = 4;

const SERIAL: usize = 2;

fn finish(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
    token: HaveCryptoExt,
) -> [[u8; 32]; 8] {
    assert!((1..=8).contains(&messages.len()));
    let len = messages[0].len();
    assert!(messages.iter().all(|m| m.len() == len));

    let mut digests = [[0u8; 32]; 8];
    for (group, digests) in messages
        .chunks(WIDTH)
        .zip(digests.as_chunks_mut::<WIDTH>().0)
    {
        if group.len() <= SERIAL {
            let serial = crate::low::generic::sha256x8::sha256_finish_x8(state, group, length);
            digests[..group.len()].copy_from_slice(&serial[..group.len()]);
            continue;
        }
        // Unused lanes hash the group's last message again.
        let lanes = core::array::from_fn(|j| group[Ord::min(j, group.len() - 1)]);
        *digests = finish_group(state, lanes, length, token);
    }
    digests
}

```
-/
def finish (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) := do
  massert (1 ≤ messages.length ∧ messages.length ≤ 8)
  let len := (messages.val[0]!).length
  massert (messages.val.all fun m => m.length = len)
  let zeros := Std.Array.repeat 4#usize (Std.Array.repeat 32#usize 0#u8)
  let d0 ← chunkDigests c state (Slice.from (messages.val.take 4) (by
    have := messages.property; simp only [List.length_take]; omega)) length zeros
  let d1 ← if 4 < messages.length then
      chunkDigests c state (Slice.from (messages.val.drop 4) (by
        have := messages.property; simp only [List.length_drop]; omega)) length zeros
    else ok zeros
  ok (Std.Array.from (d0.val ++ d1.val) (by simp))

/-- `crate::low::aarch64::sha256x8::sha256_finish_x8`: four lanes at a time
with the SHA-256 instructions, and otherwise one message at a time.

```rust
pub(crate) fn sha256_finish_x8(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
) -> [[u8; 32]; 8] {
    match HaveCryptoExt::check() {
        Some(token) => finish(state, messages, length, token),
        None => crate::low::generic::sha256x8::sha256_finish_x8(state, messages, length),
    }
}

```
-/
def sha256FinishX8 (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) := do
  let c ← low.aarch64.cpu.HaveCryptoExt.check
  match c with
  | some c => finish c state messages length
  | none => sha256FinishGeneric state messages length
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
theorem compressPass_spec (c : low.aarch64.cpu.HaveCryptoExt) (P : Nat → List U8)
    (states : sha256x4.States) (b : Std.Array (Slice U8) 4#usize) (n : Nat)
    (hR : ∀ j < 4, Absorbed sha256.compress sha256.H0 (P j) (states.val[j]!))
    (hm : n % 64 = 0) (hl : ∀ j < 4, (b.val[j]!).length = n) :
    compressPass c states b ⦃ r => ∀ j < 4,
      Absorbed sha256.compress sha256.H0 (P j ++ (b.val[j]!).val) (r.val[j]!) ⦄ := by
  unfold compressPass
  simp only [hl 0 (by decide),hl 1 (by decide),hl 2 (by decide),hl 3 (by decide)]
  step
  split
  · rename_i e
    simp only [WP.spec_ok]
    intro j hj
    have empty : (b.val[j]!).val = [] := List.length_eq_zero_iff.mp ((hl j hj).trans e)
    simpa only [empty, List.append_nil] using hR j hj
  · rename_i ne
    apply WP.spec_mono (sha256_compress_x4_spec_generated c states (b.val[0]!) (b.val[1]!)
      (b.val[2]!) (b.val[3]!) (by rwa [hl 0 (by decide)])
      (by rw [hl 0 (by decide),hl 1 (by decide)]) (by rw [hl 0 (by decide),hl 2 (by decide)])
      (by rw [hl 0 (by decide),hl 3 (by decide)]) (by rw [hl 0 (by decide)]; omega))
    intro r hr j hj
    apply absorbed_append (hR j hj) (show (b.val[j]!).val.length % 64 = 0 by
      change (b.val[j]!).length % 64 = 0; rwa [hl j hj])
    have eq : [b.val[0]!,b.val[1]!,b.val[2]!,b.val[3]!].get ⟨j,hj⟩ = b.val[j]! := by
      interval_cases j <;> rfl
    have lane := congrFun hr (⟨j,hj⟩ : Fin 4)
    simp only [sha256x4.hashes,eq,hl 0 (by decide)] at lane
    refine lane.trans ((sha256hw.hashBlocks_congr (m := fun i =>
      rind.spec.words (((bv (b.val[j]!).val).drop (64 * i)).take 64)) _ ?_).trans ?_)
    · intro i hi; simp [hi,bv]
    · have len : (b.val[j]!).val.length = n := hl j hj
      simpa only [bv, List.length_map, len, words] using s2n.hashBlocks_eq (words (states.val[j]!).val) (by simp [words]) (bv (b.val[j]!).val)

theorem finishX4_spec (c : low.aarch64.cpu.HaveCryptoExt) (P : List U8) (state : Std.Array U32 8#usize)
    (whole padded : Std.Array (Slice U8) 4#usize) (hR : Absorbed sha256.compress sha256.H0 P state)
    (w t : Nat) (hw : w % 64 = 0) (ht : t % 64 = 0)
    (hwl : ∀ j < 4, (whole.val[j]!).length = w) (htl : ∀ j < 4, (padded.val[j]!).length = t) :
    finishX4 c state whole padded ⦃ r => ∀ j < 4, bv (r.val[j]!).val =
      ((rind.spec.blocks 64 (bv (P ++ (whole.val[j]!).val ++ (padded.val[j]!).val))).foldl
        sha256.compress sha256.H0).flatMap BitVec.toBEBytes ⦄ := by
  unfold finishX4
  have rep (j : Nat) (hj : j < 4) : (Std.Array.repeat 4#usize state).val[j]! = state := by
    change (List.replicate 4 state)[j]! = state
    rw [getElem!_pos _ j (by simp; omega),List.getElem_replicate]
  step with compressPass_spec c (fun _ => P) _ whole w (fun j hj => by rw [rep j hj]; exact hR)
    hw hwl as ⟨first,h1⟩
  step with compressPass_spec c (fun j => P ++ (whole.val[j]!).val) first padded t h1 ht htl as ⟨last,h2⟩
  step with sha256_digest_spec as ⟨d0,hd0⟩
  step with sha256_digest_spec as ⟨d1,hd1⟩
  step with sha256_digest_spec as ⟨d2,hd2⟩
  step with sha256_digest_spec as ⟨d3,hd3⟩
  intro j hj
  rw [← (h2 j hj).1]
  interval_cases j <;> simp [hd0,hd1,hd2,hd3]

theorem padLane_spec (lane : Slice U8) (whole : Usize) (length : Std.Array U8 8#usize)
    (hw : whole.val ≤ lane.length) (hr : lane.length - whole.val + 1 + 8 ≤ 2 * 64) :
    padLane lane whole length ⦃ p => p.val = lane.val.drop whole.val ++ [128#u8] ++
      List.replicate (padZeros 64 8 (lane.length - whole.val)) 0#u8 ++ length.val ⦄ := by
  unfold padLane
  step as ⟨rest, hrest, hrestl⟩
  have hrl : rest.length = lane.length - whole.val := hrestl
  step with pad_spec rest length (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    (by rw [hrl]; simpa using hr) as ⟨padded, l, hpv⟩
  rw [hpv, ← hrest, hrl]

/-- `finish_group` of lanes of one length: each lane's digest is SHA-256's
of `P`, then the lane, padded and closed by `length`. -/
theorem finishGroup_spec (c : low.aarch64.cpu.HaveCryptoExt) (P : List U8) (state : Std.Array U32 8#usize)
    (lanes : Std.Array (Slice U8) 4#usize) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (len : Nat)
    (hl : ∀ j < 4, (lanes.val[j]!).length = len) :
    finishGroup c state lanes length ⦃ r => ∀ j < 4,
      bv (r.val[j]!).val = sha256Finished P (lanes.val[j]!).val length.val ⦄ := by
  unfold finishGroup
  have h0 := hl 0 (by omega)
  step with split_tail_spec (lanes.val[0]!) (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac)
    (by simp) as ⟨whole, rest0, hwm, hwr, hrl, hpz⟩
  have hwl : whole.length + rest0.length = len := by
    show whole.val.length + rest0.val.length = _
    rw [← List.length_append, hwr]; exact h0
  have hwlen : whole.len.val = whole.length := by simp [Slice.len]
  have hpad : ∀ j < 4, padLane (lanes.val[j]!) whole.len length ⦃ p => p.val =
      (lanes.val[j]!).val.drop whole.length ++ [128#u8] ++
        List.replicate (padZeros 64 8 (len - whole.length)) 0#u8 ++ length.val ⦄ := by
    intro j hj
    apply WP.spec_mono (padLane_spec (lanes.val[j]!) whole.len length (by rw [hwlen, hl j hj]; omega)
      (by rw [hwlen, hl j hj]; omega))
    intro p hp
    rw [hp, hwlen, hl j hj]
  step with hpad 0 (by omega) as ⟨p0, hp0⟩
  step with hpad 1 (by omega) as ⟨p1, hp1⟩
  step with hpad 2 (by omega) as ⟨p2, hp2⟩
  step with hpad 3 (by omega) as ⟨p3, hp3⟩
  rw [ite_eq_left (fun j hj => by rw [hl j hj]; omega)]
  have hpv : ∀ j < 4, ((Std.Array.from [p0, p1, p2, p3] rfl : Std.Array (Slice U8) 4#usize).val[j]!).val =
      (lanes.val[j]!).val.drop whole.length ++ [128#u8] ++
        List.replicate (padZeros 64 8 (len - whole.length)) 0#u8 ++ length.val := by
    intro j hj
    interval_cases j <;> simp [hp0, hp1, hp2, hp3]
  have hwv : ∀ j < 4, ((Std.Array.from (lanes.val.map fun l => Slice.from (l.val.take whole.length) (by
      have := l.property; simp only [List.length_take]; omega)) (by simp) :
      Std.Array (Slice U8) 4#usize).val[j]!).val = (lanes.val[j]!).val.take whole.length := by
    intro j hj
    rw [Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map, Slice.from_val,
      ← getElem!_pos lanes.val j (by simp; omega)]
  have h8 : length.val.length = 8 := by simp
  have hpm := pad_mod (N := 64) (L := 8) (len - whole.length) (by norm_num)
  refine WP.spec_mono (finishX4_spec c P state _ _ hR whole.length
    (len - whole.length + 1 + 8 + padZeros 64 8 (len - whole.length)) hwm (by omega) ?_ ?_) ?_
  · intro j hj
    simp only [Slice.length]
    rw [hwv j hj, List.length_take]
    have := hl j hj
    simp only [Slice.length] at this hwl ⊢
    omega
  · intro j hj
    simp only [Slice.length]
    rw [hpv j hj]
    have := hl j hj
    simp only [List.length_append, List.length_drop, List.length_replicate, List.length_singleton, h8,
      Slice.length] at this hwl ⊢
    omega
  intro r hr j hj
  rw [hr j hj, hwv j hj, hpv j hj, sha256Finished]
  have hm : whole.length ≤ (lanes.val[j]!).val.length := by
    have := hl j hj; simp only [Slice.length] at this hwl ⊢; omega
  have hpz' : padZeros 64 8 (len - whole.length) = padZeros 64 8 (lanes.val[j]!).val.length := by
    rw [← hl j hj]; exact padZeros_sub hwm hm
  rw [hpz']
  simp only [List.append_assoc]
  rw [← List.append_assoc ((lanes.val[j]!).val.take whole.length), List.take_append_drop]

/-- A chunk of one to four messages of one length: each digest is SHA-256's
of `P`, then the message, padded and closed by `length`. -/
theorem chunkDigests_spec (c : low.aarch64.cpu.HaveCryptoExt) (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (group : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (digests : Std.Array (Std.Array U8 32#usize) 4#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hg : 1 ≤ group.length ∧ group.length ≤ 4)
    (len : Nat) (heq : ∀ j < group.length, (group.val[j]!).length = len) :
    chunkDigests c state group length digests ⦃ r => ∀ j < group.length,
      bv (r.val[j]!).val = sha256Finished P (group.val[j]!).val length.val ⦄ := by
  unfold chunkDigests
  split
  · rename_i h
    step with sha256FinishGeneric_spec hb P state group length hR (by omega) as ⟨serial, hs⟩
    intro j hj
    have hsl : serial.val.length = 8 := serial.property
    rw [Std.Array.from_val, getElem!_append_of_lt _ _ (by
      rw [List.length_take, hsl]; simp only [Slice.length] at hj h ⊢; omega),
      getElem!_take_lt _ _ _ hj, hs j hj]
  · rename_i h
    apply WP.spec_mono (finishGroup_spec c P state _ length hR len (fun j hj => by
      rw [Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map, List.getElem_range]
      exact heq _ (by omega)))
    intro r hr j hj
    rw [hr j (by omega), Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map,
      List.getElem_range, Nat.min_eq_left (by omega)]

/-- `finish` of one to eight messages of one length. -/
theorem finish_spec (c : low.aarch64.cpu.HaveCryptoExt) (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    finish c state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  have hall : (messages.val.all fun m => m.length = (messages.val[0]!).length) = true := by
    rw [List.all_eq_true]
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have := heq j hj
    rw [getElem!_pos messages.val j hj] at this
    simpa using this
  have hm := messages.property
  replace hl : 1 ≤ messages.val.length ∧ messages.val.length ≤ 8 := hl
  have hlt : (Slice.from (messages.val.take 4) (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans hm) :
      Slice (Slice U8)).length = min 4 messages.val.length := by
    simp only [Slice.length, Slice.from_val, List.length_take]
  have hld : (Slice.from (messages.val.drop 4) (by simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hm) :
      Slice (Slice U8)).length = messages.val.length - 4 := by
    simp only [Slice.length, Slice.from_val, List.length_drop]
  unfold finish
  step
  step
  step with chunkDigests_spec c hb P state (Slice.from (messages.val.take 4) (by
      simp only [List.length_take]; exact (Nat.min_le_right _ _).trans hm)) length _ hR (by rw [hlt]; omega) (messages.val[0]!).length
    (fun j hj => by
      rw [hlt] at hj
      rw [Slice.from_val, getElem!_take_lt _ _ _ (by omega)]
      exact heq j (by show _ < messages.val.length; omega)) as ⟨d0, hd0⟩
  have hd0v : d0.val.length = 4 := d0.property
  split
  · rename_i h4
    simp only [Slice.length] at h4
    step with chunkDigests_spec c hb P state (Slice.from (messages.val.drop 4) (by
        simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hm)) length _ hR (by rw [hld]; omega) (messages.val[0]!).length
      (fun j hj => by
        rw [hld] at hj
        rw [Slice.from_val, getElem!_drop_add]
        exact heq _ (by show _ < messages.val.length; omega)) as ⟨d1, hd1⟩
    intro j hj
    replace hj : j < messages.val.length := hj
    rw [Std.Array.from_val]
    by_cases hj4 : j < 4
    · rw [getElem!_append_of_lt _ _ (by omega)]
      have := hd0 j (by rw [hlt]; omega)
      rwa [Slice.from_val, getElem!_take_lt _ _ _ hj4] at this
    · rw [getElem!_append_of_ge _ _ (by omega), hd0v]
      have := hd1 (j - 4) (by rw [hld]; omega)
      rwa [Slice.from_val, getElem!_drop_add, show 4 + (j - 4) = j by omega] at this
  · rename_i h4
    replace h4 : ¬ 4 < messages.val.length := h4
    simp only [bind_ok, WP.spec_ok]
    intro j hj
    replace hj : j < messages.val.length := hj
    rw [Std.Array.from_val, getElem!_append_of_lt _ _ (by omega)]
    have := hd0 j (by rw [hlt]; omega)
    rwa [Slice.from_val, getElem!_take_lt _ _ _ (by omega)] at this

/-- `sha256_finish_x8` of one to eight messages of one length, from a hash
value that has absorbed `P`: each lane's digest is SHA-256's of `P`, then its
message, padded and closed by `length`. -/
theorem sha256FinishX8_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    sha256FinishX8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  obtain ⟨c, hc⟩ := hb.crypto
  unfold sha256FinishX8
  rw [hc, bind_ok]
  cases c
  · exact sha256FinishGeneric_spec hb P state messages length hR hl.2
  · rename_i token
    exact finish_spec token hb P state messages length hR hl heq
-- END aarch64

/-- `sha3_keccak8x_available` returns, so SLH-DSA picks its lanes. -/
theorem keccak8x_available_ok (_h : RunsSha3) :
    ∃ b, low.generic.keccak4x.sha3_keccak8x_available = ok b :=
  ⟨false, by unfold low.generic.keccak4x.sha3_keccak8x_available; rfl⟩

end rind.aarch64.SlhDsaGlue
