module
public import Rind.X86_64.Aes.Types
public import Rind.X86_64.VaesPowers
public import Rind.Lanes
@[expose] public section

open Aeneas Aeneas.Std Result rind.simd
set_option linter.dupNamespace false

/-! The two FFI calls left opaque by Aeneas. `VaesKey` proves that the assembly
produces these blocks, including the preserved tail of the AVX2 table.

```rust
unsafe fn init_avx2(htable: &mut Htable, h: &[u64; 2]) {
    // SAFETY: The caller guarantees the initializer's CPU features. The
    // table and the two input words are disjoint.
    unsafe { asm_call!(unsafe extern "sysv64" gcm_init_vpclmulqdq_avx2(htable, h)) }
}

unsafe fn init_avx512(htable: &mut Htable, h: &[u64; 2]) {
    // SAFETY: The caller guarantees the initializer's CPU features. The
    // table and the two input words are disjoint.
    unsafe { asm_call!(unsafe extern "sysv64" gcm_init_vpclmulqdq_avx512(htable, h)) }
}

```
-/

namespace rind.x86_64.aes

/-- The key-table blocks written by the verified VAES initializers. -/
def low.x86_64.aes_gcm_vaes.avx2Block (h : BitVec 128) (i : Fin 16) : BitVec 128 :=
  let power := fun j => gcm_init_avx2.pw h (8 - j)
  if i.val < 8 then power i.val
  else if i.val < 12 then
    let j := 2 * (i.val - 8)
    gcm_init_avx2.kv (power (gcm_init_avx2.karaBlock j)) (power (gcm_init_avx2.karaBlock (j + 1)))
  else 0

def low.x86_64.aes_gcm_vaes.avx512Block (h : BitVec 128) (i : Fin 16) : BitVec 128 :=
  gcm_init_avx512.pz h (16 - i.val)

def low.x86_64.aes_gcm_vaes.htableOf (blocks : Fin 16 → BitVec 128) : low.x86_64.aes_gcm_vaes.Htable :=
  Array.make 16#usize (List.ofFn fun i => storeBytes (blocks i)) (by simp)

namespace low.x86_64.aes_gcm_vaes

/-- Assembly reads the high word first, then the low word. -/
def initKey (words : Std.Array U64 2#usize) : BitVec 128 :=
  words.val[0]!.bv ++ words.val[1]!.bv

/-- The AVX2 entry writes twelve blocks. The translated caller supplies a zero table. -/
def init_avx2 (table : Htable) (words : Std.Array U64 2#usize) : Result Htable :=
  ok (Array.make 16#usize (List.ofFn fun i : Fin 16 =>
    if i.val < 12 then storeBytes (avx2Block (initKey words) i) else table.val[i]) (by simp))

def init_avx512 (_ : Htable) (words : Std.Array U64 2#usize) : Result Htable :=
  ok (htableOf (avx512Block (initKey words)))

/-- The sixteen lanes consumed by the AVX-512 loop. -/
def VaesKernel.decodedPowers (self : VaesKernel) : Result (Std.Array (BitVec 128) 16#usize) :=
  ok (Std.Array.make 16#usize (self.htable.val.map (fun b => loadBytes b)) (by simp))

/-- The eight blocks consumed by the PCLMULQDQ loop on either width. -/
def VaesKernel.lowPowers (self : VaesKernel) : low.x86_64.ghash.Clmul :=
  let half : Fin 8 → Fin 16 := match self.width with
    | .Avx2 _ => fun i => ⟨i.val, by omega⟩
    | .Avx512 _ => fun i => ⟨8 + i.val, by omega⟩
  Array.make 8#usize (List.ofFn fun i => self.htable.val[half i]) (by simp)

end low.x86_64.aes_gcm_vaes

end rind.x86_64.aes
