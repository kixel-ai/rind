module
public import Rind.AssemblyAxiom
public import Rind.BytesLayout
public import Rind.X86_64.ChaCha20Poly1305Layout
public import Rind.X86_64.ChaCha20.FunsExternal

-- quote: rind/src/low/x86_64/chacha20poly1305.rs|fn one_pass(
/-!
```rust
fn one_pass(
    _: HaveSse41,
    avx2: Option<HaveAvx2>,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    seal: bool,
) -> [u8; 16] {
    let data = Data {
        key: *key,
        // Block 0 keys Poly1305.
        counter: 0,
        nonce: *nonce,
    };
    let ptr = inout.as_mut_ptr();
    // SAFETY: `inout` is `inout.len()` readable and writable bytes, which the
    // routines allow to alias exactly, `aad` is `aad.len()` readable bytes,
    // and `data` is the block they read. The tokens prove SSSE3 and SSE4.1,
    // and AVX2 and BMI2 for the AVX2 halves.
    let tag: u128 = unsafe {
        match (seal, avx2) {
            (true, Some(_)) => {
                asm_call!(unsafe extern "sysv64" seal_avx2(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (false, Some(_)) => {
                asm_call!(unsafe extern "sysv64" open_avx2(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (true, None) => {
                asm_call!(unsafe extern "sysv64" seal_sse(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (false, None) => {
                asm_call!(unsafe extern "sysv64" open_sse(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
        }
    };
    tag.to_le_bytes()
}

```
-/

@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom rind.x86_64.asm
open Rind.X86_64.ChaCha20Poly1305 (constsName consts)

namespace rind.x86_64.onePass
open chacha20poly1305asm.Entry
open rind.x86_64.chacha20.low.x86_64

abbrev Sse := cpu.HaveSse41
abbrev Avx := Sse × low.x86_64.cpu.HaveAvx2

/-- The two AVX2 arms carry both CPU tokens. -/
def call (isSeal : Bool) (sse : Sse) (avx : Option low.x86_64.cpu.HaveAvx2)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad msg : Slice U8) :=
  chacha20poly1305.one_pass sse avx key nonce aad msg isSeal

def sealAvx2 (t : Avx) := call true t.1 (some t.2)
def openAvx2 (t : Avx) := call false t.1 (some t.2)
def sealSse (t : Sse) := call true t none
def openSse (t : Sse) := call false t none

/-- SysV passes the same slice twice. The tag is a little-endian u128 in RDX:RAX. -/
def binding (α : Type) (dst src len ad an data : Reg) (counterAt nonceAt : Nat)
    (_ : α) (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad msg : Slice U8)
    (s u : S) (r : Std.Array U8 16#usize × Slice U8) : Binding :=
  let g := s.vg.gpr
  let n := (g len).toNat
  let buffer : Region := ⟨g dst, n⟩
  let associatedR : Region := ⟨g ad, (g an).toNat⟩
  let dataR : Region := ⟨g data, 48⟩
  { entry := [g src = g dst, s.lo.toNat + 368 ≤ (g .rsp).toNat,
      s.vg.wr = [⟨g .rsp,8⟩,buffer], s.vg.rd = [associatedR,dataR,static s],
      s.vg.mem.read (g data + BitVec.ofNat 64 counterAt) 4 = 0,
      (s.vg.syms constsName).toNat % 32 = 0,
      ∀ i < consts.length, s.vg.mem.readW (s.vg.syms constsName + BitVec.ofNat 64 (8*i)) 64 = consts[i]!,
      ∀ a ∈ [buffer,associatedR,dataR,static s], separate (stackBase s) 376 a.base a.len,
      separate (s.vg.syms constsName) (8 * consts.length) buffer.base buffer.len]
    frame := [∀ x, 368 ≤ (x-stackBase s).toNat → n ≤ (x-g dst).toNat → u.vg.mem x = s.vg.mem x,
      ∀ reg ∈ [Reg.rbp,.rbx,.r12,.r13,.r14,.r15,.rsp], u.vg.gpr reg = g reg,
      u.vg.wr = s.vg.wr, u.vg.rd = s.vg.rd, u.lo = s.lo, u.vg.mxcsr = s.vg.mxcsr]
    reads := [⟨Nat, (g .rdx).toNat, n, msg.length⟩, ⟨Nat, (g .r8).toNat, (g an).toNat, aad.length⟩,
      ⟨_, keyIn s, memoryBytes s.vg.mem (g data) 32, spec.bvs key.val⟩,
      ⟨_, nonceIn s, memoryBytes s.vg.mem (g data + BitVec.ofNat 64 nonceAt) 12, spec.bvs nonce.val⟩,
      ⟨_, associated s, memoryBytes s.vg.mem (g ad) (g an).toNat, spec.bvs aad.val⟩,
      ⟨_, input s, memoryBytes s.vg.mem (g dst) n, spec.bvs msg.val⟩,
      ⟨_, output s u, memoryBytes u.vg.mem (g dst) n, spec.bvs r.2.val⟩,
      ⟨_, tag u, (u.vg.gpr .rdx ++ u.vg.gpr .rax).toLEBytes, spec.bvs r.1.val⟩]
    premises := [aad.length < 2 ^ 63, msg.length ≤ 2 ^ 38 - 64]
    pub := ([dst,src,len,ad,an,data,.rsp].map fun reg => ⟨_, g reg⟩) ++ [⟨_, s.vg.syms constsName⟩] }

end rind.x86_64.onePass
