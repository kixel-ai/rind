module
public import Rind.BytesLayout
public import Rind.X86_64.VpaesLayout
public import Rind.Abi
public import Rind.X86_64.VpaesModel

-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|#[repr(C, align(16))]
-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|scope: from:unsafe impl low::generic::zeroise::Zeroable for VpaesKey|#[repr(C, align(16))]
-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|unsafe fn set_encrypt_key_asm(
-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|unsafe fn set_decrypt_key_asm(
-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|unsafe fn encrypt_asm(
-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|unsafe fn decrypt_asm(
-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|unsafe fn ctr32_asm(
-- quote: rind/src/low/x86_64/vpaes_x86_64.rs|unsafe fn cbc_asm<

@[expose] public section

/-!
# System V bindings for vpaes setup, blocks and modes

The projections read the translated fields of the two repr(C) key types.
A setup call returns the low 32 bits of RAX and the output buffer.
Only the words the assembly writes and subsequent calls read need to
be related across calls. The decryption block call aliases its pointers.
These six opaque adapters are the only Rust calls the binding assumes.

```rust
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct VpaesKey {
    rd_key: [u32; 60],
    rounds: u32,
}

#[repr(C, align(16))]
pub(crate) struct VpaesDecKey {
    rd_key: [u32; 60],
    rounds: u32,
}

unsafe fn set_encrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesKey) -> i32 {
    // SAFETY: the caller checked the key length and SSSE3. The output is a full schedule.
    unsafe { asm_call!(unsafe extern "sysv64" vpaes_set_encrypt_key(key.as_ptr(), bits, out)) }
}

unsafe fn set_decrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesDecKey) -> i32 {
    // SAFETY: the caller checked the key length and SSSE3. The output is a full schedule.
    unsafe { asm_call!(unsafe extern "sysv64" vpaes_set_decrypt_key(key.as_ptr(), bits, out)) }
}

unsafe fn encrypt_asm(key: &VpaesKey, block: &[u8; 16], out: &mut [u8; 16]) {
    // SAFETY: both buffers hold one block and the caller supplies an SSSE3 schedule.
    unsafe {
        asm_call!(unsafe extern "sysv64" vpaes_encrypt(block.as_ptr(), out.as_mut_ptr(), key))
    }
}

unsafe fn decrypt_asm(key: &VpaesDecKey, inout: &mut [u8; 16]) {
    let io = inout.as_mut_ptr();
    // SAFETY: the assembly accepts an in-place block and the caller supplies an SSSE3 schedule.
    unsafe { asm_call!(unsafe extern "sysv64" vpaes_decrypt(io, io, key)) }
}

unsafe fn ctr32_asm(key: &VpaesKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: the assembly accepts in-place blocks and the caller supplies an SSSE3 schedule.
    unsafe {
        asm_call!(unsafe extern "sysv64" vpaes_ctr32_encrypt_blocks(
            io,
            io,
            inout.len(),
            key,
            ivec,
        ))
    }
}

unsafe fn cbc_asm<K>(
    blocks: &mut [[u8; 16]],
    bytes: usize,
    key: &K,
    ivec: &mut [u8; 16],
    enc: i32,
) {
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: `blocks` is `16 * blocks.len()` readable and writable bytes,
    // which aws-lc allows to alias, and the caller vouches for `key`.
    unsafe {
        asm_call!(unsafe extern "sysv64" vpaes_cbc_encrypt(
            io,
            io,
            bytes,
            (key as *const K).cast(),
            ivec,
            enc,
        ))
    }
}

```
-/

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes

structure Schedule where
  rounds : BitVec 32
  row : Nat → Quad32
  deriving Inhabited

def raw (kw : List (BitVec 32)) (i : Nat) :=
  mkfour kw[i]! kw[i+1]! kw[i+2]! kw[i+3]!

/-- VpaesKey.rounds and consecutive four-word loads from rd_key. -/
def forward (k : VpaesKey) : Schedule :=
  ⟨k.rounds.bv, fun i => raw (k.rd_key.val.map (·.bv)) (4 * i)⟩

/-- VpaesDecKey.rounds and consecutive four-word loads from rd_key. -/
def inverse (k : VpaesDecKey) : Schedule :=
  ⟨k.rounds.bv, fun i => raw (k.rd_key.val.map (·.bv)) (4 * i)⟩

def Holds (s : Schedule) (a : Algorithm) (keys : Nat → Quad32) :=
  s.rounds = BitVec.ofNat 32 (nr a - 1) ∧ ∀ i ≤ nr a, s.row i = keys i

def KeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesKey) :=
  Holds (forward k) a (encKey a kw)

def DecKeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesDecKey) :=
  Holds (inverse k) a (decKey a kw)

structure RawInput (c : KeyCall) : Prop where
  first : Source c.start c.changes (c.start.vg.gpr .rdi) (raw c.key 0)
  extra192 : c.alg = .AES_192 → Source c.start c.changes (c.start.vg.gpr .rdi + 8) (raw c.key 2)
  extra256 : c.alg = .AES_256 → Source c.start c.changes (c.start.vg.gpr .rdi + 16) (raw c.key 4)

abbrev Block := Std.Array U8 16#usize

def batch (a : Algorithm) (kw : List (BitVec 32)) (iv : Block) (blocks : Slice Block)
    (s : State) (p : Stack) (ptr : VG.Addr) : Mode :=
  ⟨⟨s, p, a, kw, ptr⟩, blocks.length, fun i => loadBytes blocks.val[i]!.val, loadBytes iv.val⟩

/-- The generic CBC adapter takes the schedule matching its direction. -/
inductive CbcSchedule (a : Algorithm) (kw : List (BitVec 32)) : {K : Type} → K → Bool → Prop where
  | enc {k} (h : KeyIs a kw k) : CbcSchedule a kw k false
  | dec {k} (h : DecKeyIs a kw k) : CbcSchedule a kw k true

/-- The key setup writes 240 bytes of schedule space and a round count.
Only initialized rows and the low word of RAX are observable. -/
def keyCall {K : Type} (rust : Result (I32 × K)) (view : K → Schedule)
    (prog : VG.Prog isa) (a : Algorithm) (key : Slice U8) : abi.Call isa (I32 × K) where
  rust := rust
  code := prog
  entry := fun s => ∃ p,
    let c : KeyCall := ⟨s, p, a, seqNat8ToSeqNat32LE (spec.bvs key.val)⟩
    c.Layout ∧ RawInput c
  frame := fun s u => saved u = saved s ∧ ∃ p : Stack, p.At s ∧ p.At u ∧
    abi.Outside (KeyCall.mk s p a (seqNat8ToSeqNat32LE (spec.bvs key.val))).changes s.vg.mem u.vg.mem
  output := fun s u r => r.1.bv = (u.vg.gpr .rax).setWidth 32 ∧
    (view r.2).rounds = u.vg.mem.readW (s.vg.gpr .rdx + 240) 32 ∧
    ∀ i ≤ nr a, (view r.2).row i = u.vg.mem.readW (s.vg.gpr .rdx + shiftIndex i) 128

/-- The destination is the original RSI even for an in-place decryption. -/
def blockCall (rust : Result Block) (prog : VG.Prog isa) (a : Algorithm) (kw : List (BitVec 32))
    (dec : Bool) (b : Block) : abi.Call isa Block where
  rust := rust
  code := prog
  entry := fun s => ∃ p ptr, (Cipher.mk s p a kw ptr).Block dec (loadBytes b.val)
  frame := fun s u => saved u = saved s ∧ ∃ p : Stack, p.At s ∧ p.At u ∧
    abi.Outside [p.slot, ⟨s.vg.gpr .rsi, 16⟩] s.vg.mem u.vg.mem
  output := fun s u r => r = storeBytes (u.vg.mem.readW (s.vg.gpr .rsi) 128)

/-- The block count is in RDX for CTR and the byte count for CBC.
Only CBC also writes the wrapper's local IV copy. -/
def modeCall {α : Type} (rust : Result α) (blocksOf : α → Slice Block) (prog : VG.Prog isa) (a : Algorithm)
    (kw : List (BitVec 32)) (iv : Block) (blocks : Slice Block) (cbcDir : Option Bool) :
    abi.Call isa α where
  rust := rust
  code := prog
  entry := fun s => ∃ p ptr,
    let b := batch a kw iv blocks s p ptr
    match cbcDir with
    | none => b.Valid false ∧ s.vg.gpr .rdx = BitVec.ofNat 64 blocks.length
    | some dec => b.CbcCall dec
  frame := fun s u => saved u = saved s ∧ ∃ p : Stack, p.At s ∧ p.At u ∧
    abi.Outside (p.slot :: p.wr) s.vg.mem u.vg.mem
  output := fun s u result => let r := blocksOf result
    r.length = blocks.length ∧
    ∀ i < blocks.length, loadBytes r.val[i]!.val = u.vg.mem.readW (s.vg.gpr .rdi + shiftIndex i) 128

end rind.x86_64.vpaes
