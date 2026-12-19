module
public import Rind.BytesLayout
public import Rind.X86_64.VpaesLayout
public import Rind.Abi
public import Rind.X86_64.Aes.FunsExternal
@[expose] public section

/-!
# System V bindings for vpaes setup and single blocks

The opaque projections view the fields of the two repr(C) key types.
A setup call returns the low 32 bits of RAX and the output buffer.
Only the words the assembly writes and subsequent calls read need to
be related across calls. The decryption block call aliases its pointers.
-/

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.aes
open rind.x86_64.low.x86_64.vpaes_x86_64
open rind.x86_64.aes.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes

structure Schedule where
  rounds : BitVec 32
  row : Nat → Quad32
  deriving Inhabited

/-- VpaesKey.rounds and consecutive four-word loads from rd_key. -/
opaque forward : VpaesKey → Schedule
/-- VpaesDecKey.rounds and consecutive four-word loads from rd_key. -/
opaque inverse : VpaesDecKey → Schedule

def Holds (s : Schedule) (a : Algorithm) (keys : Nat → Quad32) :=
  s.rounds = BitVec.ofNat 32 (nr a - 1) ∧ ∀ i ≤ nr a, s.row i = keys i

def KeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesKey) :=
  Holds (forward k) a (encKey a kw)

def DecKeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesDecKey) :=
  Holds (inverse k) a (decKey a kw)

def raw (kw : List (BitVec 32)) (i : Nat) :=
  mkfour kw[i]! kw[i+1]! kw[i+2]! kw[i+3]!

structure RawInput (c : KeyCall) : Prop where
  first : Source c.start c.changes (c.start.vg.gpr .rdi) (raw c.key 0)
  extra192 : c.alg = .AES_192 → Source c.start c.changes (c.start.vg.gpr .rdi + 8) (raw c.key 2)
  extra256 : c.alg = .AES_256 → Source c.start c.changes (c.start.vg.gpr .rdi + 16) (raw c.key 4)

abbrev Block := Std.Array U8 16#usize

def batch (a : Algorithm) (kw : List (BitVec 32)) (iv : Block) (blocks : Slice Block)
    (s : State) (p : Stack) (ptr : VG.Addr) : Mode :=
  ⟨⟨s, p, a, kw, ptr⟩, blocks.length, fun i => loadBytes blocks.val[i]!.val, loadBytes iv.val⟩

def CbcSchedule (a : Algorithm) (kw : List (BitVec 32)) : CbcKey → Bool → Prop
  | .enc k, false => KeyIs a kw k
  | .dec k, true => DecKeyIs a kw k
  | _, _ => False

/-- The key setup writes 240 bytes of schedule space and a round count.
Only initialized rows and the low word of RAX are observable. -/
def keyCall {K : Type} (rust : Result (BitVec 32 × K)) (view : K → Schedule)
    (prog : VG.Prog isa) (a : Algorithm) (key : Slice U8) : abi.Call isa (BitVec 32 × K) where
  rust := rust
  code := prog
  entry := fun s => ∃ p,
    let c : KeyCall := ⟨s, p, a, seqNat8ToSeqNat32LE (spec.bvs key.val)⟩
    c.Layout ∧ RawInput c
  frame := fun s u => saved u = saved s ∧ ∃ p : Stack, p.At s ∧ p.At u ∧
    abi.Outside (KeyCall.mk s p a (seqNat8ToSeqNat32LE (spec.bvs key.val))).changes s.vg.mem u.vg.mem
  output := fun s u r => r.1 = (u.vg.gpr .rax).setWidth 32 ∧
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
def modeCall (rust : Result (Slice Block)) (prog : VG.Prog isa) (a : Algorithm)
    (kw : List (BitVec 32)) (iv : Block) (blocks : Slice Block) (cbcDir : Option Bool) :
    abi.Call isa (Slice Block) where
  rust := rust
  code := prog
  entry := fun s => ∃ p ptr,
    let b := batch a kw iv blocks s p ptr
    match cbcDir with
    | none => b.Valid false ∧ s.vg.gpr .rdx = BitVec.ofNat 64 blocks.length
    | some dec => b.CbcCall dec
  frame := fun s u => saved u = saved s ∧ ∃ p : Stack, p.At s ∧ p.At u ∧
    abi.Outside (p.slot :: p.wr) s.vg.mem u.vg.mem
  output := fun s u r => r.length = blocks.length ∧
    ∀ i < blocks.length, loadBytes r.val[i]!.val = u.vg.mem.readW (s.vg.gpr .rdi + shiftIndex i) 128

end rind.x86_64.vpaes
