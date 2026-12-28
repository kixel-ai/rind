module
public import RindIsa.X86_64.RsazScatter5
public import VerifiedGarbage.TCB.X86_64.Target
public import Rind.Abi
public import Rind.AssemblyAxiom
public import Rind.Spec.Bytes
public import Rind.X86_64.AsmLayout
public import Rind.X86_64.Rsa.AssemblyExternal


-- quote: rind/src/low/x86_64/rsaz.rs|fn norm2red(
-- quote: rind/src/low/x86_64/rsaz.rs|fn red2norm(
-- quote: rind/src/low/x86_64/rsaz.rs|fn scatter(
-- quote: rind/src/low/x86_64/rsaz.rs|fn gather(

/-!
```rust
fn norm2red(_: HaveAvx2, red: &mut Red, norm: &[u64; 16]) {
    // SAFETY: reads 16 words and writes 40, and the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_norm2red_avx2(red.as_mut_ptr(), norm.as_ptr()))
    };
}

fn red2norm(_: HaveAvx2, norm: &mut [u64; 16], red: &Red) {
    // SAFETY: reads 40 words and writes 16, and the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_red2norm_avx2(norm.as_mut_ptr(), red.as_ptr()))
    };
}

fn scatter(_: HaveAvx2, table: &mut Table, val: &Red, i: u32) {
    assert!(i < 32);
    // SAFETY: `i` is below 32, so the routine writes 16 bytes in each of the
    // table's 9 rows of 512, and it reads 36 words of `val`; the token proves
    // AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_scatter5_avx2(table.0.as_mut_ptr(), val.as_ptr(), i))
    };
}

fn gather(_: HaveAvx2, val: &mut Red, table: &Table, i: u32) {
    // SAFETY: the routine reads the whole 32-byte aligned table whatever `i`
    // is, and writes 40 words; the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_gather5_avx2(val.as_mut_ptr(), table.0.as_ptr(), i))
    };
}

```
-/


@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.X86_64
open rind.spec rind.x86_64.asm rind.x86_64.rsa.low.x86_64.rsaz

namespace rind.x86_64.rsazBinding

abbrev Token := low.x86_64.cpu.HaveAvx2

/-- All 40 words including the four zero padding words. -/
structure Words where
  get : Fin 40 → BitVec 64

def words (a : Red) : Words := ⟨fun i => BitVec.ofNat 64 (a.val.getD i 0#u64).val⟩

def memWords (m : Mem) (p : Addr) : Words :=
  ⟨fun i => m.readW (p + BitVec.ofNat 64 (8 * i.val)) 64⟩

/-- The contiguous pairs of words at each table position. -/
structure Cells where
  get : Fin 9 → Fin 32 → BitVec 128

def cells (t : Table) : Cells :=
  let w (k : Nat) := BitVec.ofNat 64 (t.val.getD k 0#u64).val
  ⟨fun j i => let k := 64 * j.val + 2 * i.val; w (k + 1) ++ w k⟩

def memCells (m : Mem) (p : Addr) : Cells :=
  ⟨fun j i => m.readW (p + BitVec.ofNat 64 (512 * j.val + 16 * i.val)) 128⟩

def read {α : Type} (m a : α) : Read := ⟨α, m, m, a⟩

def saved (s u : S) : Prop :=
  (∀ g ∈ calleeSaved, u.vg.gpr g = s.vg.gpr g) ∧ u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧ u.lo = s.lo

def apart (a : Addr) (n : Nat) (b : Addr) (k : Nat) :=
  a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat

def pair (s : S) (r : Addr) (nr : Nat) (a : Addr) (na : Nat) :=
  r.toNat + nr ≤ 2^64 ∧ a.toNat + na ≤ 2^64 ∧ apart r nr a na ∧
    (⟨r, nr⟩ : Region) ∈ s.vg.wr ∧ (⟨a, na⟩ : Region) ∈ s.vg.rd ++ s.vg.wr

def norm2redCall (t : Token) (r : Red) (a : Norm) := norm2red t r a
def red2normCall (t : Token) (r : Norm) (a : Red) := red2norm t r a
def scatterCall (t : Token) (r : Table) (a : Red) (i : U32) := scatter t r a i
def gatherCall (t : Token) (r : Red) (a : Table) (i : U32) := gather t r a i

def norm2redBinding (dst src : Reg) (_ : Token) (_ : Red) (a : Norm) (s u : S) (out : Red) : Binding :=
  let r := s.vg.gpr dst
  let p := s.vg.gpr src
  { entry := [pair s r 320 p 128]
    frame := [saved s u, ∀ y, 320 ≤ (y - r).toNat → u.vg.mem y = s.vg.mem y]
    reads := [read (s.vg.mem.readW p 1024).toNat (wordsNat a.val), read (memWords u.vg.mem r) (words out)]
    premises := []
    pub := [⟨_, r⟩, ⟨_, p⟩] }

def red2normBinding (dst src : Reg) (_ : Token) (_ : Norm) (a : Red) (s u : S) (out : Norm) : Binding :=
  let r := s.vg.gpr dst
  let p := s.vg.gpr src
  { entry := [pair s r 128 p 288]
    frame := [saved s u, ∀ y, 128 ≤ (y - r).toNat → u.vg.mem y = s.vg.mem y]
    reads := [read (memWords s.vg.mem p) (words a), read (u.vg.mem.readW r 1024).toNat (wordsNat out.val)]
    premises := []
    pub := [⟨_, r⟩, ⟨_, p⟩] }

def scatterBinding (dst src idx : Reg) (_ : Token) (t : Table) (a : Red) (i : U32)
    (s u : S) (out : Table) : Binding :=
  let r := s.vg.gpr dst
  let p := s.vg.gpr src
  let j := (s.vg.gpr idx).setWidth 32
  { entry := [pair s r 4608 p 288]
    frame := [saved s u, ∀ y, (∀ k < 9, 16 ≤ (y - (r + BitVec.ofNat 64 (16*i.val + 512*k))).toNat) →
      u.vg.mem y = s.vg.mem y]
    reads := [read j (BitVec.ofNat 32 i.val), read (memWords s.vg.mem p) (words a),
      read (memCells s.vg.mem r) (cells t), read (memCells u.vg.mem r) (cells out)]
    premises := [i.val < 32]
    pub := [⟨_, r⟩, ⟨_, p⟩, ⟨_, j⟩] }

def off (p : Addr) (size : Nat) (sp : Addr) (n : Nat) :=
  p.toNat + size + n ≤ sp.toNat ∨ sp.toNat ≤ p.toNat

def stack (s : S) (r : Addr) (n : Nat) (inputs : List Region) :=
  s.lo.toNat + n ≤ (s.vg.gpr .rsp).toNat ∧ ∃ rest,
    s.vg.wr = ⟨s.vg.gpr .rsp, 8⟩ :: rest ∧ (⟨r, 320⟩ : Region) ∈ rest ∧
    ∀ x ∈ inputs, x ∈ s.vg.rd ++ rest

def outside (s u : S) (r : Addr) (size n : Nat) :=
  ∀ y, size ≤ (y - r).toNat →
    y.toNat + n ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat → u.vg.mem y = s.vg.mem y

def gatherBinding (dst src idx : Reg) (_ : Token) (_ : Red) (a : Table) (i : U32)
    (s u : S) (out : Red) : Binding :=
  let r := s.vg.gpr dst
  let p := s.vg.gpr src
  let sp := s.vg.gpr .rsp
  let q := s.vg.syms Rind.X86_64.RsazScatter5.scatterPermdName
  let bits := Rind.X86_64.RsazScatter5.scatterPermd.foldr (fun w n => w.toNat + 2^64 * n) 0
  { entry := [stack s r 288 [⟨p,4608⟩], (⟨q,160⟩ : Region) ∈ s.vg.rd,
      r.toNat + 320 ≤ 2^64, p.toNat + 4608 ≤ 2^64, q.toNat + 160 ≤ 2^64,
      p.toNat % 32 = 0, q.toNat % 32 = 0, s.vg.mem.readW q 1280 = BitVec.ofNat 1280 bits,
      off r 320 sp 288, off p 4608 sp 288, off q 160 sp 288, apart r 320 p 4608]
    frame := [saved s u, outside s u r 320 289]
    reads := [read ((s.vg.gpr idx).setWidth 32) (BitVec.ofNat 32 i.val),
      read (memCells s.vg.mem p) (cells a), read (memWords u.vg.mem r) (words out)]
    premises := [i.val < 32]
    pub := [⟨_, r⟩, ⟨_, p⟩, ⟨_, sp⟩, ⟨_, q⟩] }

/-- Rust's shared and in-place borrows select the same product code. -/
inductive MulArgs where
  | separate (a b : Red)
  | byWord (b : Red)
  | self

def MulArgs.left (op : MulArgs) (z : Red) := match op with | .separate a _ => a | _ => z
def MulArgs.right (op : MulArgs) (z : Red) := match op with | .separate _ b | .byWord b => b | .self => z

def mulCall (f : Routines) (r : Red) (op : MulArgs) :=
  match op with
  | .separate a b => f.mul r a b
  | .byWord b => f.mul_by r b
  | .self => f.mul_self r

def mulBinding (dst x y m inv : Reg) (f : Routines) (z : Red) (op : MulArgs)
    (s u : S) (out : Red) : Binding :=
  let g := s.vg.gpr
  let r := g dst
  let p := g x
  let q := g y
  let n := g m
  let sp := g .rsp
  let a := op.left z
  let b := op.right z
  { entry := [stack s r 1024 [⟨p,320⟩, ⟨q,320⟩, ⟨n,320⟩],
      r.toNat + 320 ≤ 2^64, p.toNat + 320 ≤ 2^64, q.toNat + 320 ≤ 2^64, n.toNat + 320 ≤ 2^64,
      off r 320 sp 1024, off p 320 sp 1024, off q 320 sp 1024, off n 320 sp 1024,
      r = p ∨ apart r 320 p 320, r = q ∨ apart r 320 q 320, apart r 320 n 320]
    frame := [saved s u, outside s u r 320 1024]
    reads := [read (memWords s.vg.mem p) (words a), read (memWords s.vg.mem q) (words b),
      read (memWords s.vg.mem n) (words f.m), read (g inv).toNat f.n0.val,
      read (memWords u.vg.mem r) (words out)]
    premises := []
    pub := [⟨_, r⟩, ⟨_, p⟩, ⟨_, q⟩, ⟨_, n⟩, ⟨_, sp⟩] }

def sqrCall (f : Routines) (r : Red) (src : Option Red) (c : I32) :=
  match src with
  | some a => f.sqr r a c
  | none => f.sqr_by r c

def sqrBinding (dst x m inv cnt : Reg) (f : Routines) (z : Red) (src : Option Red) (c : I32)
    (s u : S) (out : Red) : Binding :=
  let g := s.vg.gpr
  let r := g dst
  let p := g x
  let n := g m
  let sp := g .rsp
  let k := (g cnt).setWidth 32
  { entry := [stack s r 3248 [⟨p,320⟩, ⟨n,320⟩],
      r.toNat + 320 ≤ 2^64, p.toNat + 320 ≤ 2^64, n.toNat + 320 ≤ 2^64,
      off r 320 sp 3247, off p 320 sp 3247, off n 320 sp 3247,
      r = p ∨ apart r 320 p 320, apart r 320 n 320]
    frame := [saved s u, outside s u r 288 3248]
    reads := [read (memWords s.vg.mem r) (words z), read (memWords s.vg.mem p) (words (src.getD z)),
      read (memWords s.vg.mem n) (words f.m), read (g inv).toNat f.n0.val,
      read k (BitVec.ofInt 32 c.val), read (memWords u.vg.mem r) (words out)]
    premises := [0 < c.val]
    pub := [⟨_, r⟩, ⟨_, p⟩, ⟨_, n⟩, ⟨_, sp⟩, ⟨_, k.toNat⟩] }

end rind.x86_64.rsazBinding
