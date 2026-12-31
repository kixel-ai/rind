import Rind.X86_64.CopyRowSpec
import Rind.X86_64.S2nNist
import Rind.X86_64.SysVProof
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.Generated.S2nRsa
open Aeneas Aeneas.Std rind.spec

/-! `admin/prove lean` checks this file: a hand-written statement that says
more than its generated axiom does not follow from it. Without its bound on
the inputs' product, `bignum_montmul_p256_spec` would claim a Montgomery
product s2n-bignum's theorem does not give, and the proof the theorem uses
fails. The same proof of the statement with its bound succeeds, so the
failure is the dropped bound's. -/

namespace rind.x86_64

example (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y

set_option linter.unusedVariables false in
example (z x y : Std.Array U64 4#usize) : True := by
  fail_if_success
    have : low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
      simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y
  trivial

-- The unchecked multiply needs every word its block reads. Changing
-- only the input length from 16 to 15 must break the application.
example (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 16) (hy : y.length = 16) :
    low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
      r.1.length = z.length ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
  apply bignum_kmul_16_32_unchecked_spec_generated <;> assumption

set_option linter.unusedVariables false in
example (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 15) (hy : y.length = 16) : True := by
  fail_if_success
    have : low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
        r.1.length = z.length ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
      apply bignum_kmul_16_32_unchecked_spec_generated <;> assumption
  trivial

/-! No `CallDesc` describes a call that cannot happen. Such a call has no entry
state, so its ABI axiom would prove `False` (kixel-ai/rind#2552). -/

section
open abi sysv

-- Two slices under 2^64 bytes need not fit in memory beside the row copy's frame.
example (z table : Slice U64) (hz : z.length = 2 ^ 60) (ht : table.length = 2 ^ 60) :
    8 * z.length < 2 ^ 64 ∧ 8 * table.length < 2 ^ 64 ∧ ∀ d : CallDesc (Slice U64), d.stack = 16 →
      ∀ rest, d.args ≠ (.rdi, .refMut (bytes z)) :: (.rsi, .ref (bytes table)) :: rest := by
  refine ⟨by omega, by omega, fun d stack rest args => ?_⟩
  have fits := d.fits.2
  simp only [stack, args, Arg.room, List.map_cons, List.sum_cons, slice_length, size_u64] at fits
  change z.val.length = _ at hz
  change table.val.length = _ at ht
  omega

-- 2^64 - 48 bytes and 40 bytes fit in memory, but not both at multiples of 32, on either target.
example {R α} [Layout α] (d : Operands R α) (r s : R) (a b : List (BitVec 8)) (ha : a.length = 2 ^ 64 - 48)
    (hb : b.length = 40) : d.args ≠ [(r, .refMut a 32), (s, .ref b 32)] := by
  intro args
  have fits := d.fits.2
  simp only [args, Arg.room, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, PNat.val_ofNat] at fits
  omega

local instance (n : Nat) : Layout {bs : List (BitVec 8) // bs.length = n} := ⟨(·.1)⟩
example (a b : List (BitVec 8)) (ha : a.length = 2 ^ 64 - 48) (hb : b.length = 40) :
    ∃ d : CallDesc {bs : List (BitVec 8) // bs.length = a.length}, d.args = [(.rdi, .refMut a), (.rsi, .ref b)] :=
  ⟨{ args := [(.rdi, .refMut a), (.rsi, .ref b)], clobbers := []
     fits := by
      simp only [Arg.room, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, PNat.val_ofNat]
      omega
     room := by simp [Arg.room, ha, hb]
     onto := fun m gpr => ⟨⟨contents m (refMuts [(.rdi, .refMut a), (.rsi, .ref b)] gpr),
      by simp [refMuts, contents, memoryBytes]⟩, rfl⟩ }, rfl⟩

-- A call that returns a register writes no buffer, which `Unit` could not hold.
example (d : CallDesc Unit) (r : VG.X86_64.Reg) (bs : List (BitVec 8)) (al : ℕ+)
    (h : (r, .refMut bs al) ∈ d.args) : bs = [] := by
  obtain ⟨_, e⟩ := d.onto (fun _ => 0) (fun _ => 0)
  have := List.flatMap_eq_nil_iff.mp (Eq.symm e) ⟨0, bs.length⟩ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  simpa [memoryBytes] using this

-- One register cannot hold two arguments or be both an argument and the stack pointer,
-- and one symbol cannot name two statics.
example (d : CallDesc Unit) (r : VG.X86_64.Reg) (a b : Arg) : d.args ≠ [(r, a), (r, b)] := fun args => by
  simpa [args] using d.distinct.1
example (d : CallDesc Unit) (a : Arg) : d.args ≠ [(.rsp, a)] := fun args => by simpa [args] using d.distinct.1
example (d : CallDesc Unit) (n : String) (a b : Arg) : d.statics ≠ [(n, a), (n, b)] := fun statics => by
  simpa [statics] using d.symbols

-- A static has only the alignment that Rust states for its path.
example (n path other : String) (words : List (BitVec 64)) (align : ℕ+) (h : path ≠ other) :
    aligned [(n, path, words)] [(other, align)] = [(n, .ref (words.flatMap BitVec.toLEBytes))] := by
  simp [aligned, List.lookup, beq_eq_false_iff_ne.mpr h]

-- A register that repeats an argument is not itself passed one, and repeats no other repeat.
example (d : CallDesc Unit) (r q : VG.X86_64.Reg) (a : Arg) (args : d.args = [(r, a)]) : d.same ≠ [(r, q)] :=
  fun same => by simpa [args, same] using d.distinct.1
example (d : CallDesc Unit) (r q : VG.X86_64.Reg) : d.same ≠ [(r, q), (q, r)] := fun same => by
  simpa [same] using d.distinct.2

-- A limit leaves room for the stack and the return address, and none lets them pass the end of memory.
example (d : CallDesc Unit) (ret : d.ret = true) (limit : d.limit = some (2 ^ 12)) : d.stack ≠ 2 ^ 12 - 8 :=
  fun stack => by
    have := d.room
    simp only [limit, stack, ret, true_or, ↓reduceIte, Option.getD_some] at this
    omega
example (d : CallDesc Unit) (ret : d.ret = true) : d.stack ≠ 2 ^ 64 - 7 := fun stack => by
  have := d.room
  simp only [stack, ret, true_or, ↓reduceIte] at this
  omega

-- A stack at the alignment System V gives a function may need up to 15 bytes more.
example (d : CallDesc Unit) (sp16 : d.sp16 = true) (ret : d.ret = true) : d.stack ≠ 2 ^ 64 - 22 := fun stack => by
  have := d.room
  simp only [stack, sp16, ret, true_or, ↓reduceIte] at this
  omega

-- A call of VG's code keeps its callee-saved registers, and memory outside its buffers and stack.
example {α} (d : CallDesc Unit) (rust : Result α) (code) (value) (masks) (clobbers : d.clobbers = volatile)
    (none : refMuts d.args = fun _ => []) (s u : VG.X86_64.State) (f : (d.vg rust code value masks).frame s u) :
    u.gpr .rbx = s.gpr .rbx ∧ Outside [⟨s.gpr .rsp - BitVec.ofNat 64 d.stack, d.stack⟩] s.mem u.mem :=
  ⟨f.gpr .rbx (by rw [clobbers]; decide), by simpa [Operands.owned, none, ofVg] using f.mem⟩

-- A register that stands for a pushed pointer names what Rust pushed, whatever the register holds, and its buffer is
-- where that points.
example {α} (d : CallDesc Unit) (rust : Result α) (code) (value) (masks) (ok) (tag : List (BitVec 8))
    (arg : (.rax, .ref tag) ∈ d.args) (s : VG.X86_64.State) (e : (d.vgPushed rust code [(.rax, 0)] value masks ok).entry s) :
    memoryBytes s.mem (s.mem.readW (s.gpr .rsp + 8) 64) tag.length = tag := (e.args _ arg).1

-- A description that does not mention the vector registers, masks or return address keeps them all, and one
-- that names no stack alignment, pushed argument, static, repeated register or limit has none.
example (o : Operands VG.X86_64.Reg Unit) (distinct) (symbols) (room) :
    let d : CallDesc Unit := { o with distinct, symbols, room }
    (d.low, d.high, d.masks, d.ret, d.sp16) = (false, false, false, false, false) ∧
      d.pushed = [] ∧ d.statics = [] ∧ d.same = [] ∧ d.limit = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Returning an `i32` drops the upper half of `rax` and all of `rdx`.
example (rdx rdx' hi hi' : BitVec 64) (lo : BitVec 32) :
    (Returns.read (rdx ++ (hi <<< 32 ||| lo.setWidth 64)) : I32) =
      Returns.read (rdx' ++ (hi' <<< 32 ||| lo.setWidth 64)) := by
  apply (IScalar.eq_equiv_bv_eq ..).mpr
  change BitVec.setWidth 32 (rdx ++ (hi <<< 32 ||| lo.setWidth 64)) =
    BitVec.setWidth 32 (rdx' ++ (hi' <<< 32 ||| lo.setWidth 64))
  bv_decide

end

end rind.x86_64
