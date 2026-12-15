module
public import Rind.X86_64.VpaesCtr
public import Rind.X86_64.VpaesCbc
@[expose] public section

/-!
# From the in-place mode calls to their block equations

The call bindings use the slice length, equal input and output pointers
and a shared schedule. CBC's writable IV is the copy local to the Rust
wrapper. Its value after the call is unobservable by the caller.
-/

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.symmetric
open rind.x86_64.low.x86_64.vpaes_x86_64
open rind.x86_64.symmetric.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes

def batch (a : Algorithm) (kw : List (BitVec 32)) (iv : Block) (blocks : Slice Block)
    (s : State) (p : Stack) (ptr : VG.Addr) : Mode :=
  ⟨⟨s, p, a, kw, ptr⟩, blocks.length, fun i => loadBytes blocks.val[i]!.val, loadBytes iv.val⟩

def ReturnedBlocks (b : Mode) (Q : Slice Block → Prop) (u : State) :=
  saved u = saved b.start ∧ b.stack.At u ∧ VG.Frame b.changes b.start.vg.mem u.vg.mem ∧
  ∀ r : Slice Block, r.length = b.n →
    (∀ i < b.n, loadBytes r.val[i]!.val = u.vg.mem.readW (b.buf i) 128) → Q r

/-- Bind the System V block count and buffers of `ctr_spec`. -/
axiom ctr_ffi {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length < 2 ^ 63) (Q : Slice Block → Prop)
    (run : ∀ s p ptr, let b := batch a kw iv blocks s p ptr
      b.Valid false → s.vg.gpr .rdx = BitVec.ofNat 64 blocks.length →
      VG.WP isa ctr32EncryptBlocks s (ReturnedBlocks b Q)) :
    VpaesKey.ctr32 k iv blocks ⦃ r => Q r ⦄

theorem KeyIs.ctr32 {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length < 2 ^ 63) :
    VpaesKey.Insts.RindLowGenericCtrCtr32.ctr32 k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt a kw (aesCtr32Block (loadBytes iv.val) i) ⦄ := by
  apply ctr_ffi h _ _ hn
  intro s p ptr b hb len
  exact VG.WP.mono (ctr_spec hb len) fun u hu => ⟨hu.keep, hu.stack, hu.frame,
    fun _ hl hr => ⟨hl, fun i hi => (hr i hi).trans (hu.result i hi)⟩⟩

def CbcSchedule (a : Algorithm) (kw : List (BitVec 32)) : CbcKey → Bool → Prop
  | .enc k, false => KeyIs a kw k
  | .dec k, true => DecKeyIs a kw k
  | _, _ => False

/-- Bind the byte count, IV copy and low 32 bits of R9 of `cbc_spec`. -/
axiom cbc_ffi {a kw key dec} (h : CbcSchedule a kw key dec) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length < 2 ^ 63) (Q : Slice Block → Prop)
    (run : ∀ s p ptr, let b := batch a kw iv blocks s p ptr
      b.CbcCall dec → VG.WP isa Rind.X86_64.Vpaes.cbcEncrypt s (ReturnedBlocks b Q)) :
    cbc_call blocks (16 * blocks.length) key iv (if dec then 0 else 1) ⦃ r => Q r ⦄

private theorem cbc_run {a kw key dec} (h : CbcSchedule a kw key dec) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) (Q : Slice Block → Prop)
    (done : ∀ s p ptr, let b := batch a kw iv blocks s p ptr
      ∀ r : Slice Block, r.length = blocks.length →
        (∀ i < blocks.length, loadBytes r.val[i]!.val = b.cbc dec i) → Q r) :
    cbc blocks key iv (if dec then 0 else 1) ⦃ r => Q r ⦄ := by
  rw [cbc, ite_eq_left (by omega)]
  have hu : Usize.max < 2 ^ 64 := by
    rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
  apply cbc_ffi h _ _ (by omega)
  intro s p ptr b hb
  refine VG.WP.mono (cbc_spec hb) ?_
  rintro u ⟨hu, _⟩
  exact ⟨hu.keep, hu.stack, hu.frame, fun r hl hr =>
    done s p ptr r hl fun i hi => (hr i hi).trans (hu.result i hi)⟩

theorem KeyIs.cbc_encrypt {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesKey.cbc_encrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt a kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i-1]!.val) ⦄ := by
  apply cbc_run (key := .enc k) (dec := false) (a := a) (kw := kw) h iv blocks hn
  intro s p ptr b r hl hr
  refine ⟨hl, ?_⟩
  intro i hi
  rw [hr i hi]
  cases i with
  | zero => rfl
  | succ i =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, hr i (by omega)]
    rfl

theorem DecKeyIs.cbc_decrypt {a kw k} (h : DecKeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesDecKey.cbc_decrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesDecrypt a kw (loadBytes blocks.val[i]!.val) ^^^
          if i = 0 then loadBytes iv.val else loadBytes blocks.val[i-1]!.val ⦄ := by
  apply cbc_run (key := .dec k) (dec := true) (a := a) (kw := kw) h iv blocks hn
  intro s p ptr b r hl hr
  refine ⟨hl, ?_⟩
  intro i hi
  rw [hr i hi]
  cases i <;> rfl

end rind.x86_64.vpaes
