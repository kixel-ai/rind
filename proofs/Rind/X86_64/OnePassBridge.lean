module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.BytesLayout
public import Rind.X86_64.Abi.ChaCha20Poly1305
public import Rind.X86_64.ChaCha20Poly1305Correct
public import Rind.X86_64.SysVProof
@[expose] public section

/-! The generic call rule gives aws-lc's one-pass ChaCha20-Poly1305 its proof's
entry state, and turns the message and tag it leaves into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.spec rind.x86_64.asm rind.x86_64.sysv
open Rind.X86_64.ChaCha20Poly1305 (constsName consts)
open rind.x86_64.chacha20poly1305asm.Entry hiding Data
namespace rind.x86_64.onepass

abbrev Fields := chacha20.low.x86_64.chacha20poly1305.Data

variable {d : CallDesc (Slice U8)} {inout aad : Slice U8} {data : Fields} {s : S}

/-- What the four descriptions say. -/
structure Describes (d : CallDesc (Slice U8)) (inout aad : Slice U8) (data : Fields) : Prop where
  args : d.args = [(.rdi, .refMut (bytes inout)), (.rdx, .imm (BitVec.ofNat 64 inout.length)),
    (.rcx, .ref (bytes aad)), (.r8, .imm (BitVec.ofNat 64 aad.length)), (.r9, .ref (bytes data) 16)]
  constants : ∀ s, d.constants s = [(s.vg.syms constsName, .ref (consts.flatMap BitVec.toLEBytes) 64)]
  same : (.rsi, .rdi) ∈ d.same
  stack : d.stack = 368
  ret : d.ret = true
  clobbers : d.clobbers = volatile
  vectors : d.low = true ∧ d.high = true ∧ d.masks = true

/-- What a call computes. -/
def Computes (isSeal : Bool) (inout aad : Slice U8) (data : Fields) (r : U128 × Slice U8) : Prop :=
  r.2.length = inout.length ∧
    Aead isSeal (bvs data.key.val) (bvs data.nonce.val) (bvs aad.val) (bvs inout.val) (bvs r.2.val) r.1.bv.toLEBytes

/-- Rust's call meets what the proof assumes, and the proof's result is what Rust relies on. -/
theorem call (isSeal avx2 : Bool) (e : sysv.Entry d s) (h : Describes d inout aad data) (zero : data.counter = 0#u32)
    (size : inout.length ≤ 2 ^ 38 - 64) (size' : aad.length < 2 ^ 63) :
    ∃ t u, Exec I (program isSeal avx2) s t u ∧ sysv.Frame d s u ∧ ∀ r : U128 × Slice U8,
      r.1.bv = u.vg.gpr .rdx ++ u.vg.gpr .rax ∧ d.Returned s.vg.gpr u.vg.mem r.2 → Computes isSeal inout aad data r := by
  have message : (bytes inout).length = (s.vg.gpr .rdx).toNat := by
    have := e.args (.rdx, .imm (BitVec.ofNat 64 inout.length)) (by simp [h.args])
    rw [show s.vg.gpr .rdx = _ from this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp
  have extra : (bytes aad).length = (s.vg.gpr .r8).toNat := by
    have := e.args (.r8, .imm (BitVec.ofNat 64 aad.length)) (by simp [h.args])
    rw [show s.vg.gpr .r8 = _ from this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp
  have words : (consts.flatMap BitVec.toLEBytes).length = 8 * consts.length := by decide +kernel
  have writes : ∀ g, refMuts d.args g = [⟨g .rdi, (s.vg.gpr .rdx).toNat⟩] := fun g => by
    simp [h.args, refMuts, message]
  have written : buf s ∈ refMuts d.args s.vg.gpr := writes _ ▸ .head _
  have msg := (e.args (.rdi, .refMut (bytes inout)) (by simp [h.args])).1
  obtain ⟨ad, -, -⟩ := e.ref (r := .rcx) (b := bytes aad) (align := 1) (by simp [h.args])
  obtain ⟨dat, -, -⟩ := e.ref (r := .r9) (b := bytes data) (align := 16) (by simp [h.args])
  obtain ⟨tab, align, -⟩ := e.const (p := s.vg.syms constsName) (b := consts.flatMap BitVec.toLEBytes) (align := 64)
    (by simp [h.constants])
  rw [message] at msg
  rw [extra] at ad
  rw [show (bytes data).length = 48 by simp] at dat
  rw [words] at tab
  have rd : s.vg.rd = [adRegion s, dataRegion s, static s] := by
    rw [e.rd, h.constants, h.args]
    simp [refs, extra, words, adRegion, dataRegion, static]
  have wr : s.vg.wr = [⟨s.vg.gpr .rsp, 8⟩, buf s] := by rw [e.wr, h.ret, writes]; rfl
  have fields : bytes data = bytes data.key ++ (bytes data.counter ++ bytes data.nonce) := rfl
  have key := range_held (o := 0) (k := 32) dat (by decide)
  rw [show s.vg.gpr .r9 + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at key
  have counter := range_held (o := 32) (k := 4) dat (by decide)
  have nonce := range_held (o := 36) (k := 12) dat (by decide)
  have clear : ∀ a ∈ [buf s, adRegion s, dataRegion s, static s], separate (stackBase s) 376 a.base a.len := by
    intro a ha x hx hx'
    have here : a ∈ s.vg.rd ++ refMuts d.args s.vg.gpr := by
      rw [rd, writes]; simp only [List.mem_cons, List.mem_append] at ha ⊢; tauto
    have low := e.frame a here x
    have high := e.ret h.ret a here x
    rw [h.stack] at low
    simp only [stackBase, Region.Contains] at hx hx' low high
    bv_omega
  obtain ⟨t, u, run, post⟩ := ok isSeal avx2 s {
    inplace := e.same _ h.same
    space := h.stack ▸ e.stack
    wr := wr
    rd := rd
    counter := by
      refine List.singleton_inj.mp (le_inj (k := 4) (by decide) ?_)
      simp only [le, List.flatMap_singleton]
      rw [read_bytes]
      refine counter.trans ?_
      rw [fields, List.drop_left' (by simp), List.take_left' (by simp), zero]
      decide +kernel
    aligned := by change _ % 64 = 0 at align; omega
    word := fun i hi => by
      rw [getElem!_pos _ i hi]
      exact (BitVec.setWidth_eq _).trans (read_le (k := 8) (by decide) tab i hi)
    frame := clear
    sep := fun x hx hx' => e.constant (static s) (by simp [h.constants, refs, words, static]) (buf s)
      (.tail _ written) x (by simp only [static, Region.Contains]; omega)
      (by simp only [buf, Region.Contains] at hx' ⊢; omega)
    size := by have : (bytes inout).length = inout.length := by simp
               omega }
  refine ⟨t, u, run, .saved h.clobbers h.vectors ?_ post.mxcsr ?_, fun r hr => ?_⟩
  · intro g hg
    exact post.saved g (by revert hg; cases g <;> decide)
  · intro y hy
    refine post.mem y ?_ ?_
    · have := hy _ List.mem_cons_self
      simp only [h.stack, Region.Contains] at this
      simp only [stackBase]
      bv_omega
    · have := hy (buf s) (.tail _ written)
      simp only [buf, Region.Contains] at this ⊢
      omega
  · obtain ⟨tag, hr⟩ := hr
    rw [Operands.Returned, writes] at hr
    have out := contents_one hr
    have len : r.2.length = inout.length := by
      have := congrArg List.length out
      rw [memoryBytes_length, ← message] at this
      simpa using this
    have result := post.result
    rw [show keyIn s = bvs data.key.val from key.trans (by
        rw [fields, List.drop_zero, List.take_left' (by simp)]
        exact flatMap_u8 _),
      show nonceIn s = bvs data.nonce.val from nonce.trans (by
        rw [fields, ← List.append_assoc, List.drop_left' (by simp), List.take_of_length_le (by simp)]
        exact flatMap_u8 _),
      show associated s = bvs aad.val from ad.trans (flatMap_u8 _),
      show input s = bvs inout.val from msg.trans (flatMap_u8 _),
      show output s u = bvs r.2.val from out.symm.trans (flatMap_u8 _),
      show chacha20poly1305asm.Entry.tag u = r.1.bv.toLEBytes from congrArg _ tag.symm] at result
    exact ⟨len, result⟩

/-- The descriptions differ only in the program they run. -/
macro "describes" : term => `(⟨rfl, fun _ => rfl, .head _, rfl, rfl, rfl, rfl, rfl, rfl⟩)

variable (inout aad data) (sse41 : chacha20.low.x86_64.cpu.HaveSse41) (avx2 : low.x86_64.cpu.HaveAvx2)
  (zero : data.counter = 0#u32) (size : inout.length ≤ 2 ^ 38 - 64) (size' : aad.length < 2 ^ 63)
include zero size size'

theorem seal_avx2_spec : chacha20.low.x86_64.chacha20poly1305.seal_avx2_call sse41 avx2 inout aad data ⦃ r =>
    Computes true inout aad data r ⦄ :=
  sysv_x86_64_call.chacha20poly1305 (.sealAvx2 sse41 avx2 inout aad data size size') _
    fun _ e => call true true e describes zero size size'

theorem open_avx2_spec : chacha20.low.x86_64.chacha20poly1305.open_avx2_call sse41 avx2 inout aad data ⦃ r =>
    Computes false inout aad data r ⦄ :=
  sysv_x86_64_call.chacha20poly1305 (.openAvx2 sse41 avx2 inout aad data size size') _
    fun _ e => call false true e describes zero size size'

theorem seal_sse_spec : chacha20.low.x86_64.chacha20poly1305.seal_sse_call sse41 inout aad data ⦃ r =>
    Computes true inout aad data r ⦄ :=
  sysv_x86_64_call.chacha20poly1305 (.sealSse sse41 inout aad data size size') _
    fun _ e => call true false e describes zero size size'

theorem open_sse_spec : chacha20.low.x86_64.chacha20poly1305.open_sse_call sse41 inout aad data ⦃ r =>
    Computes false inout aad data r ⦄ :=
  sysv_x86_64_call.chacha20poly1305 (.openSse sse41 inout aad data size size') _
    fun _ e => call false false e describes zero size size'

end rind.x86_64.onepass
