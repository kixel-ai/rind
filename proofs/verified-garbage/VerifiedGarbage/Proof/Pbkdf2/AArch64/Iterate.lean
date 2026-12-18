module

public import VerifiedGarbage.Proof.Pbkdf2.MdStep
public import VerifiedGarbage.Proof.Pbkdf2.Contract
import VerifiedGarbage.Proof.Pbkdf2.Memory
import VerifiedGarbage.Proof.MdStream.AArch64.Words
import VerifiedGarbage.Proof.Hmac.Generic.Common
public import VerifiedGarbage.Impl.Pbkdf2.AArch64
public import VerifiedGarbage.Proof.MdStream.AArch64.Common
public import VerifiedGarbage.Proof.MdStream.AArch64.OneShot
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Hmac.Common
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Spec.Sha256
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha256.Stream
public import VerifiedGarbage.Impl.MdStream.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.MdStream.Spec
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Impl.MdStream.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.MdStream.Spec
meta import VerifiedGarbage.Proof.Framework.AArch64.Call
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.MdStream.AArch64.Common
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-! ### `Pbkdf2.AArch64.Compress`, which this module and modules that import it used -/

section

/-!
# A Merkle–Damgård compression function on AArch64, called on one block

The contract of a compression function with blocks of any size `B` (`compK`,
which is that of the streaming proofs, `Proof/MdStream/AArch64/Common.lean`,
for any block size), what its callers need of an implementation (`CompOk`:
correct, constant time, without frames), and the call of it on one block
through the streaming code's `compressAt`, in one run (`compressAt_ok`) and in
two (`compressAt_rel`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.AArch64

open VG VG.AArch64 VG.Proof.MdStream
open VG.Impl.MdStream.AArch64 (compressAt compressWith mov)
open VG.Proof.MdStream.AArch64 (Upd wp_mov wp_movz)

section
variable {B N L : Nat} (H : Md B N L) (so : Nat)

/-- The contract of the compression function: updates the `N`-byte hash
value at `x0` with the `x2` blocks of `B` bytes at `x1`, with scratch space
`x3` (`so` bytes). -/
def compK : Contract isa where
  pre s :=
    let state : Region := ⟨s.gpr .x0, N⟩
    let blocks : Region := ⟨s.gpr .x1, B * (s.gpr .x2).toNat⟩
    let scratch : Region := ⟨s.gpr .x3, so⟩
    s.rd = [blocks] ∧ s.wr = [state, scratch] ∧
    state.Disjoint scratch ∧ blocks.Disjoint state ∧ blocks.Disjoint scratch
  post s s' :=
    H.stateAt s'.mem (s.gpr .x0) =
      H.compressBlocks (H.stateAt s.mem (s.gpr .x0)) s.mem (s.gpr .x1) (s.gpr .x2).toNat
  pub s₁ s₂ :=
    s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧
    s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp

/-- What a caller needs of an implementation of the compression function:
that it is correct and constant time, pushes no frames, and its checked
instructions do not write callee-saved SIMD registers. -/
structure CompOk (code : Prog isa) : Prop where
  verified : ∀ s, (compK H so).pre s → ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ (compK H so).post s s'
  ct : ConstantTime isa (compK H so).pre (compK H so).pub code
  noFrames : code.noFrames = true
  /-- Existing MD wrappers require untouched callee-saved SIMD registers. -/
  keepsV : code.allInstrs keepsV = true

end

section
variable {B N L : Nat} {H : Md B N L} {so : Nat}

/-- What the call of the compression function on the block at `x1`, into the
hash value at `x19`, with scratch space at `x20`, needs. -/
structure CallOk (s : State) (N B so : Nat) (st scr src : Addr) : Prop where
  x19 : s.gpr .x19 = st
  x20 : s.gpr .x20 = scr
  x1 : s.gpr .x1 = src
  st_scr : Region.Disjoint ⟨st, N⟩ ⟨scr, so⟩
  src_st : Region.Disjoint ⟨src, B⟩ ⟨st, N⟩
  src_scr : Region.Disjoint ⟨src, B⟩ ⟨scr, so⟩
  cov : Covers [⟨src, B⟩, ⟨st, N⟩, ⟨scr, so⟩] (s.rd ++ s.wr)
  covW : Covers [⟨st, N⟩, ⟨scr, so⟩] s.wr

theorem one_toNat : (BitVec.setWidth 64 (1 : BitVec 16)).toNat = 1 := rfl

/-- The state after the instructions that set up the call. -/
structure CSetup (s t : State) : Prop where
  x0 : t.gpr .x0 = s.gpr .x19
  x1 : t.gpr .x1 = s.gpr .x1
  x2 : t.gpr .x2 = BitVec.setWidth 64 (1 : BitVec 16)
  x3 : t.gpr .x3 = s.gpr .x20
  keep : ∀ r ∈ preserved, t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem csetup_ok (s : State) :
    WP isa (.block [mov .x0 .x19, .movz .x .x2 1 0, mov .x3 .x20]) s (CSetup s) := by
  refine wp_mov fun s₁ u₁ => wp_movz fun s₂ u₂ => wp_mov fun s₃ u₃ => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_, by rw [u₃.mem, u₂.mem, u₁.mem], by rw [u₃.rd, u₂.rd, u₁.rd],
    by rw [u₃.wr, u₂.wr, u₁.wr], by rw [u₃.sp, u₂.sp, u₁.sp]⟩
  · rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  · rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₃.other _ (by decide), u₂.gpr]
  · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
  · have : r ≠ .x0 ∧ r ≠ .x2 ∧ r ≠ .x3 := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [u₃.other _ this.2.2, u₂.other _ this.2.1, u₁.other _ this.1]

theorem call_pre {s t : State} {st scr src : Addr} (h : CallOk s N B so st scr src) (hs : CSetup s t) :
    (compK H so).pre (t.callEntry.withRegions [⟨src, B * (t.callEntry.gpr .x2).toNat⟩] [⟨st, N⟩, ⟨scr, so⟩]) := by
  have c0 : t.callEntry.gpr .x0 = st := (State.callEntry_gpr _ (by decide)).trans (hs.x0.trans h.x19)
  have c1 : t.callEntry.gpr .x1 = src := (State.callEntry_gpr _ (by decide)).trans (hs.x1.trans h.x1)
  have c2 : t.callEntry.gpr .x2 = BitVec.setWidth 64 (1 : BitVec 16) :=
    (State.callEntry_gpr _ (by decide)).trans hs.x2
  have c3 : t.callEntry.gpr .x3 = scr := (State.callEntry_gpr _ (by decide)).trans (hs.x3.trans h.x20)
  simp only [compK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, c0, c1, c2, c3, one_toNat,
    Nat.mul_one]
  exact ⟨trivial, trivial, h.st_scr, h.src_st, h.src_scr⟩

theorem c2_eq (t : State) (hs : t.gpr .x2 = BitVec.setWidth 64 (1 : BitVec 16)) :
    B * (t.callEntry.gpr .x2).toNat = B := by
  rw [State.callEntry_gpr _ (by decide), hs, one_toNat, Nat.mul_one]

/-- Compressing the block at `x1` into the hash value at `x19`, with scratch
space at `x20`: the callee-saved registers other than `x30` are kept. -/
theorem compressAt_ok {name : String} {code : Prog isa} (hf : CompOk H so code) {s : State}
    {st scr src : Addr} (h : CallOk s N B so st scr src) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r) →
      s'.sp = s.sp → Frame [⟨st, N⟩, ⟨scr, so⟩] s.mem s'.mem →
      H.stateAt s'.mem st = H.compress (H.stateAt s.mem st) (H.blockAt s.mem src) → Q s') :
    WP isa (compressAt name code) s Q := by
  unfold compressAt compressWith
  refine WP.seq (WP.mono (csetup_ok s) fun t hs => ?_)
  have e := c2_eq (B := B) t hs.x2
  have hpre := call_pre (H := H) h hs
  rw [e] at hpre
  refine WP.call (k := compK H so) hf.verified hpre ?_ ?_ ?_ hf.noFrames
  · rw [hs.rd, hs.wr]; simpa using h.cov
  · rw [hs.wr]; exact h.covW
  · intro s' hrd hwr hsp hfr hcs _ hpost
    have c0 : t.callEntry.gpr .x0 = st := (State.callEntry_gpr _ (by decide)).trans (hs.x0.trans h.x19)
    have c1 : t.callEntry.gpr .x1 = src := (State.callEntry_gpr _ (by decide)).trans (hs.x1.trans h.x1)
    have c2 : (t.callEntry.gpr .x2).toNat = 1 := by
      rw [State.callEntry_gpr _ (by decide), hs.x2, one_toNat]
    simp only [compK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, c0, c1, c2,
      hs.mem] at hpost
    rw [hs.mem] at hfr
    refine hQ s' (hrd.trans hs.rd) (hwr.trans hs.wr) (fun r hr h30 => (hcs r hr h30).trans (hs.keep r hr))
      (hsp.trans hs.sp) hfr ?_
    rw [hpost, Md.compressBlocks_one]

/-- `compressAt` is constant time, in runs that call it on the same regions. -/
theorem compressAt_rel {name : String} {code : Prog isa} (hf : CompOk H so code) {st scr src : Addr}
    {P' : State → State → Prop}
    (hP : ∀ s₁ s₂, P' s₁ s₂ → CallOk s₁ N B so st scr src ∧ CallOk s₂ N B so st scr src ∧ s₁.sp = s₂.sp) :
    RelCT isa P' (compressAt name code) fun _ _ => True := by
  unfold compressAt compressWith
  have su := (RelCT.taint (A := taint) (P := P') (Taint.ofRegs [])
    (fun s₁ s₂ hp => ⟨(hP s₁ s₂ hp).2.2, fun r hr => by simp at hr⟩)
    (c := .block [mov .x0 .x19, .movz .x .x2 1 0, mov .x3 .x20]) (by taint_decide)).wpDep
      (F := CSetup) fun s₁ s₂ _ => ⟨csetup_ok s₁, csetup_ok s₂⟩
  refine su.seq (RelCT.call (k := compK H so) hf.verified hf.ct [⟨src, B⟩] [⟨st, N⟩, ⟨scr, so⟩]
    fun t₁ t₂ ⟨_, σ₁, σ₂, hp, h₁, h₂⟩ => ?_)
  obtain ⟨c₁, c₂, hsp⟩ := hP σ₁ σ₂ hp
  have p₁ := call_pre (H := H) c₁ h₁
  have p₂ := call_pre (H := H) c₂ h₂
  rw [c2_eq t₁ h₁.x2] at p₁
  rw [c2_eq t₂ h₂.x2] at p₂
  refine ⟨p₁, p₂, ?_, by rw [h₁.rd, h₁.wr]; simpa using c₁.cov, by rw [h₁.wr]; exact c₁.covW,
    by rw [h₂.rd, h₂.wr]; simpa using c₂.cov, by rw [h₂.wr]; exact c₂.covW⟩
  simp only [compK, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
    State.callEntry_gpr _ (by decide : Reg.x0 ∉ linkRegs), State.callEntry_gpr _ (by decide : Reg.x1 ∉ linkRegs),
    State.callEntry_gpr _ (by decide : Reg.x2 ∉ linkRegs), State.callEntry_gpr _ (by decide : Reg.x3 ∉ linkRegs),
    h₁.x0, h₂.x0, h₁.x1, h₂.x1, h₁.x2, h₂.x2, h₁.x3, h₂.x3, c₁.x19, c₂.x19, c₁.x1, c₂.x1, c₁.x20, c₂.x20,
    h₁.sp, h₂.sp, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

end

end VG.Proof.Pbkdf2.AArch64

end

end

/-! ### `Pbkdf2.AArch64.Copy`, which this module and modules that import it used -/

section

/-!
# PBKDF2-HMAC's iteration on AArch64: copying words

What the copies of `Impl/Pbkdf2/AArch64.lean` write: of 32-bit words (`cp32`),
of 16 bytes at a time through `x9` and `x10` (`copyW`), and those through
bases of their own (`copyB`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.AArch64

open VG VG.AArch64
open VG.Impl.Pbkdf2.AArch64 (cp32 cp128 copy32 copyW copyB)
open VG.Proof.MdStream.AArch64 (wp_ldr wp_str wp_ldr32 wp_str32 wp_addImm add_ofNat Upd Mupd)
open VG.Proof.MdStream.AArch64.OneShot (wp_ldp wp_stp ofNat_add8 Upd2)
open VG.Proof.Sha256.Stream (writeBytes writeBytes_nil)
open VG.Proof.Hmac.Common (copy_mem bytesAt_zero)
open VG.Spec.Sha256 (bytesAt)

/-- `n` copies of 32-bit words write the `4 n` bytes at `src + o₁` to `dst + o₂`. -/
theorem copy32_ok {src dst : Reg} (hs : src ≠ .x9) (hd : dst ≠ .x9) (o₁ o₂ : Nat) (n : Nat)
    (h₁ : o₁ % 4 = 0 ∧ o₁ + 4 * n ≤ 4096 * 4) (h₂ : o₂ % 4 = 0 ∧ o₂ + 4 * n ≤ 4096 * 4) :
    ∀ (rest : List Instr) (s : State) (Q : State → Prop),
    (∀ k < n, InRegions (s.rd ++ s.wr) (s.gpr src + BitVec.ofNat 64 o₁ + BitVec.ofNat 64 (4 * k)) 4) →
    (∀ k < n, InRegions s.wr (s.gpr dst + BitVec.ofNat 64 o₂ + BitVec.ofNat 64 (4 * k)) 4) →
    Mem.Sep (s.gpr src + BitVec.ofNat 64 o₁) (4 * n) (s.gpr dst + BitVec.ofNat 64 o₂) (4 * n) →
    (∀ s', (∀ r, r ≠ .x9 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem (s.gpr dst + BitVec.ofNat 64 o₂)
        (bytesAt s.mem (s.gpr src + BitVec.ofNat 64 o₁) (4 * n)) → WP isa (.block rest) s' Q) →
    WP isa (.block ((List.range n).flatMap (cp32 src dst o₁ o₂) ++ rest)) s Q := by
  induction n with
  | zero =>
    intro rest s Q _ _ _ k
    exact k s (fun _ _ => rfl) rfl rfl rfl (by rw [Nat.mul_zero, bytesAt_zero, writeBytes_nil])
  | succ n ih =>
    intro rest s Q hin hout hsep k
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine ih ⟨h₁.1, by omega_using [h₁]⟩ ⟨h₂.1, by omega_using [h₂]⟩ _ s Q (fun j hj => hin j (by omega_using [hj]))
      (fun j hj => hout j (by omega_using [hj])) (fun x hx hy => hsep x (by omega_using [hx]) (by omega_using [hy]))
      fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
    simp only [cp32, List.cons_append, List.nil_append]
    refine wp_ldr32 (a := s.gpr src + BitVec.ofNat 64 o₁ + BitVec.ofNat 64 (4 * n)) ⟨by omega_using [h₁], by omega_using [h₁]⟩
      (by rw [g₁ _ hs, add_ofNat]) (by rw [rd₁, wr₁]; exact hin n (by omega_using [])) fun s₂ u₂ => ?_
    refine wp_str32 (a := s.gpr dst + BitVec.ofNat 64 o₂ + BitVec.ofNat 64 (4 * n)) ⟨by omega_using [h₂], by omega_using [h₂]⟩
      (by rw [u₂.other _ hd, g₁ _ hd, add_ofNat]) (by rw [u₂.wr, wr₁]; exact hout n (by omega_using []))
      fun s₃ g₃ => k s₃ (fun r hr => by rw [g₃.gpr, u₂.other r hr, g₁ r hr])
        (by rw [g₃.rd, u₂.rd, rd₁]) (by rw [g₃.wr, u₂.wr, wr₁]) (by rw [g₃.sp, u₂.sp, sp₁]) ?_
    have hlt : 4 * n + 4 < 2 ^ 64 := by omega_using [h₁]
    rw [g₃.mem, u₂.gpr, u₂.mem, m₁, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
      Nat.mul_succ]
    exact copy_mem s.mem _ _ n 4 (by rwa [← Nat.mul_succ]) hlt

/-- A 64-bit read is unchanged by a 64-bit write elsewhere. -/
theorem readW_writeW_sep {m : Mem} {a b : Addr} (v : BitVec 64) (h : Mem.Sep a 8 b 8) :
    (m.writeW b v).readW a 64 = m.readW a 64 := by
  simp only [Mem.readW, Mem.writeW]
  exact congrArg _ (Mem.read_write_sep h (by decide))

/-- One more 16-byte word copied from `A` to `B`, as two 64-bit words both
read before either is written. -/
theorem copy16_mem (m : Mem) (A B : Addr) (o : Nat) (h8 : o % 8 = 0)
    (hsep : Mem.Sep A (o + 16) B (o + 16)) (hlt : o + 16 < 2 ^ 64) :
    ((writeBytes m B (bytesAt m A o)).writeW (B + BitVec.ofNat 64 o)
        ((writeBytes m B (bytesAt m A o)).readW (A + BitVec.ofNat 64 o) 64)).writeW
      (B + BitVec.ofNat 64 o + 8) ((writeBytes m B (bytesAt m A o)).readW (A + BitVec.ofNat 64 o + 8) 64) =
      writeBytes m B (bytesAt m A (o + 16)) := by
  obtain ⟨q, rfl⟩ : ∃ q, o = 8 * q := ⟨o / 8, by omega_arith⟩
  obtain e1 := copy_mem m A B q 8 (fun x hx hy => hsep x (by omega_arith) (by omega_arith)) (by omega_arith)
  obtain e2 := copy_mem m A B (q + 1) 8 (fun x hx hy => hsep x (by omega_arith) (by omega_arith)) (by omega_arith)
  simp only [Nat.reduceMul] at e1 e2
  rw [show 8 * q + 8 = 8 * (q + 1) by omega_arith] at e1
  rw [show 8 * (q + 1) + 8 = 8 * q + 16 by omega_arith] at e2
  obtain sep : Mem.Sep (A + BitVec.ofNat 64 (8 * (q + 1))) 8 (B + BitVec.ofNat 64 (8 * q)) 8 := by
    intro x hx hy
    apply hsep x (by
      rw [show x - A = (x - (A + BitVec.ofNat 64 (8 * (q + 1)))) + BitVec.ofNat 64 (8 * (q + 1)) by
        rw [← BitVec.sub_sub, BitVec.sub_add_cancel], BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 8 * (q + 1) < 2 ^ 64 by omega_arith)]
      have := Nat.mod_le ((x - (A + BitVec.ofNat 64 (8 * (q + 1)))).toNat + 8 * (q + 1)) (2 ^ 64)
      omega_arith)
    rw [show x - B = (x - (B + BitVec.ofNat 64 (8 * q))) + BitVec.ofNat 64 (8 * q) by
      rw [← BitVec.sub_sub, BitVec.sub_add_cancel], BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * q < 2 ^ 64 by omega_arith)]
    have := Nat.mod_le ((x - (B + BitVec.ofNat 64 (8 * q))).toNat + 8 * q) (2 ^ 64)
    omega_arith
  obtain e3 : (writeBytes m B (bytesAt m A (8 * q))).readW (A + BitVec.ofNat 64 (8 * q) + 8) 64 =
      (writeBytes m B (bytesAt m A (8 * (q + 1)))).readW (A + BitVec.ofNat 64 (8 * (q + 1))) 64 := by
    rw [← e1, ofNat_add8, show 8 * q + 8 = 8 * (q + 1) by omega_arith, readW_writeW_sep _ sep]
  rw [e3, e1, ofNat_add8, show 8 * q + 8 = 8 * (q + 1) by omega_arith, e2]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- The load half of `cp128`: 16 bytes at `a` into `x9` and `x10`. -/
theorem ld16_ok {src : Reg} {o : Nat} {a : Addr} (hs : src ≠ .x9) (ho : o % 8 = 0 ∧ o + 16 ≤ 32768)
    (ha : s.gpr src + BitVec.ofNat 64 o = a) (h₁ : InRegions (s.rd ++ s.wr) a 8)
    (h₂ : InRegions (s.rd ++ s.wr) (a + 8) 8)
    (k : ∀ s', Upd2 s s' .x9 .x10 (s.mem.readW a 64) (s.mem.readW (a + 8) 64) → WP isa (.block is) s' Q) :
    WP isa (.block ((if o ≤ 496 then ([.ldp .x9 .x10 src o] : List Instr)
      else [.ldr .x .x9 src o, .ldr .x .x10 src (o + 8)]) ++ is)) s Q := by
  split
  · exact wp_ldp (by decide) ⟨ho.1, by omega_arith⟩ ha h₁ h₂ k
  · simp only [List.cons_append, List.nil_append]
    refine wp_ldr ⟨ho.1, by omega_arith⟩ ha h₁ fun s₁ u₁ => ?_
    refine wp_ldr (a := a + 8) ⟨by omega_arith, by omega_arith⟩ (by rw [u₁.other _ hs, ← ha, ofNat_add8])
      (by rw [u₁.rd, u₁.wr]; exact h₂) fun s₂ u₂ => ?_
    exact k s₂ ⟨by rw [u₂.other _ (by decide), u₁.gpr], by rw [u₂.gpr, u₁.mem],
      fun r h1 h2 => by rw [u₂.other r h2, u₁.other r h1], by rw [u₂.mem, u₁.mem],
      by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], by rw [u₂.sp, u₁.sp]⟩

/-- The store half of `cp128`: `x9` and `x10` to the 16 bytes at `a`. -/
theorem st16_ok {dst : Reg} {o : Nat} {a : Addr} (ho : o % 8 = 0 ∧ o + 16 ≤ 32768)
    (ha : s.gpr dst + BitVec.ofNat 64 o = a) (h₁ : InRegions s.wr a 8) (h₂ : InRegions s.wr (a + 8) 8)
    (k : ∀ s', Mupd s s' ((s.mem.writeW a (s.gpr .x9)).writeW (a + 8) (s.gpr .x10)) →
      WP isa (.block is) s' Q) :
    WP isa (.block ((if o ≤ 496 then ([.stp .x9 .x10 dst o] : List Instr)
      else [.str .x .x9 dst o, .str .x .x10 dst (o + 8)]) ++ is)) s Q := by
  split
  · exact wp_stp ⟨ho.1, by omega_arith⟩ ha h₁ h₂ k
  · simp only [List.cons_append, List.nil_append]
    refine wp_str ⟨ho.1, by omega_arith⟩ ha h₁ fun s₁ u₁ => ?_
    refine wp_str (a := a + 8) ⟨by omega_arith, by omega_arith⟩ (by rw [u₁.gpr, ← ha, ofNat_add8])
      (by rw [u₁.wr]; exact h₂) fun s₂ u₂ => ?_
    exact k s₂ ⟨by rw [u₂.gpr, u₁.gpr], by rw [u₂.mem, u₁.gpr, u₁.mem], by rw [u₂.rd, u₁.rd],
      by rw [u₂.wr, u₁.wr], by rw [u₂.sp, u₁.sp]⟩

end

/-- `c` 16-byte words from `src + o₁` to `dst + o₂`. -/
theorem copy128_ok {src dst : Reg} (hs : src ≠ .x9 ∧ src ≠ .x10) (hd : dst ≠ .x9 ∧ dst ≠ .x10)
    (o₁ o₂ : Nat) (c : Nat) (h₁ : o₁ % 8 = 0 ∧ o₁ + 16 * c ≤ 32768) (h₂ : o₂ % 8 = 0 ∧ o₂ + 16 * c ≤ 32768) :
    ∀ (rest : List Instr) (s : State) (Q : State → Prop),
    (∀ k < c, ∀ j < 2, InRegions (s.rd ++ s.wr)
      (s.gpr src + BitVec.ofNat 64 o₁ + BitVec.ofNat 64 (16 * k + 8 * j)) 8) →
    (∀ k < c, ∀ j < 2, InRegions s.wr (s.gpr dst + BitVec.ofNat 64 o₂ + BitVec.ofNat 64 (16 * k + 8 * j)) 8) →
    Mem.Sep (s.gpr src + BitVec.ofNat 64 o₁) (16 * c) (s.gpr dst + BitVec.ofNat 64 o₂) (16 * c) →
    (∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem (s.gpr dst + BitVec.ofNat 64 o₂)
        (bytesAt s.mem (s.gpr src + BitVec.ofNat 64 o₁) (16 * c)) → WP isa (.block rest) s' Q) →
    WP isa (.block ((List.range c).flatMap (cp128 src dst o₁ o₂) ++ rest)) s Q := by
  induction c with
  | zero =>
    intro rest s Q _ _ _ k
    exact k s (fun _ _ _ => rfl) rfl rfl rfl (by rw [Nat.mul_zero, bytesAt_zero, writeBytes_nil])
  | succ c ih =>
    intro rest s Q hin hout hsep k
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine ih ⟨h₁.1, by omega_arith⟩ ⟨h₂.1, by omega_arith⟩ _ s Q (fun j hj => hin j (by omega_arith))
      (fun j hj => hout j (by omega_arith)) (fun x hx hy => hsep x (by omega_arith) (by omega_arith))
      fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
    simp only [cp128, List.append_assoc]
    obtain i0 := hin c (by omega_arith) 0 (by omega_arith)
    obtain i1 := hin c (by omega_arith) 1 (by omega_arith)
    obtain o0 := hout c (by omega_arith) 0 (by omega_arith)
    obtain o1 := hout c (by omega_arith) 1 (by omega_arith)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at i0 i1 o0 o1
    rw [add_ofNat] at i0 i1 o0 o1
    rw [← Nat.add_assoc, ← ofNat_add8] at i1 o1
    refine ld16_ok (a := s.gpr src + BitVec.ofNat 64 (o₁ + 16 * c)) hs.1 ⟨by omega_arith, by omega_arith⟩
      (by rw [g₁ _ hs.1 hs.2]) (by rw [rd₁, wr₁]; exact i0) (by rw [rd₁, wr₁]; exact i1) fun s₂ u₂ => ?_
    refine st16_ok (a := s.gpr dst + BitVec.ofNat 64 (o₂ + 16 * c)) ⟨by omega_arith, by omega_arith⟩
      (by rw [u₂.other _ hd.1 hd.2, g₁ _ hd.1 hd.2]) (by rw [u₂.wr, wr₁]; exact o0)
      (by rw [u₂.wr, wr₁]; exact o1) fun s₃ g₃ => k s₃
        (fun r h9 h10 => by rw [g₃.gpr, u₂.other r h9 h10, g₁ r h9 h10])
        (by rw [g₃.rd, u₂.rd, rd₁]) (by rw [g₃.wr, u₂.wr, wr₁]) (by rw [g₃.sp, u₂.sp, sp₁]) ?_
    rw [g₃.mem, u₂.gpr₁, u₂.gpr₂, u₂.mem, m₁, ← add_ofNat, ← add_ofNat, Nat.mul_succ]
    exact copy16_mem s.mem _ _ (16 * c) (by omega_arith) (by rwa [← Nat.mul_succ]) (by omega_arith)

/-- `copyW src so dst d n` writes the `n` bytes (a multiple of 4) at `src + so` to `dst + d`. -/
theorem copyW_ok {src dst : Reg} (hs : src ≠ .x9 ∧ src ≠ .x10) (hd : dst ≠ .x9 ∧ dst ≠ .x10)
    (wide : Bool) (o₁ o₂ n : Nat) (hn : n % 4 = 0) (h₁ : o₁ % 4 = 0 ∧ o₁ + n ≤ 4096 * 4) (h₂ : o₂ % 4 = 0 ∧ o₂ + n ≤ 4096 * 4)
    (rest : List Instr) (s : State) (Q : State → Prop)
    (hin : ∀ a w, 0 < w → a + w ≤ n → InRegions (s.rd ++ s.wr) (s.gpr src + BitVec.ofNat 64 o₁ + BitVec.ofNat 64 a) w)
    (hout : ∀ a w, 0 < w → a + w ≤ n → InRegions s.wr (s.gpr dst + BitVec.ofNat 64 o₂ + BitVec.ofNat 64 a) w)
    (hsep : Mem.Sep (s.gpr src + BitVec.ofNat 64 o₁) n (s.gpr dst + BitVec.ofNat 64 o₂) n)
    (k : ∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem (s.gpr dst + BitVec.ofNat 64 o₂)
        (bytesAt s.mem (s.gpr src + BitVec.ofNat 64 o₁) n) → WP isa (.block rest) s' Q) :
    WP isa (.block (copyW wide src o₁ dst o₂ n ++ rest)) s Q := by
  unfold copyW
  split
  · rename_i h8
    simp only [List.append_assoc]
    refine copy128_ok hs hd o₁ o₂ (n / 16) ⟨h8.2.1, by omega_arith⟩ ⟨h8.2.2, by omega_arith⟩ _ s Q
      (fun j hj i hi => hin _ _ (by omega_arith) (by omega_arith)) (fun j hj i hi => hout _ _ (by omega_arith) (by omega_arith))
      (fun x hx hy => hsep x (by omega_arith) (by omega_arith)) fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
    -- The 8 bytes after the 16-byte words, if any.
    obtain step8 : ∀ (rest' : List Instr) (t : State), (∀ r, r ≠ .x9 → r ≠ .x10 → t.gpr r = s.gpr r) →
        t.rd = s.rd → t.wr = s.wr → t.sp = s.sp →
        t.mem = writeBytes s.mem (s.gpr dst + BitVec.ofNat 64 o₂)
          (bytesAt s.mem (s.gpr src + BitVec.ofNat 64 o₁) (16 * (n / 16))) →
        (∀ t', (∀ r, r ≠ .x9 → r ≠ .x10 → t'.gpr r = s.gpr r) → t'.rd = s.rd → t'.wr = s.wr → t'.sp = s.sp →
          t'.mem = writeBytes s.mem (s.gpr dst + BitVec.ofNat 64 o₂)
            (bytesAt s.mem (s.gpr src + BitVec.ofNat 64 o₁) (n / 8 * 8)) → WP isa (.block rest') t' Q) →
        WP isa (.block ((if n % 16 ≥ 8 then ([.ldr .x .x9 src (o₁ + 16 * (n / 16)),
          .str .x .x9 dst (o₂ + 16 * (n / 16))] : List Instr) else []) ++ rest')) t Q := by
      intro rest' t g rd wr sp m k'
      split
      · rename_i h8'
        simp only [List.cons_append, List.nil_append]
        refine wp_ldr (a := s.gpr src + BitVec.ofNat 64 o₁ + BitVec.ofNat 64 (16 * (n / 16))) ⟨by omega, by omega_using [h₁]⟩
          (by rw [g _ hs.1 hs.2, add_ofNat]) (by rw [rd, wr]; exact hin _ _ (by omega_arith) (by omega_arith)) fun t₁ u₁ => ?_
        refine wp_str (a := s.gpr dst + BitVec.ofNat 64 o₂ + BitVec.ofNat 64 (16 * (n / 16))) ⟨by omega, by omega_using [h₂]⟩
          (by rw [u₁.other _ hd.1, g _ hd.1 hd.2, add_ofNat]) (by rw [u₁.wr, wr]; exact hout _ _ (by omega_arith) (by omega_arith))
          fun t₂ g₂ => k' t₂ (fun r h9 h10 => by rw [g₂.gpr, u₁.other r h9, g r h9 h10]) (by rw [g₂.rd, u₁.rd, rd])
            (by rw [g₂.wr, u₁.wr, wr]) (by rw [g₂.sp, u₁.sp, sp]) ?_
        rw [g₂.mem, u₁.gpr, u₁.mem, m, show 16 * (n / 16) = 8 * (2 * (n / 16)) by omega_arith,
          show n / 8 * 8 = 8 * (2 * (n / 16)) + 8 by omega_arith]
        exact copy_mem s.mem _ _ (2 * (n / 16)) 8 (fun x hx hy => hsep x (by omega_arith) (by omega_arith)) (by omega_arith)
      · exact k' t g rd wr sp (by rw [m, show n / 8 * 8 = 16 * (n / 16) by omega_arith])
    refine step8 _ s₁ g₁ rd₁ wr₁ sp₁ m₁ fun s₂ g₂ rd₂ wr₂ sp₂ m₂ => ?_
    split
    · rename_i h4
      obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 4 := ⟨(n - 4) / 4, by omega_arith⟩
      obtain e8 : (4 * q + 4) / 8 * 8 = 4 * q := by omega_arith
      obtain e4 : 4 * q + 4 - 4 = 4 * q := by omega_arith
      rw [e4]
      rw [e8] at m₂
      simp only [cp32, List.cons_append, Nat.mul_zero, Nat.add_zero, List.nil_append]
      refine wp_ldr32 (a := s.gpr src + BitVec.ofNat 64 o₁ + BitVec.ofNat 64 (4 * q)) ⟨by omega_arith, by omega_arith⟩
        (by rw [g₂ _ hs.1 hs.2, add_ofNat]) (by rw [rd₂, wr₂]; exact hin _ _ (by omega_arith) (by omega_arith)) fun s₃ u₃ => ?_
      refine wp_str32 (a := s.gpr dst + BitVec.ofNat 64 o₂ + BitVec.ofNat 64 (4 * q)) ⟨by omega_arith, by omega_arith⟩
        (by rw [u₃.other _ hd.1, g₂ _ hd.1 hd.2, add_ofNat]) (by rw [u₃.wr, wr₂]; exact hout _ _ (by omega_arith) (by omega_arith))
        fun s₄ g₄ => k s₄ (fun r h9 h10 => by rw [g₄.gpr, u₃.other r h9, g₂ r h9 h10]) (by rw [g₄.rd, u₃.rd, rd₂])
          (by rw [g₄.wr, u₃.wr, wr₂]) (by rw [g₄.sp, u₃.sp, sp₂]) ?_
      rw [g₄.mem, u₃.gpr, u₃.mem, m₂, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
      exact copy_mem s.mem _ _ q 4 hsep (by omega_arith)
    · rename_i h4
      simp only [List.nil_append]
      exact k s₂ g₂ rd₂ wr₂ sp₂ (by rw [m₂, show n / 8 * 8 = n by omega_arith])
  · rename_i h8
    simp only [copy32]
    refine copy32_ok hs.1 hd.1 o₁ o₂ (n / 4) ⟨h₁.1, by omega_arith⟩ ⟨h₂.1, by omega_arith⟩ rest s Q
      (fun j hj => hin _ _ (by omega_arith) (by omega_arith)) (fun j hj => hout _ _ (by omega_arith) (by omega_arith))
      (fun x hx hy => hsep x (by omega_arith) (by omega_arith)) fun s' g rd wr sp m => k s' (fun r h9 _ => g r h9) rd wr sp
        (by rw [m, show 4 * (n / 4) = n by omega_arith])

/-- `copyB src so dst d n` writes the `n` bytes (a multiple of 4) at `src + so` to `dst + d`. -/
theorem copyB_ok {src dst : Reg} (hd : dst ≠ .x12)
    (o₁ o₂ n : Nat) (hn : n % 4 = 0 ∧ n ≤ 4096) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096)
    (rest : List Instr) (s : State) (Q : State → Prop)
    (hin : ∀ a w, 0 < w → a + w ≤ n → InRegions (s.rd ++ s.wr) (s.gpr src + BitVec.ofNat 64 o₁ + BitVec.ofNat 64 a) w)
    (hout : ∀ a w, 0 < w → a + w ≤ n → InRegions s.wr (s.gpr dst + BitVec.ofNat 64 o₂ + BitVec.ofNat 64 a) w)
    (hsep : Mem.Sep (s.gpr src + BitVec.ofNat 64 o₁) n (s.gpr dst + BitVec.ofNat 64 o₂) n)
    (k : ∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → s'.gpr r = s.gpr r) →
      s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem (s.gpr dst + BitVec.ofNat 64 o₂)
        (bytesAt s.mem (s.gpr src + BitVec.ofNat 64 o₁) n) → WP isa (.block rest) s' Q) :
    WP isa (.block (copyB src o₁ dst o₂ n ++ rest)) s Q := by
  simp only [copyB, List.cons_append, List.nil_append]
  refine wp_addImm h₁ fun s₁ u₁ => wp_addImm h₂ fun s₂ u₂ => ?_
  have e₁ : s₂.gpr .x12 + BitVec.ofNat 64 0 = s.gpr src + BitVec.ofNat 64 o₁ := by
    rw [u₂.other _ (by decide), u₁.gpr, BitVec.add_zero]
  have e₂ : s₂.gpr .x13 + BitVec.ofNat 64 0 = s.gpr dst + BitVec.ofNat 64 o₂ := by
    rw [u₂.gpr, u₁.other _ hd, BitVec.add_zero]
  have rd₂ : s₂.rd = s.rd := u₂.rd.trans u₁.rd
  have wr₂ : s₂.wr = s.wr := u₂.wr.trans u₁.wr
  have m₂ : s₂.mem = s.mem := u₂.mem.trans u₁.mem
  refine copyW_ok ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ true 0 0 n hn.1 ⟨rfl, by omega_using [hn]⟩
    ⟨rfl, by omega_using [hn]⟩ rest s₂ Q
    (fun a w h h' => by rw [e₁, rd₂, wr₂]; exact hin a w h h') (fun a w h h' => by rw [e₂, wr₂]; exact hout a w h h')
    (by rw [e₁, e₂]; exact hsep) fun s' g rd wr sp m => k s' (fun r h9 h10 h12 h13 => by
      rw [g r h9 h10, u₂.other r h13, u₁.other r h12]) (rd.trans rd₂) (wr.trans wr₂)
      (by rw [sp, u₂.sp, u₁.sp]) (by rw [m, e₁, e₂, m₂])

end VG.Proof.Pbkdf2.AArch64

end

end

/-!
# PBKDF2-HMAC's iteration over a Merkle–Damgård hash function on AArch64

The same proof as on x86-64 (`Proof/Pbkdf2/X86_64/Iterate.lean`): the
iteration (`Impl/Pbkdf2/AArch64.lean`) is correct for any hash function the
generic streaming proofs describe (`Md`), whose code stores the length field
and writes the digest as `Shape` says, with any correct compression function
(`CompOk`), used as a black box through its proof; `Md.hmac_step` says that
its two compressions per step compute HMAC.

The first instruction zero-extends `n`; the rest (`main`) runs from that
state, `zext s₀`, and the lemmas describe it in terms of the entry state
`s₀`.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.AArch64

open VG VG.AArch64
open VG.Impl.Pbkdf2.AArch64 (Params raO hvO blkO loadKey padFrom xorW xorX xorD compressBlock body prologue epilogue
  main iterate)
open VG.Impl.MdStream.AArch64 (mov save restore saved)
open VG.Proof.MdStream (Md)
open VG.Proof.MdStream.AArch64 (Dims Upd Mupd wp_mov wp_movz wp_addImm wp_subImm wp_str wp_str32 wp_ldr
  wp_ldr32 Saved saveMem saveMem_saved saveMem_frame saved_offset save_ok restore_ok preserved_of untouched
  ofNat_pred ofNat_beq_zero add_ofNat setWidth32 eval_zero eval_nonzero)
open VG.Spec.Sha256 (bytesAt)
open VG.Proof.Sha256.Stream (writeBytes writeBytes_nil writeBytes_frame writeBytes_append)
open VG.Proof.Hmac.Common (bytesAt_add bytesAt_length bytesAt_writeBytes_sep bytesAt_writeBytes_self
  writeBytes_at bytesAt_getD')
open VG.Proof.Hmac.Generic.Common (bytesAt_take bytesAt_writeBytes_self')
open VG.Spec.Hmac (StreamingHash xorPad ipad opad hmacBlockKey)

/-! ## The contract -/

/-- The contract the proof is written against: `Proof.Pbkdf2.iterateContract`
of the streaming hash function `S` with `W` words of scratch space, on
AArch64. The function uses no stack. -/
def iterK (S : StreamingHash) (W : Nat) : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .x0, 2 * S.stateBytes⟩
    let u : Region := ⟨s.gpr .x1, S.digestBytes⟩
    let t : Region := ⟨s.gpr .x3, S.digestBytes⟩
    let scratch : Region := ⟨s.gpr .x4, 8 * W⟩
    s.rd = [key, u] ∧ s.wr = [t, scratch] ∧
    key.Disjoint t ∧ key.Disjoint scratch ∧ u.Disjoint t ∧ u.Disjoint scratch ∧ t.Disjoint scratch ∧
    (s.gpr .x0).toNat + 2 * S.stateBytes ≤ 2 ^ 64 ∧ (s.gpr .x4).toNat + 8 * W ≤ 2 ^ 64
  post s s' := ∀ k0, k0.length = S.H.blockSize →
    S.Repr s.mem (s.gpr .x0) (xorPad k0 ipad) →
    S.Repr s.mem (s.gpr .x0 + BitVec.ofNat 64 S.stateBytes) (xorPad k0 opad) →
    bytesAt s'.mem (s.gpr .x3) S.digestBytes =
      Spec.Pbkdf2.iterate (hmacBlockKey S.H k0) ((s.gpr .x2).setWidth 32).toNat
        (bytesAt s.mem (s.gpr .x1) S.digestBytes) (bytesAt s.mem (s.gpr .x3) S.digestBytes)
  pub s₁ s₂ :=
    s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧
    (s₁.gpr .x2).setWidth 32 = (s₂.gpr .x2).setWidth 32 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp

/-- What `P.len` and `P.out` must do: `P.len` stores the length field for the
byte count in `x22` at `x19 + N + B - L`, writing only `x9` and `x12`, and
`P.out` writes the digest of the hash value at `x19` to `x21`, writing only
`x9`. -/
structure Shape {P : Params} (H : Md P.B P.N P.L) : Prop where
  lenKeepsV : P.len.all keepsV = true
  outKeepsV : P.out.all keepsV = true
  len : ∀ s : State, InRegions s.wr (s.gpr .x19 + BitVec.ofNat 64 (P.N + P.B - P.L)) P.L →
    WP isa (.block P.len) s fun s' => (∀ r, r ≠ .x9 → r ≠ .x12 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = writeBytes s.mem (s.gpr .x19 + BitVec.ofNat 64 (P.N + P.B - P.L)) (H.lenOf (s.gpr .x22))
  out : ∀ s : State, InRegions (s.rd ++ s.wr) (s.gpr .x19) P.N → InRegions s.wr (s.gpr .x21) P.N →
    Region.Disjoint ⟨s.gpr .x19, P.N⟩ ⟨s.gpr .x21, P.N⟩ →
    WP isa (.block P.out) s fun s' => (∀ r, r ≠ .x9 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = writeBytes s.mem (s.gpr .x21) (H.digest (H.stateAt s.mem (s.gpr .x19)))

/-- The streaming proofs' `Shape`. -/
theorem Shape.ofMd {P : VG.Impl.MdStream.AArch64.Params} {H : Md P.B P.N P.L} (h : MdStream.AArch64.Shape H) :
    Shape (P := Impl.Pbkdf2.AArch64.ofMd P) H :=
  ⟨h.lenKeepsV, h.outKeepsV, h.len, h.out⟩

/-- The sizes the proof supports, checked for each hash function by `decide`:
words of 4 bytes, a digest of at most the hash value, room for the padding
in the block after the digest and after the hash value, and room in the
scratch space for the compression function's, our caller's registers, our
return address, the hash value and the block. -/
structure Sizes (P : Params) (D W : Nat) : Prop where
  dims : Dims P.md
  B : P.B = 64 ∨ P.B = 128
  N4 : P.N % 4 = 0
  D4 : D % 4 = 0
  L4 : P.L % 4 = 0
  D0 : 0 < D
  DN : D ≤ P.N
  NL : P.N + P.L ≤ P.B
  pad : D + 4 ≤ P.B - P.L
  fits : P.so + 56 + P.N + P.B ≤ 8 * W
  W : W ≤ 1024

/-! ## The precondition -/

section
variable (P : Params) (D W : Nat) (s₀ : State)

abbrev key : Addr := s₀.gpr .x0
abbrev up : Addr := s₀.gpr .x1
abbrev tp : Addr := s₀.gpr .x3
abbrev scr : Addr := s₀.gpr .x4
/-- The number of steps. -/
abbrev nn : Nat := ((s₀.gpr .x2).setWidth 32).toNat
abbrev keyR : Region := ⟨key s₀, 2 * (P.N + P.B)⟩
abbrev uR : Region := ⟨up s₀, D⟩
abbrev tR : Region := ⟨tp s₀, D⟩
abbrev scR : Region := ⟨scr s₀, 8 * W⟩
/-- The hash value being compressed, and the block. -/
abbrev hv : Addr := scr s₀ + BitVec.ofNat 64 (P.so + 56)
abbrev blk : Addr := scr s₀ + BitVec.ofNat 64 (P.so + 56 + P.N)

end

structure Pre (P : Params) (D W : Nat) (s₀ : State) : Prop where
  rd : s₀.rd = [keyR P s₀, uR D s₀]
  wr : s₀.wr = [tR D s₀, scR W s₀]
  k_t : (keyR P s₀).Disjoint (tR D s₀)
  k_s : (keyR P s₀).Disjoint (scR W s₀)
  u_t : (uR D s₀).Disjoint (tR D s₀)
  u_s : (uR D s₀).Disjoint (scR W s₀)
  t_s : (tR D s₀).Disjoint (scR W s₀)

theorem pre_of {P : Params} {D W : Nat} {S : StreamingHash} (hS : S.stateBytes = P.N + P.B)
    (hD : S.digestBytes = D) {s₀ : State} (h : (iterK S W).pre s₀) : Pre P D W s₀ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -, -⟩ := h
  simp only [hS, hD] at *
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-! ## The parts of the scratch space -/

section
variable {P : Params} {D W : Nat} (hz : Sizes P D W)
include hz

theorem so_le : P.so ≤ 1024 := hz.dims.so.2
theorem so8 : P.so % 8 = 0 ∧ P.so ≤ 1024 := hz.dims.so
theorem saved_off {q : Reg × Nat} (hq : q ∈ saved P.md) : P.so ≤ q.2 ∧ q.2 + 8 ≤ P.so + 48 :=
  saved_offset hz.dims hq
theorem N_le : P.N ≤ 64 := hz.dims.N.2
theorem B_le : P.B ≤ 128 := by rcases hz.B with h | h <;> omega_arith
theorem B_ge : 64 ≤ P.B := by rcases hz.B with h | h <;> omega_arith

/-! Bounds the proofs use many times, proved once from `Sizes`'s fields by
`Nat` lemmas rather than by `omega` at each use. -/

theorem Sizes.N_le_B : P.N ≤ P.B := Nat.le_trans (Nat.le_add_right _ _) hz.NL
theorem Sizes.D_le_B : D ≤ P.B := Nat.le_trans hz.DN hz.N_le_B
theorem Sizes.B_lt64 : P.B < 2 ^ 64 := Nat.lt_of_le_of_lt (B_le hz) (by decide)
theorem Sizes.B_le32 : P.B ≤ 2 ^ 32 := Nat.le_trans (B_le hz) (by decide)
theorem Sizes.N_lt64 : P.N < 2 ^ 64 := Nat.lt_of_le_of_lt hz.N_le_B hz.B_lt64
theorem Sizes.N_le32 : P.N ≤ 2 ^ 32 := Nat.le_trans hz.N_le_B hz.B_le32
theorem Sizes.D_lt64 : D < 2 ^ 64 := Nat.lt_of_le_of_lt hz.D_le_B hz.B_lt64
theorem Sizes.D_le64 : D ≤ 2 ^ 64 := Nat.le_of_lt hz.D_lt64
theorem Sizes.W8 : 8 * W ≤ 8192 := Nat.mul_le_mul_left 8 hz.W
theorem Sizes.hvN_W : P.so + 56 + P.N ≤ 8 * W := Nat.le_trans (Nat.le_add_right _ _) hz.fits
theorem Sizes.hv_W : P.so + 56 ≤ 8 * W := Nat.le_trans (Nat.le_add_right _ _) hz.hvN_W
theorem Sizes.so_W : P.so ≤ 8 * W := Nat.le_trans (Nat.le_add_right _ _) hz.hv_W
theorem Sizes.W_le64 : 8 * W ≤ 2 ^ 64 := Nat.le_trans hz.W8 (by decide)
theorem Sizes.hvN_64 : P.so + 56 + P.N ≤ 2 ^ 64 := Nat.le_trans hz.hvN_W hz.W_le64
theorem Sizes.hvN_32 : P.so + 56 + P.N ≤ 2 ^ 32 := Nat.le_trans hz.hvN_W (Nat.le_trans hz.W8 (by decide))
theorem Sizes.hvNB_64 : P.so + 56 + P.N + P.B ≤ 2 ^ 64 := Nat.le_trans hz.fits hz.W_le64
theorem Sizes.hvNN_W : P.so + 56 + P.N + P.N ≤ 8 * W :=
  Nat.le_trans (Nat.add_le_add_left hz.N_le_B _) hz.fits
theorem Sizes.hvNN_64 : P.so + 56 + P.N + P.N ≤ 2 ^ 64 := Nat.le_trans hz.hvNN_W hz.W_le64
theorem Sizes.hvND_W : P.so + 56 + P.N + D ≤ 8 * W :=
  Nat.le_trans (Nat.add_le_add_left hz.D_le_B _) hz.fits
theorem Sizes.B_sub_D_64 : P.B - D ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hz.B_lt64)
theorem Sizes.B_sub_N_64 : P.B - P.N < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz.B_lt64
theorem Sizes.zD_B : 0 + D ≤ P.B := Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hz.D_le_B
theorem Sizes.N_B32 : P.N + (P.B - P.N) ≤ 2 ^ 32 :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le hz.N_le_B)) hz.B_le32
theorem Sizes.D_N32 : D + (P.N - D) ≤ 2 ^ 32 := Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le hz.DN)) hz.N_le32
theorem Sizes.D_BD : D + (P.B - D) ≤ P.B := Nat.le_of_eq (Nat.add_sub_of_le hz.D_le_B)

omit hz in
theorem scr_sub (s₀ : State) {a n : Nat} (h : a + n ≤ 8 * W) :
    Region.Sub ⟨scr s₀ + BitVec.ofNat 64 a, n⟩ (scR W s₀) :=
  Offset.sub_base _ h

end

theorem md_so (P : Params) : P.md.so = P.so := rfl

theorem add0 (p : Addr) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

/-! ## The registers during a step -/

/-- The registers `main` keeps between its pieces: ours but the count, and
the callee-saved ones it never writes. -/
abbrev kept : List Reg := [.x19, .x20, .x21, .x22, .x23, .x25, .x26, .x27, .x28]

theorem ne9 : ∀ r ∈ kept, r ≠ .x9 := by decide
theorem ne10 : ∀ r ∈ kept, r ≠ .x10 := by decide
theorem ne12 : ∀ r ∈ kept, r ≠ .x12 := by decide
theorem ne1 : ∀ r ∈ kept, r ≠ .x1 := by decide
theorem ne24 : ∀ r ∈ kept, r ≠ .x24 := by decide
theorem kept_preserved : ∀ r ∈ kept, r ∈ preserved ∧ r ≠ .x30 := by decide
theorem untouched_kept : ∀ r ∈ untouched, r ∈ kept := by decide
theorem untouched_ne22 : ∀ r ∈ untouched, r ≠ .x22 := by decide
theorem untouched_ne30 : ∀ r ∈ untouched, r ≠ .x30 := by decide
theorem untouched_not_saved (P : VG.Impl.MdStream.AArch64.Params) : ∀ r ∈ untouched, r ∉ (saved P).map Prod.fst := by
  simp only [saved, List.map_cons, List.map_nil]; decide

/-- What holds between the pieces of a step: the regions, our registers, the
callee-saved registers we never write, the stack pointer, and memory outside
the scratch space and `T` as on entry. -/
structure Regs (P : Params) (D W : Nat) (s₀ s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  x19 : s.gpr .x19 = hv P s₀
  x20 : s.gpr .x20 = scr s₀
  x21 : s.gpr .x21 = blk P s₀
  x22 : s.gpr .x22 = key s₀
  x23 : s.gpr .x23 = tp s₀
  cs : ∀ r ∈ untouched, s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  frame : Frame [tR D s₀, scR W s₀] s₀.mem s.mem

section
variable {P : Params} {D W : Nat} (hz : Sizes P D W) {s₀ : State} (hp : Pre P D W s₀)

/-- `Regs` after code that keeps our registers and writes only memory in the
regions it allows. -/
theorem Regs.write {s s' : State} (h : Regs P D W s₀ s) (hg : ∀ r ∈ kept, s'.gpr r = s.gpr r)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hsp : s'.sp = s.sp)
    (hm : Frame [tR D s₀, scR W s₀] s.mem s'.mem) : Regs P D W s₀ s' where
  rd := hrd.trans h.rd
  wr := hwr.trans h.wr
  x19 := (hg _ (by decide)).trans h.x19
  x20 := (hg _ (by decide)).trans h.x20
  x21 := (hg _ (by decide)).trans h.x21
  x22 := (hg _ (by decide)).trans h.x22
  x23 := (hg _ (by decide)).trans h.x23
  cs := fun r hr => (hg r (untouched_kept r hr)).trans (h.cs r hr)
  sp := hsp.trans h.sp
  frame := h.frame.trans hm

omit hp in
/-- A part of the scratch space, as a frame of `Regs`. -/
theorem frame_scr {m m' : Mem} {a n : Nat} (h : a + n ≤ 8 * W)
    (hf : Frame [⟨scr s₀ + BitVec.ofNat 64 a, n⟩] m m') : Frame [tR D s₀, scR W s₀] m m' :=
  hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨scR W s₀, by simp, scr_sub s₀ h⟩

include hz hp

theorem in_scr {s : State} (hwr : s.wr = s₀.wr) {a n : Nat} (h : a + n ≤ 8 * W) :
    InRegions s.wr (scr s₀ + BitVec.ofNat 64 a) n :=
  ⟨scR W s₀, by simp [hwr, hp.wr], Offset.contains_base _ h (by have hz_W := hz.W; omega_arith)⟩

theorem in_blk {s : State} (hwr : s.wr = s₀.wr) {a n : Nat} (h : a + n ≤ P.B) :
    InRegions s.wr (blk P s₀ + BitVec.ofNat 64 a) n := by
  have hz_fits := hz.fits
  rw [add_ofNat]; exact in_scr hz hp hwr (by omega_arith)

theorem in_scr' {s : State} (hwr : s.wr = s₀.wr) {a n : Nat} (h : a + n ≤ 8 * W) :
    InRegions (s.rd ++ s.wr) (scr s₀ + BitVec.ofNat 64 a) n := by
  obtain ⟨r, hr, hc⟩ := in_scr hz hp hwr h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

/-- The hash value at `key + o` into the scratch space. -/
theorem load_ok {H : Md P.B P.N P.L} (hR : H.Reloc) {s : State} (h : Regs P D W s₀ s) {o : Nat}
    (ho : o + P.N ≤ 2 * (P.N + P.B)) (ho4 : o % 4 = 0) {rest : List Instr} {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      Frame [⟨hv P s₀, P.N⟩] s.mem s'.mem →
      H.stateAt s'.mem (hv P s₀) = H.stateAt s₀.mem (key s₀ + BitVec.ofNat 64 o) →
      WP isa (.block rest) s' Q) :
    WP isa (.block (loadKey P o ++ rest)) s Q := by
  have := so_le hz; have := N_le hz; have := B_le hz; have := hz.dims.N; have hz_N4 := hz.N4; have hz_fits := hz.fits
  unfold loadKey
  refine copyW_ok ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ _ o 0 P.N hz_N4 ⟨by omega_arith, by omega_arith⟩ ⟨by omega_arith, by omega_arith⟩ rest s Q
    (fun j w _ hj => ?_) (fun j w _ hj => ?_) ?_ fun s' g' rd' wr' sp' m' => ?_
  · rw [h.x22, h.rd, hp.rd, add_ofNat]
    exact ⟨keyR P s₀, by simp, Offset.contains_base _ (by omega_using [hj, ho]) (by omega_arith)⟩
  · rw [h.x19, h.wr, hp.wr, add_ofNat, add_ofNat]
    exact ⟨scR W s₀, by simp, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  · rw [h.x22, h.x19, add_ofNat, Nat.add_zero]
    exact hp.k_s.sep (Offset.contains_base _ (by omega_arith) (by omega_arith))
      (Offset.contains_base _ (hz.hvN_W) (by omega_arith))
  rw [h.x19, h.x22, add_ofNat, Nat.add_zero] at m'
  refine k s' g' rd' wr' sp' (by rw [m']; exact writeBytes_frame _ _ _ (by
    rw [bytesAt_length]; exact Region.contains_self _ _)) ?_
  refine hR _ _ _ _ fun i hi => ?_
  rw [m', writeBytes_at _ _ _ (by rw [bytesAt_length]; exact hi) (by rw [bytesAt_length]; omega_arith),
    bytesAt_getD' _ _ hi, add_ofNat]
  exact h.frame.bytes (R := keyR P s₀) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.k_t
    · exact hp.k_s) (by show 2 * (P.N + P.B) ≤ 2 ^ 64; omega_arith) (by show o + i < 2 * (P.N + P.B); omega_using [hi, ho])

/-- What the call of the compression function needs, with the block's address in `x1`. -/
theorem callOk_of {s : State} (h : Regs P D W s₀ s) (h1 : s.gpr .x1 = blk P s₀) :
    CallOk s P.N P.B P.so (hv P s₀) (scr s₀) (blk P s₀) := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits
  obtain hsc : scR W s₀ ∈ s.wr := by simp [h.wr, hp.wr]
  refine ⟨h.x19, h.x20, h1, Offset.disjoint_base _ (Nat.le_add_right _ _) (hz.hvN_64),
    Offset.disjoint _ (.inr (Nat.le_refl _)) (hz.hvNB_64) (hz.hvN_64), Offset.disjoint_base _ (by omega_arith) (hz.hvNB_64),
    ?_, ?_⟩
  · refine Covers.of_sub fun r hr => ⟨scR W s₀, List.mem_append_right _ hsc, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, rfl, by dsimp only; omega_arith⟩
    · exact ⟨_, rfl, by dsimp only; omega_arith⟩
    · exact ⟨0, by simp, by dsimp only; omega_arith⟩
  · refine Covers.of_sub fun r hr => ⟨scR W s₀, hsc, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, rfl, by dsimp only; omega_arith⟩
    · exact ⟨0, by simp, by dsimp only; omega_arith⟩

/-- A call of the compression function on the block. -/
theorem cmp_ok {H : Md P.B P.N P.L} {name : String} {code : Prog isa} (hf : CompOk H P.so code) {s : State}
    (h : Regs P D W s₀ s) {Q : State → Prop}
    (k : ∀ s', Regs P D W s₀ s' → s'.gpr .x24 = s.gpr .x24 →
      Frame [⟨hv P s₀, P.N⟩, ⟨scr s₀, P.so⟩] s.mem s'.mem →
      H.stateAt s'.mem (hv P s₀) = H.compress (H.stateAt s.mem (hv P s₀)) (H.blockAt s.mem (blk P s₀)) →
      Q s') :
    WP isa (compressBlock name code) s Q := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits
  unfold compressBlock
  refine WP.seq (wp_mov fun s₁ u₁ => WP.block_nil ?_)
  obtain h₁ := h.write (fun r hr => u₁.other r (ne1 r hr)) u₁.rd u₁.wr u₁.sp (by rw [u₁.mem]; exact Frame.refl _ _)
  refine compressAt_ok hf (callOk_of hz hp h₁ (by rw [u₁.gpr, h.x21])) fun s' hrd hwr hcs hsp hfr hst => ?_
  obtain cs : ∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r := fun r hr h30 => by
    rw [hcs r hr h30, u₁.other r (by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  rw [u₁.mem] at hfr hst
  refine k s' (h.write (fun r hr => cs r (kept_preserved r hr).1 (kept_preserved r hr).2)
    (hrd.trans u₁.rd) (hwr.trans u₁.wr) (hsp.trans u₁.sp) (hfr.sub fun r hr => ?_))
    (cs _ (by decide) (by decide)) hfr hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨scR W s₀, by simp, scr_sub s₀ (hz.hvN_W)⟩
  · exact ⟨scR W s₀, by simp, Region.sub_prefix (hz.so_W)⟩

end

/-! ## Words of the block and of `T` -/

theorem wp_eor {is : List Instr} {s : State} {Q : State → Prop} {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n ^^^ s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .eor .x d n m :: is)) s Q :=
  MdStream.AArch64.WP.cons (s' := s.write .x d (s.gpr n ^^^ s.gpr m)) (by simp [reduceExec, State.read])
    (k _ (Upd.write64 _ _ _))

theorem xor_setWidth (a b : BitVec 32) : (a.setWidth 64 ^^^ b.setWidth 64).setWidth 32 = a ^^^ b := by
  rw [BitVec.setWidth_xor, setWidth32, setWidth32]

theorem writeW_xor32 (m m' : Mem) (d a b : Addr) :
    m.writeW d (m'.readW a 32 ^^^ m'.readW b 32) =
      writeBytes m d (Spec.Pbkdf2.xorBytes (bytesAt m' b 4) (bytesAt m' a 4)) := by
  simp only [Mem.writeW, Mem.readW]
  rw [show (32 : Nat) / 8 = 4 from rfl, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq,
    VG.WriteBytes.write_eq_writeBytes]
  congr 1
  apply List.ext_getElem (by simp [Spec.Pbkdf2.xorBytes, bytesAt])
  intro j h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp only [Spec.Pbkdf2.xorBytes, bytesAt, List.getElem_map, List.getElem_range, List.getElem_zipWith]
  rw [BitVec.extractLsb'_xor, Mem.extractLsb'_read _ _ h₁, Mem.extractLsb'_read _ _ h₁, BitVec.xor_comm]

theorem writeW_xor64 (m m' : Mem) (d a b : Addr) :
    m.writeW d (m'.readW a 64 ^^^ m'.readW b 64) =
      writeBytes m d (Spec.Pbkdf2.xorBytes (bytesAt m' b 8) (bytesAt m' a 8)) := by
  simp only [Mem.writeW, Mem.readW]
  rw [show (64 : Nat) / 8 = 8 from rfl, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq,
    VG.WriteBytes.write_eq_writeBytes]
  congr 1
  apply List.ext_getElem (by simp [Spec.Pbkdf2.xorBytes, bytesAt])
  intro j h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp only [Spec.Pbkdf2.xorBytes, bytesAt, List.getElem_map, List.getElem_range, List.getElem_zipWith]
  rw [BitVec.extractLsb'_xor, Mem.extractLsb'_read _ _ h₁, Mem.extractLsb'_read _ _ h₁, BitVec.xor_comm]

/-- One more 32-bit word of `T ← T ⊕ U`, after the first `m` bytes. -/
theorem xorW_step {tp bp : Addr} {D : Nat} (hd : Region.Disjoint ⟨tp, D⟩ ⟨bp, D⟩) (hD : D ≤ 4096)
    {m : Nat} (hm : m % 4 = 0) (hn : m + 4 ≤ D) {rest : List Instr} {s s₁ : State} {Q : State → Prop}
    (hbp : s.gpr .x21 = bp) (h23 : s.gpr .x23 = tp)
    (hin : InRegions (s.rd ++ s.wr) (bp + BitVec.ofNat 64 m) 4)
    (hw : InRegions s.wr (tp + BitVec.ofNat 64 m) 4)
    (g₁ : ∀ r, r ≠ .x9 → r ≠ .x10 → s₁.gpr r = s.gpr r) (rd₁ : s₁.rd = s.rd) (wr₁ : s₁.wr = s.wr) (sp₁ : s₁.sp = s.sp)
    (m₁ : s₁.mem = writeBytes s.mem tp (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp m) (bytesAt s.mem bp m)))
    (k : ∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem tp
        (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp (m + 4)) (bytesAt s.mem bp (m + 4))) →
      WP isa (.block rest) s' Q) :
    WP isa (.block (xorW (m / 4) ++ rest)) s₁ Q := by
  obtain hmm : 4 * (m / 4) = m := by omega_using [hm]
  simp only [xorW, List.cons_append, List.nil_append, hmm]
  refine wp_ldr32 (a := bp + BitVec.ofNat 64 m) ⟨by omega_using [hm], by omega_using [hn, hD]⟩
    (by rw [g₁ _ (by decide) (by decide), hbp]) (by rw [rd₁, wr₁]; exact hin) fun s₂ u₂ => ?_
  refine wp_ldr32 (a := tp + BitVec.ofNat 64 m) ⟨by omega_using [hm], by omega_using [hn, hD]⟩
    (by rw [u₂.other _ (by decide), g₁ _ (by decide) (by decide), h23])
    (by rw [u₂.rd, u₂.wr, rd₁, wr₁]; obtain ⟨r, hr, hc⟩ := hw; exact ⟨r, List.mem_append_right _ hr, hc⟩)
    fun s₃ u₃ => ?_
  refine wp_eor fun s₄ u₄ => ?_
  refine wp_str32 (a := tp + BitVec.ofNat 64 m) ⟨by omega_using [hm], by omega_using [hn, hD]⟩
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      g₁ _ (by decide) (by decide), h23])
    (by rw [u₄.wr, u₃.wr, u₂.wr, wr₁]; exact hw)
    fun s₅ g₅ => k s₅ (fun r h9 h10 => by
        rw [g₅.gpr, u₄.other r h9, u₃.other r h10, u₂.other r h9, g₁ r h9 h10])
      (by rw [g₅.rd, u₄.rd, u₃.rd, u₂.rd, rd₁]) (by rw [g₅.wr, u₄.wr, u₃.wr, u₂.wr, wr₁])
      (by rw [g₅.sp, u₄.sp, u₃.sp, u₂.sp, sp₁]) ?_
  obtain hl : (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp m) (bytesAt s.mem bp m)).length = m := by
    rw [Memory.xorBytes_length _ _ (by simp [bytesAt]), bytesAt_length]
  rw [g₅.mem, u₄.gpr, u₄.mem, u₃.gpr, u₃.other _ (by decide), u₃.mem, u₂.gpr, u₂.mem, xor_setWidth, 
    writeW_xor32, m₁,
    bytesAt_writeBytes_sep (p := tp + BitVec.ofNat 64 m),
    bytesAt_writeBytes_sep (p := bp + BitVec.ofNat 64 m)]
  · have e := writeBytes_append s.mem tp _ (Spec.Pbkdf2.xorBytes (bytesAt s.mem (tp + BitVec.ofNat 64 m) 4)
      (bytesAt s.mem (bp + BitVec.ofNat 64 m) 4))
      (by rw [hl, Memory.xorBytes_length _ _ (by simp [bytesAt]), bytesAt_length]; omega_using [hn, hD])
    rw [hl] at e
    rw [e, bytesAt_add, bytesAt_add, Spec.Pbkdf2.xorBytes, Spec.Pbkdf2.xorBytes,
      Spec.Pbkdf2.xorBytes, List.zipWith_append (by simp [bytesAt])]
  · intro x h₁ h₂
    rw [hl] at h₂
    exact hd x (by simp only [Region.Contains]; omega_arith) (Memory.off_contains h₁ (by omega_arith) (by omega_arith))
  · omega_arith
  · intro x h₁ h₂
    rw [hl] at h₂
    exact Memory.sep_after h₁ h₂ (by omega_arith)
  · omega_arith

/-- One more 64-bit word of `T ← T ⊕ U`, after the first `m` bytes. -/
theorem xorX_step {tp bp : Addr} {D : Nat} (hd : Region.Disjoint ⟨tp, D⟩ ⟨bp, D⟩) (hD : D ≤ 4096)
    {m : Nat} (hm : m % 8 = 0) (hn : m + 8 ≤ D) {rest : List Instr} {s s₁ : State} {Q : State → Prop}
    (hbp : s.gpr .x21 = bp) (h23 : s.gpr .x23 = tp)
    (hin : InRegions (s.rd ++ s.wr) (bp + BitVec.ofNat 64 m) 8)
    (hw : InRegions s.wr (tp + BitVec.ofNat 64 m) 8)
    (g₁ : ∀ r, r ≠ .x9 → r ≠ .x10 → s₁.gpr r = s.gpr r) (rd₁ : s₁.rd = s.rd) (wr₁ : s₁.wr = s.wr) (sp₁ : s₁.sp = s.sp)
    (m₁ : s₁.mem = writeBytes s.mem tp (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp m) (bytesAt s.mem bp m)))
    (k : ∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem tp
        (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp (m + 8)) (bytesAt s.mem bp (m + 8))) →
      WP isa (.block rest) s' Q) :
    WP isa (.block (xorX (m / 8) ++ rest)) s₁ Q := by
  obtain hmm : 8 * (m / 8) = m := by omega_using [hm]
  simp only [xorX, List.cons_append, List.nil_append, hmm]
  refine wp_ldr (a := bp + BitVec.ofNat 64 m) ⟨by omega_using [hm], by omega_using [hn, hD]⟩
    (by rw [g₁ _ (by decide) (by decide), hbp]) (by rw [rd₁, wr₁]; exact hin) fun s₂ u₂ => ?_
  refine wp_ldr (a := tp + BitVec.ofNat 64 m) ⟨by omega_using [hm], by omega_using [hn, hD]⟩
    (by rw [u₂.other _ (by decide), g₁ _ (by decide) (by decide), h23])
    (by rw [u₂.rd, u₂.wr, rd₁, wr₁]; obtain ⟨r, hr, hc⟩ := hw; exact ⟨r, List.mem_append_right _ hr, hc⟩)
    fun s₃ u₃ => ?_
  refine wp_eor fun s₄ u₄ => ?_
  refine wp_str (a := tp + BitVec.ofNat 64 m) ⟨by omega_using [hm], by omega_using [hn, hD]⟩
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      g₁ _ (by decide) (by decide), h23])
    (by rw [u₄.wr, u₃.wr, u₂.wr, wr₁]; exact hw)
    fun s₅ g₅ => k s₅ (fun r h9 h10 => by
        rw [g₅.gpr, u₄.other r h9, u₃.other r h10, u₂.other r h9, g₁ r h9 h10])
      (by rw [g₅.rd, u₄.rd, u₃.rd, u₂.rd, rd₁]) (by rw [g₅.wr, u₄.wr, u₃.wr, u₂.wr, wr₁])
      (by rw [g₅.sp, u₄.sp, u₃.sp, u₂.sp, sp₁]) ?_
  obtain hl : (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp m) (bytesAt s.mem bp m)).length = m := by
    rw [Memory.xorBytes_length _ _ (by simp [bytesAt]), bytesAt_length]
  rw [g₅.mem, u₄.gpr, u₄.mem, u₃.gpr, u₃.other _ (by decide), u₃.mem, u₂.gpr, u₂.mem, 
    writeW_xor64, m₁,
    bytesAt_writeBytes_sep (p := tp + BitVec.ofNat 64 m),
    bytesAt_writeBytes_sep (p := bp + BitVec.ofNat 64 m)]
  · have e := writeBytes_append s.mem tp _ (Spec.Pbkdf2.xorBytes (bytesAt s.mem (tp + BitVec.ofNat 64 m) 8)
      (bytesAt s.mem (bp + BitVec.ofNat 64 m) 8))
      (by rw [hl, Memory.xorBytes_length _ _ (by simp [bytesAt]), bytesAt_length]; omega_using [hn, hD])
    rw [hl] at e
    rw [e, bytesAt_add, bytesAt_add, Spec.Pbkdf2.xorBytes, Spec.Pbkdf2.xorBytes,
      Spec.Pbkdf2.xorBytes, List.zipWith_append (by simp [bytesAt])]
  · intro x h₁ h₂
    rw [hl] at h₂
    exact hd x (by simp only [Region.Contains]; omega_arith) (Memory.off_contains h₁ (by omega_arith) (by omega_arith))
  · omega_arith
  · intro x h₁ h₂
    rw [hl] at h₂
    exact Memory.sep_after h₁ h₂ (by omega_arith)
  · omega_arith

/-- `T ← T ⊕ U` for the first `n` 64-bit words of `T` at `tp` and `U` at `bp`. -/
theorem xorX_ok {tp bp : Addr} {D : Nat} (hd : Region.Disjoint ⟨tp, D⟩ ⟨bp, D⟩) (hD : D ≤ 4096) :
    ∀ n, 8 * n ≤ D → ∀ (rest : List Instr) (s : State) (Q : State → Prop), s.gpr .x21 = bp → s.gpr .x23 = tp →
    (∀ k < n, InRegions (s.rd ++ s.wr) (bp + BitVec.ofNat 64 (8 * k)) 8) →
    (∀ k < n, InRegions s.wr (tp + BitVec.ofNat 64 (8 * k)) 8) →
    (∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem tp
        (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp (8 * n)) (bytesAt s.mem bp (8 * n))) →
      WP isa (.block rest) s' Q) →
    WP isa (.block ((List.range n).flatMap xorX ++ rest)) s Q := by
  intro n
  induction n with
  | zero =>
    intro _ rest s Q _ _ _ _ k
    exact k s (fun _ _ _ => rfl) rfl rfl rfl (by simp [bytesAt, Spec.Pbkdf2.xorBytes, writeBytes_nil])
  | succ n ih =>
    intro hn rest s Q hbp h23 hin hout k
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine ih (by omega_using [hn]) _ s Q hbp h23 (fun j hj => hin j (by omega_using [hj]))
      (fun j hj => hout j (by omega_using [hj])) fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
    have := xorX_step (m := 8 * n) hd hD (Nat.mul_mod_right 8 n) (by omega_using [hn]) (rest := rest) (Q := Q) hbp h23
      (hin n (Nat.lt_succ_self _)) (hout n (Nat.lt_succ_self _)) g₁ rd₁ wr₁ sp₁ m₁ k
    rwa [Nat.mul_div_cancel_left n (by decide)] at this

/-- `T ← T ⊕ U` for the first `n` 32-bit words of `T` at `tp` and `U` at `bp`. -/
theorem xorW_ok {tp bp : Addr} {D : Nat} (hd : Region.Disjoint ⟨tp, D⟩ ⟨bp, D⟩) (hD : D ≤ 4096) :
    ∀ n, 4 * n ≤ D → ∀ (rest : List Instr) (s : State) (Q : State → Prop), s.gpr .x21 = bp → s.gpr .x23 = tp →
    (∀ k < n, InRegions (s.rd ++ s.wr) (bp + BitVec.ofNat 64 (4 * k)) 4) →
    (∀ k < n, InRegions s.wr (tp + BitVec.ofNat 64 (4 * k)) 4) →
    (∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem tp
        (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp (4 * n)) (bytesAt s.mem bp (4 * n))) →
      WP isa (.block rest) s' Q) →
    WP isa (.block ((List.range n).flatMap xorW ++ rest)) s Q := by
  intro n
  induction n with
  | zero =>
    intro _ rest s Q _ _ _ _ k
    exact k s (fun _ _ _ => rfl) rfl rfl rfl (by simp [bytesAt, Spec.Pbkdf2.xorBytes, writeBytes_nil])
  | succ n ih =>
    intro hn rest s Q hbp h23 hin hout k
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine ih (by omega_using [hn]) _ s Q hbp h23 (fun j hj => hin j (by omega_using [hj]))
      (fun j hj => hout j (by omega_using [hj])) fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
    have := xorW_step (m := 4 * n) hd hD (Nat.mul_mod_right 4 n) (by omega_using [hn]) (rest := rest) (Q := Q) hbp h23
      (hin n (Nat.lt_succ_self _)) (hout n (Nat.lt_succ_self _)) g₁ rd₁ wr₁ sp₁ m₁ k
    rwa [Nat.mul_div_cancel_left n (by decide)] at this

/-- `T ← T ⊕ U`, `xorD`. -/
theorem xor_ok {tp bp : Addr} {D : Nat} (hd : Region.Disjoint ⟨tp, D⟩ ⟨bp, D⟩) (hD : D ≤ 4096) (hD4 : D % 4 = 0)
    (rest : List Instr) (s : State) (Q : State → Prop) (hbp : s.gpr .x21 = bp) (h23 : s.gpr .x23 = tp)
    (hin : ∀ a w, 0 < w → a + w ≤ D → InRegions (s.rd ++ s.wr) (bp + BitVec.ofNat 64 a) w)
    (hout : ∀ a w, 0 < w → a + w ≤ D → InRegions s.wr (tp + BitVec.ofNat 64 a) w)
    (k : ∀ s', (∀ r, r ≠ .x9 → r ≠ .x10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem tp (Spec.Pbkdf2.xorBytes (bytesAt s.mem tp D) (bytesAt s.mem bp D)) →
      WP isa (.block rest) s' Q) :
    WP isa (.block (xorD D ++ rest)) s Q := by
  unfold xorD
  split
  swap
  · refine xorW_ok hd hD (D / 4) (by omega_using []) _ s Q hbp h23
      (fun j hj => hin _ _ (by decide) (by omega_using [hj])) (fun j hj => hout _ _ (by decide) (by omega_using [hj]))
      fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
    rw [show 4 * (D / 4) = D by omega_using [hD4]] at m₁
    exact k s₁ g₁ rd₁ wr₁ sp₁ m₁
  rw [List.append_assoc]
  refine xorX_ok hd hD (D / 8) (by omega_using []) _ s Q hbp h23
    (fun j hj => hin _ _ (by decide) (by omega_using [hj])) (fun j hj => hout _ _ (by decide) (by omega_using [hj]))
    fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
  split
  · rename_i h4
    obtain e : 8 * (D / 8) + 4 = D := by omega_using [h4]
    have := xorW_step (m := 8 * (D / 8)) hd hD (by omega_using []) (by omega_using [e]) (rest := rest) (Q := Q) hbp h23
      (hin _ _ (by decide) (by omega_using [e])) (hout _ _ (by decide) (by omega_using [e])) g₁ rd₁ wr₁ sp₁ m₁
      (by rw [e]; exact k)
    rwa [show 8 * (D / 8) / 4 = 2 * (D / 8) by omega_using []] at this
  · rename_i h4
    rw [show 8 * (D / 8) = D by omega_using [h4, hD4]] at m₁
    exact k s₁ g₁ rd₁ wr₁ sp₁ m₁

/-- Stores of zero (the low 32 bits of `x9`) at `x21 + a + 4 + 4 k`, for `k < n`. -/
theorem zeros_ok {a : Nat} {p : Addr} (ha4 : a % 4 = 0) : ∀ n, a + 4 + 4 * n ≤ 4096 * 4 →
    ∀ (rest : List Instr) (s : State) (Q : State → Prop),
    s.gpr .x21 = p → (s.gpr .x9).setWidth 32 = 0 →
    (∀ k < n, InRegions s.wr (p + BitVec.ofNat 64 (a + 4 + 4 * k)) 4) →
    (∀ s', s'.gpr = s.gpr → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem (p + BitVec.ofNat 64 (a + 4)) (List.replicate (4 * n) 0) →
      WP isa (.block rest) s' Q) →
    WP isa (.block ((List.range n).map (fun k => Instr.str .w .x9 .x21 (a + 4 + 4 * k)) ++ rest)) s Q := by
  intro n
  induction n with
  | zero =>
    intro _ rest s Q _ _ _ k
    exact k s rfl rfl rfl rfl (by simp [writeBytes_nil])
  | succ n ih =>
    intro ha rest s Q hbp hax hout k
    rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    refine ih (by omega_using [ha]) _ s Q hbp hax (fun j hj => hout j (by omega_arith)) fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
    simp only [List.cons_append, List.nil_append]
    refine wp_str32 (a := p + BitVec.ofNat 64 (a + 4 + 4 * n)) ⟨by omega_arith, by omega_using [ha]⟩ (by rw [g₁, hbp])
      (by rw [wr₁]; exact hout n (Nat.lt_succ_self _)) fun s₂ g₂ =>
        k s₂ (by rw [g₂.gpr, g₁]) (by rw [g₂.rd, rd₁]) (by rw [g₂.wr, wr₁]) (by rw [g₂.sp, sp₁]) ?_
    rw [g₂.mem, g₁, hax, m₁, Memory.writeW_bytes _ _ (0 : BitVec 32) [0, 0, 0, 0] (by decide),
      Memory.writeBytes_append' _ _ _ (by rw [List.length_replicate, add_ofNat]) (by simp; omega_using [ha]), Nat.mul_succ,
      ← List.replicate_append_replicate]
    rfl

/-- `padFrom a b` writes `0x80` and zeros from byte `a` to byte `b` of the block at `x21`. -/
theorem padFrom_ok {a b : Nat} (hab : a + 4 ≤ b) (h4 : (b - a) % 4 = 0) (ha4 : a % 4 = 0) (hb : b ≤ 4096 * 4)
    {s : State} {p : Addr}
    (hbp : s.gpr .x21 = p) (hout : ∀ k < (b - a) / 4, InRegions s.wr (p + BitVec.ofNat 64 (a + 4 * k)) 4)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .x9 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = writeBytes s.mem (p + BitVec.ofNat 64 a) ([0x80] ++ List.replicate (b - a - 1) 0) →
      WP isa (.block rest) s' Q) :
    WP isa (.block (padFrom a b ++ rest)) s Q := by
  unfold padFrom
  simp only [List.cons_append, List.nil_append]
  refine wp_movz fun s₁ u₁ => ?_
  refine wp_str32 (a := p + BitVec.ofNat 64 a) ⟨ha4, by omega_using [hb, hab]⟩ (by rw [u₁.other _ (by decide), hbp])
    (by rw [u₁.wr]; simpa using hout 0 (by omega_arith)) fun s₂ g₂ => ?_
  refine wp_movz fun s₃ u₃ => ?_
  refine zeros_ok (a := a) ha4 ((b - a) / 4 - 1) (by omega_using [hb, hab]) rest s₃ Q
    (by rw [u₃.other _ (by decide), g₂.gpr, u₁.other _ (by decide), hbp]) (by rw [u₃.gpr]; rfl)
    (fun j hj => by
      rw [u₃.wr, g₂.wr, u₁.wr, show a + 4 + 4 * j = a + 4 * (j + 1) by omega_arith]; exact hout (j + 1) (by omega_arith))
    fun s₄ g₄ rd₄ wr₄ sp₄ m₄ => k s₄ (fun r hr => by
      rw [g₄, u₃.other r hr, g₂.gpr, u₁.other r hr]) (by rw [rd₄, u₃.rd, g₂.rd, u₁.rd])
      (by rw [wr₄, u₃.wr, g₂.wr, u₁.wr]) (by rw [sp₄, u₃.sp, g₂.sp, u₁.sp]) ?_
  rw [m₄, u₃.mem, g₂.mem, u₁.gpr, u₁.mem,
    show ((BitVec.setWidth 64 (0x80 : BitVec 16)).setWidth 32 : BitVec 32) = 0x80 from rfl,
    Memory.writeW_bytes _ _ (0x80 : BitVec 32) [0x80, 0, 0, 0] (by decide),
    Memory.writeBytes_append' _ _ _ (by rw [List.length_cons, List.length_cons, List.length_cons,
      List.length_singleton, add_ofNat]) (by simp; omega_arith),
    show b - a - 1 = 3 + 4 * ((b - a) / 4 - 1) by omega_arith, ← List.replicate_append_replicate]
  rfl

/-- `padLen` writes the rest of the block at `p` (`x21`) after its first `D`
bytes, which it keeps: the padding of a `B + D`-byte message, whose length
field `P.len` stores at `x19 + N + B - L`, the block's end. -/
theorem padLen_ok {P : Params} {D : Nat} {H : Md P.B P.N P.L} (hs : Shape H) (hok : H.lenOk (P.B + D))
    (hD4 : D % 4 = 0) (hL4 : P.L % 4 = 0) (hB4 : P.B % 4 = 0) (hpad : D + 4 ≤ P.B - P.L) (hB : P.B ≤ 128)
    {s : State} {p : Addr} (hbp : s.gpr .x21 = p)
    (hbx : s.gpr .x19 + BitVec.ofNat 64 (P.N + P.B - P.L) = p + BitVec.ofNat 64 (P.B - P.L))
    (hw : ∀ a n, a + n ≤ P.B → InRegions s.wr (p + BitVec.ofNat 64 a) n) {rest : List Instr}
    {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .x9 → r ≠ .x12 → r ≠ .x22 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → Frame [⟨p, P.B⟩] s.mem s'.mem →
      bytesAt s'.mem (p + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D →
      bytesAt s'.mem p D = bytesAt s.mem p D → WP isa (.block rest) s' Q) :
    WP isa (.block (Impl.Pbkdf2.AArch64.padLen P D ++ rest)) s Q := by
  unfold Impl.Pbkdf2.AArch64.padLen
  simp only [List.append_assoc]
  refine padFrom_ok (a := D) (b := P.B - P.L) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_using [hB]) hbp
    (fun j hj => hw _ _ (by omega_using [hj])) fun s₂ g₂ rd₂ wr₂ sp₂ m₂ => ?_
  refine wp_movz fun s₃ u₃ => ?_
  change WP isa (.block (P.len ++ rest)) s₃ Q
  rw [WP.block_append_iff]
  refine WP.mono (hs.len s₃ ?_) fun s₄ ⟨g₄, rd₄, wr₄, sp₄, m₄⟩ => ?_
  · rw [u₃.other _ (by decide), g₂ _ (by decide), hbx, u₃.wr, wr₂]; exact hw _ _ (by omega_using [hpad])
  obtain zx : (BitVec.ofNat 16 (P.B + D)).setWidth 64 = BitVec.ofNat 64 (P.B + D) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hB, hpad]
  rw [u₃.other _ (by decide), g₂ _ (by decide), hbx, u₃.gpr, zx, H.lenOf_eq _ hok, u₃.mem, m₂] at m₄
  obtain lpz : ([0x80] ++ List.replicate (P.B - P.L - D - 1) 0 : List Byte).length = P.B - P.L - D := by simp; omega_using [hpad]
  obtain S1 : Mem.Sep p D (p + BitVec.ofNat 64 D) (P.B - P.L - D) := by
    have := Offset.sep p (d := 0) (n := D) (e := D) (k := P.B - P.L - D) (.inl (Nat.le_of_eq (Nat.zero_add _))) (by omega_using [hB, hpad]) (by omega_using [hB, hpad])
    rwa [add0] at this
  obtain S2 : ∀ {a n : Nat}, a + n ≤ P.B - P.L →
      Mem.Sep (p + BitVec.ofNat 64 a) n (p + BitVec.ofNat 64 (P.B - P.L)) P.L :=
    fun h' => Offset.sep _ (.inl h') (by omega_using [h', hB]) (by omega_using [hB, hpad])
  refine k s₄ (fun r h1 h2 h3 => by rw [g₄ r h1 h2, u₃.other r h3, g₂ r h1]) (by rw [rd₄, u₃.rd, rd₂])
    (by rw [wr₄, u₃.wr, wr₂]) (by rw [sp₄, u₃.sp, sp₂]) ?_ ?_ ?_
  · rw [m₄]
    refine (writeBytes_frame _ _ _ ?_).trans (writeBytes_frame _ _ _ ?_)
    · rw [lpz]; exact Offset.contains_base _ (by omega_using [hpad]) (by omega_using [hB, hpad])
    · rw [H.lenBytes_length]; exact Offset.contains_base _ (by omega_using [hpad]) (by omega_using [hB])
  · rw [show P.B - D = (P.B - P.L - D) + P.L by omega_using [hpad], bytesAt_add, add_ofNat p,
      show D + (P.B - P.L - D) = P.B - P.L by omega_using [hpad], m₄,
      bytesAt_writeBytes_self' (H.lenBytes_length _) (by omega_using [hB, hpad]),
      bytesAt_writeBytes_sep _ _ (by rw [H.lenBytes_length]; exact S2 (by omega_using [hpad])) (by omega_using [hB]),
      bytesAt_writeBytes_self' lpz (by omega_arith), Md.tailPad, show P.B - P.L - 1 - D = P.B - P.L - D - 1 by omega_using []]
  · rw [m₄, bytesAt_writeBytes_sep _ _ (by
        rw [H.lenBytes_length]; have := S2 (a := 0) (n := D) (by omega_using [hpad]); rwa [add0] at this) (by omega_arith),
      bytesAt_writeBytes_sep _ _ (by rw [lpz]; exact S1) (by omega_arith)]

/-! ## The digest into the block -/

theorem blk_sep (P : Params) (s₀ : State) {a n b k : Nat} (h : a + n ≤ b ∨ b + k ≤ a) (ha : a + n ≤ 2 ^ 32)
    (hb : b + k ≤ 2 ^ 32) (hN : P.so + 56 + P.N ≤ 2 ^ 32) :
    Mem.Sep (blk P s₀ + BitVec.ofNat 64 a) n (blk P s₀ + BitVec.ofNat 64 b) k := by
  rw [add_ofNat, add_ofNat]
  exact Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith)

theorem blk0 (P : Params) (s₀ : State) : blk P s₀ + BitVec.ofNat 64 0 = blk P s₀ := add0 _

section
variable {P : Params} {D W : Nat} (hz : Sizes P D W) {s₀ : State} (hp : Pre P D W s₀)
include hz hp

/-- The digest of the hash value into the block's first `D` bytes, the padding after them as it was. -/
theorem digest_ok {H : Md P.B P.N P.L} (hs : Shape H) {s : State} (h : Regs P D W s₀ s)
    (hpad : bytesAt s.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D) {rest : List Instr}
    {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .x9 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      Frame [⟨blk P s₀, P.N⟩] s.mem s'.mem →
      bytesAt s'.mem (blk P s₀) D = (H.digest (H.stateAt s.mem (hv P s₀))).take D →
      bytesAt s'.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D → WP isa (.block rest) s' Q) :
    WP isa (.block (Impl.Pbkdf2.AArch64.digest P D ++ rest)) s Q := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits; have hz_DN := hz.DN; have hz_NL := hz.NL
  obtain hz_D4 := hz.D4; have hz_N4 := hz.N4; have hz_pad := hz.pad
  unfold Impl.Pbkdf2.AArch64.digest
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (hs.out s ?_ ?_ ?_) fun s₁ ⟨g₁, rd₁, wr₁, sp₁, m₁⟩ => ?_
  · rw [h.x19]; exact in_scr' hz hp h.wr (a := P.so + 56) (n := P.N) (hz.hvN_W)
  · rw [h.x21]; exact in_scr hz hp h.wr (hz.hvNN_W)
  · rw [h.x19, h.x21]; exact Offset.disjoint _ (.inl (Nat.le_refl _)) (hz.hvN_64) (hz.hvNN_64)
  rw [h.x21, h.x19] at m₁
  obtain hdl := H.digest_length (H.stateAt s.mem (hv P s₀))
  obtain f₁ : Frame [⟨blk P s₀, P.N⟩] s.mem s₁.mem := by
    rw [m₁]; exact writeBytes_frame _ _ _ (by rw [hdl]; exact Region.contains_self _ _)
  obtain b₁ : bytesAt s₁.mem (blk P s₀) D = (H.digest (H.stateAt s.mem (hv P s₀))).take D := by
    rw [bytesAt_take _ _ (Nat.le_of_lt_succ (Nat.lt_succ_of_le hz.DN)), m₁, bytesAt_writeBytes_self' hdl (hz.N_lt64)]
  obtain r₁ : bytesAt s₁.mem (blk P s₀ + BitVec.ofNat 64 P.N) (P.B - P.N) =
      bytesAt s.mem (blk P s₀ + BitVec.ofNat 64 P.N) (P.B - P.N) := by
    rw [m₁]
    refine bytesAt_writeBytes_sep _ _ ?_ (hz.B_sub_N_64)
    have := blk_sep P s₀ (a := P.N) (n := P.B - P.N) (b := 0) (k := P.N) (.inr (Nat.le_of_eq (Nat.zero_add _))) (hz.N_B32) (by omega_using [hz_NL, this])
      (hz.hvN_32)
    rw [blk0] at this; rw [hdl]; exact this
  obtain hsplit : ∀ m : Mem, bytesAt m (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) =
      bytesAt m (blk P s₀ + BitVec.ofNat 64 D) (P.N - D) ++ bytesAt m (blk P s₀ + BitVec.ofNat 64 P.N) (P.B - P.N) := by
    intro m
    rw [show P.B - D = (P.N - D) + (P.B - P.N) by omega_using [hz_NL, hz_DN], bytesAt_add, add_ofNat (blk P s₀),
      show D + (P.N - D) = P.N by omega_using [hz_DN]]
  obtain hY : bytesAt s.mem (blk P s₀ + BitVec.ofNat 64 P.N) (P.B - P.N) = (H.tailPad D).drop (P.N - D) := by
    rw [← hpad, hsplit, List.drop_left' (bytesAt_length _ _ _)]
  by_cases hDN : D < P.N
  · simp only [hDN, ↓reduceIte]
    refine padFrom_ok (a := D) (b := P.N) (by omega_arith) (by omega_arith) (hz.D4) (by omega_using [hz_NL, this]) (s := s₁) (p := blk P s₀)
      (by rw [g₁ _ (by decide), h.x21]) (fun j hj => in_blk hz hp (wr₁.trans h.wr) (by omega_using [hj, hz_NL]))
      fun s₂ g₂ rd₂ wr₂ sp₂ m₂ => k s₂ (fun r hr => (g₂ r hr).trans (g₁ r hr)) (rd₂.trans rd₁) (wr₂.trans wr₁)
        (sp₂.trans sp₁) ?_ ?_ ?_
    · rw [m₂]
      refine f₁.trans (writeBytes_frame _ _ _ ?_)
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      exact Offset.contains_base _ (by omega_using [hDN]) (hz.D_lt64)
    · rw [m₂, bytesAt_writeBytes_sep _ _ ?_ (hz.D_lt64), b₁]
      have := blk_sep P s₀ (a := 0) (n := D) (b := D) (k := P.N - D) (.inl (Nat.le_of_eq (Nat.zero_add _))) (by omega_using [hz_NL, hz_DN, this]) (hz.D_N32)
        (hz.hvN_32)
      rw [blk0] at this
      obtain e : ([0x80] ++ List.replicate (P.N - D - 1) 0 : List Byte).length = P.N - D := by simp; omega_using [hDN]
      rw [e]; exact this
    · have hfix : [(0x80 : Byte)] ++ List.replicate (P.N - D - 1) 0 = (H.tailPad D).take (P.N - D) :=
        (H.tailPad_take (by omega_using [hDN]) (by omega_using [hz_NL, hz_DN])).symm
      obtain hfl : ((H.tailPad D).take (P.N - D)).length = P.N - D := by
        rw [List.length_take, H.tailPad_length (by omega_using [hz_pad])]; omega_using [hz_NL]
      rw [hsplit, m₂, hfix, bytesAt_writeBytes_self' hfl (by omega_using [hz_NL, this]),
        bytesAt_writeBytes_sep _ _ ?_ (hz.B_sub_N_64), r₁, hY, List.take_append_drop]
      have := blk_sep P s₀ (a := P.N) (n := P.B - P.N) (b := D) (k := P.N - D) (.inr (by omega_using [hz_DN])) (hz.N_B32)
        (hz.D_N32) (hz.hvN_32)
      rw [hfl]; exact this
  · simp only [hDN, ↓reduceIte, List.nil_append]
    obtain rfl : D = P.N := by omega_using [hDN, hz_DN]
    refine k s₁ g₁ rd₁ wr₁ sp₁ f₁ b₁ ?_
    rw [r₁, hY, Nat.sub_self, List.drop_zero]

end

/-! ## A step -/

section
variable (P : Params) (D : Nat) (H : Md P.B P.N P.L) (s₀ : State)

/-- A step, as the code computes it, from the key's inner and outer hash values. -/
abbrev stepM : List Byte → List Byte :=
  H.step D (H.stateAt s₀.mem (key s₀)) (H.stateAt s₀.mem (key s₀ + BitVec.ofNat 64 (P.N + P.B)))

/-- What the body writes: the compression function's scratch space, the hash
value and the block, and `T`. -/
abbrev bodyR : List Region := [⟨scr s₀, P.so⟩, ⟨hv P s₀, P.N + P.B⟩, tR D s₀]

/-- Our caller's registers and our return address, saved in the scratch space. -/
def SavedAll (m : Mem) : Prop :=
  Saved P.md (scr s₀) s₀.gpr m ∧ m.readW (scr s₀ + BitVec.ofNat 64 (raO P)) 64 = s₀.gpr .x30

end

/-- The loop invariant, with `r` steps left. -/
structure Inv (P : Params) (D W : Nat) (H : Md P.B P.N P.L) (s₀ : State) (r : Nat) (s : State) : Prop
    extends Regs P D W s₀ s where
  x24 : s.gpr .x24 = BitVec.ofNat 64 r
  saved : SavedAll P s₀ s.mem
  pad : bytesAt s.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D
  le : r ≤ nn s₀
  val : Spec.Pbkdf2.iterate (stepM P D H s₀) (nn s₀) (bytesAt s₀.mem (up s₀) D) (bytesAt s₀.mem (tp s₀) D) =
    Spec.Pbkdf2.iterate (stepM P D H s₀) r (bytesAt s.mem (blk P s₀) D) (bytesAt s.mem (tp s₀) D)

section
variable {P : Params} {D W : Nat} (hz : Sizes P D W) {s₀ : State} (hp : Pre P D W s₀)
include hz hp

/-- The saved registers are outside what the body writes. -/
theorem saved_frame {m m' : Mem} (h : SavedAll P s₀ m) (hf : Frame (bodyR P D s₀) m m') : SavedAll P s₀ m' := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits
  obtain rd : ∀ d, P.so ≤ d → d + 8 ≤ P.so + 56 →
      m'.readW (scr s₀ + BitVec.ofNat 64 d) 64 = m.readW (scr s₀ + BitVec.ofNat 64 d) 64 := fun d h₁ h₂ => by
    refine hf.readW (r := ⟨scr s₀ + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)
    · exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
    · exact (hp.t_s.sub_right (scr_sub s₀ (by omega_arith))).symm
  refine ⟨fun q hq => ?_, ?_⟩
  · have hd := saved_off hz hq
    rw [← h.1 q hq]
    exact rd _ hd.1 (by show q.2 + 8 ≤ P.so + 56; omega_arith)
  · rw [← h.2]; exact rd _ (by simp only [raO]; omega_arith) (by simp only [raO]; omega_arith)

omit hz hp in
/-- A range of the scratch space from `hv` on, within what the body writes. -/
theorem sub_body {a n : Nat} (h₁ : P.so + 56 ≤ a) (h₂ : a + n ≤ P.so + 56 + P.N + P.B) :
    ∃ r' ∈ bodyR P D s₀, Region.Sub ⟨scr s₀ + BitVec.ofNat 64 a, n⟩ r' :=
  ⟨⟨hv P s₀, P.N + P.B⟩, by simp, Offset.sub _ h₁ (by omega_arith)⟩

omit hp in
/-- A range of the block disjoint from what the compression and loading the hash value write. -/
theorem blk_disj {a n : Nat} (h : a + n ≤ P.B) :
    ∀ r ∈ [⟨hv P s₀, P.N⟩, ⟨scr s₀, P.so⟩], Region.Disjoint ⟨blk P s₀ + BitVec.ofNat 64 a, n⟩ r := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rw [add_ofNat]
  rcases hr with rfl | rfl
  · exact Offset.disjoint _ (.inr (Nat.le_add_right _ _)) (by omega_arith) (hz.hvN_64)
  · exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)

/-- Loading the key's hash value at `key + o` and compressing the block into it. -/
theorem lc_ok {H : Md P.B P.N P.L} (hR : H.Reloc) {name : String} {code : Prog isa} (hf : CompOk H P.so code)
    {o : Nat} (ho : o + P.N ≤ 2 * (P.N + P.B)) (ho4 : o % 4 = 0) {s : State} (h : Regs P D W s₀ s)
    (hpad : bytesAt s.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D) {c : Prog isa}
    {Q : State → Prop}
    (k : ∀ s', Regs P D W s₀ s' → s'.gpr .x24 = s.gpr .x24 → Frame (bodyR P D s₀) s.mem s'.mem →
      Frame [⟨scr s₀, P.so⟩, ⟨hv P s₀, P.N⟩] s.mem s'.mem →
      bytesAt s'.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D →
      bytesAt s'.mem (blk P s₀) D = bytesAt s.mem (blk P s₀) D →
      H.stateAt s'.mem (hv P s₀) =
        H.compress (H.stateAt s₀.mem (key s₀ + BitVec.ofNat 64 o)) (H.tailBlock D (bytesAt s.mem (blk P s₀) D)) →
      WP isa c s' Q) :
    WP isa (.block (loadKey P o)) s fun s' => WP isa (.seq (compressBlock name code) c) s' Q := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits; have hz_DN := hz.DN; have hz_pad := hz.pad
  have hz_NL := hz.NL
  rw [← List.append_nil (loadKey P o)]
  refine load_ok hz hp hR h (o := o) ho ho4 fun s₁ g₁ rd₁ wr₁ sp₁ f₁ e₁ => WP.block_nil ?_
  obtain h₁ := h.write (fun r hr => g₁ r (ne9 r hr) (ne10 r hr)) rd₁ wr₁ sp₁ (frame_scr (a := P.so + 56) (hz.hvN_W) f₁)
  refine WP.seq (cmp_ok hz hp hf h₁ fun s₂ h₂ x24₂ f₂ e₂ => ?_)
  obtain fh₁ : ∀ {a n : Nat}, a + n ≤ P.B → ∀ r ∈ [(⟨hv P s₀, P.N⟩ : Region)],
      Region.Disjoint ⟨blk P s₀ + BitVec.ofNat 64 a, n⟩ r :=
    fun h' r hr => blk_disj hz h' r (by simp at hr; simp [hr])
  obtain p₁ : bytesAt s₁.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D :=
    (Memory.frame_bytesAt f₁ (fh₁ (hz.D_BD)) (hz.B_sub_D_64)).trans hpad
  obtain u₁ : bytesAt s₁.mem (blk P s₀) D = bytesAt s.mem (blk P s₀) D := by
    have := Memory.frame_bytesAt f₁ (fh₁ (a := 0) (n := D) (hz.zD_B)) (hz.D_le64); rwa [blk0] at this
  obtain u₂ : bytesAt s₂.mem (blk P s₀) D = bytesAt s₁.mem (blk P s₀) D := by
    have := Memory.frame_bytesAt f₂ (blk_disj hz (a := 0) (n := D) (hz.zD_B)) (hz.D_le64); rwa [blk0] at this
  rw [e₁, H.blockAt_eq (hz.D_le_B) p₁, u₁] at e₂
  obtain f : Frame [⟨scr s₀, P.so⟩, ⟨hv P s₀, P.N⟩] s.mem s₂.mem :=
    (f₁.mono (by simp)).trans (f₂.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
  refine k s₂ h₂ (x24₂.trans (g₁ _ (by decide) (by decide))) (f.sub fun r hr => ?_) f
    ((Memory.frame_bytesAt f₂ (blk_disj hz (hz.D_BD)) (hz.B_sub_D_64)).trans p₁) (u₂.trans u₁) e₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨scr s₀, P.so⟩, by simp, fun _ h => h⟩
  · exact sub_body (Nat.le_refl _) (Nat.le_add_right _ _)

/-- The end of a step: the digest into the block, `T ← T ⊕ U` and the count. -/
theorem tail_ok {H : Md P.B P.N P.L} (hs : Shape H) {s : State} (h : Regs P D W s₀ s)
    (hpad : bytesAt s.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D) {Q : State → Prop}
    (k : ∀ s', Regs P D W s₀ s' → s'.gpr .x24 = s.gpr .x24 - BitVec.ofNat 64 1 →
      Frame (bodyR P D s₀) s.mem s'.mem →
      bytesAt s'.mem (blk P s₀ + BitVec.ofNat 64 D) (P.B - D) = H.tailPad D →
      bytesAt s'.mem (blk P s₀) D = (H.digest (H.stateAt s.mem (hv P s₀))).take D →
      bytesAt s'.mem (tp s₀) D =
        Spec.Pbkdf2.xorBytes (bytesAt s.mem (tp s₀) D) ((H.digest (H.stateAt s.mem (hv P s₀))).take D) → Q s') :
    WP isa (.block (Impl.Pbkdf2.AArch64.digest P D ++ Impl.Pbkdf2.AArch64.xorD D ++
      ([.subImm .x .x24 .x24 1] : List Instr))) s Q := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits; have hz_DN := hz.DN; have hz_D4 := hz.D4; have hz_W := hz.W
  obtain hz_pad := hz.pad; have hz_NL := hz.NL
  rw [List.append_assoc]
  refine digest_ok hz hp hs h hpad fun s₆ g₆ rd₆ wr₆ sp₆ f₆ b₆ p₆ => ?_
  obtain h₆ := h.write (fun r hr => g₆ r (ne9 r hr)) rd₆ wr₆ sp₆ (frame_scr (a := P.so + 56 + P.N) (hz.hvNN_W) f₆)
  obtain hd : Region.Disjoint (tR D s₀) ⟨blk P s₀, D⟩ := hp.t_s.sub_right (scr_sub s₀ (hz.hvND_W))
  refine xor_ok hd (by omega_using [hz_pad, this]) hz_D4 _ s₆ _ h₆.x21 h₆.x23
    (fun j w _ hj => by
      obtain ⟨r, hr, hc⟩ := in_blk hz hp h₆.wr (a := j) (n := w) (by omega_arith)
      exact ⟨r, List.mem_append_right _ hr, hc⟩)
    (fun j w _ hj => ⟨tR D s₀, by simp [h₆.wr, hp.wr], Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    fun s₇ g₇ rd₇ wr₇ sp₇ m₇ => ?_
  obtain hxl : (Spec.Pbkdf2.xorBytes (bytesAt s₆.mem (tp s₀) D) (bytesAt s₆.mem (blk P s₀) D)).length = D := by
    rw [Memory.xorBytes_length _ _ (by simp [bytesAt]), bytesAt_length]
  obtain f₇ : Frame [tR D s₀] s₆.mem s₇.mem := by
    rw [m₇]; exact writeBytes_frame _ _ _ (by rw [hxl]; exact Region.contains_self _ _)
  obtain h₇ := h₆.write (fun r hr => g₇ r (ne9 r hr) (ne10 r hr)) rd₇ wr₇ sp₇ (f₇.mono (by simp))
  refine wp_subImm (by decide) fun s₈ u₈ => WP.block_nil ?_
  obtain h₈ := h₇.write (fun r hr => u₈.other r (ne24 r hr)) u₈.rd u₈.wr u₈.sp (by rw [u₈.mem]; exact Frame.refl _ _)
  obtain x24₇ : s₇.gpr .x24 = s.gpr .x24 := by rw [g₇ _ (by decide) (by decide), g₆ _ (by decide)]
  obtain hT₆ : bytesAt s₆.mem (tp s₀) D = bytesAt s.mem (tp s₀) D :=
    Memory.frame_bytesAt f₆ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hp.t_s.sub_right (scr_sub s₀ (a := P.so + 56 + P.N) (n := P.N) (hz.hvNN_W))) (hz.D_le64)
  refine k s₈ h₈ (by rw [u₈.gpr, x24₇]) ?_ ?_ ?_ ?_
  · rw [u₈.mem]
    refine (f₆.sub fun r hr => ?_).trans (f₇.mono (by simp))
    simp only [List.mem_singleton] at hr; subst hr
    exact sub_body (Nat.le_add_right _ _) (Nat.add_le_add_left hz.N_le_B _)
  · rw [u₈.mem]
    exact (Memory.frame_bytesAt f₇ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hp.t_s.sub_right (by rw [add_ofNat]; exact scr_sub s₀ (by omega_using [hz_pad, hz_fits]))).symm) (hz.B_sub_D_64)).trans p₆
  · rw [u₈.mem, m₇, bytesAt_writeBytes_sep _ _ (hd.symm.sep (Region.contains_self _ _) (by
      rw [hxl]; exact Region.contains_self _ _)) (hz.D_lt64), b₆]
  · rw [u₈.mem, m₇, bytesAt_writeBytes_self' hxl (hz.D_lt64), hT₆, b₆]

omit hz hp in
theorem iterate_succ (f : List Byte → List Byte) (n : Nat) (u t : List Byte) :
    Spec.Pbkdf2.iterate f (n + 1) u t = Spec.Pbkdf2.iterate f n (f u) (Spec.Pbkdf2.xorBytes t (f u)) := rfl

theorem body_ok {H : Md P.B P.N P.L} (hs : Shape H) (hR : H.Reloc) {name : String} {code : Prog isa}
    (hf : CompOk H P.so code) {r : Nat} {s : State} (h : Inv P D W H s₀ (r + 1) s) :
    WP isa (body P D name code) s fun s' =>
      eval (.nonzero .x .x24) s' = some (r != 0) ∧ Inv P D W H s₀ r s' := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits; have hz_DN := hz.DN; have hz_pad := hz.pad
  have hz_NL := hz.NL
  unfold body
  refine WP.seq (lc_ok hz hp hR hf (o := 0) (by omega_using []) rfl h.toRegs h.pad fun s₂ h₂ x24₂ f₂ g₂ p₂ _ e₂ => ?_)
  refine WP.seq (digest_ok hz hp hs h₂ p₂ fun s₃ g₃ rd₃ wr₃ sp₃ f₃ b₃ p₃ => ?_)
  obtain h₃ := h₂.write (fun r hr => g₃ r (ne9 r hr)) rd₃ wr₃ sp₃ (frame_scr (a := P.so + 56 + P.N) (hz.hvNN_W) f₃)
  refine lc_ok hz hp hR hf (o := P.N + P.B) (by omega_arith) (by have hz_N4 := hz.N4; rcases hz.B with h | h <;> omega_arith) h₃ p₃ fun s₅ h₅ x24₅ f₅ g₅ p₅ _ e₅ => ?_
  refine tail_ok hz hp hs h₅ p₅ fun s₈ h₈ x24₈ f₈ p₈ b₈ t₈ => ?_
  rw [e₅, b₃, e₂, add0] at b₈ t₈
  obtain x24₅' : s₅.gpr .x24 = BitVec.ofNat 64 (r + 1) := by
    rw [x24₅, g₃ _ (by decide), x24₂, h.x24]
  obtain hlt : r + 1 < 2 ^ 64 := by
    obtain h_le := h.le; have := ((s₀.gpr .x2).setWidth 32).isLt; simp at *; omega_using [h_le]
  obtain e₈ : s₅.gpr .x24 - BitVec.ofNat 64 1 = BitVec.ofNat 64 r := by
    rw [x24₅', show BitVec.ofNat 64 1 = 1 from rfl, ofNat_pred (Nat.le_add_left _ _)]; rfl
  obtain fb : Frame (bodyR P D s₀) s.mem s₈.mem :=
    ((f₂.trans (f₃.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact sub_body (Nat.le_add_right _ _) (Nat.add_le_add_left hz.N_le_B _))).trans f₅).trans f₈
  obtain hT₅ : bytesAt s₅.mem (tp s₀) D = bytesAt s.mem (tp s₀) D := by
    refine Memory.frame_bytesAt (rs := [⟨scr s₀, P.so⟩, ⟨hv P s₀, P.N + P.B⟩])
      (((g₂.sub fun r hr => ?_).trans (f₃.sub fun r hr => ?_)).trans (g₅.sub fun r hr => ?_)) (fun r hr => ?_) (hz.D_le64)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨⟨hv P s₀, P.N + P.B⟩, by simp, Region.sub_prefix (Nat.le_add_right _ _)⟩
    · subst hr; exact ⟨⟨hv P s₀, P.N + P.B⟩, by simp, Offset.sub _ (Nat.le_add_right _ _) (by omega_arith)⟩
    · rcases hr with rfl | rfl
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨⟨hv P s₀, P.N + P.B⟩, by simp, Region.sub_prefix (Nat.le_add_right _ _)⟩
    · rcases hr with rfl | rfl
      · exact hp.t_s.sub_right (Region.sub_prefix (hz.so_W))
      · exact hp.t_s.sub_right (scr_sub s₀ (by omega_using [hz_fits]))
  rw [hT₅] at t₈
  refine ⟨?_, h₈, by rw [x24₈, e₈], saved_frame hz hp h.saved fb, p₈, by have h_le := h.le; omega_arith, ?_⟩
  · simp only [eval_nonzero, x24₈, e₈, bne, ofNat_beq_zero (by omega_arith : r < 2 ^ 64)]
    cases r <;> rfl
  · rw [h.val, iterate_succ, b₈, t₈]; rfl

theorem loop_ok {H : Md P.B P.N P.L} (hs : Shape H) (hR : H.Reloc) {name : String} {code : Prog isa}
    (hf : CompOk H P.so code) {n : Nat} {s : State} (h : Inv P D W H s₀ n s) :
    WP isa (.ite (.zero .x .x24) (.block []) (.loop (body P D name code) (.nonzero .x .x24))) s
      (Inv P D W H s₀ 0) := by
  obtain hlt : n < 2 ^ 64 := by
    obtain h_le := h.le; have := ((s₀.gpr .x2).setWidth 32).isLt; simp at *; omega_arith
  refine WP.ite (decide (n = 0)) (by change eval (.zero .x .x24) s = _; rw [eval_zero, h.x24, ofNat_beq_zero hlt]) (fun hb => ?_) (fun hb => ?_)
  · obtain rfl : n = 0 := by simpa using hb
    exact WP.block_nil h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega_arith⟩
    refine WP.loop (fun m s => Inv P D W H s₀ (m + 1) s)
      (fun m s hs' => WP.mono (body_ok hz hp hs hR hf hs') fun s' ⟨he, hi⟩ => ?_) m s h
    cases m with
    | zero => exact .inl ⟨he, hi⟩
    | succ m => exact .inr ⟨he, m, by omega_arith, hi⟩

end

/-! ## The prologue -/

/-- The memory after saving our caller's registers and our return address. -/
def saveAll (P : Params) (s₀ : State) : Mem :=
  (saveMem P.md s₀.mem (scr s₀) s₀.gpr).writeW (scr s₀ + BitVec.ofNat 64 (raO P)) (s₀.gpr .x30)

/-- The state after the first instruction, which zero-extends `n`. -/
def zext (s : State) : State := s.write .w .x2 (s.read .w .x2 + BitVec.ofNat 32 0)

theorem zext_exec (s : State) : exec (.addImm .w .x2 .x2 0) s = some (zext s) := rfl

theorem zext_upd (s : State) : Upd s (zext s) .x2 (((s.gpr .x2).setWidth 32).setWidth 64) := by
  have := Upd.write s .w .x2 (s.read .w .x2 + BitVec.ofNat 32 0)
  simpa [zext, State.read, Size.bits] using this

theorem zext_x2 (s : State) : (zext s).gpr .x2 = BitVec.ofNat 64 (nn s) := by
  rw [(zext_upd s).gpr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, nn]

/-- After saving our caller's registers and our return address and setting
up our registers. -/
structure Setup (P : Params) (s₀ s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  x19 : s.gpr .x19 = hv P s₀
  x20 : s.gpr .x20 = scr s₀
  x21 : s.gpr .x21 = blk P s₀
  x23 : s.gpr .x23 = tp s₀
  x24 : s.gpr .x24 = BitVec.ofNat 64 (nn s₀)
  x0 : s.gpr .x0 = key s₀
  x1 : s.gpr .x1 = up s₀
  cs : ∀ r ∈ untouched, s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  mem : s.mem = saveAll P s₀

section
variable {P : Params} {D W : Nat} (hz : Sizes P D W) {s₀ : State} (hp : Pre P D W s₀)
include hz hp

theorem setup_ok {rest : List Instr} {Q : State → Prop} (k : ∀ s, Setup P s₀ s → WP isa (.block rest) s Q) :
    WP isa (.block (save P.md .x4 ++
      ([.str .x .x30 .x4 (raO P), .addImm .x .x19 .x4 (hvO P), mov .x20 .x4, .addImm .x .x21 .x4 (blkO P),
        mov .x23 .x3, mov .x24 .x2] : List Instr) ++ rest)) (zext s₀) Q := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits; have hz_W := hz.W; have := so8 hz
  obtain u := zext_upd s₀
  have zg : ∀ r, r ≠ .x2 → (zext s₀).gpr r = s₀.gpr r := u.other
  simp only [List.append_assoc]
  refine save_ok hz.dims (b := .x4) (fun d h₁ h₂ => by
    rw [zg _ (by decide), u.wr]; exact in_scr hz hp rfl (by have := md_so P; omega_using [this, h₂, hz_fits]))
    fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_str (a := scr s₀ + BitVec.ofNat 64 (raO P)) ⟨by simp only [raO]; omega_arith, by simp only [raO]; omega_arith⟩
    (by rw [g₁, zg _ (by decide)]) (by rw [wr₁, u.wr]; exact in_scr hz hp rfl (by simp only [raO]; omega_using [hz_fits]))
    fun s₂ g₂ => ?_
  refine wp_addImm (by simp only [hvO]; omega_arith) fun s₃ u₃ => wp_mov fun s₄ u₄ =>
    wp_addImm (by simp only [blkO]; omega_arith) fun s₅ u₅ => wp_mov fun s₆ u₆ => wp_mov fun s₇ u₇ => ?_
  obtain G : ∀ r, r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x23 → r ≠ .x24 → s₇.gpr r = s₁.gpr r :=
    fun r h1 h2 h3 h4 h5 => by
      rw [u₇.other r h5, u₆.other r h4, u₅.other r h3, u₄.other r h2, u₃.other r h1, g₂.gpr]
  obtain g0 : ∀ r, r ≠ .x2 → s₁.gpr r = s₀.gpr r := fun r h => by rw [g₁, zg r h]
  refine k s₇ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_⟩
  · rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, g₂.rd, rd₁, u.rd]
  · rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, g₂.wr, wr₁, u.wr]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr,
      g₂.gpr, g0 _ (by decide), hvO]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide),
      g₂.gpr, g0 _ (by decide)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      g₂.gpr, g0 _ (by decide), blkO]
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      g₂.gpr, g0 _ (by decide)]
  · rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      g₂.gpr, g₁, zext_x2]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), g0 _ (by decide)]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), g0 _ (by decide)]
  · have : r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x2 := by
      simp only [untouched, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [G r this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1, g0 r this.2.2.2.2.2]
  · rw [u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, g₂.sp, sp₁, u.sp]
  · rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, g₂.mem, m₁, g₁, zg _ (by decide), zg _ (by decide), u.mem, saveAll]
    congr 1

omit hp in
theorem saveAll_frame : Frame [⟨scr s₀, P.so + 56⟩] s₀.mem (saveAll P s₀) := by
  have := so8 hz
  refine ((saveMem_frame hz.dims s₀.mem (scr s₀) s₀.gpr).sub fun r hr => ?_).writeW (List.mem_singleton_self _) _
    (Offset.contains_base _ (by simp only [raO]; omega_arith) (by simp only [raO]; omega_arith))
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by have := md_so P; omega_using [this])⟩

omit hp in
theorem saveAll_saved : SavedAll P s₀ (saveAll P s₀) := by
  have := so8 hz
  refine ⟨fun q hq => ?_, Mem.readW_writeW_self64 _ _ _⟩
  obtain hd := saved_off hz hq
  rw [saveAll, Mem.readW_writeW_sep (Offset.sep _ (.inl (by simp only [raO]; omega_using [hd]))
    (by omega_arith) (by simp only [raO]; omega_arith)) (by decide)]
  exact saveMem_saved hz.dims _ _ _ q hq

/-- Writing `U`, the padding and the length field into the block. -/
theorem fill_ok {H : Md P.B P.N P.L} (hs : Shape H) (hok : H.lenOk (P.B + D)) {s : State}
    (h : Setup P s₀ s) :
    WP isa (.block (Impl.Pbkdf2.AArch64.copyW true .x1 0 .x21 0 D ++
      Impl.Pbkdf2.AArch64.padLen P D ++ ([mov .x22 .x0] : List Instr))) s (Inv P D W H s₀ (nn s₀)) := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits; have hz_DN := hz.DN; have hz_pad := hz.pad
  obtain hz_NL := hz.NL; have hz_D4 := hz.D4; have hz_L4 := hz.L4; have hz_W := hz.W; have := B_ge hz
  have : P.B % 4 = 0 := by rcases hz.B with h | h <;> omega_arith
  simp only [List.append_assoc]
  refine copyW_ok ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ true 0 0 D hz_D4 ⟨rfl, by omega_arith⟩ ⟨rfl, by omega_arith⟩ _ s _
    (fun j w _ hj => ?_) (fun j w _ hj => ?_) ?_ fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => ?_
  · rw [h.x1, h.rd, hp.rd, add0]
    exact ⟨uR D s₀, by simp, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  · rw [h.x21, blk0]; exact in_blk hz hp h.wr (by omega_using [hj, hz_pad])
  · rw [h.x1, h.x21, blk0, add0]
    exact hp.u_s.sep (Region.contains_self _ _) (Offset.contains_base _ (hz.hvND_W) (Nat.lt_of_le_of_lt hz.hvN_W (Nat.lt_of_le_of_lt hz.W8 (by decide))))
  rw [h.x21, h.x1, blk0, add0] at m₁
  refine padLen_ok hs hok hz.D4 hz.L4 this (hz.pad) (B_le hz) (s := s₁) (p := blk P s₀)
    (by rw [g₁ _ (by decide) (by decide), h.x21])
    (by rw [g₁ _ (by decide) (by decide), h.x19, add_ofNat, add_ofNat,
      show P.so + 56 + (P.N + P.B - P.L) = P.so + 56 + P.N + (P.B - P.L) by omega_using [hz_pad]])
    (fun a n h' => in_blk hz hp (wr₁.trans h.wr) h') fun s₄ g₄ rd₄ wr₄ sp₄ f₄ p₄ u₄ => ?_
  refine wp_mov fun s₅ u₅ => WP.block_nil ?_
  obtain hG : ∀ r ∈ kept, r ≠ .x22 → s₅.gpr r = s.gpr r := fun r hr h2 => by
    rw [u₅.other r h2, g₄ r (ne9 r hr) (ne12 r hr) h2, g₁ r (ne9 r hr) (ne10 r hr)]
  obtain f₁ : Frame [⟨blk P s₀, P.B⟩] s.mem s₁.mem := by
    rw [m₁]; refine writeBytes_frame _ _ _ ?_
    rw [bytesAt_length]
    have := Offset.contains_base (blk P s₀) (d := 0) (n := D) (k := P.B) (hz.zD_B) (by omega_arith)
    rwa [blk0] at this
  obtain fM : Frame [⟨blk P s₀, P.B⟩] s.mem s₅.mem := by
    rw [u₅.mem]; exact f₁.trans f₄
  obtain fB : Frame (bodyR P D s₀) s.mem s₅.mem := fM.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact sub_body (Nat.le_add_right _ _) (Nat.le_refl _)
  obtain fS : Frame [tR D s₀, scR W s₀] s₀.mem s.mem := by
    rw [h.mem]; exact saveAll_frame hz |>.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨scR W s₀, by simp, Region.sub_prefix (hz.hv_W)⟩
  refine ⟨⟨by rw [u₅.rd, rd₄, rd₁, h.rd], by rw [u₅.wr, wr₄, wr₁, h.wr],
    by rw [hG _ (by decide) (by decide), h.x19], by rw [hG _ (by decide) (by decide), h.x20],
    by rw [hG _ (by decide) (by decide), h.x21],
    by rw [u₅.gpr, g₄ _ (by decide) (by decide) (by decide), g₁ _ (by decide) (by decide), h.x0],
    by rw [hG _ (by decide) (by decide), h.x23],
    fun r hr => by rw [hG _ (untouched_kept r hr) (untouched_ne22 r hr), h.cs r hr],
    by rw [u₅.sp, sp₄, sp₁, h.sp],
    fS.trans (frame_scr (a := P.so + 56 + P.N) (hz.fits) fM)⟩,
    by rw [u₅.other _ (by decide), g₄ _ (by decide) (by decide) (by decide), g₁ _ (by decide) (by decide), h.x24],
    saved_frame hz hp (h.mem ▸ saveAll_saved hz) fB, by rw [u₅.mem]; exact p₄, Nat.le_refl _, ?_⟩
  · -- `U` and `T`.
    obtain hU : bytesAt s₅.mem (blk P s₀) D = bytesAt s₀.mem (up s₀) D := by
      rw [u₅.mem, u₄, m₁, bytesAt_writeBytes_self' (bytesAt_length _ _ _) (hz.D_lt64), h.mem]
      refine Memory.frame_bytesAt (saveAll_frame hz) (fun r hr => ?_) (hz.D_le64)
      simp only [List.mem_singleton] at hr; subst hr
      exact hp.u_s.sub_right (Region.sub_prefix (hz.hv_W))
    obtain hT : bytesAt s₅.mem (tp s₀) D = bytesAt s₀.mem (tp s₀) D := by
      refine Memory.frame_bytesAt ((saveAll_frame hz).mono
        (rs' := [⟨scr s₀, P.so + 56⟩, ⟨blk P s₀, P.B⟩]) (by simp) |>.trans
        ((h.mem ▸ fM).mono (by simp))) (fun r hr => ?_) (hz.D_le64)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.t_s.sub_right (Region.sub_prefix (hz.hv_W))
      · exact hp.t_s.sub_right (scr_sub s₀ (hz.fits))
    rw [hU, hT]

theorem prologue_ok {H : Md P.B P.N P.L} (hs : Shape H) (hok : H.lenOk (P.B + D)) :
    WP isa (.block (prologue P D)) (zext s₀) (Inv P D W H s₀ (nn s₀)) := by
  have := setup_ok hz hp (rest := Impl.Pbkdf2.AArch64.copyW true .x1 0 .x21 0 D ++
    Impl.Pbkdf2.AArch64.padLen P D ++ [mov .x22 .x0]) fun s h => fill_ok hz hp hs hok h
  unfold prologue
  simpa only [List.append_assoc] using this

omit hz hp in
/-- The final `T` is PBKDF2's, for a key as the contract requires. -/
theorem post_eq {H : Md P.B P.N P.L} {S : StreamingHash} {iv : H.HV} (hl : H.Link S iv D) {m : Mem}
    (hT : bytesAt m (tp s₀) D =
      Spec.Pbkdf2.iterate (stepM P D H s₀) (nn s₀) (bytesAt s₀.mem (up s₀) D) (bytesAt s₀.mem (tp s₀) D))
    {k0 : List Byte} (hk : k0.length = S.H.blockSize) (hi : S.Repr s₀.mem (key s₀) (xorPad k0 ipad))
    (ho : S.Repr s₀.mem (key s₀ + BitVec.ofNat 64 S.stateBytes) (xorPad k0 opad)) :
    bytesAt m (tp s₀) S.digestBytes =
      Spec.Pbkdf2.iterate (hmacBlockKey S.H k0) (nn s₀) (bytesAt s₀.mem (up s₀) S.digestBytes)
        (bytesAt s₀.mem (tp s₀) S.digestBytes) := by
  obtain hB : 0 < P.B := by have hl_DL := hl.DL; omega_arith
  rw [hl.hB] at hk
  rw [hl.hS] at ho
  obtain li : (xorPad k0 ipad).length = P.B := by simp [xorPad, hk]
  obtain lo : (xorPad k0 opad).length = P.B := by simp [xorPad, hk]
  obtain ei := Md.stateAt_of_repr hB li (hl.repr _ _ _ hi)
  obtain eo := Md.stateAt_of_repr hB lo (hl.repr _ _ _ ho)
  rw [hl.hD]
  refine hT.trans (Md.iterate_congr (fun u hu => ?_) (fun u => Md.step_length H hl.DN _ _ u) _ _ _
    (bytesAt_length _ _ _)).symm
  rw [Md.hmac_step hl hk hu, ei, eo]

theorem epilogue_ok {H : Md P.B P.N P.L} {S : StreamingHash} {iv : H.HV} (hl : H.Link S iv D) {s : State}
    (h : Inv P D W H s₀ 0 s) :
    WP isa (.block (epilogue P)) s fun s' => GprAbi s₀ s' ∧ (iterK S W).post s₀ s' := by
  have := so_le hz; have := N_le hz; have := B_le hz; have hz_fits := hz.fits; have hz_W := hz.W; have := so8 hz
  unfold epilogue
  refine wp_ldr (a := scr s₀ + BitVec.ofNat 64 (raO P)) ⟨by simp only [raO]; omega_arith, by simp only [raO]; omega_arith⟩
    (by rw [h.x20]) (in_scr' hz hp h.wr (by simp only [raO]; omega_arith)) fun s₁ u₁ => ?_
  refine restore_ok hz.dims (scr := scr s₀) (by rw [u₁.other _ (by decide), h.x20])
    (fun d _ hd₂ => by rw [u₁.rd, u₁.wr]; exact in_scr' hz hp h.wr (by have := md_so P; omega_arith))
    s₀.gpr (by rw [u₁.mem]; exact h.saved.1)
    fun s' hsv hother hmem _ _ hsp => ⟨⟨fun r hr => ?_, by rw [hsp, u₁.sp, h.sp]⟩, fun k0 hk hi ho => ?_⟩
  · by_cases h30 : r = .x30
    · subst h30; rw [hother _ (by simp [saved]), u₁.gpr, h.saved.2]
    · refine preserved_of (P := P.md) hsv (fun r hr => ?_) r hr h30
      rw [hother r (untouched_not_saved _ r hr), u₁.other r (untouched_ne30 r hr),
        h.cs r hr]
  · rw [hmem, u₁.mem]; exact post_eq hl h.val.symm hk hi ho

end

/-! ## Correctness -/

/-- What the proof needs of a hash function, with its code's `Params`, a
`D`-byte digest and `W` words of scratch space: the sizes, the length field
and digest of its code, that its hash value depends only on the bytes it is
stored in, that the length field of a `B + D`-byte message is its byte
count's, and that it is the hash function `S` of the specification. -/
structure HashOk (P : Params) (D W : Nat) (S : StreamingHash) (H : Md P.B P.N P.L) (iv : H.HV) : Prop where
  sizes : Sizes P D W
  shape : Shape H
  reloc : H.Reloc
  lenOk : H.lenOk (P.B + D)
  link : H.Link S iv D

theorem main_ok {P : Params} {D W : Nat} {S : StreamingHash} {H : Md P.B P.N P.L} {iv : H.HV}
    (ho : HashOk P D W S H iv) {name : String} {code : Prog isa} (hf : CompOk H P.so code) {s₀ : State}
    (hp : Pre P D W s₀) :
    WP isa (main P D name code) (zext s₀) fun s' => GprAbi s₀ s' ∧ (iterK S W).post s₀ s' := by
  unfold main
  refine WP.seq (WP.mono (prologue_ok ho.sizes hp ho.shape ho.lenOk) fun s₁ h => ?_)
  exact WP.seq (WP.mono (loop_ok ho.sizes hp ho.shape ho.reloc hf h) fun s₂ h₂ =>
    epilogue_ok ho.sizes hp ho.link h₂)

/-- `padLen` writes no SIMD register. -/
theorem padLen_keepsV {P : Params} {D : Nat} {H : Md P.B P.N P.L} (hs : Shape H) :
    (Impl.Pbkdf2.AArch64.padLen P D).all keepsV = true := by
  simp [Impl.Pbkdf2.AArch64.padLen, padFrom, keepsV, vdstOf, hs.lenKeepsV]

/-- `copyW` writes no SIMD register. -/
theorem copyW_keepsV (wide : Bool) (src : Reg) (so : Nat) (dst : Reg) (d n : Nat) :
    (Impl.Pbkdf2.AArch64.copyW wide src so dst d n).all keepsV = true := by
  have h2 : ∀ (c : Prop) [Decidable c] (a b : List Instr), a.all keepsV = true → b.all keepsV = true →
      (if c then a else b).all keepsV = true := fun c _ a b ha hb => by
    split
    · exact ha
    · exact hb
  unfold Impl.Pbkdf2.AArch64.copyW
  refine h2 _ _ _ ?_ ?_
  · simp only [List.all_append, List.all_flatMap, Impl.Pbkdf2.AArch64.cp128]
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun k _ => ?_,
      Bool.and_eq_true_iff.mpr ⟨h2 _ _ _ rfl rfl, h2 _ _ _ rfl rfl⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨h2 _ _ _ rfl rfl, h2 _ _ _ rfl rfl⟩
  · simp [Impl.Pbkdf2.AArch64.copy32, Impl.Pbkdf2.AArch64.cp32, keepsV, vdstOf]

/-- `xorD` writes no SIMD register. -/
theorem xorD_keepsV (D : Nat) : (xorD D).all keepsV = true := by
  have h : ∀ k, (xorX k).all keepsV = true := fun _ => rfl
  have h' : ∀ k, (xorW k).all keepsV = true := fun _ => rfl
  unfold xorD
  split
  swap
  · simp only [List.all_flatMap, h', List.all_eq_true, implies_true]
  split <;> simp only [List.all_append, List.all_flatMap, h, h', List.all_nil, Bool.and_true, List.all_eq_true, implies_true]

/-- The wrapper adds scalar instructions and checked length/digest code. -/
theorem iterate_keepsV {P : Params} {D : Nat} {H : Md P.B P.N P.L}
    (hs : Shape H) {name : String} {code : Prog isa} (hc : code.allInstrs keepsV = true) :
    (iterate P D name code).allInstrs keepsV = true := by
  rw [Code.allInstrs_eq] at hc ⊢
  by_cases hDN : D < P.N <;>
  simp [iterate, main, prologue, epilogue, body, loadKey, compressBlock,
    Impl.Pbkdf2.AArch64.compressAs, Impl.Pbkdf2.AArch64.digest, padFrom, copyW_keepsV, xorD_keepsV, Impl.MdStream.AArch64.compressAt,
    Impl.MdStream.AArch64.compressWith, Impl.MdStream.AArch64.save,
    Impl.MdStream.AArch64.saved, Impl.MdStream.AArch64.restore, Impl.MdStream.AArch64.mov,
    instrs, keepsV, vdstOf, hc, padLen_keepsV hs, hs.outKeepsV, hDN]

theorem correct {P : Params} {D W : Nat} {S : StreamingHash} {H : Md P.B P.N P.L} {iv : H.HV}
    (ho : HashOk P D W S H iv) {name : String} {code : Prog isa} (hf : CompOk H P.so code) {s₀ : State}
    (hp : Pre P D W s₀) :
    WP isa (iterate P D name code) s₀ fun s' => abiPreserved s₀ s' ∧ (iterK S W).post s₀ s' :=
  WP.withPreservedV
    (WP.seq (MdStream.AArch64.WP.cons (zext_exec s₀) (WP.block_nil (main_ok ho hf hp))))
    (iterate_keepsV ho.shape hf.keepsV)

/-- `iterate` is correct and keeps what the calling convention requires. -/
theorem iterate_ok {P : Params} {D W : Nat} {S : StreamingHash} {H : Md P.B P.N P.L} {iv : H.HV}
    (ho : HashOk P D W S H iv) {name : String} {code : Prog isa} (hf : CompOk H P.so code)
    (s : State) (hs : (iterK S W).pre s) :
    ∃ t s', Exec isa (iterate P D name code) s t s' ∧ abiPreserved s s' ∧ (iterK S W).post s s' := by
  obtain ⟨t, s', he, h⟩ := correct ho hf (pre_of ho.link.hS ho.link.hD hs)
  exact ⟨t, s', he, h⟩

end VG.Proof.Pbkdf2.AArch64
