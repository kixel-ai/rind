module

public import VerifiedGarbage.Proof.MlKem.X86_64.S4Verified16
public import VerifiedGarbage.Impl.MlKem.X86_64.Wipe
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlKem.X86_64.SHCT
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.MlKem.X86_64.FragPrim
public import VerifiedGarbage.Proof.MlKem.X86_64.Prfs
public import VerifiedGarbage.Proof.MlKem.X86_64.Prf8
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
public import VerifiedGarbage.Proof.Bignum.X86_64.Loop
public import VerifiedGarbage.Proof.Framework.Range
public import VerifiedGarbage.Proof.MlKem.X86_64.Cbd
public import VerifiedGarbage.Proof.MlKem.X86_64.Decode12
public import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
public import VerifiedGarbage.Proof.MlKem.X86_64.DecodeDecompress
public import VerifiedGarbage.Proof.MlKem.X86_64.Encode12
public import VerifiedGarbage.Proof.MlKem.X86_64.Lit
public import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Top
public import VerifiedGarbage.Proof.MlKem.X86_64.YNttPack
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
public import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlKem.X86_64.FinY
public import VerifiedGarbage.Proof.MlKem.X86_64.Zero
public import VerifiedGarbage.Proof.Poly1305.Limbs64
public import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
import VerifiedGarbage.Proof.MlKem.Bits
meta import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Impl.MlKem.X86_64.Frag
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
meta import VerifiedGarbage.Impl.MlKem.X86_64.Frag
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.X86_64.Words
meta import VerifiedGarbage.Proof.MlKem.Compress
meta import VerifiedGarbage.Proof.MlKem.Encode
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Tab
meta import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
meta import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
meta import VerifiedGarbage.Proof.MlKem.X86_64.SHCT
import VerifiedGarbage.Proof.Framework.TaintBatch
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.MlKem.PolyW
meta import VerifiedGarbage.Proof.Framework.TaintBatch
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Sha3.X86_64.Permute
meta import VerifiedGarbage.Proof.MlKem.X86_64.Prfs
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Sha3.X86_64.Permute

/-! ### `MlKem.X86_64.SHPCT`, which only this module used -/

section

/-! ### `MlKem.X86_64.SHP`, which this module and modules that import it used -/

section

/-!
# ML-KEM on x86-64: `Sample4.sampleP` and `sampleG`, outputs of `PRF₂` and `G` in the fourth state

`sampleP fast` (`Impl/MlKem/X86_64/SampleH.lean`) samples three
entries of the matrix as `sampleHM fast 0` does, while the fourth state
computes `PRF₂(σ, N₀)`, `PRF₂(σ, N₀ + 1)` and `PRF₂(σ, N₀ + 2)`, for
`0x1f00 + N₀` in `r9`. Before
each of the squeezes its lanes are those of the padded block of
`σ ‖ N` (`pload_ok`, with `Prf4.P0`, the state `PrfBatch.lean`'s four-way
`PRF₂` permutes), and after it the first 128 bytes of the permuted state are
copied out (`pext_ok`).

The contract (`samplePK N₀`): `vg_mlkem_sample_ntt4`'s precondition and
public data, with `N₀` in `r9`, and as postcondition its result and polynomials for the first
three seeds (`Post3`) and the three outputs at `scratch + oPO`, of `σ` at
`scratch + oPS`. `sampleG fast` computes `(K, r) = G` of the 64 bytes at `scratch + oPS` in the
first squeeze (`gload_ok`), and the two other outputs of `r`: `samplePK N₀ true`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (keccakF bytesAt)

/-- `(K, r) = G(b)` and `PRF₂(r, N₀ + 1)` and `PRF₂(r, N₀ + 2)` in the working space at `p`. -/
def GOut (N₀ : Nat) (b : List Byte) (p : Addr) (m : Mem) : Prop :=
  (bytesAt m (p + BitVec.ofNat 64 Impl.MlKem.X86_64.Sample4.oPO) 32 = (G b).1 ∧
    bytesAt m (p + BitVec.ofNat 64 (Impl.MlKem.X86_64.Sample4.oPO + 32)) 32 = (G b).2) ∧ ∀ N < 3, 1 ≤ N →
    bytesAt m (p + BitVec.ofNat 64 (Impl.MlKem.X86_64.Sample4.oPO + 128 * N)) 128 = prf 2 (G b).2 (BitVec.ofNat 8 (N₀ + N))

/-- What the fourth state computed in the working space at `p`, from its memory `m` at entry: with `g`,
`GOut`; else `PRF₂(σ, N₀)` to `PRF₂(σ, N₀ + 2)`. -/
def POut (g : Bool) (N₀ : Nat) (p : Addr) (m m' : Mem) : Prop :=
  match g with
  | false => ∀ N < 3, bytesAt m' (p + BitVec.ofNat 64 (Impl.MlKem.X86_64.Sample4.oPO + 128 * N)) 128 =
      prf 2 (bytesAt m (p + BitVec.ofNat 64 Impl.MlKem.X86_64.Sample4.oPS) 32) (BitVec.ofNat 8 (N₀ + N))
  | true => GOut N₀ (bytesAt m (p + BitVec.ofNat 64 Impl.MlKem.X86_64.Sample4.oPS) 64) p m'

/-- The contract of `Sample4.sampleP fast` and, with `g`, of `Sample4.sampleG fast`, for `N₀`. -/
def samplePK (N₀ : Nat) (g : Bool := false) : Contract isa where
  pre s := (sample4KW true).pre s ∧ s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀)
  post s s' := SH.Post3 true s s' ∧ POut g N₀ (s.gpr .rdx) s.mem s'.mem
  pub := sample4K.pub

namespace SH

open VG.Impl.MlKem.X86_64.Sample4
open VG.Proof.MlKem.X86_64.S4
open VG.Proof.Sha3 (byteOf byteOf_eq iterF)
open VG.Proof.Sha3.X86_64.X4 (la lane_ext)
open VG.Proof.MlKem.X86_64.Prf4 (P0 byteOf_P0 bytes_prf)

/-! ### `G`'s -/

/-- The state whose permutation is the padded `b`, of 64 bytes (one block of SHA3-512). -/
def Pg (b : List Byte) : Spec.Sha3.State :=
  Proof.Sha3.xorByte (Proof.Sha3.xorByte (Proof.Sha3.Rep 72 b) 64 0x06) 71 0x80

theorem padded_Pg {b : List Byte} (h : b.length = 64) :
    VG.Proof.MlKem.padded 72 Spec.Sha3.sha3Suffix b = keccakF (Pg b) := by
  rw [VG.Proof.MlKem.padded, Proof.Sha3.absorb_pad (by decide) (by decide), h]; rfl

theorem byteOf_Pg {b : List Byte} (h : b.length = 64) {q : Nat} (hq : q < 200) :
    byteOf (Pg b) q = if q < 64 then b.getD q 0 else if q = 64 then 0x06 else if q = 71 then 0x80 else 0 := by
  have hz : byteOf Spec.Sha3.zero q = 0 := by
    simp only [byteOf, Spec.Sha3.zero, getElem!_pos (Vector.replicate 25 (0 : BitVec 64)) (q / 8) (by omega_arith),
      Vector.getElem_replicate]
    apply BitVec.eq_of_getLsbD_eq; intro j _; simp
  have ha : Spec.Sha3.absorb 72 b = Spec.Sha3.zero := by simp [Spec.Sha3.absorb, h]
  have hr : byteOf (Proof.Sha3.Rep 72 b) q = b.getD q 0 := by
    rw [Proof.Sha3.Rep, ha, Proof.Sha3.byteOf_xorBytes _ _ hq, hz, h, show 72 * (64 / 72) = 0 from rfl, List.drop_zero]
    exact BitVec.zero_xor
  rw [Pg, Proof.Sha3.byteOf_xorByte _ _ _ hq, Proof.Sha3.byteOf_xorByte _ _ _ hq, hr]
  by_cases e1 : q < 64
  · rw [ifn (show ¬ q = 71 by omega_arith), ifn (show ¬ q = 64 by omega_arith), ifp e1]
  · rw [ifn e1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_arith), Option.getD_none]
    by_cases e2 : q = 64
    · subst e2; rfl
    · rw [ifn e2, ifn e2]
      by_cases e3 : q = 71
      · rw [ifp e3, ifp e3]; exact BitVec.zero_xor
      · rw [ifn e3, ifn e3]

/-- `G(b)` in memory, from its bytes. -/
theorem bytes_G {m : Mem} {p : Addr} {b : List Byte} (h : b.length = 64)
    (hb : ∀ j < 64, m (p + BitVec.ofNat 64 j) = byteOf (keccakF (Pg b)) j) :
    bytesAt m p 32 = (G b).1 ∧ bytesAt m (p + 32) 32 = (G b).2 := by
  have e : ∀ q, q + 32 ≤ 64 → bytesAt m (p + BitVec.ofNat 64 q) 32 =
      Spec.Sha3.squeezeFrom 72 (VG.Proof.MlKem.padded 72 Spec.Sha3.sha3Suffix b) q 32 := fun q hq => by
    apply List.ext_getElem (by rw [VG.Proof.Sha3.length_squeezeFrom (by decide) (by decide)]; simp [bytesAt])
    intro j h₁ _
    simp only [bytesAt, List.length_map, List.length_range] at h₁
    rw [Proof.Sha3.squeezeFrom_getElem (rate := 72) (by decide) (by decide) _ (by omega_arith),
      show (q + j) / 72 = 0 by omega_arith, show (q + j) % 72 = q + j by omega_arith, padded_Pg h]
    simp only [bytesAt, List.getElem_map, List.getElem_range, Offset.add_add]
    exact hb _ (by omega_arith)
  rw [VG.Proof.MlKem.G_eq]
  exact ⟨by rw [← e 0 (by decide)]; simp, e 32 (by decide)⟩

/-- Lane `j` of `Pg` of the 64 bytes at `p`. -/
def GV (m : Mem) (p : Addr) (j : Nat) : BitVec 64 :=
  if j < 8 then m.readW (p + BitVec.ofNat 64 (8 * j)) 64 else if j = 8 then 0x8000000000000006#64 else 0

theorem lane8_byte : ∀ b < 8, (0x8000000000000006#64).extractLsb' (8 * b) 8 = if b = 0 then 0x06 else if b = 7 then 0x80 else 0 := by
  decide

theorem Pg_lane {m : Mem} {p : Addr} {j : Nat} (hj : j < 25) : (Pg (bytesAt m p 64))[j]! = GV m p j := by
  have hl : (bytesAt m p 64).length = 64 := VG.Proof.MlKem.bytesAt_length _ _ _
  refine lane_ext fun b hb => ?_
  have e := byteOf_eq (Pg (bytesAt m p 64)) hj hb
  rw [byteOf_Pg hl (by omega_arith)] at e
  rw [VG.Proof.Sha3.getElem!_eq _ hj, ← e]
  unfold GV
  by_cases h8 : j < 8
  · rw [ifp h8, byte_readW _ _ (by omega_arith), Offset.add_add, ifp (by omega_arith),
      VG.Proof.MlKem.bytesAt_getD _ _ (by omega_arith)]
  · rw [ifn h8, ifn (by omega_arith)]
    by_cases e8 : j = 8
    · subst e8
      rw [ifp rfl, lane8_byte b hb]
      by_cases e0 : b = 0
      · subst e0; rfl
      · rw [ifn e0, ifn (by omega_arith)]
        by_cases e7 : b = 7
        · subst e7; rfl
        · rw [ifn e7, ifn (by omega_arith)]
    · rw [ifn e8, ifn (by omega_arith), ifn (by omega_arith)]
      exact (BitVec.extractLsb'_zero ..).symm

/-! ## The fourth state overwritten -/

section
variable {w16 : Bool}

/-- The four states. -/
abbrev stR (σ : State) : Region := ⟨scr σ, 800⟩

/-- During `pload`, from `s₀`: the first `i` lanes of the fourth state are `V`'s. -/
structure PLI (σ s₀ : State) (V : Nat → BitVec 64) (i : Nat) (s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  gpr : ∀ r, r ≠ .rax → s.gpr r = s₀.gpr r
  fr : Frame [stR σ] s₀.mem s.mem
  w : ∀ j < 25, ∀ k < 4, s.mem.readW (la (scr σ) j k) 64 =
    if k = 3 ∧ j < i then V j else s₀.mem.readW (la (scr σ) j k) 64

/-- Lane `j` of the fourth state stored, with `V j`. -/
theorem PLI.store {σ s₀ : State} {V : Nat → BitVec 64} {j : Nat} (hj : j < 25) {s s₂ : State}
    (h : PLI σ s₀ V j s) {v : BitVec 64} (hv : v = V j) (hm : s₂.mem = s.mem.writeW (at' σ (32 * j + 24)) v)
    (hrd : s₂.rd = s.rd) (hwr : s₂.wr = s.wr) (hg : ∀ r, r ≠ .rax → s₂.gpr r = s.gpr r) : PLI σ s₀ V (j + 1) s₂ := by
  have hf : Frame [⟨at' σ (32 * j + 24), 8⟩] s.mem s₂.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨hrd.trans h.rd, hwr.trans h.wr, fun r hr => (hg r hr).trans (h.gpr r hr),
    h.fr.trans (hf.sub fun r hr => ⟨stR σ, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by omega_arith)⟩), fun i hi k hk => ?_⟩
  rw [hm]
  by_cases e : i = j ∧ k = 3
  · obtain ⟨rfl, rfl⟩ := e
    rw [show la (scr σ) i 3 = at' σ (32 * i + 24) from rfl, Mem.readW_writeW_self64, ite_eq_left ⟨rfl, by omega_arith⟩, hv]
  · have e' := readW_writeW_off s.mem (scr σ) v (d := 32 * i + 8 * k) (e := 32 * j + 24) (n := 8) (by omega_arith) (by omega_arith)
      (by omega_arith)
    rw [show la (scr σ) i k = scr σ + BitVec.ofNat 64 (32 * i + 8 * k) from rfl, e', ← la, h.w i hi k hk]
    by_cases c : k = 3 ∧ i < j
    · rw [ite_eq_left c, ite_eq_left ⟨c.1, by omega_arith⟩]
    · rw [ite_eq_right c, ite_eq_right (by omega_arith)]

/-- The lanes `pload os` stores, from `s₀`: `PV` of `σ` at `scratch + os` and `r9`. -/
abbrev PVs (σ s₀ : State) (os : Nat) : Nat → BitVec 64 := PV s₀.mem (at' σ os) (s₀.gpr .r9)

/-- The fourth state overwritten by `pl` with the lanes of `P`: it writes only the four states. -/
abbrev Load4 (w16 : Bool) (σ : State) (P : Spec.Sha3.State) (n : Nat) (pl : List Instr) (s : State) : Prop :=
  WP isa (.block pl) s fun s' => SqY w16 σ P 0 n s' ∧ Frame [stR σ] s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
    ∀ r, r ≠ .rax → s'.gpr r = s.gpr r

open VG.Proof.Sha3.X86_64 (Upd WP.cons) in
/-- `xor r32, r32`. -/
theorem wp_zero32 {is : List Instr} {s : State} {Q : State → Prop} {d : Reg}
    (k : ∀ s', Upd s s' d 0 → WP isa (.block is) s' Q) : WP isa (.block (.alu32 .xor d (.reg d) :: is)) s Q := by
  refine WP.cons rfl (k _ ?_)
  have h := Upd.flags s d ((s.gpr d).setWidth 32 ^^^ (s.gpr d).setWidth 32) false false
    (((s.gpr d).setWidth 32 ^^^ (s.gpr d).setWidth 32).setWidth 64)
  have e : ((s.gpr d).setWidth 32 ^^^ (s.gpr d).setWidth 32).setWidth 64 = (0 : BitVec 64) := by
    rw [BitVec.xor_self]; rfl
  exact ⟨h.gpr.trans e, h.other, h.mem, h.rd, h.wr⟩

open VG.Proof.Sha3.X86_64 (wp_movm wp_store wp_movi64 wp_nil) in
theorem plane_ok {σ : State} (hp : PreW w16 σ) {s₀ : State} (he : EnvW w16 σ s₀) {os : Nat} (ho : 800 ≤ os)
    (ho' : os + 32 ≤ 8192) {j : Nat} (hj : j < 25) {s : State}
    (h : PLI σ s₀ (PVs σ s₀ os) j s) : WP isa (.block (plane os j)) s (PLI σ s₀ (PVs σ s₀ os) (j + 1)) := by
  have hrd : s.rd = σ.rd := h.rd.trans he.rd
  have hwr : s.wr = σ.wr := h.wr.trans he.wr
  have hbx : s.gpr .rbx = scr σ := (h.gpr _ (by decide)).trans he.rbx
  have hst : InRegions s.wr (at' σ (32 * j + 24)) 8 := in_scr hp hwr (by omega_arith)
  have hea : s.ea (at_ .rbx (32 * j + 24)) = at' σ (32 * j + 24) := by rw [ea_at, hbx]
  unfold plane
  by_cases h4 : j < 4
  · rw [ifp h4]
    refine wp_movm (a := at' σ (os + 8 * j)) (by rw [ea_at, hbx]) (in_scr' hp hrd hwr (by omega_arith))
      fun s₁ u₁ => wp_store (a := at' σ (32 * j + 24)) (by rw [ea_at, u₁.other _ (by decide), hbx])
        (by rw [u₁.wr]; exact hst) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
    refine h.store hj ?_ (by rw [m₂, u₁.mem, u₁.gpr]) (r₂.trans u₁.rd) (w₂.trans u₁.wr)
      fun r hr => by rw [g₂, u₁.other r hr]
    rw [PVs, PV, ifp h4, at', Offset.add_add]
    exact h.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint_base (scr σ) (k := 800) (d := os + 8 * j) (n := 8) (by omega_arith)
        (by omega_arith)) (by decide)
  · rw [ifn h4]
    by_cases e4 : j = 4
    · subst e4
      rw [ifp rfl]
      refine wp_store (a := at' σ (32 * 4 + 24)) hea hst fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
      refine h.store hj ?_ m₂ r₂ w₂ fun r _ => by rw [g₂]
      rw [PVs, PV, ifn (by decide), ifp rfl, h.gpr _ (by decide)]
    · rw [ifn e4]
      by_cases e16 : j = 16
      · subst e16
        rw [ifp rfl]
        refine wp_movi64 fun s₁ u₁ => wp_store (a := at' σ (32 * 16 + 24)) (by rw [ea_at, u₁.other _ (by decide), hbx])
          (by rw [u₁.wr]; exact hst) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
        refine h.store hj (v := 0x8000000000000000#64) ?_ (by rw [m₂, u₁.mem, u₁.gpr]) (r₂.trans u₁.rd)
          (w₂.trans u₁.wr) fun r hr => by rw [g₂, u₁.other r hr]
        rw [PVs, PV, ifn (by decide), ifn (by decide), ifp rfl]
      · rw [ifn e16]
        refine wp_zero32 fun s₁ u₁ => wp_store (a := at' σ (32 * j + 24)) (by rw [ea_at, u₁.other _ (by decide), hbx])
          (by rw [u₁.wr]; exact hst) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
        refine h.store hj (v := 0) ?_ (by rw [m₂, u₁.mem, u₁.gpr]) (r₂.trans u₁.rd)
          (w₂.trans u₁.wr) fun r hr => by rw [g₂, u₁.other r hr]
        rw [PVs, PV, ifn h4, ifn e4, ifn e16]

open VG.Proof.Sha3.X86_64 (wp_movm wp_store wp_movi64 wp_nil) in
theorem gplane_ok {σ : State} (hp : PreW w16 σ) {s₀ : State} (he : EnvW w16 σ s₀) {j : Nat} (hj : j < 25) {s : State}
    (h : PLI σ s₀ (GV s₀.mem (at' σ oPS)) j s) : WP isa (.block (gplane j)) s (PLI σ s₀ (GV s₀.mem (at' σ oPS)) (j + 1)) := by
  have hrd : s.rd = σ.rd := h.rd.trans he.rd
  have hwr : s.wr = σ.wr := h.wr.trans he.wr
  have hbx : s.gpr .rbx = scr σ := (h.gpr _ (by decide)).trans he.rbx
  have hst : InRegions s.wr (at' σ (32 * j + 24)) 8 := in_scr hp hwr (by omega_arith)
  unfold gplane
  by_cases h8 : j < 8
  · rw [ifp h8]
    refine wp_movm (a := at' σ (oPS + 8 * j)) (by rw [ea_at, hbx]) (in_scr' hp hrd hwr (by simp only [oPS]; omega_arith))
      fun s₁ u₁ => wp_store (a := at' σ (32 * j + 24)) (by rw [ea_at, u₁.other _ (by decide), hbx])
        (by rw [u₁.wr]; exact hst) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
    refine h.store hj ?_ (by rw [m₂, u₁.mem, u₁.gpr]) (r₂.trans u₁.rd) (w₂.trans u₁.wr)
      fun r hr => by rw [g₂, u₁.other r hr]
    rw [GV, ifp h8, at', Offset.add_add]
    exact h.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint_base (scr σ) (k := 800) (d := oPS + 8 * j) (n := 8) (by simp only [oPS]; omega_arith)
        (by simp only [oPS]; omega_arith)) (by decide)
  · rw [ifn h8]
    by_cases e8 : j = 8
    · subst e8
      rw [ifp rfl]
      refine wp_movi64 fun s₁ u₁ => wp_store (a := at' σ (32 * 8 + 24)) (by rw [ea_at, u₁.other _ (by decide), hbx])
        (by rw [u₁.wr]; exact hst) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
      refine h.store hj (v := 0x8000000000000006#64) ?_ (by rw [m₂, u₁.mem, u₁.gpr]) (r₂.trans u₁.rd)
        (w₂.trans u₁.wr) fun r hr => by rw [g₂, u₁.other r hr]
      rw [GV, ifn (by decide), ifp rfl]
    · rw [ifn e8]
      refine wp_zero32 fun s₁ u₁ => wp_store (a := at' σ (32 * j + 24)) (by rw [ea_at, u₁.other _ (by decide), hbx])
        (by rw [u₁.wr]; exact hst) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
      refine h.store hj (v := 0) ?_ (by rw [m₂, u₁.mem, u₁.gpr]) (r₂.trans u₁.rd)
        (w₂.trans u₁.wr) fun r hr => by rw [g₂, u₁.other r hr]
      rw [GV, ifn h8, ifn e8]

/-- The fourth state overwritten, lane by lane, with `P`. -/
theorem load4_ok {σ : State} {Y P : Spec.Sha3.State} {n : Nat} {s : State}
    (h : SqY w16 σ Y 0 n s) (hn : n ≤ 3) {V : Nat → BitVec 64} {pl : Nat → List Instr} (hV : ∀ j < 25, P[j]! = V j)
    (hl : ∀ j t, j < 25 → PLI σ s V j t → WP isa (.block (pl j)) t (PLI σ s V (j + 1))) :
    Load4 w16 σ P n ((List.range 25).flatMap pl) s := by
  refine WP.mono (wp_range_flatMap (M := isa) (PLI σ s V) hl 25
    (Nat.le_refl _) s ⟨rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun j _ k _ => by rw [ite_eq_right (by omega_arith)]⟩)
    fun s' h' => ⟨?_, h'.fr, h'.rd, h'.wr, h'.gpr⟩
  have hsub : ∀ r ∈ [stR σ], Region.Sub r ⟨scr σ, oSave⟩ := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by simp only [oSave]; omega_arith)
  refine ⟨EnvW.low h.env hsub h'.fr h'.rd h'.wr fun r hr => h'.gpr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
    by rw [h'.gpr _ (by decide), h.r14], fun r hr k hk => ?_, fun j hj k hk => ?_, fun k hk p hp' => ?_⟩
  · rw [h'.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint_base (scr σ) (k := 800) (d := 32 * (50 + r) + 8 * k) (n := 8) (by omega_arith) (by omega_arith))
      (by decide)]
    exact h.rc r hr k hk
  · rw [h'.w j hj k hk]
    by_cases e : k = 3
    · subst e
      rw [ite_eq_left ⟨rfl, hj⟩, L3_three, hV j hj]
    · rw [ite_eq_right (by omega_arith), h.lanes j hj k hk, L3_lt (by omega_arith), L3_lt (by omega_arith)]
  · rw [h'.fr (at' σ (oBuf + 504 * k + p)) fun r hr hc => by
      rw [List.mem_singleton.mp hr] at hc
      exact (Offset.disjoint_base (scr σ) (k := 800) (d := oBuf + 504 * k + p) (n := 1) (by simp only [oBuf]; omega_arith)
        (by simp only [oBuf]; omega_arith)) _ (Region.contains_self _ _) hc]
    exact h.buf k hk p hp'

/-- The fourth state overwritten with the padded block of `σ ‖ N`, for `N` in
`r9` (with SHAKE's suffix). -/
theorem pload_ok {σ : State} (hp : PreW w16 σ) {Y : Spec.Sha3.State} {n : Nat} {s : State}
    (h : SqY w16 σ Y 0 n s) (hn : n ≤ 3) {os : Nat} (ho : 800 ≤ os) (ho' : os + 32 ≤ 8192) {N : Nat} (hN : N < 256)
    (h9 : s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) :
    Load4 w16 σ (P0 (bytesAt s.mem (at' σ os) 32) (BitVec.ofNat 8 N)) n (pload os) s :=
  load4_ok h hn (V := PVs σ s os) (fun j hj => by rw [PVs, h9, P0_lane hN hj]) fun _ _ hi ht => plane_ok hp h.env ho ho' hi ht

/-- The fourth state overwritten with the padded block of `G`'s input. -/
theorem gload_ok {σ : State} (hp : PreW w16 σ) {Y : Spec.Sha3.State} {n : Nat} {s : State} (h : SqY w16 σ Y 0 n s)
    (hn : n ≤ 3) : Load4 w16 σ (Pg (bytesAt s.mem (at' σ oPS) 64)) n gload s :=
  load4_ok h hn (V := GV s.mem (at' σ oPS)) (fun _ hj => Pg_lane hj) fun _ _ hi ht => gplane_ok hp h.env hi ht

end

/-! ## The output copied out -/

section
variable {w16 : Bool}

/-- During `pext`, from `s₀`, to `o`: the first `i` lanes of the fourth state copied. -/
structure PXI (σ s₀ : State) (o : Nat) (i : Nat) (s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  gpr : ∀ r, r ≠ .rax → s.gpr r = s₀.gpr r
  fr : Frame [⟨at' σ o, 128⟩] s₀.mem s.mem
  out : ∀ l < i, s.mem.readW (at' σ (o + 8 * l)) 64 = s₀.mem.readW (la (scr σ) l 3) 64

open VG.Proof.Sha3.X86_64 (wp_movm wp_store wp_nil) in
theorem pext_step {σ : State} (hp : PreW w16 σ) {s₀ : State} (he : EnvW w16 σ s₀) {o : Nat} (ho : 800 ≤ o)
    (ho' : o + 128 ≤ 8192) (h8 : s₀.gpr .r8 = at' σ o) {i : Nat} (hi : i < 16) {s : State} (h : PXI σ s₀ o i s) :
    WP isa (.block [.mov .rax (.mem (at_ .rbx (32 * i + 24))), .store (at_ .r8 (8 * i)) .rax]) s
      (PXI σ s₀ o (i + 1)) := by
  have hrd : s.rd = σ.rd := h.rd.trans he.rd
  have hwr : s.wr = σ.wr := h.wr.trans he.wr
  have hbx : s.gpr .rbx = scr σ := (h.gpr _ (by decide)).trans he.rbx
  have hr8 : s.gpr .r8 = at' σ o := (h.gpr _ (by decide)).trans h8
  refine wp_movm (a := at' σ (32 * i + 24)) (by rw [ea_at, hbx]) (in_scr' hp hrd hwr (by omega_arith)) fun s₁ u₁ =>
    wp_store (a := at' σ (o + 8 * i)) (by rw [ea_at, u₁.other _ (by decide), hr8, at', at', Offset.add_add])
      (by rw [u₁.wr]; exact in_scr hp hwr (by omega_arith)) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hv : s.mem.readW (at' σ (32 * i + 24)) 64 = s₀.mem.readW (la (scr σ) i 3) 64 :=
    h.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint (scr σ) (d := 32 * i + 24) (n := 8) (e := o) (k := 128) (.inl (by omega_arith)) (by omega_arith)
        (by omega_arith)) (by decide)
  have hm : s₂.mem = s.mem.writeW (at' σ (o + 8 * i)) (s₀.mem.readW (la (scr σ) i 3) 64) := by
    rw [m₂, u₁.mem, u₁.gpr, hv]
  have hf : Frame [⟨at' σ (o + 8 * i), 8⟩] s.mem s₂.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨(r₂.trans u₁.rd).trans h.rd, (w₂.trans u₁.wr).trans h.wr, fun r hr => by rw [g₂, u₁.other r hr, h.gpr r hr],
    h.fr.trans (hf.sub fun r hr => ⟨⟨at' σ o, 128⟩, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub _ (by omega_arith) (by omega_arith)⟩), fun l hl => ?_⟩
  rw [hm]
  by_cases e : l = i
  · subst e; exact Mem.readW_writeW_self64 _ _ _
  · rw [rd64_off (by omega_arith) (by omega_arith) (by omega_arith)]
    exact h.out l (by omega_arith)

theorem pext_eq : pext = (List.range 16).flatMap (fun i => [.mov .rax (.mem (at_ .rbx (32 * i + 24))),
    .store (at_ .r8 (8 * i)) .rax]) ++ ([.alu .add .r8 (.imm 128), .alu .add .r9 (.imm 1)] : List Instr) := rfl

open VG.Proof.Sha3.X86_64 (wp_addi wp_nil) in
/-- The first 128 bytes of the fourth state `Z` to `r8`, and `r8` and `r9` to the next. -/
theorem pext_ok {σ : State} (hp : PreW w16 σ) {Z : Spec.Sha3.State} {t n : Nat} {s : State} (h : SqY w16 σ Z t n s)
    (hn : n ≤ 3) {o : Nat} (ho : 800 ≤ o) (ho' : o + 128 ≤ 8192) (ho₁ : oSave + 40 ≤ o) (h8 : s.gpr .r8 = at' σ o) :
    WP isa (.block pext) s fun s' => SqY w16 σ Z t n s' ∧ Frame [⟨at' σ o, 128⟩] s.mem s'.mem ∧
      (∀ j < 128, s'.mem (at' σ o + BitVec.ofNat 64 j) = byteOf Z j) ∧ s'.gpr .r8 = at' σ (o + 128) ∧
      s'.gpr .r9 = s.gpr .r9 + 1 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ r, r ≠ .rax → r ≠ .r8 → r ≠ .r9 → s'.gpr r = s.gpr r := by
  rw [pext_eq, WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (PXI σ s o) (fun i t hi ht => pext_step hp h.env ho ho' h8 hi ht) 16
    (Nat.le_refl _) s ⟨rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (by omega_arith)⟩)
    fun t ht => wp_addi fun t₁ u₁ => wp_addi fun t₂ u₂ => wp_nil ?_
  have hm : t₂.mem = t.mem := u₂.mem.trans u₁.mem
  have hg : ∀ r, r ≠ .rax → r ≠ .r8 → r ≠ .r9 → t₂.gpr r = s.gpr r := fun r h₁ h₂ h₃ => by
    rw [u₂.other r h₃, u₁.other r h₂, ht.gpr r h₁]
  have hf : Frame [⟨at' σ o, 128⟩] s.mem t₂.mem := by rw [hm]; exact ht.fr
  refine ⟨h.apart hn hf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint _ (by simp only [oSave] at ho₁ ⊢; omega_arith) (by omega_arith))
    (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (.inl (by simp only [oSave] at ho₁ ⊢; omega_arith)) (by simp only [oSave]; omega_arith) (by omega_arith))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨scrR σ, by simp, sub_scr (by omega_arith)⟩)
    (u₂.rd.trans (u₁.rd.trans ht.rd)) (u₂.wr.trans (u₁.wr.trans ht.wr)) fun r hr => hg r
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with h | h | h | h | h | h <;> simp [h])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with h | h | h | h | h | h <;> simp [h])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with h | h | h | h | h | h <;> simp [h]),
    hf, fun j hj => ?_, ?_, ?_, u₂.rd.trans (u₁.rd.trans ht.rd), u₂.wr.trans (u₁.wr.trans ht.wr), hg⟩
  · rw [hm]
    have hl := h.lanes (j / 8) (by omega_arith) 3 (by decide)
    rw [L3_three, VG.Proof.Sha3.getElem!_eq _ (show j / 8 < 25 by omega_arith)] at hl
    have e := (ht.out (j / 8) (by omega_arith)).trans hl
    have b := congrArg (BitVec.extractLsb' (8 * (j % 8)) 8) e
    rw [byte_readW _ _ (by omega_arith), at', Offset.add_add, show o + 8 * (j / 8) + j % 8 = o + j by omega_arith,
      ← Offset.add_add, ← at'] at b
    have be := byteOf_eq Z (show j / 8 < 25 by omega_arith) (show j % 8 < 8 by omega_arith)
    rw [show 8 * (j / 8) + j % 8 = j by omega_arith] at be
    rw [b, be]
  · rw [u₂.other _ (by decide), u₁.gpr, ht.gpr _ (by decide), h8, at', at',
      show (128 : BitVec 32).signExtend 64 = BitVec.ofNat 64 128 from rfl, Offset.add_add]
  · rw [u₂.gpr, u₁.other _ (by decide), ht.gpr _ (by decide)]; rfl

end

/-! ## The two squeezes with `PRF₂`, and the third -/

section
variable {w16 : Bool}

/-- `squeeze`, keeping `r9` too. -/
theorem sqYg_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {Y : Spec.Sha3.State} {t n : Nat} (hn : n < 3) {s : State}
    (h : SqY w16 σ Y t n s) (hbp : s.gpr .rbp = at' σ (oBuf + 168 * n)) :
    WP isa (squeeze fast) s fun s' => (SqY w16 σ (keccakF Y) t (n + 1) s' ∧ Frame [lowR σ] s.mem s'.mem) ∧
      s'.gpr .rbp = s.gpr .rbp ∧ s'.gpr .r10 = s.gpr .r10 ∧ s'.gpr .r8 = s.gpr .r8 ∧ s'.gpr .r9 = s.gpr .r9 := by
  unfold squeeze
  exact permY_ok (fast := fast) hp hn h fun s' ⟨he, h14, hrc, hl, hb, hf, h₁, h₂, hg⟩ =>
    WP.mono (WP.keep [.rax] (extractY_ok hp hn ⟨he, h14, hrc, hl, fun k hk p _ hc => hb k hk p (by omega_arith), hf,
      by rw [h₁, hbp]⟩) (by decide)) fun s'' ⟨h', k⟩ =>
        ⟨h', by rw [k.gpr (by decide), h₁], by rw [k.gpr (by decide), h₂],
          by rw [k.gpr (by decide), hg _ (by decide) (by decide) (by decide) (by decide) (by decide)],
          by rw [k.gpr (by decide), hg _ (by decide) (by decide) (by decide) (by decide) (by decide)]⟩

/-- `σ` at entry. -/
abbrev sigB (σ : State) : List Byte := bytesAt σ.mem (at' σ oPS) 32

/-- The fourth state after `i` of the squeezes with `PRF₂`, from `PRF₂(σ, N₀)`. -/
def Yp (σ : State) (N₀ : Nat) : Nat → Spec.Sha3.State
  | 0 => A0 (B σ 3)
  | i + 1 => keccakF (P0 (sigB σ) (BitVec.ofNat 8 (N₀ + i)))

/-- Output `N` of `PRF₂`. -/
abbrev poA (σ : State) (N : Nat) : Addr := at' σ (oPO + 128 * N)

/-- After `i` of the squeezes with `PRF₂`, from `PRF₂(σ, N₀)`. -/
structure PI (w16 : Bool) (σ : State) (N₀ i : Nat) (t : State) : Prop where
  sq : SqY w16 σ (Yp σ N₀ i) 0 i t
  hr : HR σ t.mem
  r8 : t.gpr .r8 = poA σ i
  r9 : t.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀ + i)
  out : ∀ N < i, bytesAt t.mem (poA σ N) 128 = prf 2 (sigB σ) (BitVec.ofNat 8 (N₀ + N))

/-- `σ` in the sponge's blocks, as at entry. -/
theorem HR.sig {σ : State} {m : Mem} (h : HR σ m) : bytesAt m (at' σ oPS) 32 = sigB σ :=
  VG.Proof.MlKem.bytesAt_congr fun k hk => by
    rw [at', Offset.add_add, show oPS + k = oHS + (200 + k) by simp only [oPS, oHS]; omega_arith, ← at']
    exact h _ (by omega_arith)

/-- A region of the scratch space from `oSave + 40` on, apart from the sponge's state and blocks. -/
theorem hR_apart (σ : State) {d n : Nat} (h : oHS + 608 ≤ d) (h' : d + n ≤ 8192) :
    (hR σ).Disjoint ⟨at' σ d, n⟩ :=
  Offset.disjoint _ (.inl (by simp only [oHS] at h ⊢; omega_arith)) (by simp only [oHS]; omega_arith) (by omega_arith)

/-- After a squeeze, the `i`-th, with `P` in the fourth state: its first 128 bytes permuted in output `i`. -/
structure SqO (w16 : Bool) (σ : State) (P : Spec.Sha3.State) (i : Nat) (t t' : State) : Prop where
  sq : SqY w16 σ (keccakF P) 0 (i + 1) t'
  fr : Frame [lowR σ, ⟨poA σ i, 128⟩] t.mem t'.mem
  out : ∀ j < 128, t'.mem (poA σ i + BitVec.ofNat 64 j) = byteOf (keccakF P) j
  r8 : t'.gpr .r8 = poA σ (i + 1)
  r9 : t'.gpr .r9 = t.gpr .r9 + 1

/-- A squeeze with `P`, which `pl` loads, in the fourth state. -/
theorem squeeze1_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {i : Nat} (hi : i < 3) {P : Spec.Sha3.State}
    {pl : List Instr} {t : State} (hl : Load4 w16 σ P i pl t) (h8 : t.gpr .r8 = poA σ i)
    (hbp : t.gpr .rbp = at' σ (oBuf + 168 * i)) :
    WP isa (.seq (.block pl) (.seq (squeeze fast) (.block pext))) t fun t' => SqO w16 σ P i t t' ∧
      t'.gpr .rbp = t.gpr .rbp ∧ t'.gpr .r10 = t.gpr .r10 := by
  refine WP.seq (WP.mono hl fun t₁ ⟨q₁, f₁, rd₁, wr₁, g₁⟩ => ?_)
  refine WP.seq (WP.mono (sqYg_ok (fast := fast) hp (by omega_arith) q₁ (by rw [g₁ _ (by decide), hbp])) fun t₂ ⟨⟨q₂, f₂⟩, bp₂, r10₂, r8₂, r9₂⟩ => ?_)
  refine WP.mono (pext_ok hp q₂ (by omega_arith) (o := oPO + 128 * i) (by simp only [oPO]; omega_arith) (by simp only [oPO]; omega_arith)
    (by simp only [oPO, oSave]; omega_arith) (by rw [r8₂, g₁ _ (by decide), h8])) fun t₃ ⟨q₃, f₃, b₃, r8₃, r9₃, _, _, g₃⟩ => ?_
  have m1 : lowR σ ∈ [lowR σ, ⟨poA σ i, 128⟩] := List.mem_cons_self ..
  refine ⟨⟨q₃, ((f₁.sub fun r hr => ⟨_, m1, by
        rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by simp only [oSave]; omega_arith)⟩).trans
      (f₂.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact m1)).trans
      (f₃.mono fun r hr => List.mem_cons_of_mem _ hr), b₃,
    by rw [r8₃, poA, show oPO + 128 * i + 128 = oPO + 128 * (i + 1) by omega_arith],
    by rw [r9₃, r9₂, g₁ _ (by decide)]⟩, ?_, ?_⟩
  · rw [g₃ _ (by decide) (by decide) (by decide), bp₂, g₁ _ (by decide)]
  · rw [g₃ _ (by decide) (by decide) (by decide), r10₂, g₁ _ (by decide)]

/-- Bytes after the buffers and the saved registers, apart from output `i`, are kept by its squeeze. -/
theorem SqO.kept {σ : State} {P : Spec.Sha3.State} {i : Nat} {t t' : State} (h : SqO w16 σ P i t t') (hi : i < 3) {d n : Nat}
    (hd : oSave ≤ d) (hd' : d + n ≤ 8192) (ho : d + n ≤ oPO + 128 * i ∨ oPO + 128 * i + 128 ≤ d) :
    bytesAt t'.mem (at' σ d) n = bytesAt t.mem (at' σ d) n :=
  VG.Proof.MlKem.bytesAt_frame h.fr (fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (Offset.base_disjoint _ hd (by simp only [oSave] at hd ⊢; omega_arith)).symm
    · rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ ho (by omega_arith) (by simp only [oPO]; omega_arith)) (by omega_arith)

/-- The index of the next output, with SHAKE's suffix. -/
theorem r9_next {v : BitVec 64} {N₀ i : Nat} (h : v = BitVec.ofNat 64 (0x1f00 + N₀ + i)) :
    v + 1 = BitVec.ofNat 64 (0x1f00 + N₀ + (i + 1)) := by
  rw [h, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat,
    congrArg (BitVec.ofNat 64) (show 0x1f00 + N₀ + i + 1 = 0x1f00 + N₀ + (i + 1) by omega_arith)]

theorem squeezeP_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {N₀ i : Nat} (hi : i < 3) (hN : N₀ + i < 256) {t : State}
    (h : PI w16 σ N₀ i t) (hbp : t.gpr .rbp = at' σ (oBuf + 168 * i)) :
    WP isa (squeezeP fast) t fun t' => PI w16 σ N₀ (i + 1) t' ∧ t'.gpr .rbp = t.gpr .rbp ∧ t'.gpr .r10 = t.gpr .r10 := by
  have hl := pload_ok hp h.sq (by omega_arith) (os := oPS) (by decide) (by decide) (N := N₀ + i) hN (by rw [h.r9, Nat.add_assoc])
  rw [h.hr.sig] at hl
  refine WP.mono (squeeze1_ok (fast := fast) hp hi hl h.r8 hbp) fun t' ⟨o, g⟩ => ⟨⟨o.sq, h.hr.frame o.fr fun r hr => ?_, o.r8,
    by rw [o.r9, r9_next h.r9], fun N hN => ?_⟩, g⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact (Offset.base_disjoint _ (by decide) (by decide)).symm
    · rw [List.mem_singleton.mp hr]; exact hR_apart σ (by simp only [oPO, oHS]; omega_arith) (by simp only [oPO]; omega_arith)
  · rcases (by omega_arith : N < i ∨ N = i) with hN' | rfl
    · rw [poA, o.kept hi (by simp only [oPO, oSave]; omega_arith) (by simp only [oPO]; omega_arith) (.inl (by omega_arith))]
      exact h.out N hN'
    · exact bytes_prf (VG.Proof.MlKem.bytesAt_length _ _ _) o.out

/-! ### `G`, then `PRF₂` of its result -/

/-- `G`'s input at entry. -/
abbrev gB (σ : State) : List Byte := bytesAt σ.mem (at' σ oPS) 64

/-- The fourth state after `i` of the squeezes, the first with `G`. -/
def Yg (σ : State) (N₀ : Nat) : Nat → Spec.Sha3.State
  | 0 => A0 (B σ 3)
  | 1 => keccakF (Pg (gB σ))
  | i + 2 => keccakF (P0 (G (gB σ)).2 (BitVec.ofNat 8 (N₀ + (i + 1))))

/-- After `i ≥ 1` of the squeezes, the first with `G`. -/
structure PG (w16 : Bool) (σ : State) (N₀ i : Nat) (t : State) : Prop where
  sq : SqY w16 σ (Yg σ N₀ i) 0 i t
  r8 : t.gpr .r8 = poA σ i
  r9 : t.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀ + i)
  k : bytesAt t.mem (at' σ oPO) 32 = (G (gB σ)).1 ∧ bytesAt t.mem (at' σ (oPO + 32)) 32 = (G (gB σ)).2
  out : ∀ N < i, 1 ≤ N → bytesAt t.mem (poA σ N) 128 = prf 2 (G (gB σ)).2 (BitVec.ofNat 8 (N₀ + N))

theorem HR.gB {σ : State} {m : Mem} (h : HR σ m) : bytesAt m (at' σ oPS) 64 = gB σ :=
  VG.Proof.MlKem.bytesAt_congr fun k hk => by
    rw [at', Offset.add_add, show oPS + k = oHS + (200 + k) by simp only [oPS, oHS]; omega_arith, ← at']
    exact h _ (by omega_arith)

theorem squeezeG_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {N₀ : Nat} {t : State} (h : PI w16 σ N₀ 0 t)
    (hbp : t.gpr .rbp = at' σ oBuf) :
    WP isa (squeezeG fast) t fun t' => PG w16 σ N₀ 1 t' ∧ t'.gpr .rbp = t.gpr .rbp ∧ t'.gpr .r10 = t.gpr .r10 := by
  have hl := gload_ok hp h.sq (by decide)
  rw [h.hr.gB] at hl
  refine WP.mono (squeeze1_ok (fast := fast) hp (by decide) hl h.r8 hbp) fun t' ⟨o, g⟩ => ⟨⟨o.sq, o.r8,
    by rw [o.r9, r9_next h.r9], ?_, fun N hN h1 => absurd hN (by omega_arith)⟩, g⟩
  have e := bytes_G (VG.Proof.MlKem.bytesAt_length _ _ _) fun j hj => o.out j (by omega_arith)
  exact ⟨e.1, by rw [at', ← Offset.add_add]; exact e.2⟩

theorem squeezeP2_ok {fast : Bool} {σ : State} (hp : PreW w16 σ) {N₀ i : Nat} (h1 : 1 ≤ i) (hi : i < 3) (hN : N₀ + i < 256)
    {t : State} (h : PG w16 σ N₀ i t) (hbp : t.gpr .rbp = at' σ (oBuf + 168 * i)) :
    WP isa (squeezeP fast (squeeze fast) (oPO + 32)) t fun t' => PG w16 σ N₀ (i + 1) t' ∧ t'.gpr .rbp = t.gpr .rbp ∧
      t'.gpr .r10 = t.gpr .r10 := by
  have hl := pload_ok hp h.sq (by omega_arith) (os := oPO + 32) (by decide) (by decide) (N := N₀ + i) hN (by rw [h.r9, Nat.add_assoc])
  rw [h.k.2] at hl
  have hG : (G (gB σ)).2.length = 32 := by rw [← h.k.2]; exact VG.Proof.MlKem.bytesAt_length _ _ _
  refine WP.mono (squeeze1_ok (fast := fast) hp hi hl h.r8 hbp) fun t' ⟨o, g⟩ => ⟨⟨?_, o.r8, by rw [o.r9, r9_next h.r9], ?_, fun N hN h1' => ?_⟩, g⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega_arith⟩
    exact o.sq
  · rw [o.kept hi (by decide) (by decide) (.inl (by omega_arith)), o.kept hi (by decide) (by decide) (.inl (by omega_arith))]
    exact h.k
  · rcases (by omega_arith : N < i ∨ N = i) with hN' | rfl
    · rw [poA, o.kept hi (by simp only [oPO, oSave]; omega_arith) (by simp only [oPO]; omega_arith) (.inl (by omega_arith))]
      exact h.out N hN' h1'
    · exact bytes_prf hG o.out

end

/-! ## The fragment -/

section

/-- The `m ≤ 3` outputs of `PRF₂`, from `PRF₂(σ, N₀)`. -/
def HP (σ : State) (N₀ m : Nat) (M : Mem) : Prop :=
  ∀ N < m, bytesAt M (poA σ N) 128 = prf 2 (sigB σ) (BitVec.ofNat 8 (N₀ + N))

theorem HP.stab (σ : State) {N₀ m : Nat} (hm : m ≤ 3) : Stab σ (HP σ N₀ m) := fun {M M' rs} h hf hd N hN => by
  have hs : Region.Sub ⟨poA σ N, 128⟩ (hkR σ) :=
    Offset.sub (scr σ) (d := oPO + 128 * N) (n := 128) (e := oHS) (k := 1472) (by simp only [oPO, oHS]; omega_arith)
      (by simp only [oPO, oHS]; omega_arith)
  rw [VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left hs) (by decide)]
  exact h N hN

open VG.Proof.Sha3.X86_64 (wp_mov wp_addi wp_mov32i wp_nil) in
/-- The prologue, the round constants, the padded seeds, and `r8`. -/
theorem startP_ok {σ : State} (hp : PreW true σ) {N₀ : Nat} (h9 : σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀)) :
    WP isa (.block (pro ++ Impl.Sha3.X86_64.X4.rcTable .rbx (oRc / 32) ++ absorb4 ++
      ([.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oPO))] : List Instr))) σ
      (PI true σ N₀ 0) := by
  rw [show ∀ (a b c d : List Instr), a ++ b ++ c ++ d = (a ++ b ++ c) ++ d from fun _ _ _ _ => by
    simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono (WP.keep [.rax, .rbx, .rbp, .r12, .r13, .r14] (startF_ok hp) (by decide +kernel))
    fun s₁ ⟨⟨h₁, r₁⟩, k₁⟩ => wp_mov fun s₂ u₂ => wp_addi fun s₄ u₄ => wp_nil ?_
  have hm : s₄.mem = s₁.mem := u₄.mem.trans u₂.mem
  have k : Keep [.r8] s₁ s₄ := ⟨fun r hr => by
      rw [u₄.other r (by simp at hr; exact hr), u₂.other r (by simp at hr; exact hr)],
    u₄.rd.trans u₂.rd, u₄.wr.trans u₂.wr⟩
  refine ⟨⟨h₁.env.keep hm k (by decide), by rw [k.gpr (by decide), h₁.r14], by rw [hm]; exact h₁.rc,
      fun j hj c hc => ?_, fun _ _ p hp' => absurd hp' (by omega_arith)⟩, by rw [hm]; exact r₁, ?_, ?_,
    fun _ hN => absurd hN (by omega_arith)⟩
  · rw [hm, h₁.lanes j hj c hc]
    by_cases e : c < 3
    · rw [L3_lt e]
    · rw [show c = 3 by omega_arith, L3_three]; rfl
  · rw [u₄.gpr, u₂.gpr, h₁.env.rbx, poA, at', sx_ofNat (by simp only [oPO]; omega_arith), Nat.mul_zero,
      Nat.add_zero]
  · rw [k.gpr (by decide), k₁.gpr (by decide), h9, Nat.add_zero]

/-- The `m` squeezes with `PRF₂`, from the start. -/
theorem squeezesP_ok {fast : Bool} {σ : State} (hp : PreW true σ) {N₀ m : Nat} (hm : 0 < m) (hm' : m ≤ 3)
    (hN : N₀ + m ≤ 256) {s : State} (h : PI true σ N₀ 0 s) :
    WP isa (blocks oBuf 168 m (squeezeP fast)) s (PI true σ N₀ m) := by
  have hbx : s.gpr .rbx = scr σ := h.sq.env.rbx
  refine WP.mono (blocks_ok (start := oBuf) (step := 168) (b := 0) (n := m) (P := PI true σ N₀) hm (by omega_arith) (by simp only [oBuf]; omega_arith) (by decide)
    (fun _ _ _ h' hm hrd hwr hg => ⟨h'.sq.frame hm hrd hwr hg, by rw [hm]; exact h'.hr,
      by rw [hg _ (by decide) (by decide)]; exact h'.r8, by rw [hg _ (by decide) (by decide)]; exact h'.r9,
      by rw [hm]; exact h'.out⟩)
    (fun i t _ hi hI hbp => squeezeP_ok (fast := fast) hp (by omega_arith) (by omega_arith) hI (by
      rw [hbp, hbx, at', Offset.add_add, Nat.sub_zero])) h) fun _ h => by rwa [Nat.zero_add] at h

theorem GOut.stab (σ : State) {N₀ : Nat} : Stab σ (GOut N₀ (gB σ) (scr σ)) := fun {M M' rs} h hf hd => by
  have k : ∀ d n, oPO ≤ d → d + n ≤ oPO + 384 → bytesAt M' (at' σ d) n = bytesAt M (at' σ d) n := fun d n h1 h2 =>
    VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left
      (Offset.sub (scr σ) (d := d) (n := n) (e := oHS) (k := 1472) (by simp only [oPO, oHS] at h1 h2 ⊢; omega_arith)
        (by simp only [oPO, oHS] at h1 h2 ⊢; omega_arith))) (by simp only [oPO] at h2; omega_arith)
  refine ⟨⟨(k _ _ (by decide) (by decide)).trans h.1.1, (k _ _ (by decide) (by decide)).trans h.1.2⟩, fun N hN h1 =>
    (k _ _ (by omega_arith) (by omega_arith)).trans (h.2 N hN h1)⟩

/-- The three squeezes, the first with `G`, from the start. -/
theorem squeezesG_ok {fast : Bool} {σ : State} (hp : PreW true σ) {N₀ : Nat} (hN : N₀ + 3 ≤ 256) {s : State}
    (h : PI true σ N₀ 0 s) : WP isa (squeezesG fast) s (PG true σ N₀ 3) := by
  refine WP.seq (WP.mono (blocks_ok (start := oBuf) (step := 168) (b := 0) (n := 1)
    (P := fun i => if i = 0 then PI true σ N₀ 0 else PG true σ N₀ 1) (by decide) (by decide) (by decide) (by decide)
    (fun i _ _ h' hm hrd hwr hg => ?_) (fun i t _ hi hI hbp => ?_) (by exact h)) fun s₁ h₁ => ?_)
  · by_cases e : i = 0
    · rw [ifp e] at h' ⊢
      exact ⟨h'.sq.frame hm hrd hwr hg, by rw [hm]; exact h'.hr,
        by rw [hg _ (by decide) (by decide)]; exact h'.r8, by rw [hg _ (by decide) (by decide)]; exact h'.r9, by rw [hm]; exact h'.out⟩
    · rw [ifn e] at h' ⊢
      exact ⟨h'.sq.frame hm hrd hwr hg, by rw [hg _ (by decide) (by decide)]; exact h'.r8,
        by rw [hg _ (by decide) (by decide)]; exact h'.r9, by rw [hm]; exact h'.k, by rw [hm]; exact h'.out⟩
  · obtain rfl : i = 0 := by omega_arith
    exact squeezeG_ok (fast := fast) hp hI (by rw [hbp, h.sq.env.rbx, at', Offset.add_add]; rfl)
  · have h₁ : PG true σ N₀ 1 s₁ := h₁
    exact blocks_ok (start := oBuf + 168) (step := 168) (b := 1) (n := 2) (P := PG true σ N₀) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ _ h' hm hrd hwr hg => ⟨h'.sq.frame hm hrd hwr hg, by rw [hg _ (by decide) (by decide)]; exact h'.r8,
        by rw [hg _ (by decide) (by decide)]; exact h'.r9, by rw [hm]; exact h'.k, by rw [hm]; exact h'.out⟩)
      (fun i t h1 hi hI hbp => squeezeP2_ok (fast := fast) hp h1 (by omega_arith) (by omega_arith) hI (by
        rw [hbp, h₁.sq.env.rbx, at', Offset.add_add, show oBuf + 168 + 168 * (i - 1) = oBuf + 168 * i by omega_arith])) h₁

theorem correctG {fast : Bool} (c : Bool := false) {N₀ : Nat} (hN : N₀ + 3 ≤ 256)
    (hc : (sampleG fast (tl := sampleTail fast true (c := c))).allInstrs (fun i => !loadsMxcsr i) = true) (σ : State)
    (hs : (samplePK N₀ true).pre σ) :
    ∃ t s', Exec isa (sampleG fast (tl := sampleTail fast true (c := c))) σ t s' ∧ abiPreserved σ s' ∧ (samplePK N₀ true).post σ s' := by
  have hp := preW_of (w16 := true) hs.1
  unfold sampleG at hc ⊢
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (startP_ok hp hs.2) fun s₁ h₁ =>
    WP.seq (WP.mono (squeezesG_ok (fast := fast) hp hN h₁) fun s₂ h₂ =>
      run3G_ok (fast := fast) (c := c) (H := GOut N₀ (gB σ) (scr σ)) hp h₂.sq ⟨h₂.k, h₂.out⟩ (GOut.stab σ)))
  exact ⟨t, s', he, abiPreserved_of_exec hc he hF.2.2, hF.1, hF.2.1⟩

theorem correctP {fast : Bool} (c : Bool := false) {N₀ : Nat} (hN : N₀ + 3 ≤ 256)
    (hc : (sampleP fast (tl := sampleTail fast true (c := c))).allInstrs (fun i => !loadsMxcsr i) = true) (σ : State)
    (hs : (samplePK N₀).pre σ) :
    ∃ t s', Exec isa (sampleP fast (tl := sampleTail fast true (c := c))) σ t s' ∧ abiPreserved σ s' ∧ (samplePK N₀).post σ s' := by
  have hp := preW_of (w16 := true) hs.1
  unfold sampleP at hc ⊢
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (startP_ok hp hs.2) fun s₁ h₁ =>
    WP.seq (WP.mono (squeezesP_ok (fast := fast) hp (by decide) (Nat.le_refl 3) hN h₁) fun s₂ h₂ =>
      run3G_ok (fast := fast) (c := c) (H := HP σ N₀ 3) hp h₂.sq h₂.out (HP.stab σ (Nat.le_refl 3))))
  exact ⟨t, s', he, abiPreserved_of_exec hc he hF.2.2, hF.1, hF.2.1⟩

end

end SH

end VG.Proof.MlKem.X86_64

end

end

/-!
# ML-KEM on x86-64: `Sample4.sampleP`, constant time but for the seeds

As `sampleH` (`SHCT.lean`): the code but for the loops and the checks of the
counts is proven by the taint analysis from the pointers, with every byte
of the states secret. `σ`, which the fourth state absorbs, flows only into
the states, the fourth buffer and the outputs of `PRF₂`, at fixed addresses;
the loops of both runs read the same output of the first three seeds.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.SH

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Proof.MlKem.X86_64.S4
open VG.Proof.Sha3 (iterF)

/-- The states the function starts from. -/
abbrev PE (N₀ : Nat) (σ s : State) : Prop := s = σ ∧ σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N₀)

/-- The start. -/
theorem startP_ct {N₀ : Nat} :
    RelCT isa (S4.R4W true (PE N₀))
    (.block (pro ++ Impl.Sha3.X86_64.X4.rcTable .rbx (oRc / 32) ++ absorb4 ++
      ([.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 oPO))] : List Instr)))
    (S4.R4W true fun σ s => PI true σ N₀ 0 s) :=
  relInv (fun σ s hp h => by obtain ⟨rfl, h9⟩ := h; exact startP_ok (preW_of hp) h9)
    (taintRel [.rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      rw [h₁.1, h₂.1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1]) (by taint_decide))

theorem sqP_regs {N₀ : Nat} (x y : State) (h : S4.R4W true (fun σ s => PI true σ N₀ 0 s) x y) :
    ∀ r ∈ ([.rbx, .r8] : List Reg), x.gpr r = y.gpr r := fun r hr => by
  obtain ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ := h
  have hb := env_rbx hq h₁.sq.env h₂.sq.env
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hb
  · rw [h₁.r8, h₂.r8, poA, poA, at', at', ← h₁.sq.env.rbx, ← h₂.sq.env.rbx, hb]

/-- The squeezes with `PRF₂`. -/
theorem sqP_ct {fast : Bool} {N₀ : Nat} (hN : N₀ + 3 ≤ 256) {hc : VG.Taint.Hint X86_64.Taint.T}
    (c : (taint.check (X86_64.Taint.ofRegs [.rbx, .r8]) (blocks oBuf 168 3 (squeezeP fast)) hc).isSome = true) :
    RelCT isa (S4.R4W true fun σ s => PI true σ N₀ 0 s) (blocks oBuf 168 3 (squeezeP fast))
      (S4.R4W true fun σ s => SqY true σ (iterF (3 - 3) (Yp σ N₀ 3)) 0 3 s ∧ HP σ N₀ 3 s.mem) :=
  relInv (fun σ s hp h => WP.mono (squeezesP_ok (fast := fast) (preW_of hp) (by decide) (Nat.le_refl 3) hN h)
      fun _ h => ⟨h.sq, h.out⟩)
    (taintRel [.rbx, .r8] sqP_regs c)

/-- What follows the squeezes. -/
theorem runs_ct {fast c : Bool} {Y : State → Spec.Sha3.State} {H : State → Mem → Prop} (hH : ∀ σ, Stab σ (H σ)) :
    RelCT isa (S4.R4W true fun σ s => SqY true σ (Y σ) 0 3 s ∧ H σ s.mem)
      (.seq (.block tabAddr) (.seq (run1 0 true fast c) (.seq (run1 1 true fast c) (.seq (run1 2 true fast c) (tail3 fast true (c := c))))))
      fun _ _ => True := by
  refine RelCT.seq (tabY_ct hH) ?_
  refine RelCT.seq (run1Y_ct (K := 0) (by decide) (by taint_decide)) ?_
  refine RelCT.seq (run1Y_ct (K := 1) (by decide) (by taint_decide)) ?_
  refine RelCT.seq (run1Y_ct (K := 2) (by decide) (by taint_decide)) ?_
  exact tail3_ct

theorem ctP_of {fast : Bool} {c : Bool} {N₀ : Nat} (hN : N₀ + 3 ≤ 256) {hc : VG.Taint.Hint X86_64.Taint.T}
    (tc : (taint.check (X86_64.Taint.ofRegs [.rbx, .r8]) (blocks oBuf 168 3 (squeezeP fast)) hc).isSome = true) :
    ConstantTime isa (samplePK N₀).pre (samplePK N₀).pub (sampleP fast (tl := sampleTail fast true (c := c))) := by
  have h : RelCT isa (S4.R4W true (PE N₀)) (sampleP fast (tl := sampleTail fast true (c := c))) fun _ _ => True := by
    unfold sampleP
    exact RelCT.seq startP_ct (RelCT.seq (sqP_ct hN tc) (runs_ct (Y := fun σ => iterF (3 - 3) (Yp σ N₀ 3)) (H := fun σ => HP σ N₀ 3)
      fun σ => HP.stab σ (Nat.le_refl 3)))
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' hs₁ hs₂ hp e₁ e₂ =>
    (h s₁ s₂ t₁ t₂ s₁' s₂' ⟨s₁, s₂, hs₁.1, hs₂.1, hp, ⟨rfl, hs₁.2⟩, ⟨rfl, hs₂.2⟩⟩ e₁ e₂).1

theorem ctP {fast : Bool} (c : Bool := false) {N₀ : Nat} (hN : N₀ + 3 ≤ 256) :
    ConstantTime isa (samplePK N₀).pre (samplePK N₀).pub (sampleP fast (tl := sampleTail fast true (c := c))) := by
  cases fast <;> refine ctP_of hN (hc := ?_) ?_
  taint_decide_all

theorem ctG_of {fast : Bool} {c : Bool} {N₀ : Nat} (hN : N₀ + 3 ≤ 256) {hc : VG.Taint.Hint X86_64.Taint.T}
    (tc : (taint.check (X86_64.Taint.ofRegs [.rbx, .r8]) (squeezesG fast) hc).isSome = true) :
    ConstantTime isa (samplePK N₀ true).pre (samplePK N₀ true).pub (sampleG fast (tl := sampleTail fast true (c := c))) := by
  have h : RelCT isa (S4.R4W true (PE N₀)) (sampleG fast (tl := sampleTail fast true (c := c))) fun _ _ => True := by
    unfold sampleG
    refine RelCT.seq startP_ct (RelCT.seq (relInv (fun σ s hp h => WP.mono (squeezesG_ok (fast := fast) (preW_of hp) hN h)
        fun _ h => ⟨h.sq, ⟨h.k, h.out⟩⟩) (taintRel [.rbx, .r8] (sqP_regs) tc))
      (runs_ct (Y := fun σ => Yg σ N₀ 3) (H := fun σ => GOut N₀ (gB σ) (scr σ)) fun σ => GOut.stab σ))
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' hs₁ hs₂ hp e₁ e₂ =>
    (h s₁ s₂ t₁ t₂ s₁' s₂' ⟨s₁, s₂, hs₁.1, hs₂.1, hp, ⟨rfl, hs₁.2⟩, ⟨rfl, hs₂.2⟩⟩ e₁ e₂).1

theorem ctG {fast : Bool} (c : Bool := false) {N₀ : Nat} (hN : N₀ + 3 ≤ 256) :
    ConstantTime isa (samplePK N₀ true).pre (samplePK N₀ true).pub (sampleG fast (tl := sampleTail fast true (c := c))) := by
  cases fast <;> refine ctG_of hN (hc := ?_) ?_
  taint_decide_all

end VG.Proof.MlKem.X86_64.SH

end

end

/-! ### `MlKem.X86_64.SHM`, which only this module used -/

section

/-!
# ML-KEM on x86-64: `Sample4.sampleHM`, the sponge absorbing `m` blocks

`sampleH` (`SHTop.lean`, `SHCT.lean`) with the fourth state absorbing only
the first `m ≤ 3` blocks (`squeezesH'_ok`), stored back as the sponge's
after the `m`-th squeeze (`hsave_ok`), then permuted by the other squeezes
(`sqYs_ok`), which write below the sponge's state; the runs on the first
three seeds do not depend on the fourth state.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.SH

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Proof.MlKem.X86_64.S4
open VG.Proof.Sha3 (iterF)

/-- The three squeezes, the first `m` absorbing a block, with the sponge's
state stored after the `m`-th. -/
theorem squeezesHM_ok {fast : Bool} {m : Nat} (hm : m ≤ 3) {σ : State} (hp : PreW true σ) {s : State}
    (h : SqY true σ (hst σ 0) 0 0 s) (hr : HR σ s.mem) :
    WP isa (squeezesHM fast m) s fun s' => SqY true σ (iterF (3 - m) (hst σ m)) 0 3 s' ∧ HS σ (hst σ m) s'.mem := by
  unfold squeezesHM
  have h₁ : WP isa (if m = 0 then .block [] else squeezesHM.squeezesH' fast m) s
      fun s' => SqY true σ (hst σ m) 0 m s' := by
    by_cases h0 : m = 0
    · subst h0; rw [ite_eq_left rfl]; exact WP.block_nil h
    · rw [ite_eq_right h0]; exact WP.mono (squeezesH'_ok (by omega_using [h0]) hm hp h hr) fun _ h' => h'.1
  refine WP.seq (WP.mono h₁ fun s₁ q₁ => WP.seq (WP.mono (hsave_ok hp q₁ hm) fun s₂ ⟨q₂, e₂⟩ => ?_))
  by_cases h3 : m = 3
  · subst h3; rw [ite_eq_left rfl]; exact WP.block_nil ⟨q₂, e₂⟩
  · rw [ite_eq_right h3]
    refine WP.mono (sqYs_ok (fast := fast) hp (n := 3 - m) (by omega_using [hm, h3]) (by omega_using [hm]) q₂) fun s' ⟨q', f'⟩ => ?_
    refine ⟨by rwa [show m + (3 - m) = 3 by omega_using [hm]] at q', HS.stab σ _ e₂ f' fun r hr => ?_⟩
    rw [List.mem_singleton.mp hr]; exact (low_hs σ).symm

theorem correctHM {fast : Bool} (c : Bool := false) {m : Nat} (hm : m ≤ 3) (σ : State) (hs : (sampleHMKW true m).pre σ) :
    ∃ t s', Exec isa (sampleHM fast m (tl := sampleTail fast true (c := c))) σ t s' ∧ abiPreserved σ s' ∧ (sampleHMKW true m).post σ s' := by
  have hp := preW_of (w16 := true) hs
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (startF_ok hp) fun s₁ ⟨h₁, r₁⟩ =>
    WP.seq (WP.mono (hload_ok hp h₁ r₁) fun s₂ ⟨h₂, r₂⟩ =>
      WP.seq (WP.mono (squeezesHM_ok (fast := fast) hm hp h₂ r₂) fun s₃ ⟨h₃, e₃⟩ =>
        run3_ok (fast := fast) (c := c) hp h₃ e₃)))
  refine ⟨t, s', he, abiPreserved_of_exec ?_ he hF.2, hF.1⟩
  rcases (by omega_using [hm] : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> cases fast <;> cases c <;> decide +kernel

theorem squeezesHM_ct {fast : Bool} {m : Nat} (hm : m ≤ 3) :
    RelCT isa (S4.R4W true fun σ s => SqY true σ (hst σ 0) 0 0 s ∧ HR σ s.mem) (squeezesHM fast m)
      (S4.R4W true fun σ s => SqY true σ (iterF (3 - m) (hst σ m)) 0 3 s ∧ HS σ (hst σ m) s.mem) := by
  have hsq : ∃ hc : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs [.rbx]) (squeezesHM fast m) hc).isSome = true := by
    rcases (by omega_using [hm] : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> cases fast
    all_goals exact ⟨_, by taint_decide⟩
  obtain ⟨_, c⟩ := hsq
  exact relInv (fun σ s hp h => squeezesHM_ok (fast := fast) hm (preW_of hp) h.1 h.2)
    (taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact env_rbx hq h₁.1.env h₂.1.env) c)

theorem ctHM {fast : Bool} (c : Bool := false) {m : Nat} (hm : m ≤ 3) :
    ConstantTime isa (sampleHMKW true m).pre (sampleHMKW true m).pub (sampleHM fast m (tl := sampleTail fast true (c := c))) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq startH_ct (RelCT.seq hload_ct
    (RelCT.seq (squeezesHM_ct (fast := fast) hm)
      (RelCT.seq (tabY_ct (Y := fun σ => iterF (3 - m) (hst σ m)) (H := fun σ => HS σ (hst σ m)) fun σ => HS.stab σ _) ?_))))
  refine RelCT.seq (run1Y_ct (K := 0) (by decide) (by taint_decide)) ?_
  refine RelCT.seq (run1Y_ct (K := 1) (by decide) (by taint_decide)) ?_
  refine RelCT.seq (run1Y_ct (K := 2) (by decide) (by taint_decide)) ?_
  exact tail3_ct

end VG.Proof.MlKem.X86_64.SH

end

end

/-! ### `MlKem.X86_64.S4Scalar`, which only this module used -/

section

/-!
# ML-KEM on x86-64: `vg_mlkem_sample_ntt4`, verified

The baseline implementation of `vg_mlkem_sample_ntt4` calls
`vg_mlkem_sample_ntt` on each seed, between the prologue and the epilogue of
the one for AVX2; its proofs are the pieces of that one's for the calls
(`S4Parse.lean`, `S4CT.lean`), with nothing to keep of the memory but the
polynomials already sampled.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.S4

variable {w16 : Bool}

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Spec.MlKem

/-- Nothing of the memory. -/
abbrev NoX (_ : Mem) : Prop := True

section
variable {σ : State} (hp : PreW w16 σ)
include hp

theorem callK_ok' {K : Nat} (hK : K < 4) {s : State} (h : PCW w16 NoX σ K s) : WP isa (callK K w16) s (PCW w16 NoX σ (K + 1)) :=
  WP.seq (WP.mono (argsK_ok hK h) fun _ h₂ => WP.seq (WP.mono (callK_ok hp hK (fun _ _ _ _ => trivial) h₂)
    fun _ h₃ => andK_ok h₃))

theorem scalar_body_ok {s : State} (h : I0W w16 σ s) :
    WP isa (.seq (callK 0 w16) (.seq (callK 1 w16) (.seq (callK 2 w16) (.seq (callK 3 w16) (.block epi))))) s fun s' =>
      (sample4KW w16).post σ s' ∧ gprPreserved σ s' := by
  have p₀ : PCW w16 NoX σ 0 s := ⟨h.env, trivial, by rw [h.r14]; rfl, fun _ h _ _ => absurd h (by omega_using [])⟩
  exact WP.seq (WP.mono (callK_ok' hp (by decide) p₀) fun _ p₁ => WP.seq (WP.mono (callK_ok' hp (by decide) p₁)
    fun _ p₂ => WP.seq (WP.mono (callK_ok' hp (by decide) p₂) fun _ p₃ =>
      WP.seq (WP.mono (callK_ok' hp (by decide) p₃) fun _ p₄ => end_ok hp p₄))))

end

theorem correct_scalar (σ : State) (hs : (sample4KW w16).pre σ) :
    ∃ t s', Exec isa (Impl.MlKem.X86_64.Sample4.sampleNTT4 w16) σ t s' ∧ abiPreserved σ s' ∧
      (sample4KW w16).post σ s' := by
  have hp := preW_of hs
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok hp) fun _ h => scalar_body_ok hp h)
  exact ⟨t, s', he, abiPreserved_of_exec (by cases w16 <;> decide +kernel) he hF.2, hF.1⟩

/-- The taint analysis of the arguments of the call on seed `K`, of either width. -/
theorem args_taint {K : Nat} (hK : K < 4) (w16 : Bool) : ∃ hc : VG.Taint.Hint X86_64.Taint.T,
    (taint.check (X86_64.Taint.ofRegs [.r12, .r13, .rbx])
      (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (34 * K))),
        .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (pBytes w16 * K))), .mov .rdx (.reg .rbx),
        .alu .add .rdx (.imm (BitVec.ofNat 32 oScalar))]) hc).isSome = true := by
  rcases (by omega_using [hK] : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3) with rfl | rfl | rfl | rfl <;> cases w16 <;>
    exact ⟨_, by taint_decide⟩

/-- The call on seed `K`. -/
theorem callK_ct {K : Nat} (hK : K < 4) :
    RelCT isa (R4W w16 fun σ s => PCW w16 NoX σ K s) (callK K w16) (R4W w16 fun σ s => PCW w16 NoX σ (K + 1) s) := by
  obtain ⟨_, c⟩ := args_taint hK w16
  exact RelCT.seq (args_ct (X := fun _ => NoX) hK c) (RelCT.seq (call_ct hK fun _ _ _ _ _ _ => trivial) and_ct)

theorem ct_scalar : ConstantTime isa (sample4KW w16).pre (sample4KW w16).pub (Impl.MlKem.X86_64.Sample4.sampleNTT4 w16) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (RelCT.mono (relInv (I' := fun σ s => PCW w16 NoX σ 0 s)
    (fun σ s hp h => by
      subst h
      exact WP.mono (pro_ok (preW_of hp)) fun _ h => ⟨h.env, trivial, by rw [h.r14]; rfl, fun _ h _ _ => absurd h (by omega_using [])⟩)
    (taintRel [.rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      subst h₁ h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1]) (by taint_decide))) (fun _ _ h => h) fun _ _ h => h) ?_)
  refine RelCT.seq (callK_ct (K := 0) (by decide)) (RelCT.seq (callK_ct (K := 1) (by decide))
    (RelCT.seq (callK_ct (K := 2) (by decide)) (RelCT.seq (callK_ct (K := 3) (by decide)) ?_)))
  exact taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact env_rbx hq h₁.env h₂.env) (by taint_decide)

end VG.Proof.MlKem.X86_64.S4

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64

theorem sample4_scalar_correct (σ : State) (hs : sample4K.pre σ) :
    ∃ t s', Exec isa Impl.MlKem.X86_64.Sample4.sampleNTT4 σ t s' ∧ abiPreserved σ s' ∧ sample4K.post σ s' := by
  rw [sample4K_eq] at hs ⊢; exact S4.correct_scalar (w16 := false) σ hs

theorem sample4_scalar_ct : ConstantTime isa sample4K.pre sample4K.pub Impl.MlKem.X86_64.Sample4.sampleNTT4 := by
  rw [sample4K_eq]; exact S4.ct_scalar (w16 := false)

end VG.Proof.MlKem.X86_64

end

end

/-!
# Implementations of `vg_mlkem_sample_ntt4` on x86-64

A `Sample4Impl` is what a function that calls `vg_mlkem_sample_ntt4` needs
of it, so that its proof holds for every implementation: each is a variant
of the interface `MlKemSample4` on x86-64 (`Variants/MlKemSample4/X86_64/`),
and each caller (the top-level functions of ML-KEM-768 and ML-KEM-1024, in
`Generic/MlKemSample4/X86_64/`) is emitted once for each of them (see
`TCB/Emit.lean`). Each is proven with 24 bytes of stack below its return
address: the baseline's calls of `vg_mlkem_sample_ntt`, three deep (the
others call nothing).

Those with AVX2 are code with 16-bit coefficients (`Callee4.s16`,
`vg_mlkem16_sample_ntt4_avx2` and `_avx512`), proven against `sample4KW true`
(`S16Ok`), and their callers run with 16-bit polynomials; their functions of
`u32`s, which the callers never run, are the baseline's.

Each also comes with the computation of several outputs of `PRF₂` that its
callers inline (`Callee4.prfs`): one at a time for the baseline, and four
at a time with AVX2 (`Prfs.lean`); and, for
those with AVX2, the function encapsulation calls to sample three entries
of the matrix with 16-bit coefficients while absorbing blocks of `ek`
(`Callee4.batchH16`, `Sample4.sampleHC`), with its proofs (`BatchHOk16`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64

/-! ## The samplers as emitted: the calls of the squeeze and of the tail -/

/-- The bytes below `rsp` that the nested calls use are apart from the buffers. -/
theorem s4_clear {s : State} (h : (sample4KW true).pre s) : Clear (holeN (s.gpr .rsp) 2) s := by
  obtain ⟨hrd, hwr, _, _, _, _, _, _, k₁, k₂, k₃, _⟩ := h
  have hs : Region.Sub (holeN (s.gpr .rsp) 2) (below (s.gpr .rsp) 24) :=
    below_sub (a := 16) (by decide) (by decide)
  intro r hr
  rw [hrd, hwr] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (k₁.sub_left hs).symm
  · exact (k₂.sub_left hs).symm
  · exact (k₃.sub_left hs).symm

theorem patch_frame (H : Region) (b : State) (hv : Mem) (u : Nat → BitVec 64) :
    Frame [H] b.mem (b.patch H hv u).mem := fun x hx => by
  have : ¬ H.Contains x 1 := hx H (List.mem_singleton_self _)
  simp only [State.patch, overlay, this, ite_false]

/-- A contract of a sampler, whose postcondition reads only the result and the buffers. -/
structure S4Ctr (K : Contract isa) : Prop where
  pre : ∀ s, K.pre s → (sample4KW true).pre s
  rsp : ∀ s₁ s₂, K.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp
  post : ∀ s (b b' : State), K.pre s → b'.gpr .rax = b.gpr .rax → Frame [holeN (s.gpr .rsp) 2] b.mem b'.mem →
    K.post s b → K.post s b'

/-- The regions a sampler's postcondition reads are apart from the return addresses. -/
theorem s4_apart {s : State} (h : (sample4KW true).pre s) :
    (∀ p n, Region.Sub ⟨p, n⟩ ⟨s.gpr .rsi, 2048⟩ ∨ Region.Sub ⟨p, n⟩ ⟨s.gpr .rdx, 8192⟩ →
      ∀ r ∈ [holeN (s.gpr .rsp) 2], Region.Disjoint ⟨p, n⟩ r) := by
  have hc := s4_clear h
  obtain ⟨_, hwr, _⟩ := h
  intro p n hp r hr
  rw [List.mem_singleton.mp hr]
  rcases hp with hp | hp
  · exact (hc ⟨s.gpr .rsi, 2048⟩ (by rw [hwr]; simp [Impl.MlKem.X86_64.Sample4.pBytes])).sub_left hp
  · exact (hc ⟨s.gpr .rdx, 8192⟩ (by rw [hwr]; simp)).sub_left hp

/-- The polynomials a sampler leaves do not change with the return addresses. -/
theorem s4_polys {s b b' : State} (h : (sample4KW true).pre s) (hf : Frame [holeN (s.gpr .rsp) 2] b.mem b'.mem)
    {k : Nat} (hk : k < 4) {f : Spec.MlKem.Poly} (hp : PolyIsW (cw true) b.mem (poly4W true (s.gpr .rsi) k) f) :
    PolyIsW (cw true) b'.mem (poly4W true (s.gpr .rsi) k) f :=
  polyIsW16_frame hf (s4_apart h _ _ (.inl (Offset.sub_base _ (by
    simp only [Impl.MlKem.X86_64.Sample4.pBytes, ite_true]; omega_using [hk])))) hp

theorem s4Ctr : S4Ctr (sample4KW true) where
  pre _ h := h
  rsp _ _ h := h.2.2.2.1
  post _ _ _ hs hr hf h := ⟨by rw [hr]; exact h.1, fun k hk f hk' => s4_polys hs hf hk (h.2 k hk f hk')⟩

theorem sampleHMCtr (m : Nat) : S4Ctr (sampleHMKW true m) where
  pre _ h := h
  rsp _ _ h := h.2.2.2.1
  post s _ _ hs hr hf h := ⟨by rw [hr]; exact h.1,
    fun k hk f hk' => s4_polys hs hf (by omega_using [hk]) (h.2.1 k hk f hk'), by
      rw [← h.2.2]
      exact Proof.Sha3.stateAt_congr (VG.Proof.MlKem.bytes_frame hf (s4_apart hs _ 200
        (.inr (Offset.sub_base _ (by decide)))) (by decide))⟩

theorem POut.congr {g : Bool} {N₀ : Nat} {p : Addr} {m₀ m m' : Mem} (h : POut g N₀ p m₀ m)
    (hk : ∀ d n, d + n ≤ 384 → Spec.Sha3.bytesAt m' (p + BitVec.ofNat 64 (Impl.MlKem.X86_64.Sample4.oPO + d)) n =
      Spec.Sha3.bytesAt m (p + BitVec.ofNat 64 (Impl.MlKem.X86_64.Sample4.oPO + d)) n) : POut g N₀ p m₀ m' := by
  cases g
  · exact fun N hN => (hk (128 * N) 128 (by omega_using [hN])).trans (h N hN)
  · exact ⟨⟨(hk 0 32 (by decide)).trans h.1.1, (hk 32 32 (by decide)).trans h.1.2⟩,
      fun N hN h1 => (hk (128 * N) 128 (by omega_using [hN])).trans (h.2 N hN h1)⟩

theorem POut.entry {g : Bool} {N₀ : Nat} {p : Addr} {m₀ m m' : Mem} (h : POut g N₀ p m₀ m')
    (hk : ∀ n ≤ 64, Spec.Sha3.bytesAt m₀ (p + BitVec.ofNat 64 Impl.MlKem.X86_64.Sample4.oPS) n =
      Spec.Sha3.bytesAt m (p + BitVec.ofNat 64 Impl.MlKem.X86_64.Sample4.oPS) n) : POut g N₀ p m m' := by
  cases g
  · intro N hN; rw [← hk 32 (by decide)]; exact h N hN
  · simp only [POut] at h ⊢; rwa [← hk 64 (by decide)]

theorem samplePCtr (N₀ : Nat) (g : Bool) : S4Ctr (samplePK N₀ g) where
  pre _ h := h.1
  rsp _ _ h := h.2.2.2.1
  post s _ _ hs hr hf h := ⟨⟨by rw [hr]; exact h.1.1,
    fun k hk f hk' => s4_polys hs.1 hf (by omega_using [hk]) (h.1.2 k hk f hk')⟩, POut.congr (g := g) h.2 fun d n hd =>
      VG.Proof.MlKem.bytesAt_frame hf (s4_apart hs.1 _ n
        (.inr (Offset.sub_base _ (by simp only [Impl.MlKem.X86_64.Sample4.oPO]; omega_using [hd])))) (by omega_using [hd])⟩

/-- The code as emitted is correct, if that of its calls inlined is. -/
theorem S4Ctr.ok {K : Contract isa} (hK : S4Ctr K) {c : Prog isa} (hc : c.InlineOkN 2 = true)
    (h : ∀ s, K.pre s → ∃ t s', Exec isa c.inlineAll s t s' ∧ abiPreserved s s' ∧ K.post s s') (s : State) (hs : K.pre s) :
    ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s' :=
  ok_of_inlineAll hc (by decide) h (fun s b hv u hs _ hp => hK.post s b (b.patch (holeN (s.gpr .rsp) 2) hv u) hs rfl (patch_frame _ b hv u) hp) s
    ⟨hs, s4_clear (hK.pre s hs)⟩

/-- And constant time. -/
theorem S4Ctr.ct {K : Contract isa} (hK : S4Ctr K) {c : Prog isa} (hc : c.InlineOkN 2 = true)
    (h : ∀ s, K.pre s → ∃ t s', Exec isa c.inlineAll s t s' ∧ abiPreserved s s' ∧ K.post s s')
    (hct : ConstantTime isa K.pre K.pub c.inlineAll) : ConstantTime isa K.pre K.pub c :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => ct_of_inlineAll hc (by decide) (fun s hs => let ⟨t, s', e, _⟩ := h s hs; ⟨t, s', e⟩)
    hK.rsp hct s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, s4_clear (hK.pre _ h₁)⟩ ⟨h₂, s4_clear (hK.pre _ h₂)⟩

/-- What encapsulation and key generation need of a sampler they call that absorbs `m`
blocks (`Callee4.batchH16`, for `m = 3`, and `Callee4.batchHM16`): it meets `sampleHMKW true m`,
in constant time, keeps MXCSR's control bits and never writes the stack pointer. -/
structure BatchHMOk16 (m : Nat) (b : Prog isa) : Prop where
  ok : ∀ s, (sampleHMKW true m).pre s → ∃ t s', Exec isa b s t s' ∧ abiPreserved s s' ∧ (sampleHMKW true m).post s s'
  ct : ConstantTime isa (sampleHMKW true m).pre (sampleHMKW true m).pub b
  ctl : ctlOk b = true
  sp : b.all (fun i => !isa.writesSp i) = true
  /-- Its calls use at most 16 bytes of stack. -/
  xd : b.x86_64Depth ≤ 16
  /-- It never changes the stack pointer, including through a frame. -/
  nosp : NoSp b

/-- `BatchHMOk16` of a sampler absorbing three blocks. -/
abbrev BatchHOk16 (b : Prog isa) : Prop := BatchHMOk16 3 b

/-- The checks of every instruction of a sampler, at once, with the tests of an instruction
in one match (`hasBits`, `Proof/Framework/X86_64/InstrBits.lean`): what the kernel evaluates,
for every sampler of a kind in one declaration, so that it builds what they share once. -/
noncomputable def batchChecks (b : Prog isa) : Bool :=
  b.allInstrs (hasBits (bMx + bSp + bNs)) && decide (b.x86_64Depth ≤ 16) && b.InlineOkN 2

theorem batchChecks_spec {b : Prog isa} (h : batchChecks b = true) :
    ctlOk b = true ∧ b.all (fun i => !isa.writesSp i) = true ∧ b.x86_64Depth ≤ 16 ∧ NoSp b ∧ b.InlineOkN 2 = true := by
  simp only [batchChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨ctlOk_of_noLoad (Code.noMx_of_bits rfl h.1.1), Code.all_of_allInstrs (Code.sp_of_bits rfl h.1.1), h.1.2,
    nosp_of (Code.noRsp_of_bits rfl h.1.1), h.2⟩

/-- The samplers emitted with AVX2, with AVX-512 and, with `c`, with AVX512_VBMI2. -/
def kinds : List (Bool × Bool) := [(false, false), (true, false), (true, true)]

theorem kinds_cases {fast c : Bool} (h : (fast, c) ∈ kinds) :
    (fast = false ∧ c = false) ∨ (fast = true ∧ c = false) ∨ (fast = true ∧ c = true) := by
  simpa [kinds] using h

theorem samplers_checks {fast c : Bool} (hf : (fast, c) ∈ kinds) :
    (batchChecks (Impl.MlKem.X86_64.Sample4.sampleHC fast c) = true ∧ batchChecks (Impl.MlKem.X86_64.Sample4.samplePC fast c) = true ∧
      batchChecks (Impl.MlKem.X86_64.Sample4.sampleGC fast c) = true) ∧
      ∀ m ≤ 3, batchChecks (Impl.MlKem.X86_64.Sample4.sampleHMC fast m c) = true := by
  have h : (kinds.all fun (fast, c) => (batchChecks (Impl.MlKem.X86_64.Sample4.sampleHC fast c) &&
      (batchChecks (Impl.MlKem.X86_64.Sample4.samplePC fast c) && batchChecks (Impl.MlKem.X86_64.Sample4.sampleGC fast c))) && (List.range 4).all fun m =>
      batchChecks (Impl.MlKem.X86_64.Sample4.sampleHMC fast m c)) = true := by decide +kernel
  have h := List.all_eq_true.mp h _ hf
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun m hm => h.2 m (by omega_using [hm])⟩

theorem sampleHC_inline {fast c : Bool} (hf : (fast, c) ∈ kinds) : (Impl.MlKem.X86_64.Sample4.sampleHC fast c).inlineAll =
    Impl.MlKem.X86_64.Sample4.sampleH fast true (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c)) := by
  rcases kinds_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> kernel_rfl

theorem sampleHMC_inline {fast c : Bool} (hf : (fast, c) ∈ kinds) {m : Nat} (hm : m ≤ 3) : (Impl.MlKem.X86_64.Sample4.sampleHMC fast m c).inlineAll =
    Impl.MlKem.X86_64.Sample4.sampleHM fast m (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c)) := by
  rcases (by omega_using [hm] : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
    rcases kinds_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> kernel_rfl

theorem samplePC_inline {fast c : Bool} (hf : (fast, c) ∈ kinds) : (Impl.MlKem.X86_64.Sample4.samplePC fast c).inlineAll =
    Impl.MlKem.X86_64.Sample4.sampleP fast (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c)) := by
  rcases kinds_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> kernel_rfl

theorem sampleGC_inline {fast c : Bool} (hf : (fast, c) ∈ kinds) : (Impl.MlKem.X86_64.Sample4.sampleGC fast c).inlineAll =
    Impl.MlKem.X86_64.Sample4.sampleG fast (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c)) := by
  rcases kinds_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> kernel_rfl

theorem sampleH16_ok {fast c : Bool} (hf : (fast, c) ∈ kinds) : BatchHOk16 (Impl.MlKem.X86_64.Sample4.sampleHC fast c) := by
  obtain ⟨hl, hs, hx, hn, hc⟩ := batchChecks_spec (samplers_checks hf).1.1
  have h : ∀ s, (sampleHMKW true 3).pre s → ∃ t s', Exec isa (Impl.MlKem.X86_64.Sample4.sampleHC fast c).inlineAll s t s' ∧
      abiPreserved s s' ∧ (sampleHMKW true 3).post s s' := by
    rw [sampleHC_inline hf]; exact SH.correctW (w16 := true) (fast := fast) c
  exact ⟨(sampleHMCtr 3).ok hc h, (sampleHMCtr 3).ct hc h (by
    rw [sampleHC_inline hf]; exact SH.ctW (w16 := true) (fast := fast) c), hl, hs, hx, hn⟩

theorem sampleHM16_ok {fast c : Bool} (hf : (fast, c) ∈ kinds) {m : Nat} (hm : m ≤ 3) : BatchHMOk16 m (Impl.MlKem.X86_64.Sample4.sampleHMC fast m c) := by
  obtain ⟨hl, hs, hx, hn, hc⟩ := batchChecks_spec ((samplers_checks hf).2 m hm)
  have h : ∀ s, (sampleHMKW true m).pre s → ∃ t s', Exec isa (Impl.MlKem.X86_64.Sample4.sampleHMC fast m c).inlineAll s t s' ∧
      abiPreserved s s' ∧ (sampleHMKW true m).post s s' := by
    rw [sampleHMC_inline hf hm]; exact SH.correctHM (fast := fast) c hm
  exact ⟨(sampleHMCtr m).ok hc h, (sampleHMCtr m).ct hc h (by
    rw [sampleHMC_inline hf hm]; exact SH.ctHM (fast := fast) c hm), hl, hs, hx, hn⟩

/-- What key generation and encapsulation need of the function they call that
computes outputs of `PRF₂` (`Callee4.batchP16`) and, with `g`, of the one that computes `G` too
(`Callee4.batchG16`): as `BatchHMOk16`, with `samplePK N₀ g` for every `N₀`. -/
structure BatchPOk16 (b : Prog isa) (g : Bool := false) : Prop where
  ok : ∀ N₀, N₀ + 3 ≤ 256 → ∀ s, (samplePK N₀ g).pre s →
    ∃ t s', Exec isa b s t s' ∧ abiPreserved s s' ∧ (samplePK N₀ g).post s s'
  ct : ∀ N₀, N₀ + 3 ≤ 256 → ConstantTime isa (samplePK N₀ g).pre (samplePK N₀ g).pub b
  ctl : ctlOk b = true
  sp : b.all (fun i => !isa.writesSp i) = true
  /-- Its calls use at most 16 bytes of stack. -/
  xd : b.x86_64Depth ≤ 16
  nosp : NoSp b

theorem sampleP_noMx {fast c : Bool} (hf : (fast, c) ∈ kinds) : (Impl.MlKem.X86_64.Sample4.sampleP fast (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c))).allInstrs (fun i => !loadsMxcsr i) = true ∧
    (Impl.MlKem.X86_64.Sample4.sampleG fast (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c))).allInstrs (fun i => !loadsMxcsr i) = true := by
  have h : (kinds.all fun (fast, c) => (Impl.MlKem.X86_64.Sample4.sampleP fast (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c))).allInstrs (hasBits bMx) &&
      (Impl.MlKem.X86_64.Sample4.sampleG fast (tl := Impl.MlKem.X86_64.Sample4.sampleTail fast true (c := c))).allInstrs (hasBits bMx)) = true := by decide +kernel
  have h := List.all_eq_true.mp h _ hf
  rw [Bool.and_eq_true] at h
  exact ⟨Code.noMx_of_bits rfl h.1, Code.noMx_of_bits rfl h.2⟩

theorem sampleP16_ok {fast c : Bool} (hf : (fast, c) ∈ kinds) : BatchPOk16 (Impl.MlKem.X86_64.Sample4.samplePC fast c) := by
  obtain ⟨hl, hs, hx, hn, hc⟩ := batchChecks_spec (samplers_checks hf).1.2.1
  have h : ∀ N₀, N₀ + 3 ≤ 256 → ∀ s, (samplePK N₀).pre s →
      ∃ t s', Exec isa (Impl.MlKem.X86_64.Sample4.samplePC fast c).inlineAll s t s' ∧ abiPreserved s s' ∧ (samplePK N₀).post s s' := by
    rw [samplePC_inline hf]; exact fun _ hN => SH.correctP (fast := fast) c hN (sampleP_noMx hf).1
  exact ⟨fun N₀ hN => (samplePCtr N₀ false).ok hc (h N₀ hN), fun N₀ hN => (samplePCtr N₀ false).ct hc (h N₀ hN) (by
    rw [samplePC_inline hf]; exact SH.ctP (fast := fast) c hN), hl, hs, hx, hn⟩

theorem sampleG16_ok {fast c : Bool} (hf : (fast, c) ∈ kinds) : BatchPOk16 (Impl.MlKem.X86_64.Sample4.sampleGC fast c) true := by
  obtain ⟨hl, hs, hx, hn, hc⟩ := batchChecks_spec (samplers_checks hf).1.2.2
  have h : ∀ N₀, N₀ + 3 ≤ 256 → ∀ s, (samplePK N₀ true).pre s →
      ∃ t s', Exec isa (Impl.MlKem.X86_64.Sample4.sampleGC fast c).inlineAll s t s' ∧ abiPreserved s s' ∧ (samplePK N₀ true).post s s' := by
    rw [sampleGC_inline hf]; exact fun _ hN => SH.correctG (fast := fast) c hN (sampleP_noMx hf).2
  exact ⟨fun N₀ hN => (samplePCtr N₀ true).ok hc (h N₀ hN), fun N₀ hN => (samplePCtr N₀ true).ct hc (h N₀ hN) (by
    rw [sampleGC_inline hf]; exact SH.ctG (fast := fast) c hN), hl, hs, hx, hn⟩

/-- What a caller needs of an implementation's code with 16-bit
coefficients (`Callee4.s16`): it meets `sample4KW true`, in constant time,
never writes the stack pointer, calls at most three deep and keeps MXCSR's
control bits. -/
structure S16Ok (c : Prog isa) : Prop where
  ok : ∀ s, (sample4KW true).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (sample4KW true).post s s'
  ct : ConstantTime isa (sample4KW true).pre (sample4KW true).pub c
  nosp : NoSp c
  depth_le : c.depth ≤ 3
  mxcsr : ctlOk c = true
  spSafe : c.all (fun i => !isa.writesSp i) = true

/-- What the cleanup of the functions of ML-KEM over the implementation `c`
needs of the code of each (the body that `callWipe` calls, `Impl/MlKem/X86_64/Wipe.lean`),
at the level `k`: at most 32 bytes of stack, vector instructions of at most
that level, no load of MXCSR and no indirect call (`X86_64.Scrub.calleeSide`). -/
structure KemSides (c : Impl.MlKem.X86_64.Callee4) (k : Nat) : Prop where
  keyGen : X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.keyGen c) k 32 = true
  encapsH : X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.encapsH c) k 32 = true
  encaps : X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.encaps c) k 32 = true
  decaps : X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.decaps c) k 32 = true
  keyGen1024 : X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.keyGen1024 c) k 32 = true
  encapsH1024 : X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.encapsH1024 c) k 32 = true
  encaps1024 : X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.encaps1024 c) k 32 = true
  decaps1024 : X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.decaps1024 c) k 32 = true

/-- `KemSides`, in one evaluation: the kernel walks what the functions call once for all of them. -/
noncomputable def kemSides (c : Impl.MlKem.X86_64.Callee4) (k : Nat) : Bool :=
  X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.keyGen c) k 32 &&
  X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.encapsH c) k 32 &&
  X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.encaps c) k 32 &&
  X86_64.Scrub.calleeSide (Impl.MlKem.X86_64.decaps c) k 32 &&
  X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.keyGen1024 c) k 32 &&
  X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.encapsH1024 c) k 32 &&
  X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.encaps1024 c) k 32 &&
  X86_64.Scrub.calleeSide (Impl.MlKem1024.X86_64.decaps1024 c) k 32

theorem kemSides_spec {c : Impl.MlKem.X86_64.Callee4} {k : Nat} (h : kemSides c k = true) : KemSides c k := by
  simp only [kemSides, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `kemSides` of the bodies over `c` with a stub in the place of the
permutation (`Proof.Sha3.X86_64.hole`), whose calls take 8 bytes of stack: what
the cleanup needs of them with any permutation (`kemSides_of_stub`), which the
kernel evaluates once for an implementation of the sampler. -/
noncomputable def kemSidesG (c : Impl.MlKem.X86_64.Callee4) (k : Nat) : Bool :=
  X86_64.Scrub.stubCalleeG (Impl.MlKem.X86_64.keyGen c) k (fun _ => 8) 32 &&
  X86_64.Scrub.stubCalleeG (Impl.MlKem.X86_64.encapsH c) k (fun _ => 8) 32 &&
  X86_64.Scrub.stubCalleeG (Impl.MlKem.X86_64.encaps c) k (fun _ => 8) 32 &&
  X86_64.Scrub.stubCalleeG (Impl.MlKem.X86_64.decaps c) k (fun _ => 8) 32 &&
  X86_64.Scrub.stubCalleeG (Impl.MlKem1024.X86_64.keyGen1024 c) k (fun _ => 8) 32 &&
  X86_64.Scrub.stubCalleeG (Impl.MlKem1024.X86_64.encapsH1024 c) k (fun _ => 8) 32 &&
  X86_64.Scrub.stubCalleeG (Impl.MlKem1024.X86_64.encaps1024 c) k (fun _ => 8) 32 &&
  X86_64.Scrub.stubCalleeG (Impl.MlKem1024.X86_64.decaps1024 c) k (fun _ => 8) 32

/-- `KemSides` of the bodies over `c` with the permutation `K`, from
`kemSidesG` of the bodies over the stub, at a level `ks ≤ k`, and the bodies
over `K` filling the stub (`fill_code`, given that the call of `K` meets
`calleeSide` at `k`). -/
theorem kemSides_of_stub {c : Impl.MlKem.X86_64.Callee4} {K : Impl.Sha3.X86_64.Stream.Callee} {ks k : Nat}
    (h : kemSidesG { c with keccak := Proof.Sha3.X86_64.hole } ks = true) (hk : ks ≤ k)
    (f1 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem.X86_64.keyGen { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem.X86_64.keyGen { c with keccak := K }))
    (f2 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem.X86_64.encapsH { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem.X86_64.encapsH { c with keccak := K }))
    (f3 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem.X86_64.encaps { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem.X86_64.encaps { c with keccak := K }))
    (f4 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem.X86_64.decaps { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem.X86_64.decaps { c with keccak := K }))
    (f5 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem1024.X86_64.keyGen1024 { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem1024.X86_64.keyGen1024 { c with keccak := K }))
    (f6 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem1024.X86_64.encapsH1024 { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem1024.X86_64.encapsH1024 { c with keccak := K }))
    (f7 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem1024.X86_64.encaps1024 { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem1024.X86_64.encaps1024 { c with keccak := K }))
    (f8 : X86_64.Scrub.FillG k (fun _ => 8) (Impl.MlKem1024.X86_64.decaps1024 { c with keccak := Proof.Sha3.X86_64.hole }) (Impl.MlKem1024.X86_64.decaps1024 { c with keccak := K })) :
    KemSides { c with keccak := K } k := by
  simp only [kemSidesG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨X86_64.Scrub.calleeSide_of_fillG f1 hk h1, X86_64.Scrub.calleeSide_of_fillG f2 hk h2,
    X86_64.Scrub.calleeSide_of_fillG f3 hk h3, X86_64.Scrub.calleeSide_of_fillG f4 hk h4,
    X86_64.Scrub.calleeSide_of_fillG f5 hk h5, X86_64.Scrub.calleeSide_of_fillG f6 hk h6,
    X86_64.Scrub.calleeSide_of_fillG f7 hk h7, X86_64.Scrub.calleeSide_of_fillG f8 hk h8⟩

/-- What a caller generic over the permutation needs of its bodies over `c`:
`KemSides` with any permutation `K` whose call meets `calleeSide` at a
level `k` at least the sampler's. -/
def KemSidesK (c : Impl.MlKem.X86_64.Callee4) (ks : Nat) : Prop :=
  ∀ (K : Impl.Sha3.X86_64.Stream.Callee) (k : Nat), ks ≤ k →
    X86_64.Scrub.calleeSide (.call K.name K.code) k 8 = true → KemSides { c with keccak := K } k

/-- What the cleanup of a caller needs of `vg_keccak_f1600`. -/
theorem scalar_kside : X86_64.Scrub.calleeSide Impl.Sha3.X86_64.Stream.Callee.scalar.code
    Impl.Scrub.X86_64.VecLevel.sse.level 0 = true := by
  lit_decide

/-- An implementation of `vg_mlkem_sample_ntt4` on x86-64. -/
structure Sample4Impl where
  /-- Its symbol and code. -/
  callee : Impl.MlKem.X86_64.Callee4
  /-- It is correct. -/
  ok : ∀ s, sample4K.pre s → ∃ t s', Exec isa callee.code s t s' ∧ abiPreserved s s' ∧ sample4K.post s s'
  /-- It is constant time. -/
  ct : ConstantTime isa sample4K.pre sample4K.pub callee.code
  /-- It never writes the stack pointer. -/
  nosp : NoSp callee.code
  /-- Its calls are at most three deep. -/
  depth_le : callee.code.depth ≤ 3
  /-- It keeps MXCSR's control bits. -/
  mxcsr : ctlOk callee.code = true
  spSafe : callee.code.all (fun i => !isa.writesSp i) = true
  /-- Its code with 16-bit coefficients, if any, is verified. -/
  s16 : ∀ n c, callee.s16 = some (n, c) → S16Ok c
  /-- Its outputs of `PRF₂` are correct. -/
  prfs_ok : ∀ {rbs wbs : List (Reg × Nat)} {s : State}, Lay rbs wbs s → (∀ b ∈ rbs ++ wbs, b.1 ∈ bases) →
    ∀ {N₀ n o wl : Nat}, N₀ + n + 8 ≤ 256 → prfsChk (rbs ++ wbs) wbs n o wl = true →
      WP isa (callee.prfs N₀ n o wl) s (PrfsPost s N₀ n o wl)
  /-- They are constant time. -/
  prfs_tr : ∀ {rbs wbs : List (Reg × Nat)}, (∀ b ∈ rbs ++ wbs, b.1 ∈ bases) →
    ∀ {N₀ n o wl : Nat}, N₀ + n + 8 ≤ 256 → prfsChk (rbs ++ wbs) wbs n o wl = true →
      RelCT isa (LRel rbs wbs) (callee.prfs N₀ n o wl) fun _ _ => True
  prfs_ctl : ∀ N₀ n o wl, ctlOk (callee.prfs N₀ n o wl) = true
  prfs_sp : ∀ N₀ n o wl, (callee.prfs N₀ n o wl).all (fun i => !isa.writesSp i) = true
  /-- Its calls use at most 16 bytes of stack. -/
  prfs_xd : ∀ N₀ n o wl, (callee.prfs N₀ n o wl).x86_64Depth ≤ 16
  /-- The polynomial arithmetic that goes with it is correct, constant
  time, and safe to call. -/
  arith : ArithOk callee.arith
  /-- Its sampler for encapsulation, if any, is verified. -/
  batchH16 : ∀ b, callee.batchH16 = some b → BatchHOk16 b
  /-- Its samplers for key generation, if any, are verified. -/
  batchHM16 : ∀ b, callee.batchHM16 = some b → ∀ m ≤ 3, BatchHMOk16 m (b m)
  /-- Its function computing outputs of `PRF₂` for key generation and
  encapsulation, if any, is verified. -/
  batchP16 : ∀ b, callee.batchP16 = some b → BatchPOk16 b
  /-- Its function computing `G` too for encapsulation, if any, is verified. -/
  batchG16 : ∀ b, callee.batchG16 = some b → BatchPOk16 b true
  /-- What the names of its callers' instances end with (e.g. `_avx2`;
  nothing for the baseline implementation). -/
  suffix : String
  /-- How its callers compute the outputs of `PRF₂`, for their documentation. -/
  prfsDoc : String
  /-- The level of the vector instructions of the functions that call it. -/
  level : Impl.Scrub.X86_64.VecLevel
  /-- What their cleanup needs of their code over it, with any permutation,
  evaluated here, once, with a stub in the place of the permutation. -/
  ksides : KemSidesK callee level.level
  /-- The CPU features its code requires, which its callers require too. -/
  features : List String
  /-- The permutation of its callers' hashes of one input at a time (`Callee4.keccak`). -/
  keccak : Proof.Sha3.X86_64.Permutation := .scalar
  hkeccak : keccak.callee = callee.keccak := by rfl
  /-- What the cleanup of its callers needs of the permutation's code, at
  the level of its vector instructions, which is at most theirs. -/
  kside : X86_64.Scrub.calleeSide keccak.callee.code keccak.callee.vec.level 0 = true := by exact scalar_kside
  klevel : keccak.callee.vec.level ≤ level.level := by decide

namespace Sample4Impl

/-- The checks of every instruction of an implementation's code, at once:
the kernel builds the code once for all four. -/
noncomputable def codeChecks (c : Prog isa) : Bool :=
  c.allInstrs (fun i => !Taint.clobbers i .rsp) && decide (c.depth ≤ 3) && ctlOk c &&
    c.allInstrs (fun i => !isa.writesSp i)

theorem codeChecks_spec {c : Prog isa} (h : codeChecks c = true) :
    NoSp c ∧ c.depth ≤ 3 ∧ ctlOk c = true ∧ c.all (fun i => !isa.writesSp i) = true := by
  simp only [codeChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨nosp_of h.1.1.1, h.1.1.2, h.1.2, Code.all_of_allInstrs h.2⟩

/-- `codeChecks`, with the tests of an instruction in one match (`hasBits`)
and one walk of the code for them: what the kernel evaluates. -/
noncomputable def codeChecksB (c : Prog isa) : Bool :=
  c.allInstrs (hasBits (bMx + bSp + bNs)) && decide (c.depth ≤ 3)

theorem codeChecks_of_B {c : Prog isa} (h : codeChecksB c = true) : codeChecks c = true := by
  simp only [codeChecksB, Bool.and_eq_true] at h
  simp only [codeChecks, Bool.and_eq_true]
  exact ⟨⟨⟨Code.noRsp_of_bits rfl h.1, h.2⟩, ctlOk_of_noLoad (Code.noMx_of_bits rfl h.1)⟩, Code.sp_of_bits rfl h.1⟩

theorem scalar_checks : codeChecks (Impl.MlKem.X86_64.Callee4.scalar).code = true :=
  codeChecks_of_B (by decide +kernel)

/-- What the cleanup of ML-KEM's functions over `scalar` needs of their code,
with a stub in the place of the permutation. -/
theorem scalar_stub : kemSidesG { Impl.MlKem.X86_64.Callee4.scalar with keccak := Proof.Sha3.X86_64.hole }
    Impl.Scrub.X86_64.VecLevel.sse.level = true := by
  lit_decide

/-- What the cleanup of ML-KEM's functions over `scalar` needs of their code,
with any permutation. -/
theorem scalar_ksides : KemSidesK .scalar Impl.Scrub.X86_64.VecLevel.sse.level := fun _ _ hk _ =>
  kemSides_of_stub scalar_stub hk (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code)

/-- The baseline implementation, `vg_mlkem_sample_ntt4`, which calls `vg_mlkem_sample_ntt`. -/
def scalar : Sample4Impl where
  callee := .scalar
  ok := sample4_scalar_correct
  ct := sample4_scalar_ct
  nosp := (codeChecks_spec scalar_checks).1
  depth_le := (codeChecks_spec scalar_checks).2.1
  mxcsr := (codeChecks_spec scalar_checks).2.2.1
  spSafe := (codeChecks_spec scalar_checks).2.2.2
  s16 := fun _ _ h => nomatch h
  prfs_ok := fun L hcs => prfsScalar_ok L hcs
  prfs_tr := fun hcs => prfsScalar_tr hcs
  prfs_ctl := prfsScalar_ctl
  prfs_sp := prfsScalar_sp
  prfs_xd := prfsScalar_xd
  arith := ArithOk.sse
  batchH16 := fun _ h => nomatch h
  batchHM16 := fun _ h => nomatch h
  batchP16 := fun _ h => nomatch h
  batchG16 := fun _ h => nomatch h
  suffix := ""
  prfsDoc := "one at a time"
  features := []
  level := .sse
  ksides := scalar_ksides

/-- The checks of the AVX2 and the AVX-512 code, which share most of it, at once. -/
theorem avx_checks16 {fast c : Bool} (hf : (fast, c) ∈ kinds) : codeChecks (Impl.MlKem.X86_64.Sample4.ntt4C fast c) = true ∧
    (Impl.MlKem.X86_64.Sample4.ntt4C fast c).InlineOkN 2 = true := by
  have h : (kinds.all fun (fast, c) => codeChecksB (Impl.MlKem.X86_64.Sample4.ntt4C fast c) &&
      (Impl.MlKem.X86_64.Sample4.ntt4C fast c).InlineOkN 2) = true := by decide +kernel
  have h := List.all_eq_true.mp h _ hf
  rw [Bool.and_eq_true] at h
  exact ⟨codeChecks_of_B h.1, h.2⟩

theorem ntt4C_inline {fast c : Bool} (hf : (fast, c) ∈ kinds) : (Impl.MlKem.X86_64.Sample4.ntt4C fast c).inlineAll =
    Impl.MlKem.X86_64.Sample4.sampleNTT4Avx2 fast true (fin := Impl.MlKem.X86_64.Sample4.fin4 fast true (c := c)) := by
  rcases kinds_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> kernel_rfl

theorem ntt4C_s16 {fast c : Bool} (hf : (fast, c) ∈ kinds) : S16Ok (Impl.MlKem.X86_64.Sample4.ntt4C fast c) := by
  obtain ⟨hk, hc⟩ := avx_checks16 hf
  have hk := codeChecks_spec hk
  have h : ∀ s, (sample4KW true).pre s → ∃ t s', Exec isa (Impl.MlKem.X86_64.Sample4.ntt4C fast c).inlineAll s t s' ∧
      abiPreserved s s' ∧ (sample4KW true).post s s' := by
    rw [ntt4C_inline hf]; exact S4.correct (w16 := true) (fast := fast) c
  exact ⟨s4Ctr.ok hc h, s4Ctr.ct hc h (by rw [ntt4C_inline hf]; exact S4.ct (w16 := true) (fast := fast) c),
    hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩

/-- What the cleanup of ML-KEM's functions over `avx2` needs of their code,
with a stub in the place of the permutation. -/
theorem avx2_stub : kemSidesG { Impl.MlKem.X86_64.Callee4.avx2 with keccak := Proof.Sha3.X86_64.hole }
    Impl.Scrub.X86_64.VecLevel.avx.level = true := by
  lit_decide

/-- What the cleanup of ML-KEM's functions over `avx2` needs of their code,
with any permutation. -/
theorem avx2_ksides : KemSidesK .avx2 Impl.Scrub.X86_64.VecLevel.avx.level := fun _ _ hk _ =>
  kemSides_of_stub avx2_stub hk (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code)

/-- The AVX2 implementation, `vg_mlkem16_sample_ntt4_avx2`: its callers run with 16-bit
polynomials, and its functions of `u32`s, which they never run, are the baseline's. -/
def avx2 : Sample4Impl where
  callee := .avx2
  ok := sample4_scalar_correct
  ct := sample4_scalar_ct
  nosp := (codeChecks_spec scalar_checks).1
  depth_le := (codeChecks_spec scalar_checks).2.1
  mxcsr := (codeChecks_spec scalar_checks).2.2.1
  spSafe := (codeChecks_spec scalar_checks).2.2.2
  s16 := fun _ _ h => by injection h with h; cases h; exact ntt4C_s16 (fast := false) (c := false) (by decide)
  prfs_ok := fun L hcs => prfsAvx2_ok L hcs
  prfs_tr := fun hcs => prfsAvx2_tr hcs
  prfs_ctl := prfsAvx2_ctl
  prfs_sp := prfsAvx2_sp
  prfs_xd := prfsAvx2_xd
  arith := ArithOk.sse16
  batchH16 := fun _ h => Option.some.inj h ▸ sampleH16_ok (fast := false) (c := false) (by decide)
  batchHM16 := fun _ h m hm => Option.some.inj h ▸ sampleHM16_ok (fast := false) (c := false) (by decide) hm
  batchP16 := fun _ h => Option.some.inj h ▸ sampleP16_ok (fast := false) (c := false) (by decide)
  batchG16 := fun _ h => Option.some.inj h ▸ sampleG16_ok (fast := false) (c := false) (by decide)
  suffix := "_avx2"
  prfsDoc := "four at a time, with AVX2 (and the first one or two of `4k + 1` or `4k + 2` on their own)"
  features := ["avx", "avx2"]
  level := .avx
  ksides := avx2_ksides

/-- What the cleanup of ML-KEM's functions over `avx512` needs of their code,
with a stub in the place of the permutation. -/
theorem avx512_stub : kemSidesG { Impl.MlKem.X86_64.Callee4.avx512 with keccak := Proof.Sha3.X86_64.hole }
    Impl.Scrub.X86_64.VecLevel.evex.level = true := by
  lit_decide

/-- What the cleanup of ML-KEM's functions over `avx512` needs of their code,
with any permutation. -/
theorem avx512_ksides : KemSidesK .avx512 Impl.Scrub.X86_64.VecLevel.evex.level := fun _ _ hk _ =>
  kemSides_of_stub avx512_stub hk (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code)

/-- The AVX-512 implementation, `vg_mlkem16_sample_ntt4_avx512`: as `avx2`, with
AVX-512VL quadword rotates, and sixteen iterations of `SampleNTT`'s loop at a
time with AVX512BW (`Sample4.zgrp`). -/
def avx512 : Sample4Impl where
  callee := .avx512
  ok := sample4_scalar_correct
  ct := sample4_scalar_ct
  nosp := (codeChecks_spec scalar_checks).1
  depth_le := (codeChecks_spec scalar_checks).2.1
  mxcsr := (codeChecks_spec scalar_checks).2.2.1
  spSafe := (codeChecks_spec scalar_checks).2.2.2
  s16 := fun _ _ h => by injection h with h; cases h; exact ntt4C_s16 (fast := true) (c := false) (by decide)
  prfs_ok := fun L hcs => prfsAvx512_ok L hcs
  prfs_tr := fun hcs => prfsAvx512_tr hcs
  prfs_ctl := prfsAvx512_ctl
  prfs_sp := prfsAvx512_sp
  prfs_xd := prfsAvx512_xd
  arith := ArithOk.sse512
  batchH16 := fun _ h => Option.some.inj h ▸ sampleH16_ok (fast := true) (c := false) (by decide)
  batchHM16 := fun _ h m hm => Option.some.inj h ▸ sampleHM16_ok (fast := true) (c := false) (by decide) hm
  batchP16 := fun _ h => Option.some.inj h ▸ sampleP16_ok (fast := true) (c := false) (by decide)
  batchG16 := fun _ h => Option.some.inj h ▸ sampleG16_ok (fast := true) (c := false) (by decide)
  suffix := "_avx512"
  prfsDoc := "up to eight at once, with AVX-512 (and the first of nine on its own)"
  features := ["avx", "avx2", "avx512f", "avx512vl", "avx512bw"]
  level := .evex
  ksides := avx512_ksides

/-- What the cleanup of ML-KEM's functions over `vbmi2` needs of their code,
with a stub in the place of the permutation. -/
theorem vbmi2_stub : kemSidesG { Impl.MlKem.X86_64.Callee4.vbmi2 with keccak := Proof.Sha3.X86_64.hole }
    Impl.Scrub.X86_64.VecLevel.evex.level = true := by
  lit_decide

/-- What the cleanup of ML-KEM's functions over `vbmi2` needs of their code,
with any permutation. -/
theorem vbmi2_ksides : KemSidesK .vbmi2 Impl.Scrub.X86_64.VecLevel.evex.level := fun _ _ hk _ =>
  kemSides_of_stub vbmi2_stub hk (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code) (by fill_code)

/-- The implementation with AVX512_VBMI2, `vg_mlkem16_sample_ntt4_vbmi2`: as `avx512`, storing the
candidates less than `q` of each vector at once (`Sample4.cbody`). -/
def vbmi2 : Sample4Impl where
  callee := .vbmi2
  ok := sample4_scalar_correct
  ct := sample4_scalar_ct
  nosp := (codeChecks_spec scalar_checks).1
  depth_le := (codeChecks_spec scalar_checks).2.1
  mxcsr := (codeChecks_spec scalar_checks).2.2.1
  spSafe := (codeChecks_spec scalar_checks).2.2.2
  s16 := fun _ _ h => by injection h with h; cases h; exact ntt4C_s16 (fast := true) (c := true) (by decide)
  prfs_ok := fun L hcs => prfsAvx512_ok L hcs
  prfs_tr := fun hcs => prfsAvx512_tr hcs
  prfs_ctl := prfsAvx512_ctl
  prfs_sp := prfsAvx512_sp
  prfs_xd := prfsAvx512_xd
  arith := ArithOk.sse512
  batchH16 := fun _ h => Option.some.inj h ▸ sampleH16_ok (fast := true) (c := true) (by decide)
  batchHM16 := fun _ h m hm => Option.some.inj h ▸ sampleHM16_ok (fast := true) (c := true) (by decide) hm
  batchP16 := fun _ h => Option.some.inj h ▸ sampleP16_ok (fast := true) (c := true) (by decide)
  batchG16 := fun _ h => Option.some.inj h ▸ sampleG16_ok (fast := true) (c := true) (by decide)
  suffix := "_vbmi2"
  prfsDoc := "up to eight at once, with AVX-512 (and the first of nine on its own)"
  features := ["avx", "avx2", "avx512f", "avx512vl", "avx512bw", "avx512vbmi2", "popcnt"]
  level := .evex
  ksides := vbmi2_ksides

/-- What the cleanup needs of the bodies over `v`, with its own permutation. -/
theorem sides (v : Sample4Impl) : KemSides v.callee v.level.level :=
  v.ksides v.callee.keccak v.level.level (Nat.le_refl _)
    (X86_64.Scrub.FillG.calleeSide_call _ (by
      rw [← v.hkeccak]; exact X86_64.Scrub.calleeSide_mono v.klevel (Nat.le_refl 0) v.kside))

/-- `v` with the permutation `P` (whose code meets `calleeSide` at its own
level, `hs`): its callers' instructions are of the level of both. -/
def withKeccak (v : Sample4Impl) (P : Proof.Sha3.X86_64.Permutation)
    (hs : X86_64.Scrub.calleeSide P.callee.code P.callee.vec.level 0 = true) : Sample4Impl :=
  { v with
    callee := { v.callee with keccak := P.callee }
    level := v.level.join P.callee.vec
    ksides := fun K k hk hK => v.ksides K k (Nat.le_trans (X86_64.Scrub.level_join_left _ _) hk) hK
    keccak := P
    hkeccak := rfl
    kside := hs
    klevel := X86_64.Scrub.level_join_right _ _ }

end Sample4Impl

/-! ## The calls of the permutation

What the code-property tactics below need of the calls of `v`'s permutation
(`v.callee.keccak`), from its own properties (`v.keccak`): each sponge
function's own instructions evaluated once, with a stub for the permutation. -/

section Keccak


theorem absorbP_ctl (P : Proof.Sha3.X86_64.Permutation) : ctlOk (Impl.Sha3.X86_64.Stream.absorbWith P.callee) = true :=
  ctlOk_of_noLoad (Code.allInstrs_of_fillDeep (Proof.Sha3.X86_64.Stream.Absorb.absorb_fill _) P.noMx (by decide +kernel))

theorem padP_ctl (P : Proof.Sha3.X86_64.Permutation) : ctlOk (Impl.Sha3.X86_64.Stream.padWith P.callee) = true :=
  ctlOk_of_noLoad (Code.allInstrs_of_fillDeep (Proof.Sha3.X86_64.Stream.Pad.pad_fill _) P.noMx (by decide +kernel))

theorem squeezeP_ctl (P : Proof.Sha3.X86_64.Permutation) : ctlOk (Impl.Sha3.X86_64.Stream.squeezeWith P.callee) = true :=
  ctlOk_of_noLoad (Code.allInstrs_of_fillDeep (Proof.Sha3.X86_64.Stream.Squeeze.squeeze_fill _) P.noMx (by decide +kernel))

theorem absorbP_sp (P : Proof.Sha3.X86_64.Permutation) : (Impl.Sha3.X86_64.Stream.absorbWith P.callee).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Absorb.absorb_fill _) P.spSafe (Code.all_of_spTest (by decide +kernel))

theorem padP_sp (P : Proof.Sha3.X86_64.Permutation) : (Impl.Sha3.X86_64.Stream.padWith P.callee).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Pad.pad_fill _) P.spSafe (Code.all_of_spTest (by decide +kernel))

theorem squeezeP_sp (P : Proof.Sha3.X86_64.Permutation) : (Impl.Sha3.X86_64.Stream.squeezeWith P.callee).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Squeeze.squeeze_fill _) P.spSafe (Code.all_of_spTest (by decide +kernel))

theorem Sample4Impl.kabs_ctl (v : Sample4Impl) : ctlOk (Impl.Sha3.X86_64.Stream.absorbCall v.callee.keccak) = true := by
  rw [← v.hkeccak]; exact absorbP_ctl v.keccak

theorem Sample4Impl.kpad_ctl (v : Sample4Impl) : ctlOk (Impl.Sha3.X86_64.Stream.padCall v.callee.keccak) = true := by
  rw [← v.hkeccak]; exact padP_ctl v.keccak

theorem Sample4Impl.ksqz_ctl (v : Sample4Impl) : ctlOk (Impl.Sha3.X86_64.Stream.squeezeCall v.callee.keccak) = true := by
  rw [← v.hkeccak]; exact squeezeP_ctl v.keccak

theorem Sample4Impl.kperm_ctl (v : Sample4Impl) (n : String) : ctlOk (.call n v.callee.keccak.code) = true := by
  rw [← v.hkeccak]; exact ctlOk_of_noLoad v.keccak.noMx

theorem Sample4Impl.kabs_sp (v : Sample4Impl) : (Impl.Sha3.X86_64.Stream.absorbCall v.callee.keccak).all (fun i => !isa.writesSp i) = true := by
  rw [← v.hkeccak]; exact absorbP_sp v.keccak

theorem Sample4Impl.kpad_sp (v : Sample4Impl) : (Impl.Sha3.X86_64.Stream.padCall v.callee.keccak).all (fun i => !isa.writesSp i) = true := by
  rw [← v.hkeccak]; exact padP_sp v.keccak

theorem Sample4Impl.ksqz_sp (v : Sample4Impl) : (Impl.Sha3.X86_64.Stream.squeezeCall v.callee.keccak).all (fun i => !isa.writesSp i) = true := by
  rw [← v.hkeccak]; exact squeezeP_sp v.keccak

theorem Sample4Impl.kperm_sp (v : Sample4Impl) (n : String) :
    (Code.call n v.callee.keccak.code : Prog isa).all (fun i => !isa.writesSp i) = true := by
  rw [← v.hkeccak]; exact v.keccak.spSafe

end Keccak

open Lean Elab Tactic in
/-- Fails if the goal mentions the variable `v`: the kernel evaluates only
code that does not call the implementation `v`, each part once (rather than
failing on code that does, after evaluating its other parts). -/
elab "closed_in " v:ident : tactic => withMainContext do
  let e ← elabTerm v none
  if (← instantiateMVars (← getMainTarget)).containsFVar e.fvarId! then
    throwError "the goal mentions {e}"

/-- `ctlOk` of code that calls the implementation `v`: evaluated by the
kernel but for the calls of `v`. -/
tactic_template "s4_ctl " v:ident : tactic =>
  `(tactic| repeat' (first
    | (closed_in $v; decide +kernel) | with_reducible exact ($v).arith.dm_ctl
    | with_reducible exact ($v).kabs_ctl | with_reducible exact ($v).kpad_ctl | with_reducible exact ($v).ksqz_ctl
    | with_reducible exact ($v).kperm_ctl _
    | with_reducible exact ($v).arith.em_ctl | with_reducible exact ($v).arith.km_ctl | apply ctlOk_seq | apply ctlOk_ite
    | (apply ctlOk_call; exact ($v).mxcsr) | exact ($v).prfs_ctl _ _ _ _
    | exact ($v).arith.nttInv.ctl | exact ($v).arith.add.ctl | exact ($v).arith.sub.ctl
    | exact ($v).arith.cbd.ctl | exact ($v).arith.cbd16.ctl | exact ($v).arith.dec12.ctl | exact ($v).arith.enc12.ctl | exact Codecs.ce_ctl _ | exact Codecs.dd_ctl _
    | rfl))

/-- Code that does not call the implementation `v` never writes the stack pointer: by evaluation. -/
tactic_template "s4_sp_closed " v:ident : tactic =>
  `(tactic| (closed_in $v; exact Code.all_of_spTest (by decide +kernel)))

/-- That code that calls the implementation `v` never writes the stack pointer. -/
tactic_template "s4_sp " v:ident : tactic =>
  `(tactic| repeat' (first
    | s4_sp_closed $v | with_reducible exact ($v).arith.dm_sp
    | with_reducible exact ($v).kabs_sp | with_reducible exact ($v).kpad_sp | with_reducible exact ($v).ksqz_sp
    | with_reducible exact ($v).kperm_sp _ | with_reducible exact ($v).arith.em_sp | with_reducible exact ($v).arith.km_sp
    | apply all_seq | apply all_ite
    | (apply all_call; exact ($v).spSafe) | exact ($v).prfs_sp _ _ _ _
    | exact ($v).arith.nttInv.sp | exact ($v).arith.add.sp | exact ($v).arith.sub.sp
    | exact ($v).arith.cbd.sp | exact ($v).arith.cbd16.sp | exact ($v).arith.dec12.sp | exact ($v).arith.enc12.sp | exact Codecs.ce_sp _ | exact Codecs.dd_sp _
    | rfl))

end VG.Proof.MlKem.X86_64
