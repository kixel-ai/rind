module

public import VerifiedGarbage.Impl.MlKem.X86_64.Encaps8
meta import VerifiedGarbage.Impl.MlKem.X86_64.Encaps8
public import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
meta import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample8
meta import VerifiedGarbage.Proof.MlKem.X86_64.Sample8
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.CallLay

/-!
# ML-KEM on x86-64: decapsulation and encapsulation with eight Keccak states

Correctness (`kemDecapsJ8_correct`, `kemEncaps8_correct`) and constant time
(`kemDecapsJ8_ct`, `kemEncaps8_ct`) of `kemDecapsJ8` and `kemEncaps8`, and the
decapsulation and the encapsulation of each implementation (`decapsSel_verified`,
`encapsSel_verified`). What the two share is proven for any function whose sponge
absorbs a public string next to the matrix (`DjP16.Cx`).

What holds between two pieces of the code is a number of entries of `Â` and a
list of facts (`DjP16.Fact`), each about a region of `scratch` (`DjP16.St`). A piece's
lemma (`DjP16.Pc`) says which facts it takes to which, and that it leaks only
public values; that it keeps the others is a check of the layout (`DjP16.kp`),
evaluated for each parameter set (`DjP16.D8Wf`, `DjP16.E8Wf`). Two runs for keys with the same `ρ`
have the same seeds of `Â`, the only values the code branches on.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt keccakF)

/-! ## The calls -/

section
open S8 (SqX Sq3 B0 KO laneS spA squeezeJ8K FnOk prfJK)
variable {rbs wbs : List (Reg × Nat)}

/-- What `squeezeJ16` writes. -/
abbrev sqjW (oz os : Nat) : List (Ptr × Nat) := [(sc oz, 4384), (sc (oz + 8192), 4384), (sc os, 608)]

/-- The checks of `squeezeJ16`. -/
def sqjChk (bs wbs : List (Reg × Nat)) (oz os : Nat) : Bool :=
  wrOk bs wbs (sc oz) 4384 && wrOk bs wbs (sc (oz + 8192)) 4384 && sepB bs (sc oz) 4384 (sc (oz + 8192)) 4384 &&
    (wrOk bs wbs (sc os) 608 && sepB bs (sc os) 608 (sc oz) 4384 && sepB bs (sc os) 608 (sc (oz + 8192)) 4384)

/-- What `squeezeJ16` needs of the regions. -/
structure SqJ (oz os : Nat) (s : State) : Prop where
  oA : oz < 2 ^ 31
  oB : oz + 8192 < 2 ^ 31
  oS : os < 2 ^ 31
  ab : Region.Disjoint ⟨pa s (sc oz), 4384⟩ ⟨pa s (sc (oz + 8192)), 4384⟩
  sa : Region.Disjoint ⟨pa s (sc os), 608⟩ ⟨pa s (sc oz), 4384⟩
  sb : Region.Disjoint ⟨pa s (sc os), 608⟩ ⟨pa s (sc (oz + 8192)), 4384⟩
  kA : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc oz), 4384⟩
  kB : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc (oz + 8192)), 4384⟩
  kS : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc os), 608⟩
  c : Covers ([] ++ [⟨pa s (sc oz), 4384⟩, ⟨pa s (sc (oz + 8192)), 4384⟩, ⟨pa s (sc os), 608⟩]) (s.rd ++ s.wr)
  w : Covers [⟨pa s (sc oz), 4384⟩, ⟨pa s (sc (oz + 8192)), 4384⟩, ⟨pa s (sc os), 608⟩] s.wr

theorem SqJ.of {s : State} (L : Lay rbs wbs s) {oz os : Nat} (hc : sqjChk (rbs ++ wbs) wbs oz os = true) : SqJ oz os s := by
  simp only [sqjChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨oA, rA⟩, wA⟩, ⟨oB, rB⟩, wB⟩, ab⟩, ⟨⟨⟨oS, rS⟩, wS⟩, sa⟩, sb⟩ := hc
  exact ⟨oA, oB, oS, L.disj ab, L.disj sa, L.disj sb, L.stkD rA, L.stkD rB, L.stkD rS,
    covers_cons (L.cR rA) (covers_cons (L.cR rB) (covers_cons (L.cR rS) covers_nil)),
    covers_cons (L.cW wA) (covers_cons (L.cW wB) (covers_cons (L.cW wS) covers_nil))⟩

theorem sqJPre {K oz os : Nat} (hK : K ≤ 4) {s s1 : State} (h : SqJ oz os s) {BA BB : Nat → List Byte} (qa : SqX K s.mem (pa s (sc oz)) BA 0 0)
    (qb : Sq3 s.mem (pa s (sc (oz + 8192))) BB 0)
    (hv : s1.gpr .rdi = pa s (sc oz) ∧ s1.gpr .rsi = pa s (sc (oz + 8192)) ∧ s1.gpr .rdx = pa s (sc os)) (hm : s1.mem = s.mem)
    (k : Keep argRegs s s1) :
    (squeezeJ8K K BA BB).pre (s1.callEntry.withRegions []
      [⟨pa s (sc oz), 4384⟩, ⟨pa s (sc (oz + 8192)), 4384⟩, ⟨pa s (sc os), 608⟩]) := by
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  have d1 := h.kA
  have d2 := h.kB
  have d3 := h.kS
  rw [← hsp] at d1 d2 d3
  simp only [squeezeJ8K, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
    ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp),
    hv.1, hv.2.1, hv.2.2]
  exact ⟨trivial, trivial, h.ab, ⟨ret_disj s1 d1, ret_disj s1 d2, ret_disj s1 d3, stk_disj8 s1 d1, stk_disj8 s1 d2, stk_disj8 s1 d3⟩, ⟨h.sa, h.sb⟩,
    ce_sq s1 hK (by decide) d1 (by rw [hm]; exact qa), ce_sq s1 (by decide) (by decide) d2 (by rw [hm]; exact qb)⟩

/-- The sponge after writes elsewhere. -/
theorem spA_frame {m m' : Mem} {M : Addr} {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨M, 608⟩ r) {n : Nat} (hn : n ≤ 3) :
    spA m' M n = spA m M n := by
  unfold spA
  rw [S8.stateAt_frame hf fun r hr => (hd r hr).sub_left (Region.sub_prefix (by decide))]
  exact EkF.habs_congr _ n fun j hj => VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega_using [hj, hn]))) (by decide)

theorem squeezeJ16_ok {K oz os : Nat} (hK : K ≤ 4) {s : State} (h : SqJ oz os s) {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34)
    (hB : ∀ k, (BB k).length = 34) (qa : SqX K s.mem (pa s (sc oz)) BA 0 0) (qb : Sq3 s.mem (pa s (sc (oz + 8192))) BB 0) :
    WP isa (squeezeJ16 oz os) s fun s' => PPost s s' (sqjW oz os) ∧
      (SqX K s'.mem (pa s' (sc oz)) BA 3 3 ∧ Sq3 s'.mem (pa s' (sc (oz + 8192))) BB 3) ∧
      B0 s'.mem (pa s' (sc oz)) (laneS s.mem (pa s (sc oz)) 3) ∧ stateAt s'.mem (pa s' (sc os)) = spA s.mem (pa s (sc os)) 3 := by
  have F := S8.squeezeJ8_fn hK hA hB
  refine WP.mono (glueCall_ok F.ok F.nosp F.depth_le (s8Glue_ok oz (oz + 8192) os h.oA h.oB h.oS s)
    (fun s1 hv hm k => sqJPre hK h qa qb hv hm k) h.c h.w) fun s' ⟨hP, s1, hV, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, ?_⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  rw [hP.pa rbx_cs, hP.pa rbx_cs, hP.pa rbx_cs]
  simp only [squeezeJ8K, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), hV.1, hV.2.1, hV.2.2, hm₂] at hq
  rw [S8.laneS_frame (by decide) (ce_frame s1) (by simpa [hsp] using h.kA.symm),
    spA_frame (ce_frame s1) (by simpa [hsp] using h.kS.symm) (Nat.le_refl _), hm] at hq
  exact hq

theorem squeezeJ16_tr {K oz os : Nat} (hK : K ≤ 4) {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) :
    RelCT isa (fun x y => (SqJ oz os x ∧ SqX K x.mem (pa x (sc oz)) BA 0 0 ∧ Sq3 x.mem (pa x (sc (oz + 8192))) BB 0) ∧
        (SqJ oz os y ∧ SqX K y.mem (pa y (sc oz)) BA 0 0 ∧ Sq3 y.mem (pa y (sc (oz + 8192))) BB 0) ∧
        x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) (squeezeJ16 oz os) fun _ _ => True := by
  have F := S8.squeezeJ8_fn hK hA hB
  refine glueCall_tr F.ok F.ct (block_nomem_tr (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y ⟨⟨hx, _⟩, ⟨hy, _⟩, _⟩ => ⟨s8Glue_ok oz (oz + 8192) os hx.oA hx.oB hx.oS x, s8Glue_ok oz (oz + 8192) os hy.oA hy.oB hy.oS y⟩) ?_
  rintro x y x1 y1 ⟨⟨hx, ax, bx⟩, ⟨hy, ay, byy⟩, e1, e2⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  refine ⟨_, _, _, _, sqJPre hK hx ax bx hv1 hm1 k1, sqJPre hK hy ay byy hv2 hm2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact hx.c,
    by rw [k1.2.2]; exact hx.w, by rw [k2.2.1, k2.2.2]; exact hy.c, by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e2]⟩
  simp only [squeezeJ8K, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2,
    pa, e1, hs1, hs2, e2, and_self]

/-- The outputs of `PRF₂(sg, ·)` in the buffers at `P`: the `3 i + k`-th is the `i`-th of state `k`. -/
def PJ9 (m : Mem) (P : Addr) (sg : List Byte) : Prop :=
  ∀ i < 3, ∀ k < 3, bytesAt m (P + BitVec.ofNat 64 (Sample4.oBuf + 504 * k + 168 * i)) 128 = prf 2 sg (BitVec.ofNat 8 (3 * i + k))

theorem prfJAt_ok {oa oz : Nat} {s : State} (h : S4H16 oa oz s) :
    WP isa (prfJAt oa oz) s fun s' => PPost s s' (halfW oa oz) ∧
      stateAt s'.mem (pa s' (sc oz) + BitVec.ofNat 64 Sample4.oHS) = spA s.mem (pa s (sc oz) + BitVec.ofNat 64 Sample4.oHS) 3 ∧
      PJ9 s'.mem (pa s' (sc oz)) (bytesAt s.mem (pa s (sc oz) + BitVec.ofNat 64 Sample4.oPJ) 32) := by
  refine WP.mono (glueCall_ok (k := prfJK) S8.prfJ_fn.ok S8.prfJ_fn.nosp S8.prfJ_fn.depth_le (s8Glue_ok 0 oa oz (by decide) h.offA h.offZ s)
    (fun s1 hv _ k => s4_16Pre h hv k) h.c h.w) fun s' ⟨hP, s1, hV, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, ?_⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  rw [hP.pa rbx_cs]
  simp only [prfJK, State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), hV.2.2, hm₂] at hq
  rw [spA_frame (ce_frame s1) (by
      simpa [hsp] using h.kZ.symm.sub_left (Offset.sub_base _ (by decide))) (Nat.le_refl _),
    ce_bytesAt s1 (n := 32) (by decide) (by rw [hsp]; exact h.kZ.sub_right (Offset.sub_base _ (by decide))), hm] at hq
  exact hq

theorem prfJAt_tr {oa oz : Nat} :
    RelCT isa (fun x y => S4H16 oa oz x ∧ S4H16 oa oz y ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp)
      (prfJAt oa oz) fun _ _ => True := by
  refine glueCall_tr S8.prfJ_fn.ok S8.prfJ_fn.ct (block_nomem_tr (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y ⟨hx, hy, _⟩ => ⟨s8Glue_ok 0 oa oz (by decide) hx.offA hx.offZ x, s8Glue_ok 0 oa oz (by decide) hy.offA hy.offZ y⟩) ?_
  rintro x y x1 y1 ⟨hx, hy, e1, e2⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  refine ⟨_, _, _, _, s4_16Pre hx hv1 k1, s4_16Pre hy hv2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact hx.c,
    by rw [k1.2.2]; exact hx.w, by rw [k2.2.1, k2.2.2]; exact hy.c, by rw [k2.2.2]; exact hy.w, by rw [hs1, hs2, e2]⟩
  simp only [prfJK, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2,
    pa, e1, hs1, hs2, e2, and_self]

/-- `(K, r)` from the first block of the padded `b`. -/
theorem B0.ko {m : Mem} {P : Addr} {b : List Byte} (hb : b.length = 64) (h : B0 m P (SH.Pg b)) :
    bytesAt m (P + BitVec.ofNat 64 (Sample4.oBuf + 504 * 3)) 64 = (Spec.MlKem.G b).1 ++ (Spec.MlKem.G b).2 := by
  have e := SH.bytes_G (m := m) (p := P + BitVec.ofNat 64 (Sample4.oBuf + 504 * 3)) hb fun j hj => by
    rw [Offset.add_add]; exact h j (by omega_using [hj])
  exact (VG.Proof.MlKem.bytesAt_add _ _ 32 32).trans (by rw [e.1]; exact congrArg _ e.2)

end

/-! ## What holds between the pieces -/

namespace DjP16

open VG.Proof.MlKem.X86_64.Decaps (DC DM dcDk dcC dcEk dcM' dcG dcKb dcR dcW dcB dcB_bases dcChk DcWfB slice_of R dc_lrel rho_pub)
open VG.Proof.MlKem.HSponge (hstate)
open VG.Proof.MlKem.X86_64.EkF (blk Partial hbE habs_blk habs_congr)
open VG.Impl.MlKem.X86_64.Encaps (nb)
open VG.Impl.MlKem.X86_64.Encaps16 (oHS oHB hzero)
open VG.Impl.MlKem.X86_64.DecapsJ16 (jLen jblk)
open VG.Impl.MlKem.X86_64.DecapsJ8 (kJ)
open VG.Impl.MlKem.X86_64.Top16 (aP rP)
open DjF16 (JbWf jblk_ok zcE zcE_length)
open S8 (SqX Sq3 B0 laneS spA)

/-- A fact about the `n` bytes at `p`, kept by writes elsewhere. -/
structure Fact where
  p : Ptr
  n : Nat
  P : Mem → Addr → Prop
  keep : ∀ {rs : List Region} {m m' : Mem} {A : Addr}, Frame rs m m' → (∀ r ∈ rs, Region.Disjoint ⟨A, n⟩ r) → n ≤ 2 ^ 64 → P m A → P m' A

/-- Where a fact is about. -/
abbrev Fact.r (f : Fact) : Ptr × Nat := (f.p, f.n)

/-- The facts `fs` hold. -/
@[reducible] def Facts : List Fact → State → Prop
  | [], _ => True
  | f :: fs, s => f.P s.mem (pa s f.p) ∧ Facts fs s

theorem Facts.keep {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay rbs wbs s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) :
    ∀ {fs : List Fact}, (fs.map Fact.r).all (fun r => keepB (rbs ++ wbs) ws r.1 r.2) = true → Facts fs s → Facts fs s'
  | [], _, _ => trivial
  | f :: fs, hc, h => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hc
    refine ⟨?_, Facts.keep L hP hc.2 h.2⟩
    have hin : inB (rbs ++ wbs) f.p f.n = true := by
      have := hc.1; simp only [keepB, Bool.and_eq_true] at this; exact this.1.2
    obtain ⟨b, hb, hl⟩ := inB_spec hin
    have := L.small _ hb
    rw [hP.pa (keepB_cs hc.1)]
    exact f.keep hP.frame (L.fdisj hc.1) (by omega_using [hl, this]) h.1

/-- `n` bytes. -/
def fB (p : Ptr) (n : Nat) (v : List Byte) : Fact :=
  ⟨p, n, fun m A => bytesAt m A n = v, fun hf hd hn h => (VG.Proof.MlKem.bytesAt_frame hf hd hn).trans h⟩

/-- The state of a sponge. -/
def fH (o : Nat) (H : Spec.Sha3.State) : Fact :=
  ⟨sc o, 200, fun m A => stateAt m A = H, fun hf hd _ h => (S8.stateAt_frame hf hd).trans h⟩

/-- Keccak states squeezing `SampleNTT`'s seeds. -/
def fQ (k : Nat) (hk : k ≤ 4) (o : Nat) (B : Nat → List Byte) (n : Nat) (hn : n ≤ 3) : Fact :=
  ⟨sc o, 4384, fun m A => SqX k m A B n n, fun hf hd _ h => h.frame hk hn hf hd⟩

/-- The fourth state. -/
def fL (o : Nat) (X : Spec.Sha3.State) : Fact :=
  ⟨sc o, 4384, fun m A => laneS m A 3 = X, fun hf hd _ h => (S8.laneS_frame (by decide) hf hd).trans h⟩

/-- The seeds of entries `a, …, a + N - 1`. -/
def fS (ρ : List Byte) (k a N : Nat) : Fact :=
  ⟨sc 0, 34 * N, fun m A => ∀ i < N, bytesAt m (A + BitVec.ofNat 64 (34 * i)) 34 = sd4 ρ k a i, fun hf hd _ h i hi =>
    (VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega_using [hi]))) (by decide)).trans (h i hi)⟩

/-- Outputs of `PRF₂`. -/
def fP (o : Nat) (sg : List Byte) : Fact :=
  ⟨sc o, 4384, fun m A => PJ9 m A sg, fun hf hd _ h i hi k hk =>
    (VG.Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by simp only [Sample4.oBuf]; omega_using [hi, hk]))) (by decide)).trans (h i hi k hk)⟩

/-- The first `N` polynomials of the noise. -/
def fN (K : Kem16) (sg : List Byte) (N : Nat) : Fact :=
  ⟨sc K.oR, 512 * N, fun m A => ∀ i < N, PolyIsW 16 m (A + BitVec.ofNat 64 (512 * i)) (cbd sg i), fun hf hd _ h i hi =>
    polyIsW_frame true hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (show 512 * i + 512 ≤ 512 * N by omega_using [hi]))) (h i hi)⟩

/-- Nothing. -/
def fT : Fact := ⟨sc 0, 0, fun _ _ => True, fun _ _ _ h => h⟩

variable {K : Kem16}

/-- A function that samples `Â` while a sponge absorbs a message: its buffers and pointers, its contract, what it keeps
(`I`, for writes that pass `chk`), `ρ`, the message `E` of `len` bytes with its suffix, and the code that copies the
message's blocks three at a time. -/
structure Cx (K : Kem16) where
  rbs : List (Reg × Nat)
  wbs : List (Reg × Nat)
  regs : List Reg
  k : Contract isa
  I : State → State → Prop
  chk : List (Ptr × Nat) → Bool
  rho : State → List Byte
  E : State → List Byte
  len : Nat
  d : Byte
  blk : Nat → Prog isa

abbrev Cx.B (C : Cx K) : List (Reg × Nat) := C.rbs ++ C.wbs

/-- The taint check of code, from the pointers. -/
abbrev TOk (rs : List Reg) (c : Prog isa) : Prop := ∃ h, (taint.check (X86_64.Taint.ofRegs rs) c h).isSome = true

/-- What the pieces need of the function. -/
structure Cx.Ok (C : Cx K) : Prop where
  bs : ∀ b ∈ C.B, b.1 ∈ bases
  in0 : inB C.B (sc 0) 1 = true
  lay : ∀ {σ s}, C.k.pre σ → C.I σ s → Lay C.rbs C.wbs s
  step : ∀ {σ s s'}, C.k.pre σ → C.I σ s → ∀ {ws}, PPostB s s' ws → C.chk ws = true → C.I σ s'
  lrel : ∀ {σ₁ σ₂ x y}, C.k.pre σ₁ → C.k.pre σ₂ → C.k.pub σ₁ σ₂ → C.I σ₁ x → C.I σ₂ y → LRel C.rbs C.wbs x y
  rho_pub : ∀ {σ₁ σ₂}, C.k.pub σ₁ σ₂ → C.rho σ₁ = C.rho σ₂
  tr : ∀ {c}, TOk C.regs c → RelCT isa (LRel C.rbs C.wbs) c fun _ _ => True

/-- The message takes `3 nb` blocks, the last of them partial, which `blk` copies. -/
structure Cx.Msg (C : Cx K) : Prop where
  len : ∀ σ, (C.E σ).length = C.len
  part : 0 < C.len % 136 ∧ C.len % 136 < 135
  nb : 3 * Encaps.nb K.L = C.len / 136 + 1
  last : 272 < C.len - 408 * (Encaps.nb K.L - 1) ∧ C.len - 408 * (Encaps.nb K.L - 1) < 406 ∧ C.len < 408 * Encaps.nb K.L
  ok : ∀ {i}, i < Encaps.nb K.L → ∀ {σ s}, C.k.pre σ → C.I σ s → WP isa (C.blk i) s fun s' =>
    PPostB s s' [(sc (oHB (kJ K)), 408)] ∧ s'.gpr .r15 = s.gpr .r15 ∧ bytesAt s'.mem (pa s (sc (oHB (kJ K)))) 408 = hbE (C.E σ) i C.d
  tr : ∀ i < Encaps.nb K.L, TOk C.regs (C.blk i)

variable {C : Cx K}

/-- A piece that writes `ws` keeps the first `e` entries of `Â` and the facts about `rs`. -/
def kp (C : Cx K) (ws : List (Ptr × Nat)) (e : Nat) (rs : List (Ptr × Nat)) : Bool :=
  C.chk ws && (List.range e).all (fun i => keepB C.B ws (aP K i) 512) && rs.all fun r => keepB C.B ws r.1 r.2

/-- The first `e` entries of `Â`, and the facts `fs`. -/
structure St (C : Cx K) (σ : State) (e : Nat) (fs : List Fact) (s : State) : Prop where
  dc : C.I σ s
  m : MatB16 K.L.k K.oA (C.rho σ) e s
  f : Facts fs s

theorem St.next (W : C.Ok) {σ s s' : State} (hp : C.k.pre σ) {e e' : Nat} {fs fs' : List Fact} (h : St C σ e fs s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hc : kp C ws e (fs'.map Fact.r) = true) (hf : Facts fs' s)
    (hm : (∀ i < e, keepB C.B ws (aP K i) 512 = true) → MatB16 K.L.k K.oA (C.rho σ) e' s') : St C σ e' fs' s' := by
  simp only [kp, Bool.and_eq_true] at hc
  exact ⟨W.step hp h.dc hP hc.1.1, hm fun i hi => List.all_eq_true.1 hc.1.2 i (List.mem_range.2 hi), hf.keep (W.lay hp h.dc) hP hc.2⟩

/-- A piece that keeps `r15`. -/
theorem St.step (W : C.Ok) {σ s s' : State} (hp : C.k.pre σ) {e : Nat} {fs fs' : List Fact} (h : St C σ e fs s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (h15 : s'.gpr .r15 = s.gpr .r15) (hc : kp C ws e (fs'.map Fact.r) = true)
    (hf : Facts fs' s) : St C σ e fs' s' :=
  h.next W hp hP hc hf fun hA => ⟨by rw [h15]; exact h.m.r15, fun i hi f hi' => (W.lay hp h.dc).keepPoly16 hP (hA i hi) (h.m.mat i hi f hi')⟩

theorem St.add {σ s : State} {e : Nat} {fs : List Fact} (h : St C σ e fs s) {f : Fact} (hf : f.P s.mem (pa s f.p)) :
    St C σ e (f :: fs) s := ⟨h.dc, h.m, hf, h.f⟩

/-- A piece that takes `fs` with `e` entries to `fs'` with `e'`, and leaks only public values. -/
structure Pc (C : Cx K) (c : Prog isa) (e : Nat) (fs : State → List Fact) (e' : Nat) (fs' : State → List Fact) : Prop where
  ok : ∀ σ s, C.k.pre σ → St C σ e (fs σ) s → WP isa c s (St C σ e' (fs' σ))
  tr : RelCT isa (Rel2 C.k.pre C.k.pub fun σ s => St C σ e (fs σ) s) c fun _ _ => True

theorem Pc.seq {a b : Prog isa} {e e₁ e₂ : Nat} {fs fs₁ fs₂ : State → List Fact} (h₁ : Pc C a e fs e₁ fs₁) (h₂ : Pc C b e₁ fs₁ e₂ fs₂) :
    Pc C (.seq a b) e fs e₂ fs₂ :=
  ⟨fun σ s hp h => WP.seq (WP.mono (h₁.ok σ s hp h) fun s₁ h' => h₂.ok σ s₁ hp h'), RelCT.seq (relInv h₁.ok h₁.tr) h₂.tr⟩

theorem Pc.seqR {f : Nat → Prog isa} {e : Nat → Nat} {fs : Nat → State → List Fact} {n a : Nat}
    (h : ∀ k, a ≤ k → k < a + n → Pc C (f k) (e k) (fs k) (e (k + 1)) (fs (k + 1))) : Pc C (seqR f a n) (e a) (fs a) (e (a + n)) (fs (a + n)) :=
  ⟨fun σ s hp hs => seqR_ok (I := fun k s => St C σ (e k) (fs k σ) s) n a (fun k h₁ h₂ s hs => (h k h₁ h₂).ok σ s hp hs) s hs,
    RelCT.mono (seqR_tr (R := fun k => Rel2 C.k.pre C.k.pub fun σ s => St C σ (e k) (fs k σ) s) n a fun k h₁ h₂ => relInv (h k h₁ h₂).ok (h k h₁ h₂).tr)
      (fun _ _ h => h) fun _ _ _ => trivial⟩

section
variable (W : C.Ok)
include W

theorem tr_of {c : Prog isa} (h : RelCT isa (LRel C.rbs C.wbs) c fun _ _ => True) {e : Nat}
    {fs : State → List Fact} : RelCT isa (Rel2 C.k.pre C.k.pub fun σ s => St C σ e (fs σ) s) c fun _ _ => True :=
  rel2_of h fun _ _ _ _ p₁ p₂ pub h₁ h₂ => W.lrel p₁ p₂ pub h₁.dc h₂.dc

variable {e : Nat} {fs fs' : State → List Fact}

/-! ## The pieces -/

theorem copy_pc {dst src : Ptr} {n : Nat} {v : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (hsr : src.1 ≠ .rdi) (hd : dst.1 ∈ calleeSaved) (hc : copyChk C.B C.wbs dst src n = true)
    (t : TOk C.regs (copy dst src n)) (hv : ∀ σ s, St C σ e (fs σ) s → bytesAt s.mem (pa s src) n = v σ)
    (hk : ∀ σ, kp C [(dst, n)] e ((fs' σ).map Fact.r) = true) : Pc C (copy dst src n) e fs e fun σ => fB dst n (v σ) :: fs' σ :=
  ⟨fun σ s hp h => WP.mono (copy_okL (W.lay hp h.dc) hsr hc) fun s' ⟨hP, hb⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (by
        show bytesAt s'.mem (pa s' dst) n = v σ
        rw [hP.pa hd, hb]; exact hv σ s h),
    tr_of W (W.tr t)⟩

theorem hzero_pc (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (hin : inB C.wbs (sc (oHS (kJ K))) 200 = true) (t : TOk C.regs (.block (hzero (kJ K))))
    (hk : ∀ σ, kp C [(sc (oHS (kJ K)), 200)] e ((fs' σ).map Fact.r) = true) :
    Pc C (.block (hzero (kJ K))) e fs e fun σ => fH (oHS (kJ K)) (hstate (C.E σ) 0 C.d) :: fs' σ :=
  ⟨fun σ s hp h => WP.mono (EkF16.hzero16_ok (W.lay hp h.dc) hin) fun s' ⟨hP, hz⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (by
        show stateAt s'.mem (pa s' (sc (oHS (kJ K)))) = _
        rw [hP.pa rbx_cs, hz, HSponge.hstate_zero]),
    tr_of W (W.tr t)⟩

/-- The message's three blocks from `3 i`. -/
abbrev fJ (C : Cx K) (i : Nat) (σ : State) : Fact := fB (sc (oHB (kJ K))) 408 (hbE (C.E σ) i C.d)

/-- The sponge after `n` blocks. -/
abbrev fZ (C : Cx K) (n : Nat) (σ : State) : Fact := fH (oHS (kJ K)) (hstate (C.E σ) n C.d)

theorem blk_pc {i : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (M : C.Msg) (hi : i < nb K.L)
    (hk : ∀ σ, kp C [(sc (oHB (kJ K)), 408)] e ((fs' σ).map Fact.r) = true) : Pc C (C.blk i) e fs e fun σ => fJ C i σ :: fs' σ :=
  ⟨fun σ s hp h => WP.mono (M.ok hi hp h.dc) fun s' ⟨hP, h15, hb⟩ =>
      (h.step W hp hP h15 (hk σ) (hf σ s h.f)).add (by
        show bytesAt s'.mem (pa s' (sc (oHB (kJ K)))) 408 = _
        rw [hP.pa rbx_bases]; exact hb),
    tr_of W (W.tr (M.tr i hi))⟩

omit W in
theorem seedsN_ok {rbs wbs : List (Reg × Nat)} (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases) {N : Nat} (hc : ∀ k < N, seedsChk (rbs ++ wbs) wbs k = true)
    {ρ : List Byte} {n e : Nat} (he : e + N ≤ 256) {s : State} (L : Lay rbs wbs s)
    (hsb : bytesAt s.mem (pa s (sc oSB)) 32 = ρ) :
    WP isa (seqR (fun k => seedAt k ((e + k) / n) ((e + k) % n)) 0 N) s fun s' => PPost s s' [(sc 0, 34 * N)] ∧ SeedsIs ρ n e N s' := by
  have hw : ∀ w ∈ [(sc 0, 34 * N)], w.1.1 ∈ calleeSaved := fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact rbx_cs
  refine WP.mono (seqR_ok (I := fun k s' => PPost s s' [(sc 0, 34 * N)] ∧ SeedsIs ρ n e k s' ∧ Lay rbs wbs s') N 0
    (fun k _ hk s₁ ⟨hP, h, L₁⟩ => ?_) s ⟨Post.refl _ _, ⟨hsb, fun _ h => absurd h (Nat.not_lt_zero _)⟩, L⟩)
    fun s' ⟨hP, h, _⟩ => ⟨hP, by rwa [Nat.zero_add] at h⟩
  refine WP.mono (seed_step L₁ hcs (by omega_using [he, hk]) (hc k (by omega_using [hk])) h) fun s₂ ⟨hP₂, h₂⟩ =>
    ⟨PPost.trans hP (PPost.weaken hP₂ fun w hw' => ⟨_, List.mem_singleton_self _, ?_⟩) hw (fun _ h => h) fun _ h => h,
      h₂, L₁.post hP₂.b hcs⟩
  simp only [List.mem_append, List.mem_singleton] at hw'
  rcases hw' with rfl | rfl | rfl <;>
  · simp only [toR, pa, BitVec.add_zero]
    exact Offset.sub_base _ (by omega_using [hk])

theorem seeds_pc {a N : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ha : a + N ≤ 256) (hN : N ≤ 8) (hc : ∀ k < N, seedsChk C.B C.wbs k = true)
    (hij : ∀ k < N, (a + k) / K.L.k < 4 ∧ (a + k) % K.L.k < 4) (hsb : ∀ σ s, St C σ e (fs σ) s → bytesAt s.mem (pa s (sc oSB)) 32 = C.rho σ)
    (hk : ∀ σ, kp C [(sc 0, 34 * N)] e ((fs' σ).map Fact.r) = true) :
    Pc C (seqR (fun i => seedAt i ((a + i) / K.L.k) ((a + i) % K.L.k)) 0 N) e fs e fun σ => fS (C.rho σ) K.L.k a N :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (seedsN_ok W.bs hc ha (W.lay hp h.dc) (hsb σ s h)) fun s' ⟨hP, hS⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add fun i hi => ?_, ?_⟩
  · have := hS.seeds i hi
    rw [fS, pa, off_add, Nat.zero_add]; exact this
  · refine RelCT.mono (RelCT.exists_ (P := fun ρ => RQ C.rbs C.wbs ρ K.L.k a 0) (Q := fun _ _ => True) fun ρ =>
      RelCT.mono (seqR_tr (R := fun k => RQ C.rbs C.wbs ρ K.L.k a k) N 0 fun k _ hk =>
        seed_tr W.bs (by omega_using [ha, hk]) (by omega_using [hk, hN]) (hij k (by omega_using [hk])).1 (hij k (by omega_using [hk])).2
          (hc k (by omega_using [hk]))) (fun _ _ h => h) fun _ _ _ => trivial) ?_ fun _ _ _ => trivial
    rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    exact ⟨C.rho σ₁, W.lrel p₁ p₂ pub h₁.dc h₂.dc, ⟨hsb _ _ h₁, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨(hsb _ _ h₂).trans (W.rho_pub pub).symm, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

omit W in
/-- Four of the seeds. -/
theorem seeds4 {s : State} {ρ : List Byte} {k a N b : Nat} (h : (fS ρ k a N).P s.mem (pa s (sc 0))) (hN : b + 4 ≤ N) :
    ∀ j < 4, seed4 s.mem (pa s (sc (34 * b))) j = sd4 ρ k (a + b) j := fun j hj => by
  have := h (b + j) (by omega_using [hj, hN])
  rw [pa, off_add, Nat.zero_add] at this
  unfold seed4
  rw [pa, off_add, show 34 * b + 34 * j = 34 * (b + j) by omega_using [], this, sd4, sd4, Nat.add_assoc]

omit W in
theorem sd4_length {σ s : State} {a : Nat} (hsb : bytesAt s.mem (pa s (sc oSB)) 32 = C.rho σ) (n j : Nat) : (sd4 (C.rho σ) n a j).length = 34 := by
  simp only [← hsb, matSeed, List.length_append, bytesAt_length, List.length_cons, List.length_nil]

/-- The first three squeezes' start, of the seeds at `os`, of entries `a, …`. -/
theorem start_pc {os oa oz a : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ho : os < 2 ^ 31) (hc : s4_16Chk C.B C.wbs oa oz os = true)
    (hs : ∀ σ s, St C σ e (fs σ) s → ∀ j < 4, seed4 s.mem (pa s (sc os)) j = sd4 (C.rho σ) K.L.k a j)
    (hk : ∀ σ, kp C (halfW oa oz) e ((fs' σ).map Fact.r) = true) :
    Pc C (start16 os oa oz) e fs e fun σ => fQ 4 (by decide) oz (sd4 (C.rho σ) K.L.k a) 0 (by decide) :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (start16_ok ho (S4H16.of (W.lay hp h.dc) hc) (hs σ s h)) fun s' ⟨hP, q⟩ =>
      (h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add q, ?_⟩
  refine rel2_of (half_tr S8.start_fn rfl ho (P := (S4H16 oa oz · os)) (fun _ h => h) fun _ _ h hv _ k => s4_16Pre h hv k)
    fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => ?_
  have hl := W.lrel p₁ p₂ pub h₁.dc h₂.dc
  exact ⟨.of hl.1 hc, .of hl.2.1 hc, hl.eq (inS hc), hl.2.2.2, bytes136_eq (hs _ _ h₁) fun j hj => by rw [hs _ _ h₂ j hj, ← W.rho_pub pub]⟩

omit W in
/-- The sponge after three more blocks. -/
theorem spA_step (M : C.Msg) {σ s : State} {i : Nat} (hi : i < nb K.L)
    (h : (fZ C (3 * i) σ).P s.mem (pa s (sc (oHS (kJ K))))) (hb : (fJ C i σ).P s.mem (pa s (sc (oHB (kJ K))))) :
    spA s.mem (pa s (sc (oHS (kJ K)))) 3 = hstate (C.E σ) (3 * i + 3) C.d := by
  have hn := M.nb
  have hp : Partial (C.E σ) := by rw [Partial, M.len]; exact M.part
  have e : stateAt s.mem (pa s (sc (oHS (kJ K)))) = _ := h
  rw [spA, e, habs_congr _ 3 fun j hj => ?_]
  · exact habs_blk hp (by rw [M.len]; omega_using [hi, hn])
  · refine Eq.trans ?_ (EkF16.blocks16_eq (K := kJ K) (M.len σ) M.last hi hb hj)
    rw [pa, pa, off_add, off_add]
    exact congrArg (fun o => bytesAt s.mem (s.gpr .rbx + BitVec.ofNat 64 o) 136) (show (kJ K).oW + 6720 + (200 + 136 * j) = (kJ K).oW + (6920 + 136 * j) by omega_using [])

/-- The padded block of `G`'s input to the fourth state. -/
theorem gload_pc {o a : Nat} {g : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s)
    (hw : wrOk C.B C.wbs (sc o) 4384 = true) (hg : rdOk C.B (sc oG) 64 = true)
    (hd : sepB C.B (sc oG) 64 (sc o) 4384 = true) (t : TOk C.regs (.block (lea .rdi (sc o) ++ lea .r11 (sc oG) ++ Sample8.gload .rdi)))
    (hq : ∀ σ s, Facts (fs σ) s → SqX 4 s.mem (pa s (sc o)) (sd4 (C.rho σ) K.L.k a) 0 0)
    (hv : ∀ σ s, Facts (fs σ) s → bytesAt s.mem (pa s (sc oG)) 64 = g σ) (hk : ∀ σ, kp C [(sc o, 800)] e ((fs' σ).map Fact.r) = true) :
    Pc C (.block (lea .rdi (sc o) ++ lea .r11 (sc oG) ++ Sample8.gload .rdi)) e fs e
      fun σ => fQ 3 (by decide) o (sd4 (C.rho σ) K.L.k a) 0 (by decide) :: fL o (SH.Pg (g σ)) :: fs' σ := by
  refine ⟨fun σ s hp h => ?_, tr_of W (W.tr t)⟩
  simp only [wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hw hg
  have L₀ := W.lay hp h.dc
  have hoG : oG < 2 ^ 31 := by decide
  have G : WP isa (.block (lea .rdi (sc o) ++ lea .r11 (sc oG))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc o) ∧ s1.gpr .r11 = pa s (sc oG)) ∧ s1.mem = s.mem) ∧ Keep [.rdi, .r11] s s1 := by
    refine WP.keep _ ?_ (by rfl)
    unfold lea
    xrun [sx_ofNat hw.1.1, sx_ofNat hoG, List.cons_append, List.nil_append]
  refine WP.block_append_iff.mpr (WP.mono G fun s1 ⟨⟨⟨v1, v2⟩, hm⟩, k⟩ => ?_)
  refine WP.mono (S8.gload_ok (by decide) v1 (by rw [k.2.2]; exact L₀.cW hw.2 _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩) v2
    (by rw [k.2.1, k.2.2]; exact L₀.cR hg.2 _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)
    ((L₀.disj hd).sub_right (Region.sub_prefix (by decide)))) fun s' q => ?_
  have hf' := q.fr
  rw [hm] at hf'
  have hP : PPost s s' [(sc o, 800)] := post_of_keep (k.trans q.keep) (by decide) hf'
  have hl := q.l
  have hu := q.u
  rw [hm] at hl hu
  rw [hv σ s h.f] at hl
  refine ((h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (f := fL o (SH.Pg (g σ))) ?_).add ?_
  · show laneS s'.mem (pa s' (sc o)) 3 = _
    rw [hP.pa rbx_cs, hl]
  · show SqX 3 s'.mem (pa s' (sc o)) _ 0 0
    rw [hP.pa rbx_cs]
    exact (hq σ s h.f).three.perm (by decide) (by decide) hf' (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base _ (by decide) (by decide)) fun i hi k hk =>
      (hu i hi k hk).trans ((hq σ s h.f).three.lanes i hi k hk)

/-- What the three joint squeezes need of the facts. -/
structure SqF (C : Cx K) (k a b i : Nat) (σ s : State) : Prop where
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = C.rho σ
  a : SqX k s.mem (pa s (sc K.oW)) (sd4 (C.rho σ) K.L.k a) 0 0
  b : Sq3 s.mem (pa s (sc (K.oW + 8192))) (sd4 (C.rho σ) K.L.k b) 0
  z : (fZ C (3 * i) σ).P s.mem (pa s (sc (oHS (kJ K))))
  j : (fJ C i σ).P s.mem (pa s (sc (oHB (kJ K))))

/-- The squeezes of the groups' seeds, and the next three blocks. `g` is what the fourth state computes. -/
theorem squeeze_pc {k : Nat} {hk4 : k ≤ 4} {a b i : Nat} {g : State → Fact} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s)
    (M : C.Msg) (hi : i < nb K.L) (hc : sqjChk C.B C.wbs K.oW (oHS (kJ K)) = true)
    (hq : ∀ σ s, Facts (fs σ) s → SqF C k a b i σ s)
    (hg : ∀ σ s s', Facts (fs σ) s → B0 s'.mem (pa s' (sc K.oW)) (laneS s.mem (pa s (sc K.oW)) 3) → (g σ).P s'.mem (pa s' (g σ).p))
    (hk : ∀ σ, kp C (sqjW K.oW (oHS (kJ K))) e ((fs' σ).map Fact.r) = true) :
    Pc C (squeezeJ16 K.oW (oHS (kJ K))) e fs e fun σ => fQ k hk4 K.oW (sd4 (C.rho σ) K.L.k a) 3 (by decide) ::
      fQ 3 (by decide) (K.oW + 8192) (sd4 (C.rho σ) K.L.k b) 3 (by decide) :: fZ C (3 * i + 3) σ :: g σ :: fs' σ := by
  refine ⟨fun σ s hp h => ?_, ?_⟩
  · have q := hq σ s h.f
    refine WP.mono (squeezeJ16_ok hk4 (SqJ.of (W.lay hp h.dc) hc) (sd4_length q.sb _) (sd4_length q.sb _) q.a q.b) fun s' ⟨hP, ⟨qa, qb⟩, b0, hs⟩ => ?_
    exact ((((h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (hg σ s s' h.f b0)).add (f := fZ C (3 * i + 3) σ)
      (hs.trans (spA_step M hi q.z q.j))).add (f := fQ 3 _ (K.oW + 8192) _ 3 _) qb).add (f := fQ k hk4 K.oW _ 3 _) qa
  · refine RelCT.mono (RelCT.exists_ (P := fun (B : {B : (Nat → List Byte) × (Nat → List Byte) // (∀ j, (B.1 j).length = 34) ∧ ∀ j, (B.2 j).length = 34}) (x y : State) =>
        (SqJ K.oW (oHS (kJ K)) x ∧ SqX k x.mem (pa x (sc K.oW)) B.1.1 0 0 ∧ Sq3 x.mem (pa x (sc (K.oW + 8192))) B.1.2 0) ∧
        (SqJ K.oW (oHS (kJ K)) y ∧ SqX k y.mem (pa y (sc K.oW)) B.1.1 0 0 ∧ Sq3 y.mem (pa y (sc (K.oW + 8192))) B.1.2 0) ∧
        x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) (Q := fun _ _ => True) fun B => squeezeJ16_tr hk4 B.2.1 B.2.2) ?_ fun _ _ _ => trivial
    rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    have hl := W.lrel p₁ p₂ pub h₁.dc h₂.dc
    have q₁ := hq _ _ h₁.f
    have q₂ := hq _ _ h₂.f
    have hr : C.rho σ₂ = C.rho σ₁ := (W.rho_pub pub).symm
    have a₂ := q₂.a
    have b₂ := q₂.b
    rw [hr] at a₂ b₂
    exact ⟨⟨(_, _), sd4_length q₁.sb _, sd4_length q₁.sb _⟩, ⟨.of hl.1 hc, q₁.a, q₁.b⟩, ⟨.of hl.2.1 hc, a₂, b₂⟩, hl.eq (p := sc 0) (l := 1) W.in0, hl.2.2.2⟩

/-- What the sampling of the squeezed seeds needs of the facts. -/
structure FnF (C : Cx K) (k oz os e : Nat) (σ s : State) : Prop where
  h : ∀ j < 4, seed4 s.mem (pa s (sc os)) j = sd4 (C.rho σ) K.L.k e j
  q : SqX k s.mem (pa s (sc oz)) (sd4 (C.rho σ) K.L.k e) 3 3

/-- Three entries. -/
theorem fin3_pc {cm : Bool} {oa oz os : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ho : os < 2 ^ 31) (hoa : oa = K.oA + 512 * e) (hc : s4_16Chk C.B C.wbs oa oz os = true)
    (hq : ∀ σ s, Facts (fs σ) s → FnF C 3 oz os e σ s) (hk : ∀ σ, kp C (halfW oa oz) e ((fs' σ).map Fact.r) = true) :
    Pc C (fin3At os oa oz cm) e fs (e + 3) fs' := by
  subst hoa
  refine ⟨fun σ s hp h => WP.mono (fin3At_ok ho (S4H16.of (W.lay hp h.dc) hc) (hq σ s h.f).h (hq σ s h.f).q) fun s' hP =>
    h.next W hp hP.b (hk σ) (hf σ s h.f) fun kA => EkF16.MatB16.three (K := K) h.m (W.lay hp h.dc) hP.b kA hP.r15 hP.res, ?_⟩
  refine RelCT.mono (RelCT.exists_ (P := fun (B : Nat → List Byte) (x y : State) => _) (Q := fun _ _ => True) fun B => fin3At_tr ho (B := B)) ?_ fun _ _ _ => trivial
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  have hl := W.lrel p₁ p₂ pub h₁.dc h₂.dc
  have q₁ := hq _ _ h₁.f
  have q₂ := hq _ _ h₂.f
  have hr : C.rho σ₂ = C.rho σ₁ := (W.rho_pub pub).symm
  have a₂ := q₂.q
  have b₂ := q₂.h
  rw [hr] at a₂ b₂
  exact ⟨_, ⟨.of hl.1 hc, q₁.h, q₁.q⟩, ⟨.of hl.2.1 hc, b₂, a₂⟩, hl.eq (p := sc 0) (l := 1) W.in0, hl.2.2.2⟩

/-- Four entries. -/
theorem fin4_pc {cm : Bool} {oa oz os : Nat} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (ho : os < 2 ^ 31) (hoa : oa = K.oA + 512 * e) (hc : s4_16Chk C.B C.wbs oa oz os = true)
    (hsb : ∀ σ s, Facts (fs σ) s → bytesAt s.mem (pa s (sc oSB)) 32 = C.rho σ)
    (hq : ∀ σ s, Facts (fs σ) s → FnF C 4 oz os e σ s) (hk : ∀ σ, kp C (halfW oa oz) e ((fs' σ).map Fact.r) = true) :
    Pc C (fin16 os oa oz cm) e fs (e + 4) fs' := by
  subst hoa
  refine ⟨fun σ s hp h => WP.mono (fin16_ok ho (S4H16.of (W.lay hp h.dc) hc) (hq σ s h.f).h (hq σ s h.f).q) fun s' hP =>
    h.next W hp hP.b (hk σ) (hf σ s h.f) fun kA => ?_, ?_⟩
  · have H := Half.of hP (hq σ s h.f).h
    refine MatB16.four h.m (hsb σ s h.f) (W.lay hp h.dc) hP.b kA (by rw [hsb σ s h.f]; exact H.r15) fun t ht f hf' => ?_
    rw [hsb σ s h.f] at hf'
    have := H.res t ht f hf'
    rwa [hP.b.pa rbx_bases] at this
  · refine RelCT.mono (RelCT.exists_ (P := fun (B : Nat → List Byte) (x y : State) => _) (Q := fun _ _ => True) fun B => fin16_tr ho (B := B)) ?_ fun _ _ _ => trivial
    rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
    have hl := W.lrel p₁ p₂ pub h₁.dc h₂.dc
    have q₁ := hq _ _ h₁.f
    have q₂ := hq _ _ h₂.f
    have hr : C.rho σ₂ = C.rho σ₁ := (W.rho_pub pub).symm
    have a₂ := q₂.q
    have b₂ := q₂.h
    rw [hr] at a₂ b₂
    exact ⟨_, ⟨.of hl.1 hc, q₁.h, q₁.q⟩, ⟨.of hl.2.1 hc, b₂, a₂⟩, hl.eq (p := sc 0) (l := 1) W.in0, hl.2.2.2⟩

/-- What a sampler that also absorbs three blocks needs of the facts. -/
structure FzF (C : Cx K) (i : Nat) (σ s : State) : Prop where
  z : (fZ C (3 * i) σ).P s.mem (pa s (sc (oHS (kJ K))))
  j : (fJ C i σ).P s.mem (pa s (sc (oHB (kJ K))))

omit W in
theorem oHS_pa (s : State) : pa s (sc (kJ K).oW) + BitVec.ofNat 64 Sample4.oHS = pa s (sc (oHS (kJ K))) := off_add _ _ _

/-- The last three entries, and the next three blocks, with seeds that depend only on `ρ`. -/
theorem row_pc {n : String} {b : Prog isa} {i : Nat} {B : List Byte → Nat → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s)
    (M : C.Msg) (hB : BatchHOk16 b) (hi : i < nb K.L)
    (hc : s4_16Chk C.B C.wbs (K.oA + 512 * e) (kJ K).oW = true) (hq : ∀ σ s, Facts (fs σ) s → FzF C i σ s)
    (hs : ∀ σ s, Facts (fs σ) s → ∀ j < 4, seed4 s.mem (pa s (sc 0)) j = B (C.rho σ) j) (h3 : ∀ ρ, ∀ j < 3, B ρ j = sd4 ρ K.L.k e j)
    (hk : ∀ σ, kp C (halfW (K.oA + 512 * e) (kJ K).oW) e ((fs' σ).map Fact.r) = true) :
    Pc C (Encaps.sampleHAt n b (aP K e) (sc (kJ K).oW)) e fs (e + 3) fun σ => fZ C (3 * i + 3) σ :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (sampleHAtM16_ok hB (Nat.le_refl 3) (SHH16.of (W.lay hp h.dc) hc)) fun s' hP => ?_, ?_⟩
  · have hsd : ∀ j < 3, seed4 s.mem (pa s (sc 0)) j = sd4 (C.rho σ) K.L.k e j := fun j hj => (hs σ s h.f j (Nat.lt_succ_of_lt hj)).trans (h3 _ j hj)
    refine (h.next W hp hP.b (hk σ) (hf σ s h.f) fun kA => EkF16.MatB16.three (K := K) h.m (W.lay hp h.dc) hP.b kA ?_ fun t ht f hf' => ?_).add
      (f := fZ C (3 * i + 3) σ) ?_
    · rw [hP.r15, all3_16, range_all_congr fun k hk => congrArg (fun B => (sampleNTT minIterations B).isSome) (hsd k hk)]
    · have := hP.res t ht f (by rw [hsd t ht]; exact hf')
      rwa [poly4W, pBytes_true, pa, off_add] at this
    · show stateAt s'.mem (pa s' (sc (oHS (kJ K)))) = _
      have e1 := hP.hs
      rw [oHS_pa] at e1
      rw [hP.b.pa rbx_bases, e1, ← spA_step M hi (hq σ s h.f).z (hq σ s h.f).j, spA]
      refine habs_congr _ 3 fun j _ => ?_
      rw [pa, pa, off_add, off_add]
      exact congrArg (fun o => bytesAt s.mem (s.gpr .rbx + BitVec.ofNat 64 o) 136)
        (show (kJ K).oW + (6920 + 136 * j) = (kJ K).oW + 6720 + (200 + 136 * j) by omega_using [])
  · refine rel2_of (sampleHAtM16_tr hB) fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => ?_
    have hl := W.lrel p₁ p₂ pub h₁.dc h₂.dc
    exact ⟨.of hl.1 hc, .of hl.2.1 hc, hl.eq (inS hc), hl.2.2.2, bytes136_eq (hs _ _ h₁.f) fun j hj => by rw [hs _ _ h₂.f j hj, ← W.rho_pub pub]⟩

/-- The outputs of `PRF₂`, and the last three blocks. -/
theorem prfJ_pc {i : Nat} {sg : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (M : C.Msg) (hi : i < nb K.L) (hc : s4_16Chk C.B C.wbs K.oR (kJ K).oW = true)
    (hq : ∀ σ s, Facts (fs σ) s → FzF C i σ s)
    (hs : ∀ σ s, Facts (fs σ) s → bytesAt s.mem (pa s (sc ((kJ K).oW + Sample4.oPJ))) 32 = sg σ)
    (hk : ∀ σ, kp C (halfW K.oR (kJ K).oW) e ((fs' σ).map Fact.r) = true) :
    Pc C (prfJAt K.oR (kJ K).oW) e fs e fun σ => fP (kJ K).oW (sg σ) :: fZ C (3 * i + 3) σ :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (prfJAt_ok (S4H16.of (W.lay hp h.dc) hc)) fun s' ⟨hP, hz, hp9⟩ => ?_, ?_⟩
  · rw [oHS_pa, oHS_pa, spA_step M hi (hq σ s h.f).z (hq σ s h.f).j] at hz
    have e1 : bytesAt s.mem (pa s (sc (kJ K).oW) + BitVec.ofNat 64 Sample4.oPJ) 32 = sg σ := by
      rw [pa, off_add]; exact hs σ s h.f
    rw [e1] at hp9
    exact ((h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) (hf σ s h.f)).add (f := fZ C (3 * i + 3) σ) hz).add (f := fP (kJ K).oW _) hp9
  · refine rel2_of prfJAt_tr fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => ?_
    have hl := W.lrel p₁ p₂ pub h₁.dc h₂.dc
    exact ⟨.of hl.1 hc, .of hl.2.1 hc, hl.eq (inS hc), hl.2.2.2⟩

/-- Polynomial `N` of the noise. -/
theorem cbd_pc {A : Arith} {N : Nat} {sg : State → List Byte} (hf : ∀ σ s, Facts (fs σ) s → Facts (fs' σ) s) (hA : ArithOk A) (hN : N < 9)
    (hc : twoChk C.B C.wbs (sc ((kJ K).oW + (Sample4.oBuf + 504 * (N % 3) + 168 * (N / 3)))) 128 (rP K N) 512 = true)
    (hp9 : ∀ σ s, Facts (fs σ) s → (fP (kJ K).oW (sg σ)).P s.mem (pa s (sc (kJ K).oW)))
    (hn : ∀ σ s, Facts (fs σ) s → (fN K (sg σ) N).P s.mem (pa s (sc K.oR)))
    (hk : ∀ σ, kp C [(rP K N, 512)] e ((fN K (sg σ) N :: fs' σ).map Fact.r) = true) :
    Pc C (DecapsJ8.cbdJ K A N) e fs e fun σ => fN K (sg σ) (N + 1) :: fs' σ := by
  refine ⟨fun σ s hp h => WP.mono (cbd2_16At_okL hA (W.lay hp h.dc) rbx_na hc) fun s' ⟨hP, hc'⟩ => ?_, tr_of W (cbd2_16At_trL hA rbx_na hc)⟩
  have h' := h.step W hp hP.b (hP.cs .r15 (by decide)) (hk σ) ⟨hn σ s h.f, hf σ s h.f⟩
  refine ⟨h'.dc, h'.m, fun i hi => ?_, h'.f.2⟩
  rcases (by omega_using [hi] : i < N ∨ i = N) with hi | rfl
  · exact h'.f.1 i hi
  · have e1 := hp9 σ s h.f (i / 3) (by omega_using [hN]) (i % 3) (Nat.mod_lt _ (by decide))
    rw [pa, off_add, Nat.div_add_mod] at e1
    rw [pa, e1] at hc'
    show PolyIsW 16 s'.mem (pa s' (sc K.oR) + BitVec.ofNat 64 (512 * i)) _
    rw [hP.pa rbx_cs, pa, off_add]
    exact hc'

end

theorem Pc.pre {c : Prog isa} {e e' : Nat} {fs gs fs' : State → List Fact} (h : Pc C c e gs e' fs') (hf : ∀ σ s, Facts (fs σ) s → Facts (gs σ) s) :
    Pc C c e fs e' fs' :=
  ⟨fun σ s hp h' => h.ok σ s hp ⟨h'.dc, h'.m, hf σ s h'.f⟩, RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ =>
    ⟨σ₁, σ₂, p₁, p₂, pub, ⟨h₁.dc, h₁.m, hf _ _ h₁.f⟩, ⟨h₂.dc, h₂.m, hf _ _ h₂.f⟩⟩) fun _ _ h => h⟩

theorem Pc.post {c : Prog isa} {e e' : Nat} {fs gs fs' : State → List Fact} (h : Pc C c e fs e' gs) (hf : ∀ σ s, Facts (gs σ) s → Facts (fs' σ) s) :
    Pc C c e fs e' fs' :=
  ⟨fun σ s hp h' => WP.mono (h.ok σ s hp h') fun _ h => ⟨h.dc, h.m, hf _ _ h.f⟩, h.tr⟩

/-! ## The layout -/

section
variable (C : Cx K)

abbrev qM : Ptr × Nat := (sc oM, 32)
abbrev qR : Ptr × Nat := (sc oSB, 32)
abbrev qG : Ptr × Nat := (sc oG, 64)
abbrev qS (N : Nat) : Ptr × Nat := (sc 0, 34 * N)
abbrev qD : Ptr × Nat := (sc 102, 34)
abbrev qZ (K : Kem16) : Ptr × Nat := (sc (oHS (kJ K)), 200)
abbrev qJ (K : Kem16) : Ptr × Nat := (sc (oHB (kJ K)), 408)
abbrev qA (K : Kem16) : Ptr × Nat := (sc K.oW, 4384)
abbrev qB (K : Kem16) : Ptr × Nat := (sc (K.oW + 8192), 4384)

/-- A copy. -/
structure CpWf (dst src : Ptr) (n e : Nat) (rs : List (Ptr × Nat)) : Prop where
  c : copyChk C.B C.wbs dst src n = true
  t : TOk C.regs (copy dst src n)
  k : kp C [(dst, n)] e rs = true

/-- A call of a function of half of eight seeds. -/
structure HfWf (oa oz os e : Nat) (rs : List (Ptr × Nat)) : Prop where
  c : s4_16Chk C.B C.wbs oa oz os = true
  k : kp C (halfW oa oz) e rs = true

/-- What every function with eight Keccak states needs of the layout. -/
structure S8Wf : Prop where
  sd : ∀ k < 8, seedsChk C.B C.wbs k = true
  qc : sqjChk C.B C.wbs K.oW (oHS (kJ K)) = true
  zi : inB C.wbs (sc (oHS (kJ K))) 200 = true
  zt : TOk C.regs (.block (hzero (kJ K)))

/-- What `seven K e`, keeping `qs`, needs of the layout. -/
structure SvWf (e : Nat) (qs : List (Ptr × Nat)) : Prop where
  s : kp C [qS 8] e (qJ K :: qZ K :: qR :: qs) = true
  a : HfWf C (K.oA + 512 * e) K.oW 0 e (qS 8 :: qJ K :: qZ K :: qR :: qs)
  b : HfWf C (K.oA + 512 * (e + 4)) (K.oW + 8192) 136 e (qA K :: qS 8 :: qJ K :: qZ K :: qR :: qs)
  qk : kp C (sqjW K.oW (oHS (kJ K))) e (qS 8 :: qR :: qs) = true
  x : kp C (halfW (K.oA + 512 * e) K.oW) e (qB K :: qS 8 :: qZ K :: qR :: qs) = true
  y : kp C (halfW (K.oA + 512 * (e + 4)) (K.oW + 8192)) (e + 4) (qD :: qZ K :: qR :: qs) = true

/-- What `three K n b e`, keeping `qs`, needs of the layout. -/
structure ThWf (e : Nat) (qs : List (Ptr × Nat)) : Prop where
  s : kp C [qS 3] e (qD :: qJ K :: qZ K :: qR :: qs) = true
  w : HfWf C (K.oA + 512 * e) (kJ K).oW 0 e (qD :: qR :: qs)

end

/-! ## Entries of the matrix -/

theorem ij_of (hk : K.L.k = 3 ∨ K.L.k = 4) {a N : Nat} (h : a + N ≤ 4 * K.L.k) : ∀ k < N, (a + k) / K.L.k < 4 ∧ (a + k) % K.L.k < 4 := fun k hN => by
  rcases hk with e | e <;> rw [e] at h ⊢ <;> omega_using [h, hN]

/-- `ρ`. -/
abbrev fR (C : Cx K) (σ : State) : Fact := fB (sc oSB) 32 (C.rho σ)
/-- The seed of the fourth state, which another entry's leaves. -/
abbrev fD (C : Cx K) (a : Nat) (σ : State) : Fact := fB (sc 102) 34 (sd4 (C.rho σ) K.L.k a 3)

theorem fD_of {σ s : State} {a N : Nat} (hN : 3 < N) (h : (fS (C.rho σ) K.L.k a N).P s.mem (pa s (sc 0))) :
    (fD C a σ).P s.mem (pa s (sc 102)) := by
  have := h 3 hN
  rwa [pa, off_add] at this

section
variable (W : C.Ok) (M : C.Msg) (F : S8Wf C) (hk : K.L.k = 3 ∨ K.L.k = 4) {gs : State → List Fact} {qs : List (Ptr × Nat)} (hg : ∀ σ, (gs σ).map Fact.r = qs)
include W M hk hg

include F in
theorem seven_pc {cm : Bool} {e i : Nat} (he : e + 8 ≤ 4 * K.L.k) (hi : i < nb K.L) (S : SvWf C e qs) : Pc C (DecapsJ8.seven K e cm)
    e (fun σ => fJ C i σ :: fZ C (3 * i) σ :: fR C σ :: gs σ) (e + 7) fun σ => fD C e σ :: fZ C (3 * i + 3) σ :: fR C σ :: gs σ := by
  have h16 : e + 8 ≤ 256 := by rcases hk with h | h <;> rw [h] at he <;> omega_using [he]
  unfold DecapsJ8.seven
  refine .seq (seeds_pc W (a := e) (N := 8) (fun _ _ h => h) h16 (by decide) F.sd (ij_of hk he) (fun _ _ h => h.f.2.2.1)
    (fun σ => by have h := S.s; rw [← hg σ] at h; exact h)) ?_
  refine .seq (start_pc W (a := e) (fun _ _ h => h) (by decide) S.a.c (fun _ _ h => seeds4 (b := 0) h.f.1 (by decide))
    (fun σ => by have h := S.a.k; rw [← hg σ] at h; exact h)) ?_
  refine .seq (start_pc W (a := e + 4) (fun _ _ h => h) (by decide) S.b.c (fun _ _ h => seeds4 (b := 4) h.f.2.1 (by decide))
    (fun σ => by have h := S.b.k; rw [← hg σ] at h; exact h)) ?_
  refine .seq (squeeze_pc W (k := 4) (hk4 := by decide) (a := e) (b := e + 4) (i := i) (fs' := fun σ => fS (C.rho σ) K.L.k e 8 :: fR C σ :: gs σ)
    (g := fun _ => fT) (fun _ _ h => ⟨h.2.2.1, h.2.2.2.2.2⟩) M hi F.qc
    (fun _ _ h => ⟨h.2.2.2.2.2.1, h.2.1, h.1.three, h.2.2.2.2.1, h.2.2.2.1⟩) (fun _ _ _ _ _ => trivial)
    (fun σ => by have h := S.qk; rw [← hg σ] at h; exact h)) ?_
  refine .seq (fin4_pc W (e := e) (fs' := fun σ => fQ 3 (by decide) (K.oW + 8192) (sd4 (C.rho σ) K.L.k (e + 4)) 3 (by decide) ::
      fS (C.rho σ) K.L.k e 8 :: fZ C (3 * i + 3) σ :: fR C σ :: gs σ)
    (fun _ _ h => ⟨h.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2⟩) (by decide) rfl S.a.c (fun _ _ h => h.2.2.2.2.2.1)
    (fun _ _ h => ⟨seeds4 (b := 0) h.2.2.2.2.1 (by decide), h.1⟩)
    (fun σ => by have h := S.x; rw [← hg σ] at h; exact h)) ?_
  exact fin3_pc W (e := e + 4) (fun _ _ h => ⟨fD_of (by decide) h.2.1, h.2.2⟩) (by decide) rfl S.b.c
    (fun _ _ h => ⟨seeds4 (b := 4) h.2.1 (by decide), h.1⟩)
    (fun σ => by have h := S.y; rw [← hg σ] at h; exact h)

include F in
theorem three_pc {n : String} {b : Prog isa} (hB : BatchHOk16 b) {e i a : Nat} (he : e + 3 ≤ K.L.k * K.L.k) (hi : i < nb K.L) (S : ThWf C e qs) :
    Pc C (DecapsJ8.three K n b e) e (fun σ => fJ C i σ :: fD C a σ :: fZ C (3 * i) σ :: fR C σ :: gs σ)
      (e + 3) fun σ => fD C a σ :: fZ C (3 * i + 3) σ :: fR C σ :: gs σ := by
  have h4 : e + 3 ≤ 4 * K.L.k := by rcases hk with h | h <;> rw [h] at he ⊢ <;> omega_using [he]
  have h := row_pc W (n := n) (i := i) (e := e) (B := fun ρ j => if j < 3 then sd4 ρ K.L.k e j else sd4 ρ K.L.k a 3)
    (fs := fun σ => fS (C.rho σ) K.L.k e 3 :: fD C a σ :: fJ C i σ :: fZ C (3 * i) σ :: fR C σ :: gs σ)
    (fs' := fun σ => fD C a σ :: fR C σ :: gs σ)
    (fun _ _ h => ⟨h.2.1, h.2.2.2.2⟩) M hB hi S.w.c (fun _ _ h => ⟨h.2.2.2.1, h.2.2.1⟩) (fun σ s h j hj => ?_)
    (fun ρ j hj => ifp hj _ _) (fun σ => by have h := S.w.k; rw [← hg σ] at h; exact h)
  · unfold DecapsJ8.three
    exact .seq (seeds_pc W (a := e) (N := 3) (fs' := fun σ => fD C a σ :: fJ C i σ :: fZ C (3 * i) σ :: fR C σ :: gs σ)
      (fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩) (by rcases hk with h | h <;> rw [h] at h4 <;> omega_using [h4]) (by decide)
      (fun k hk => F.sd k (by omega_using [hk])) (ij_of hk h4) (fun _ _ h => h.f.2.2.2.1) (fun σ => by have h := S.s; rw [← hg σ] at h; exact h)) 
      (Pc.post h fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩)
  · rcases (by omega_using [hj] : j < 3 ∨ j = 3) with hj | rfl
    · rw [ifp hj]
      exact h.1 j hj
    · have : bytesAt s.mem (pa s (sc 102)) 34 = _ := h.2.1
      rw [ifn (by decide)]
      show bytesAt s.mem (pa s (sc 0) + BitVec.ofNat 64 102) 34 = _
      rw [pa, off_add]; exact this

end
/-! ## Decapsulation's layout -/

/-- Decapsulation, whose sponge absorbs `z ‖ c`. -/
abbrev dcx (K : Kem16) : Cx K where
  rbs := dcR K.L
  wbs := dcW K.L
  regs := [.rbx, .rbp, .r12, .r14]
  k := decapsK K.L
  I := DC K.L
  chk := dcChk K.L
  rho σ := Enc.rhoE K.L (dcEk K.L σ)
  E := zcE K.L
  len := jLen K
  d := BitVec.ofNat 8 0x1f
  blk := jblk (kJ K)

theorem dcx_ok (W : DcWfB K.L oCT16) (hb : inB (dcB K.L) (.rbp, 0) 1 = true) : (dcx K).Ok where
  bs := dcB_bases K.L
  in0 := W.inBs.1
  lay hp h := h.lay W hp
  step hp h _ hP hc := h.step W hp hP hc
  lrel := dc_lrel W
  rho_pub := rho_pub
  tr := fun ⟨_, t⟩ => taintRel [.rbx, .rbp, .r12, .r14] (fun _ _ h =>
    fa4 (h.eq (p := sc 0) (l := 1) W.inBs.1) (h.eq (p := (.rbp, 0)) (l := 1) hb)
      (h.eq (p := (.r12, 0)) (l := 1) W.inBs.2.1) (h.eq (p := (.r14, 0)) (l := 1) W.inBs.2.2)) t

theorem dcx_msg (F : JbWf (kJ K)) (W : DcWfB K.L oCT16) (T : ∀ i < nb K.L, TOk (dcx K).regs (jblk (kJ K) i)) : (dcx K).Msg where
  len := zcE_length K.L
  part := F.part
  nb := F.nbJ
  last := F.last
  ok hi _ _ hp h := jblk_ok F hi (h.lay W hp) h
  tr := T

section
variable (K)

/-- What `first` needs of the layout. -/
structure FstWf : Prop where
  j : kp (dcx K) [qJ K] 0 [qZ K, qR, qM] = true
  s : kp (dcx K) [qS 8] 0 [qJ K, qZ K, qR, qM] = true
  a : HfWf (dcx K) K.oA K.oW 0 0 [qS 8, qJ K, qZ K, qR, qM]
  b : HfWf (dcx K) (K.oA + 1536) (K.oW + 8192) 102 0 [qA K, qS 8, qJ K, qZ K, qR, qM]
  g₁ : CpWf (dcx K) (sc oG) (sc oM) 32 0 [qB K, qA K, qS 8, qJ K, qZ K, qR, qM]
  g₂ : CpWf (dcx K) (sc (oG + 32)) (.rbp, 768 * K.L.k + 32) 32 0 [(sc oG, 32), qB K, qA K, qS 8, qJ K, qZ K, qR, qM]
  gw : wrOk (dcB K.L) (dcW K.L) (sc K.oW) 4384 = true
  gr : rdOk (dcB K.L) (sc oG) 64 = true
  gd : sepB (dcB K.L) (sc oG) 64 (sc K.oW) 4384 = true
  gt : TOk (dcx K).regs (.block (lea .rdi (sc K.oW) ++ lea .r11 (sc oG) ++ Sample8.gload .rdi))
  gk : kp (dcx K) [(sc K.oW, 800)] 0 [qB K, qS 8, qJ K, qZ K, qR, qM] = true
  qk : kp (dcx K) (sqjW K.oW (oHS (kJ K))) 0 [qS 8, qR, qM] = true
  kr : CpWf (dcx K) (sc oG) (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64 0 [qA K, qB K, qZ K, qS 8, qR, qM]
  x : kp (dcx K) (halfW K.oA K.oW) 0 [qB K, qS 8, qG, qZ K, qR, qM] = true
  y : kp (dcx K) (halfW (K.oA + 1536) (K.oW + 8192)) 3 [qD, qZ K, qR, qG, qM] = true

/-- What `second` needs of the layout. -/
structure SndWf : Prop where
  j : kp (dcx K) [qJ K] 6 [qZ K, qR, qG, qM] = true
  v : SvWf (dcx K) 6 [qG, qM]

/-- The polynomials of the noise. -/
def cbChk (N : Nat) : Bool :=
  twoChk (dcB K.L) (dcW K.L) (sc ((kJ K).oW + (Sample4.oBuf + 504 * (N % 3) + 168 * (N / 3)))) 128 (rP K N) 512 &&
    kp (dcx K) [(rP K N, 512)] (K.L.k * K.L.k) [(sc K.oR, 512 * N), (sc (kJ K).oW, 4384), (sc oKB, 32), qG, qM]

/-- What the decapsulation with eight states needs of the layout, evaluated for each parameter set. -/
structure D8Wf : Prop extends Decaps16.Dc16Wf K where
  rb : inB (dcB K.L) (.rbp, 0) 1 = true
  jb : JbWf (kJ K)
  nk : nb K.L = K.L.k
  s8 : S8Wf (dcx K)
  r : CpWf (dcx K) (sc oSB) (.rbp, 384 * K.L.k + 384 * K.L.k) 32 0 [qM]
  zk : kp (dcx K) [qZ K] 0 [qR, qM] = true
  f : FstWf K
  -- the last row
  wj : kp (dcx K) [qJ K] (K.L.k * K.L.k - 3) [qD, qZ K, qR, qG, qM] = true
  w : ThWf (dcx K) (K.L.k * K.L.k - 3) [qG, qM]
  -- the noise
  nj : kp (dcx K) [qJ K] (K.L.k * K.L.k) [qZ K, qG, qM] = true
  nc : CpWf (dcx K) (sc ((kJ K).oW + Sample4.oPJ)) (sc (oG + 32)) 32 (K.L.k * K.L.k) [qJ K, qZ K, qG, qM]
  np : HfWf (dcx K) K.oR (kJ K).oW 0 (K.L.k * K.L.k) [qG, qM]
  nb' : CpWf (dcx K) (sc oKB) (sc (oHS (kJ K))) 32 (K.L.k * K.L.k) [(sc (kJ K).oW, 4384), qG, qM]
  cb : ∀ N < 2 * K.L.k + 1, cbChk K N = true
  fl : kp (dcx K) [] (K.L.k * K.L.k) [(sc K.oR, 512 * (2 * K.L.k + 1)), (sc (kJ K).oW, 4384), (sc oKB, 32), qG, qM] = true

end


/-! ## The matrix and the noise -/

/-- `m'`, `ρ` and `(K', r')`. -/
abbrev fM (K : Kem16) (σ : State) : Fact := fB (sc oM) 32 (dcM' K.L σ)
abbrev fG (K : Kem16) (σ : State) : Fact := fB (sc oG) 64 ((dcG K.L σ).1 ++ (dcG K.L σ).2)
/-- `m' ‖ h`. -/
abbrev gE (K : Kem16) (σ : State) : List Byte := dcM' K.L σ ++ KPke.dkH K.L.p (dcDk K.L σ)

theorem dkH_length (L : Kem) (σ : State) : (KPke.dkH L.p (dcDk L σ)).length = 32 := by
  simp only [KPke.dkH, List.length_take, List.length_drop, dcDk, bytesAt_length]
  have : L.dkLen = 768 * L.p.k + 96 := rfl
  omega_using [this]

theorem D8Wf.ok (F : D8Wf K) : (dcx K).Ok := dcx_ok F.toDcWfB F.rb

theorem D8Wf.msg (F : D8Wf K) (T : ∀ i < nb K.L, TOk (dcx K).regs (jblk (kJ K) i)) : (dcx K).Msg := dcx_msg F.jb F.toDcWfB T

section
variable (F : D8Wf K) (T : ∀ i < nb K.L, TOk (dcx K).regs (jblk (kJ K) i))
include F T

/-- The facts `first` keeps before the squeezes. -/
abbrev cG (K : Kem16) (σ : State) : List Fact :=
  [fQ 3 (by decide) (K.oW + 8192) (sd4 ((dcx K).rho σ) K.L.k 3) 0 (by decide), fS ((dcx K).rho σ) K.L.k 0 8, fJ (dcx K) 0 σ, fZ (dcx K) 0 σ, fR (dcx K) σ, fM K σ]

omit T in
theorem gloadC_pc : Pc (dcx K) (DecapsJ8.gload K) 0 (fun σ => [fQ 4 (by decide) (K.oW + 8192) (sd4 ((dcx K).rho σ) K.L.k 3) 0 (by decide),
      fQ 4 (by decide) K.oW (sd4 ((dcx K).rho σ) K.L.k 0) 0 (by decide), fS ((dcx K).rho σ) K.L.k 0 8, fJ (dcx K) 0 σ, fZ (dcx K) 0 σ, fR (dcx K) σ, fM K σ]) 0
    fun σ => fQ 3 (by decide) K.oW (sd4 ((dcx K).rho σ) K.L.k 0) 0 (by decide) :: fL K.oW (SH.Pg (gE K σ)) :: cG K σ := by
  have W := F.ok
  have c₁ := F.f.g₁
  have c₂ := F.f.g₂
  refine .seq (copy_pc W (fun _ _ h => h) (by decide) (by decide) c₁.c c₁.t (fun _ _ h => h.f.2.2.2.2.2.2.1) fun _ => c₁.k) ?_
  refine .seq (copy_pc W (v := fun σ => KPke.dkH K.L.p (dcDk K.L σ)) (fun _ _ h => h) (show Reg.rbp ≠ .rdi by decide) rbx_cs c₂.c c₂.t
      (fun σ _ h => slice_of h.dc.dk (show 768 * K.L.k + 32 + 32 ≤ 768 * K.L.k + 96 by omega_using [])) fun _ => c₂.k) ?_
  refine gload_pc W (fs' := cG K) (g := gE K) (a := 0) (fun _ _ h => ⟨h.2.2.1.three, h.2.2.2.2⟩) F.f.gw F.f.gr F.f.gd F.f.gt (fun _ _ h => h.2.2.2.1)
    (fun σ s h => ?_) fun _ => F.f.gk
  have e₂ : bytesAt s.mem (pa s (sc (oG + 32))) 32 = _ := h.1
  have e₁ : bytesAt s.mem (pa s (sc oG)) 32 = _ := h.2.1
  refine (VG.Proof.MlKem.bytesAt_add _ _ 32 32).trans ?_
  rw [e₁, gE, ← e₂, pa, pa, ← off_add]

theorem first_pc {cm : Bool} : Pc (dcx K) (DecapsJ8.first K cm) 0 (fun σ => [fZ (dcx K) 0 σ, fR (dcx K) σ, fM K σ]) 6 fun σ => [fD (dcx K) 0 σ, fZ (dcx K) 3 σ, fR (dcx K) σ, fG K σ, fM K σ] := by
  have W := F.ok
  have hk := F.k34
  have hn : 0 < nb K.L := by rw [F.nk]; omega_using [hk]
  have hkr := F.f.kr
  unfold DecapsJ8.first
  refine .seq (blk_pc W (fun _ _ h => h) (F.msg T) hn fun _ => F.f.j) ?_
  refine .seq (seeds_pc W (a := 0) (N := 8) (fun _ _ h => h) (by decide) (by decide) F.s8.sd (ij_of hk (by omega_using [hk])) (fun _ _ h => h.f.2.2.1) fun _ => F.f.s) ?_
  refine .seq (start_pc W (a := 0) (fun _ _ h => h) (by decide) F.f.a.c (fun _ _ h => seeds4 (b := 0) h.f.1 (by decide)) fun _ => F.f.a.k) ?_
  refine .seq (start_pc W (a := 3) (fun _ _ h => h) (by decide) F.f.b.c (fun _ _ h => seeds4 (b := 3) h.f.2.1 (by decide)) fun _ => F.f.b.k) ?_
  refine .seq (gloadC_pc F) ?_
  refine .seq (squeeze_pc W (k := 3) (hk4 := by decide) (a := 0) (b := 3) (fs' := fun σ => [fS ((dcx K).rho σ) K.L.k 0 8, fR (dcx K) σ, fM K σ])
    (g := fun σ => fB (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64 ((dcG K.L σ).1 ++ (dcG K.L σ).2))
    (fun _ _ h => ⟨h.2.2.2.1, h.2.2.2.2.2.2⟩) (F.msg T) hn F.s8.qc (fun _ _ h => ⟨h.2.2.2.2.2.2.1, h.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1⟩)
    (fun σ s s' h hb => ?_) fun _ => F.f.qk) ?_
  · have e : laneS s.mem (pa s (sc K.oW)) 3 = _ := h.2.1
    rw [e] at hb
    have := B0.ko (b := gE K σ) ?_ hb
    · show bytesAt s'.mem (pa s' (sc (K.oW + (Sample4.oBuf + 504 * 3)))) 64 = _
      rw [pa, ← off_add]; exact this
    · have hm : bytesAt s.mem (pa s (sc oM)) 32 = dcM' K.L σ := h.2.2.2.2.2.2.2.1
      rw [gE, List.length_append, ← hm, bytesAt_length, dkH_length]
  refine .seq (copy_pc W (v := fun σ => (dcG K.L σ).1 ++ (dcG K.L σ).2)
    (fs' := fun σ => [fQ 3 (by decide) K.oW (sd4 ((dcx K).rho σ) K.L.k 0) 3 (by decide), fQ 3 (by decide) (K.oW + 8192) (sd4 ((dcx K).rho σ) K.L.k 3) 3 (by decide),
      fZ (dcx K) 3 σ, fS ((dcx K).rho σ) K.L.k 0 8, fR (dcx K) σ, fM K σ])
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (show Reg.rbx ≠ .rdi by decide) rbx_cs hkr.c hkr.t (fun _ _ h => h.f.2.2.2.1) fun _ => hkr.k) ?_
  refine .seq (fin3_pc W (e := 0) (fs' := fun σ => [fQ 3 (by decide) (K.oW + 8192) (sd4 ((dcx K).rho σ) K.L.k 3) 3 (by decide),
      fS ((dcx K).rho σ) K.L.k 0 8, fG K σ, fZ (dcx K) 3 σ, fR (dcx K) σ, fM K σ])
    (fun _ _ h => ⟨h.2.2.1, h.2.2.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2.2⟩) (by decide) rfl F.f.a.c
    (fun _ _ h => ⟨seeds4 (b := 0) h.2.2.2.2.1 (by decide), h.2.1⟩) fun _ => F.f.x) ?_
  exact fin3_pc W (e := 3) (fun _ _ h => ⟨fD_of (by decide) h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2⟩) (by decide) rfl F.f.b.c
    (fun _ _ h => ⟨seeds4 (b := 3) h.2.1 (by decide), h.1⟩) fun _ => F.f.y

theorem second_pc {cm : Bool} (S : SndWf K) (h4 : K.L.k = 4) : Pc (dcx K) (DecapsJ8.second K cm) 6 (fun σ => [fD (dcx K) 0 σ, fZ (dcx K) 3 σ, fR (dcx K) σ, fG K σ, fM K σ])
    13 fun σ => [fD (dcx K) 6 σ, fZ (dcx K) 6 σ, fR (dcx K) σ, fG K σ, fM K σ] := by
  have hn : 1 < nb K.L := by rw [F.nk, h4]; decide
  unfold DecapsJ8.second
  refine .seq (blk_pc F.ok (i := 1) (fs' := fun σ => [fZ (dcx K) 3 σ, fR (dcx K) σ, fG K σ, fM K σ]) (fun _ _ h => h.2) (F.msg T) hn fun _ => S.j) ?_
  exact (seven_pc F.ok (F.msg T) F.s8 F.k34 (gs := fun σ => [fG K σ, fM K σ]) (fun _ => rfl) (by rw [h4]; decide) hn S.v)

/-- The entry of the fourth seed of the last row's states, less 3. -/
abbrev a₀ (K : Kem16) : Nat := if K.L.k = 4 then 6 else 0

/-- The last row's entries. -/
theorem last_pc {n : String} {b : Prog isa} (hB : BatchHOk16 b) :
    Pc (dcx K) (DecapsJ8.row K n b) (K.L.k * K.L.k - 3) (fun σ => [fD (dcx K) (a₀ K) σ, fZ (dcx K) (3 * (K.L.k - 2)) σ, fR (dcx K) σ, fG K σ, fM K σ])
      (K.L.k * K.L.k) fun σ => [fZ (dcx K) (3 * (K.L.k - 1)) σ, fG K σ, fM K σ] := by
  have hk := F.k34
  have hn : K.L.k - 2 < nb K.L := by rw [F.nk]; omega_using [hk]
  have e1 : K.L.k * K.L.k - 3 + 3 = K.L.k * K.L.k := by rcases hk with e | e <;> rw [e]
  have e2 : 3 * (K.L.k - 2) + 3 = 3 * (K.L.k - 1) := by rcases hk with e | e <;> rw [e]
  have h := three_pc F.ok (F.msg T) F.s8 hk (gs := fun σ => [fG K σ, fM K σ]) (fun _ => rfl) (n := n) hB (a := a₀ K) (Nat.le_of_eq e1) hn F.w
  rw [e1, e2] at h
  unfold DecapsJ8.row
  refine .seq (blk_pc F.ok (i := K.L.k - 2) (fun _ _ h => h) (F.msg T) hn fun _ => F.wj) ?_
  exact h.post fun _ _ h => ⟨h.2.1, h.2.2.2⟩

/-- `K̄`. -/
abbrev fK (K : Kem16) (σ : State) : Fact := fB (sc oKB) 32 (dcKb K.L σ)

omit F T in
theorem gB {K : Kem16} {σ s : State} (h : (fG K σ).P s.mem (pa s (sc oG))) : bytesAt s.mem (pa s (sc oG)) 32 = (dcG K.L σ).1 ∧
    bytesAt s.mem (pa s (sc (oG + 32))) 32 = (dcG K.L σ).2 := by
  have h' : bytesAt s.mem (pa s (sc oG)) (32 + 32) = _ := h
  rw [VG.Proof.MlKem.bytesAt_add, pa, off_add] at h'
  exact List.append_inj h' (by rw [bytesAt_length, VG.Proof.MlKem.G_fst_length])

theorem noise_pc {A : Arith} (hA : ArithOk A) :
    Pc (dcx K) (DecapsJ8.noise K A) (K.L.k * K.L.k) (fun σ => [fZ (dcx K) (3 * (K.L.k - 1)) σ, fG K σ, fM K σ])
      (K.L.k * K.L.k) fun σ => [fN K (dcG K.L σ).2 (2 * K.L.k + 1), fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ] := by
  have W := F.ok
  have hk := F.k34
  have hn : K.L.k - 1 < nb K.L := by rw [F.nk]; omega_using [hk]
  have hc := F.nc
  have hb := F.nb'
  have hJ := F.jb.nbJ
  unfold DecapsJ8.noise
  refine .seq (blk_pc W (fun _ _ h => h) (F.msg T) hn fun _ => F.nj) ?_
  refine .seq (copy_pc W (v := fun σ => (dcG K.L σ).2) (fun _ _ h => h) (show Reg.rbx ≠ .rdi by decide) rbx_cs hc.c hc.t
    (fun _ _ h => (gB h.f.2.2.1).2) fun _ => hc.k) ?_
  refine .seq (prfJ_pc W (i := K.L.k - 1) (sg := fun σ => (dcG K.L σ).2) (fs' := fun σ => [fG K σ, fM K σ]) (fun _ _ h => h.2.2.2) (F.msg T) hn F.np.c
    (fun _ _ h => ⟨h.2.2.1, h.2.1⟩) (fun _ _ h => h.1) fun _ => F.np.k) ?_
  refine .seq (copy_pc W (v := fun σ => dcKb K.L σ) (fs' := fun σ => [fP (kJ K).oW (dcG K.L σ).2, fG K σ, fM K σ]) (fun _ _ h => ⟨h.1, h.2.2⟩)
    (show Reg.rbx ≠ .rdi by decide) rbx_cs hb.c hb.t (fun σ s h => ?_) fun _ => hb.k) ?_
  · have e : stateAt s.mem (pa s (sc (oHS (kJ K)))) = hstate (zcE K.L σ) (3 * (K.L.k - 1) + 3) (BitVec.ofNat 8 0x1f) := h.f.2.1
    rw [HSponge.bytesAt_stateAt, e, ← HSponge.J_of_hstate]
    have e2 : 3 * (K.L.k - 1) + 3 = 3 * nb K.L := by rw [F.nk]; omega_using [hk]
    have e3 : 3 * nb K.L = jLen K / 136 + 1 := hJ
    rw [zcE_length K.L σ, e2, e3]
    show jLen K < _
    omega_using []
  have h := Pc.seqR (C := dcx K) (f := DecapsJ8.cbdJ K A) (e := fun _ => K.L.k * K.L.k) (fs := fun N σ => [fN K (dcG K.L σ).2 N, fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ])
    (n := 2 * K.L.k + 1) (a := 0) fun N _ hN => ?_
  · rw [Nat.zero_add] at h
    exact h.pre fun _ _ h => ⟨fun i hi => absurd hi (Nat.not_lt_zero _), h.2.1, h.1, h.2.2⟩
  · have hc := F.cb N (by omega_using [hN])
    simp only [cbChk, Bool.and_eq_true] at hc
    exact cbd_pc W (fun _ _ h => h.2) hA (by omega_using [hN, hk]) hc.1 (fun _ _ h => h.2.1) (fun _ _ h => h.1) fun _ => hc.2

/-- `ρ` to `SB`, `Â`, `(K', r')`, `K̄` and the noise. -/
theorem mat_pc (S : K.L.k = 4 → SndWf K) (c : Callee4) {b : Prog isa} (hA : ArithOk c.arith) (hB : BatchHOk16 b) :
    Pc (dcx K) (DecapsJ8.mat K c b) 0 (fun σ => [fM K σ])
      (K.L.k * K.L.k) fun σ => [fN K (dcG K.L σ).2 (2 * K.L.k + 1), fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ] := by
  have W := F.ok
  have hdk : 768 * K.L.k + 96 = K.L.dkLen := rfl
  have hr := F.r
  unfold DecapsJ8.mat
  refine .seq (copy_pc W (v := (dcx K).rho) (fun _ _ h => h) (show Reg.rbp ≠ .rdi by decide) rbx_cs hr.c hr.t (fun σ s h => ?_) fun _ => hr.k) ?_
  · have e : _ = dcEk K.L σ := slice_of h.dc.dk (show 384 * K.L.k + (384 * K.L.k + 32) ≤ K.L.dkLen by omega_using [hdk])
    show _ = Enc.rhoE K.L (dcEk K.L σ)
    rw [← e]
    show _ = ((bytesAt s.mem (pa s (.rbp, 384 * K.L.k)) (384 * K.L.k + 32)).drop (384 * K.L.k)).take 32
    rw [bytesAt_slice _ _ (show 384 * K.L.k + 32 ≤ 384 * K.L.k + 32 from Nat.le_refl _), pa, pa, off_add]
  refine .seq (hzero_pc W (fun _ _ h => h) F.s8.zi F.s8.zt fun _ => F.zk) ?_
  refine .seq (first_pc F T) ?_
  refine .seq (e₁ := K.L.k * K.L.k - 3) (fs₁ := fun σ => [fD (dcx K) (a₀ K) σ, fZ (dcx K) (3 * (K.L.k - 2)) σ, fR (dcx K) σ, fG K σ, fM K σ]) ?_ (.seq (last_pc F T hB) (noise_pc F T hA))
  rcases F.k34 with e | e
  · rw [ifn (by rw [e]; decide), a₀, ifn (by rw [e]; decide), e]
    exact ⟨fun _ _ _ h => WP.block_nil_iff.mpr h, RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial⟩
  · rw [ifp e, a₀, ifp e]
    have := second_pc (cm := c.cmp) F T (S e) e
    rw [e]
    exact this

end

/-! ## The decapsulation -/

/-- After the matrix and the noise. -/
abbrev Fin (K : Kem16) (σ : State) : State → Prop :=
  St (dcx K) σ (K.L.k * K.L.k) [fN K (dcG K.L σ).2 (2 * K.L.k + 1), fP (kJ K).oW (dcG K.L σ).2, fK K σ, fG K σ, fM K σ]

/-- The inputs of `vg_mlkem*_kpke_encrypt`, if every `SampleNTT` succeeded. -/
theorem Fin.ert (W : DcWfB K.L oCT16) {σ s : State} (hp : (decapsK K.L).pre σ) (h : Fin K σ s) (ho : allOk K.L.k (Enc.rhoE K.L (dcEk K.L σ)) (K.L.k * K.L.k)) :
    Enc16.ERT16 K (Decaps.dcX W σ) (.rbp, 384 * K.L.k) (dcEk K.L σ) (dcM' K.L σ) (dcG K.L σ).2 s := by
  have hdk : 768 * K.L.k + 96 = K.L.dkLen := rfl
  have g := gB h.f.2.2.2.1
  refine ⟨⟨⟨hp, h.dc, g.1, h.f.2.2.1⟩, slice_of h.dc.dk (show 384 * K.L.k + (384 * K.L.k + 32) ≤ K.L.dkLen by omega_using [hdk]), h.f.2.2.2.2.1, g.2⟩,
    by rw [h.m.r15, ifp ho], ho, fun e he => h.m.mat e he _ (aHat_eq ho (div_lt_k he) (mod_lt_k he)), fun N hN => ?_⟩
  have := h.f.1 N hN
  rwa [pa, off_add] at this

theorem ifEnc_ok (hK : KpkeOk K.L) {M : KMul} (F : D8Wf K) {σ s : State} (hp : (decapsK K.L).pre σ) (h : Fin K σ s) :
    WP isa (ifOk (K.L.kpkeEncAt M (sc oCT16) (sc K.oA) (.rbp, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ))) s (Decaps16.EncO16 F.toDc16Wf σ) := by
  have W := F.toDcWfB
  have flag : ∀ {s₁}, PPost s s₁ [] → Fin K σ s₁ := fun hP => h.step F.ok hp hP.b (hP.cs .r15 (by decide)) F.fl h.f
  refine ifOk_ok (fun s₁ hP hne => ?_) fun s₁ hP he => ?_
  · have h₁ := (flag hP).ert W hp (KeyGen.r15_ne h.m.r15 hne)
    exact WP.mono (Enc16.tail_okT hK (show Reg.rbp ∉ argRegs by decide) (by decide) F.tl h₁) fun s' ⟨_, ho, h15, hct⟩ =>
      ⟨ho, by rw [h15, ifp h₁.ok], fun _ => hct⟩
  · have h₁ := flag hP
    have g := gB h₁.f.2.2.2.1
    exact ⟨⟨hp, h₁.dc, g.1, h₁.f.2.2.1⟩, h₁.m.r15, fun ho => absurd ho (KeyGen.r15_eq h.m.r15 he)⟩

theorem ifEnc_tr (hK : KpkeOk K.L) {M : KMul} (F : D8Wf K) :
    RelCT isa (R K.L (Fin K)) (ifOk (K.L.kpkeEncAt M (sc oCT16) (sc K.oA) (.rbp, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ))) fun _ _ => True := by
  have W := F.toDcWfB
  refine ifOk_tr (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by rw [h₁.m.r15, h₂.m.r15, F.ok.rho_pub pub]) ?_ fun _ _ _ => trivial
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => LRel (dcR K.L) (dcW K.L) x y ∧ Enc16.ERT16ρ K (Decaps.dcXA W) (.rbp, 384 * K.L.k) ρ x ∧
      Enc16.ERT16ρ K (Decaps.dcXA W) (.rbp, 384 * K.L.k) ρ y) (Q := fun _ _ => True) fun ρ =>
      RelCT.mono (Enc16.tail_trT hK (show Reg.rbp ∉ argRegs by decide) (by decide) F.tl) (fun _ _ h => h) fun _ _ _ => trivial) ?_ fun _ _ _ => trivial
  rintro x y ⟨x₀, y₀, ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, hx, hy, hne⟩
  have o₁ := KeyGen.r15_ne h₁.m.r15 hne
  have o₂ : allOk K.L.k (Enc.rhoE K.L (dcEk K.L σ₂)) (K.L.k * K.L.k) := by rw [← rho_pub pub]; exact o₁
  have e₁ := Fin.ert W p₁ (h₁.step F.ok p₁ hx.b (hx.cs .r15 (by decide)) F.fl h₁.f) o₁
  have e₂ := Fin.ert W p₂ (h₂.step F.ok p₂ hy.b (hy.cs .r15 (by decide)) F.fl h₂.f) o₂
  exact ⟨Enc.rhoE K.L (dcEk K.L σ₁), (dc_lrel W p₁ p₂ pub h₁.dc h₂.dc).post (dcB_bases K.L) hx.b hy.b,
    ⟨_, _, _, rfl, Decaps.EIn.any e₁.i, e₁.r15, e₁.ok, e₁.mat, e₁.rr⟩, ⟨_, _, _, (rho_pub pub).symm, Decaps.EIn.any e₂.i, e₂.r15, e₂.ok, e₂.mat, e₂.rr⟩⟩

theorem DM.st {σ s : State} (h : DM K.L σ s) : St (dcx K) σ 0 [fM K σ] s := ⟨h.dc, MatB16.zero _ _ _ h.r15, h.m, trivial⟩

end DjP16

open Decaps Decaps16 DjP16 in
theorem kemDecapsJ8_correct {K : Kem16} (hK : KpkeOk K.L) (c : Callee4) (hA : ArithOk c.arith) (F : D8Wf K) (T : ∀ i < Encaps.nb K.L, TOk (dcx K).regs (DecapsJ16.jblk (DecapsJ8.kJ K) i))
    (S : K.L.k = 4 → SndWf K) {b : Prog isa} (hB : BatchHOk16 b) (hctl : ctlOk (kemDecapsJ8 K c b) = true) (σ : State) (hp : (decapsK K.L).pre σ) :
    ∃ t s', Exec isa (kemDecapsJ8 K c b) σ t s' ∧ abiPreserved σ s' ∧ (decapsK K.L).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok F.toDcWfB hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (dec_ok hK F.toDc16Wf hp h₁ h15) fun s₂ h₂ =>
      WP.seq (WP.mono ((mat_pc F T S c hA hB).ok σ s₂ hp (DM.st h₂)) fun s₄ h₄ =>
        WP.seq (WP.mono (ifEnc_ok hK F hp h₄) fun s₅ h₅ =>
          WP.seq (WP.mono (select_okD F.toDcWfB (EncO16.sel (W := F.toDc16Wf) h₅)) fun s₆ h₆ =>
            WP.mono (topEpi_ok h₆.dc.top (h₆.hin F.toDcWfB hp)) fun s₇ ⟨hr, hg, hm⟩ =>
              (⟨hg, post_of F.toDcWfB h₆ hr hm⟩ : gprPreserved σ s₇ ∧ (decapsK K.L).post σ s₇))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open Decaps Decaps16 DjP16 in
theorem kemDecapsJ8_ct {K : Kem16} (hK : KpkeOk K.L) (c : Callee4) (hA : ArithOk c.arith) (F : D8Wf K) (T : ∀ i < Encaps.nb K.L, TOk (dcx K).regs (DecapsJ16.jblk (DecapsJ8.kJ K) i))
    (S : K.L.k = 4 → SndWf K) {b : Prog isa} (hB : BatchHOk16 b) : ConstantTime isa (decapsK K.L).pre (decapsK K.L).pub (kemDecapsJ8 K c b) := by
  have M := mat_pc F T S c hA hB
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemDecapsJ8
  refine RelCT.seq (relInv (I' := fun σ s => DC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok F.toDcWfB hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => St (dcx K) σ 0 [fM K σ] s) (fun σ s hp hs => WP.mono (dec_ok hK F.toDc16Wf hp hs.1 hs.2) fun _ h => DM.st h)
    (dec_tr hK F.toDc16Wf)) ?_
  refine RelCT.seq (relInv (I' := Fin K) M.ok M.tr) ?_
  refine RelCT.seq (relInv (I' := EncO16 F.toDc16Wf) (fun σ s hp hs => ifEnc_ok hK F hp hs) (ifEnc_tr hK F)) ?_
  refine RelCT.seq (relInv (I' := DEnd K.L) (fun σ s _ hs => select_okD F.toDcWfB hs.sel)
    (RelCT.mono (select_tr F.toDcWfB) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, p₁, p₂, pub, h₁.sel, h₂.sel⟩) fun _ _ h => h)) ?_
  exact RelCT.mono epi_tr (fun _ _ h => h) fun _ _ _ => trivial


/-! ## Encapsulation's matrix -/

namespace DjP16

open VG.Proof.MlKem.HSponge (hstate)
open VG.Proof.MlKem.X86_64.EkF (blk Partial hbE habs_blk habs_congr)
open VG.Impl.MlKem.X86_64.Encaps (nb)
open VG.Impl.MlKem.X86_64.Encaps16 (oHS oHB hzero)
open VG.Impl.MlKem.X86_64.DecapsJ16 (jLen jblk)
open VG.Impl.MlKem.X86_64.DecapsJ8 (kJ)
open VG.Impl.MlKem.X86_64.Top16 (aP rP)
open DjF16 (JbWf jblk_ok zcE zcE_length)
open S8 (SqX Sq3 B0 laneS spA)
open VG.Proof.MlKem.X86_64.Ek (EK ekE ek_lrel)
open VG.Proof.MlKem.X86_64.Encaps (EcWfB ecB_bases ecChk trL)
open VG.Proof.MlKem.X86_64.EkF16 (HbWf hblk16_ok MI16 Ek16HWf)
open VG.Impl.MlKem.X86_64.Encaps16 (hblk)

variable {K : Kem16}

/-- Encapsulation, whose sponge absorbs `ek`. -/
abbrev ekx (K : Kem16) : Cx K where
  rbs := Encaps.ecR K.L
  wbs := Encaps.ecW K.L
  regs := [.rbx, .rbp, .r12, .r13, .r14]
  k := encK K.L
  I := EK K.L
  chk := ecChk K.L
  rho σ := Enc.rhoE K.L (ekE K.L σ)
  E := ekE K.L
  len := K.L.ekLen
  d := BitVec.ofNat 8 6
  blk := hblk (kJ K)

theorem ekx_ok (W : EcWfB K.L) : (ekx K).Ok where
  bs := ecB_bases K.L
  in0 := W.inBs.1
  lay hp h := h.lay W hp
  step hp h _ hP hc := h.step W hp hP hc
  lrel := ek_lrel W
  rho_pub := Ek.rho_pub
  tr := fun ⟨_, t⟩ => trL W t

theorem ekx_msg (F : HbWf (kJ K)) (W : EcWfB K.L) (T : ∀ i < nb K.L, TOk (ekx K).regs (hblk (kJ K) i)) : (ekx K).Msg where
  len _ := bytesAt_length _ _ _
  part := F.part
  nb := F.nbE
  last := F.last
  ok hi _ _ hp h := hblk16_ok F hi (h.lay W hp) h
  tr := T

/-- What the encapsulation with eight states needs of the layout, evaluated for each parameter set. -/
structure E8Wf (K : Kem16) : Prop where
  k4 : K.L.k = 4
  n4 : nb K.L = 4
  s8 : S8Wf (ekx K)
  hb : HbWf (kJ K)
  r : CpWf (ekx K) (sc oSB) (.r14, 384 * K.L.k) 32 0 []
  zk : kp (ekx K) [qZ K] 0 [qR] = true
  j : kp (ekx K) [qJ K] 0 [qZ K, qR] = true
  s : SvWf (ekx K) 0 []
  tj : ∀ i < 3, kp (ekx K) [qJ K] (7 + 3 * i) [qD, qZ K, qR] = true
  t₀ : ThWf (ekx K) 7 []
  t₁ : ThWf (ekx K) 10 []
  t₂ : ThWf (ekx K) 13 []
  h : CpWf (ekx K) (sc oH) (sc (oHS (kJ K))) 32 16 [qR]

/-- `ρ` to `SB`, `Â` and `H(ek)` to `H`. -/
theorem matE_pc (F : E8Wf K) (W₀ : EcWfB K.L) (T : ∀ i < nb K.L, TOk (ekx K).regs (hblk (kJ K) i)) {cm : Bool} {n : String} {b : Prog isa} (hB : BatchHOk16 b) :
    Pc (ekx K) (Encaps8.mat K n b cm) 0 (fun _ => []) 16 fun σ => [fB (sc oH) 32 (Spec.MlKem.H (ekE K.L σ)), fR (ekx K) σ] := by
  have W := ekx_ok W₀
  have M := ekx_msg F.hb W₀ T
  have hr := F.r
  have hh := F.h
  have hn := M.nb
  have h4 := F.n4
  unfold Encaps8.mat
  refine .seq (copy_pc W (v := (ekx K).rho) (fun _ _ h => h) (show Reg.r14 ≠ .rdi by decide) rbx_cs hr.c hr.t (fun σ s h => ?_) fun _ => hr.k) ?_
  · show _ = Enc.rhoE K.L (ekE K.L σ)
    rw [← h.dc.ek]
    show _ = ((bytesAt s.mem (pa s (.r14, 0)) (384 * K.L.k + 32)).drop (384 * K.L.k)).take 32
    rw [bytesAt_slice _ _ (Nat.le_refl _), pa, pa, off_add, Nat.zero_add]
  refine .seq (hzero_pc W (fun _ _ h => h) F.s8.zi F.s8.zt fun _ => F.zk) ?_
  refine .seq (blk_pc W (i := 0) (fun _ _ h => h) M (by rw [h4]; decide) fun _ => F.j) ?_
  refine .seq (seven_pc W M F.s8 (.inr F.k4) (gs := fun _ => []) (fun _ => rfl) (by rw [F.k4]; decide) (by rw [h4]; decide) F.s) ?_
  refine .seq (Pc.seqR (C := ekx K) (e := fun i => 7 + 3 * i) (fs := fun i σ => [fD (ekx K) 0 σ, fZ (ekx K) (3 * (i + 1)) σ, fR (ekx K) σ]) (n := 3) (a := 0)
    fun i _ hi => ?_) ?_
  · refine .seq (blk_pc W (i := i + 1) (fun _ _ h => h) M (by rw [h4]; omega_using [hi]) fun _ => F.tj i (by omega_using [hi])) ?_
    have S : ThWf (ekx K) (7 + 3 * i) [] := by
      rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      exacts [F.t₀, F.t₁, F.t₂]
    exact three_pc W M F.s8 (.inr F.k4) (gs := fun _ => []) (fun _ => rfl) hB (by rw [F.k4]; omega_using [hi]) (by rw [h4]; omega_using [hi]) S
  refine (copy_pc W (v := fun σ => Spec.MlKem.H (ekE K.L σ)) (fun _ _ h => h.2.2) (show Reg.rbx ≠ .rdi by decide) rbx_cs hh.c hh.t (fun σ s h => ?_) fun _ => hh.k)
  have e : stateAt s.mem (pa s (sc (oHS (kJ K)))) = hstate (ekE K.L σ) 12 (BitVec.ofNat 8 6) := h.f.2.1
  rw [HSponge.bytesAt_stateAt, e, ← HSponge.H_of_hstate]
  rw [M.len]
  omega_using [hn, h4]

theorem eMI (F : E8Wf K) {σ s : State} (h : St (ekx K) σ 16 [fB (sc oH) 32 (Spec.MlKem.H (ekE K.L σ)), fR (ekx K) σ] s) :
    MI16 K σ (K.L.k * K.L.k) s :=
  ⟨h.dc, h.f.2.1, by rw [show K.L.k * K.L.k = 16 by rw [F.k4]]; exact h.m, h.f.1⟩

theorem eSt {σ s : State} (h : Ek.ProOut K.L σ s) : St (ekx K) σ 0 [] s := ⟨h.ec, MatB16.zero _ _ _ h.r15, trivial⟩

end DjP16

open EkF16 Ek DjP16 in
theorem kemEncaps8_correct {K : Kem16} (hK : KpkeOk K.L) (v : Sample4Impl) (F : Ek16HWf K) (E : E8Wf K)
    (T : ∀ i < Encaps.nb K.L, TOk (ekx K).regs (Encaps16.hblk (DecapsJ8.kJ K) i)) {b : Prog isa} (hB : BatchHOk16 b)
    (hctl : ctlOk (kemEncaps8 K v.callee b) = true) (σ : State) (hp : (encK K.L).pre σ) :
    ∃ t s', Exec isa (kemEncaps8 K v.callee b) σ t s' ∧ abiPreserved σ s' ∧ (encK K.L).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok F.toEcWfB hp) fun s₁ h₁ =>
    WP.seq (WP.mono ((matE_pc (cm := v.callee.cmp) (n := v.callee.hashName) E F.toEcWfB T hB).ok σ s₁ hp (eSt h₁)) fun s₂ h₂ =>
      WP.seq (WP.mono (hashesF16_ok F v.keccak v.hkeccak hp (eMI E h₂)) fun s₃ h₃ =>
        WP.seq (WP.mono (ifRest16_ok hK v F h₃) fun s₄ h₄ =>
          WP.seq (WP.mono (out16_ok F h₄) fun s₅ h₅ =>
            WP.mono (topEpi_ok h₅.ec.top (h₅.hin F.toEcWfB hp)) fun s₆ ⟨hr, hg, hm⟩ =>
              (⟨hg, post_of F.toEcWfB h₅ hr hm⟩ : gprPreserved σ s₆ ∧ (encK K.L).post σ s₆))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open EkF16 Ek DjP16 in
theorem kemEncaps8_ct {K : Kem16} (hK : KpkeOk K.L) (v : Sample4Impl) (F : Ek16HWf K) (E : E8Wf K)
    (T : ∀ i < Encaps.nb K.L, TOk (ekx K).regs (Encaps16.hblk (DecapsJ8.kJ K) i)) {b : Prog isa} (hB : BatchHOk16 b) :
    ConstantTime isa (encK K.L).pre (encK K.L).pub (kemEncaps8 K v.callee b) := by
  have M := matE_pc (cm := v.callee.cmp) (n := v.callee.hashName) E F.toEcWfB T hB
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemEncaps8
  refine RelCT.seq (relInv (I' := fun σ s => St (ekx K) σ 0 [] s) (fun σ s hp hs => by subst hs; exact WP.mono (pro_ok F.toEcWfB hp) fun _ h => eSt h) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => MI16 K σ (K.L.k * K.L.k) s) (fun σ s hp hs => WP.mono (M.ok σ s hp hs) fun _ h => eMI E h) M.tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => Enc16.EB16 K (ekC F.toEcWfB σ) (.r14, 0) (ekE K.L σ) (ekMs σ)
    (ekG K.L σ).2 (K.L.k * K.L.k) s) (fun σ s hp hs => hashesF16_ok F v.keccak v.hkeccak hp hs) (hashesF16_tr F v.keccak v.hkeccak)) ?_
  refine RelCT.seq (relInv (I' := EncO16 F) (fun σ s _ hs => ifRest16_ok hK v F hs) (ifRest16_tr hK v F)) ?_
  refine RelCT.seq (relInv (I' := EKEnd K.L) (fun σ s _ hs => out16_ok F hs) (out16_tr F)) ?_
  exact RelCT.mono epi_tr (fun _ _ h => h) fun _ _ _ => trivial

/-! ## The decapsulation of each implementation -/

/-- What the decapsulation with eight Keccak states needs of the layout. -/
structure DjP16.D8Ok (K : Kem16) : Prop where
  wf : DjP16.D8Wf K
  snd : K.L.k = 4 → DjP16.SndWf K
  jT : ∀ i < Encaps.nb K.L, DjP16.TOk (dcx K).regs (DecapsJ16.jblk (DecapsJ8.kJ K) i)

/-- What holds of the decapsulations with eight and with four Keccak states. -/
theorem decapsJ_of {P : Prog isa → Prop} {K : Kem16} {c : Callee4} {p : String × Prog isa} {b : Prog isa} (h8 : P (kemDecapsJ8 K c b))
    (h4 : P (kemDecapsJ16 K c p b)) : P (kemDecapsJ K c p b) := by
  unfold kemDecapsJ
  split
  · exact h8
  · exact h4

/-- Decapsulation with 16-bit polynomials, against the contract of `K` with the
first `n` bytes of `scratch`. -/
theorem decapsJ_narrow {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : DjF16.DjHWf (narrowK K n)) (T16 : DjF16.DjTWf (narrowK K n)) (F8 : DjP16.D8Ok (narrowK K n)) {m : String} {c : Prog isa}
    (hs : v.callee.s16 = some (m, c)) {b : Prog isa} (hb : v.callee.batchH16 = some b)
    (hctl : ctlOk (kemDecapsJ K v.callee (m, c) b) = true) (hsat : ∃ s, (decapsK K.L).pre s) :
    Verified X86_64.target (kemDecapsJ K v.callee (m, c) b) (decapsK (narrowL K.L n)) := by
  have hsat' : ∃ s, (decapsK (narrowL K.L n)).pre s := hsat.elim fun _ hs => ⟨_, decapsK_pre hn hs⟩
  revert hctl
  unfold kemDecapsJ
  split
  · exact fun hctl => Verified.of_correct
      (kemDecapsJ8_correct (K := narrowK K n) (hK.narrow n) v.callee v.arith F8.wf F8.jT F8.snd (v.batchH16 b hb) hctl)
      (kemDecapsJ8_ct (K := narrowK K n) (hK.narrow n) v.callee v.arith F8.wf F8.jT F8.snd (v.batchH16 b hb)) (.refl hsat')
  · exact fun hctl => Verified.of_correct (kemDecapsJ16_correct (K := narrowK K n) (hK.narrow n) v F16 hs hb hctl)
      (kemDecapsJ16_ct (K := narrowK K n) (hK.narrow n) v F16 T16 hs hb) (.refl hsat')

theorem decapsSel_verified {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : DjF16.DjHWf (narrowK K n)) (T16 : DjF16.DjTWf (narrowK K n)) (F8 : DjP16.D8Ok (narrowK K n)) (W : Decaps.DcWf K.L) {wc wd : List Nat}
    (C : KemCalls K.L wc wd) {k : Contract isa} (hk : (decapsK K.L).Implies k)
    (hctl16 : ∀ n c b, S16Ok c → BatchHOk16 b → ctlOk (kemDecapsJ K v.callee (n, c) b) = true)
    (hctl : ctlOk (kemDecaps K.L v.callee) = true) :
    Verified X86_64.target (kemDecapsSel K v.callee) k := by
  unfold kemDecapsSel
  split
  · rename_i p b hs hb
    obtain ⟨m, c⟩ := p
    exact Verified.of_implies (decapsK_widen hn (decapsJ_narrow hn hK v F16 T16 F8 hs hb
      (hctl16 m c b (v.s16 m c hs) (v.batchH16 b hb)) hk.sat_left) hk.sat_left) hk
  · exact Verified.of_correct (kemDecaps_correct v W C hctl) (kemDecaps_ct v W C) hk

/-- Decapsulation hashing `z ‖ c` in the fragments leaves `scratch` from its
`n`-th byte on as it was. -/
theorem decapsSel_keep {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : DjF16.DjHWf (narrowK K n)) (T16 : DjF16.DjTWf (narrowK K n)) (F8 : DjP16.D8Ok (narrowK K n)) {m : String} {c : Prog isa}
    (hs : v.callee.s16 = some (m, c)) {b : Prog isa} (hb : v.callee.batchH16 = some b)
    (hctl : ctlOk (kemDecapsJ K v.callee (m, c) b) = true) (hsp : SpSafe (kemDecapsJ K v.callee (m, c) b))
    (hd : (kemDecapsJ K v.callee (m, c) b).x86_64Depth ≤ 32) {s : State} (hp : (decapsK K.L).pre s)
    {t : List Leak} {s' : State} (he : Exec isa (kemDecapsSel K v.callee) s t s') {i : Nat} (hi : n ≤ i)
    (hil : i < K.L.scr) : s'.mem (s.gpr .rcx + BitVec.ofNat 64 i) = s.mem (s.gpr .rcx + BitVec.ofNat 64 i) := by
  unfold kemDecapsSel at he
  rw [hs, hb] at he
  obtain ⟨-, hwr, -, -, -, -, d5, -, -, -, -, -, -, -, b4, -, -, -, o4⟩ := id hp
  refine verified_keepTail (decapsJ_narrow hn hK v F16 T16 F8 hs hb hctl ⟨s, hp⟩) hsp hd (decapsK_pre hn hp)
    (by rw [hwr]; exact prefix2 hn) he o4 (fun r hr => ?_) b4 hi hil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr d5
  · exact .inl rfl

/-- What holds of the code of each kind of implementation. -/
theorem decapsSel_of {K : Kem16} (v : Sample4Impl) {P : Prog isa → Prop}
    (h8 : ∀ b, BatchHOk16 b → P (kemDecapsJ8 K v.callee b)) (h16 : ∀ n c b, S16Ok c → BatchHOk16 b → P (kemDecapsJ16 K v.callee (n, c) b))
    (h : P (kemDecaps K.L v.callee)) : P (kemDecapsSel K v.callee) := by
  unfold kemDecapsSel
  split
  · rename_i q b hs hb
    obtain ⟨n, c⟩ := q
    exact decapsJ_of (h8 b (v.batchH16 b hb)) (h16 n c b (v.s16 n c hs) (v.batchH16 b hb))
  · exact h

/-! ## The encapsulation of each implementation -/

/-- What the encapsulation with eight Keccak states needs of the layout. -/
structure DjP16.E8Ok (K : Kem16) : Prop where
  wf : DjP16.E8Wf K
  hT : ∀ i < Encaps.nb K.L, DjP16.TOk (ekx K).regs (Encaps16.hblk (DecapsJ8.kJ K) i)

/-- Encapsulation with 16-bit polynomials, against the contract of `K` with the
first `n` bytes of `scratch`. -/
theorem encapsE_narrow {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : EkF16.Ek16HWf (narrowK K n)) (T16 : EkF16.EkT16Wf (narrowK K n)) (F8 : K.L.k = 4 → DjP16.E8Ok (narrowK K n)) {m : String} {c : Prog isa}
    (hs : v.callee.s16 = some (m, c)) {b : Prog isa} (hb : v.callee.batchH16 = some b)
    (hctl : ctlOk (kemEncapsE K v.callee (m, c) b) = true) (hsat : ∃ s, (encK K.L).pre s) :
    Verified X86_64.target (kemEncapsE K v.callee (m, c) b) (encK (narrowL K.L n)) := by
  revert hctl
  unfold kemEncapsE
  split
  · rename_i h
    exact fun hctl => Verified.of_correct (kemEncaps8_correct (K := narrowK K n) (hK.narrow n) v F16 (F8 h.1).wf (F8 h.1).hT (v.batchH16 b hb) hctl)
      (kemEncaps8_ct (K := narrowK K n) (hK.narrow n) v F16 (F8 h.1).wf (F8 h.1).hT (v.batchH16 b hb)) (.refl (hsat.elim fun _ hs => ⟨_, encK_pre hn hs⟩))
  · exact fun hctl => encaps16_narrow hn hK v F16 T16 hs hb hctl hsat

theorem encapsSel_verified {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : EkF16.Ek16HWf (narrowK K n)) (T16 : EkF16.EkT16Wf (narrowK K n)) (F8 : K.L.k = 4 → DjP16.E8Ok (narrowK K n)) (W : Ek.EkWf K.L)
    {wc wd : List Nat} (C : KemCalls K.L wc wd) {k : Contract isa} (hk : (encK K.L).Implies k)
    (hctl16 : ∀ n c b, S16Ok c → BatchHOk16 b → ctlOk (kemEncapsE K v.callee (n, c) b) = true)
    (hctl : ctlOk (kemEncaps K.L v.callee) = true) :
    Verified X86_64.target (kemEncapsSel K v.callee) k := by
  unfold kemEncapsSel
  split
  · rename_i p b hs hb
    obtain ⟨m, c⟩ := p
    exact Verified.of_implies (encK_widen hn (encapsE_narrow hn hK v F16 T16 F8 hs hb
      (hctl16 m c b (v.s16 m c hs) (v.batchH16 b hb)) hk.sat_left) hk.sat_left) hk
  · exact Verified.of_correct (kemEncaps_correct v W C hctl) (kemEncaps_ct v W C) hk

/-- Encapsulation with 16-bit polynomials leaves `scratch` from its `n`-th
byte on as it was. -/
theorem encapsSel_keep {K : Kem16} {n : Nat} (hn : n ≤ K.L.scr) (hK : KpkeOk K.L) (v : Sample4Impl)
    (F16 : EkF16.Ek16HWf (narrowK K n)) (T16 : EkF16.EkT16Wf (narrowK K n)) (F8 : K.L.k = 4 → DjP16.E8Ok (narrowK K n)) {m : String} {c : Prog isa}
    (hs : v.callee.s16 = some (m, c)) {b : Prog isa} (hb : v.callee.batchH16 = some b)
    (hctl : ctlOk (kemEncapsE K v.callee (m, c) b) = true) (hsp : SpSafe (kemEncapsE K v.callee (m, c) b))
    (hd : (kemEncapsE K v.callee (m, c) b).x86_64Depth ≤ 32) {s : State} (hp : (encK K.L).pre s)
    {t : List Leak} {s' : State} (he : Exec isa (kemEncapsSel K v.callee) s t s') {i : Nat} (hi : n ≤ i)
    (hil : i < K.L.scr) : s'.mem (s.gpr .r8 + BitVec.ofNat 64 i) = s.mem (s.gpr .r8 + BitVec.ofNat 64 i) := by
  unfold kemEncapsSel at he
  rw [hs, hb] at he
  obtain ⟨-, hwr, -, -, -, -, -, -, -, d8, d9, -, -, -, -, -, -, -, -, -, b5, -, -, -, -, o5⟩ := id hp
  refine verified_keepTail (encapsE_narrow hn hK v F16 T16 F8 hs hb hctl ⟨s, hp⟩) hsp hd (encK_pre hn hp)
    (by rw [hwr]; exact prefix3 hn) he o5 (fun r hr => ?_) b5 hi hil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr d8
  · exact .inr d9
  · exact .inl rfl

/-- What holds of the encapsulations with eight and with four Keccak states. -/
theorem encapsE_of {P : Prog isa → Prop} {K : Kem16} {c : Callee4} {p : String × Prog isa} {b : Prog isa} (h8 : K.L.k = 4 → P (kemEncaps8 K c b))
    (h4 : P (kemEncaps16 K c p b)) : P (kemEncapsE K c p b) := by
  unfold kemEncapsE
  split
  · rename_i h
    exact h8 h.1
  · exact h4

/-- What holds of the code of each kind of implementation. -/
theorem encapsSel_of {K : Kem16} (v : Sample4Impl) {P : Prog isa → Prop}
    (h8 : K.L.k = 4 → ∀ b, BatchHOk16 b → P (kemEncaps8 K v.callee b)) (h16 : ∀ n c b, S16Ok c → BatchHOk16 b → P (kemEncaps16 K v.callee (n, c) b))
    (h : P (kemEncaps K.L v.callee)) : P (kemEncapsSel K v.callee) := by
  unfold kemEncapsSel
  split
  · rename_i q b hs hb
    obtain ⟨n, c⟩ := q
    exact encapsE_of (fun k => h8 k b (v.batchH16 b hb)) (h16 n c b (v.s16 n c hs) (v.batchH16 b hb))
  · exact h

end VG.Proof.MlKem.X86_64

end
