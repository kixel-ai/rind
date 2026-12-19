module

public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Proof.MlKem.X86_64.DjP16
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA16
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
meta import VerifiedGarbage.Spec.MlKem.EncapsH
public meta import VerifiedGarbage.Proof.MlKem.X86_64.DjP16
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA16
public meta import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKgV
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDecV
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.StLit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKgV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDecV
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.StLit
meta import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Impl.MlKem.X86_64.EncapsHP16
public meta import VerifiedGarbage.Impl.MlKem.X86_64.EncapsHP16
import VerifiedGarbage.Proof.MlKem.X86_64.EkFused16
import VerifiedGarbage.Proof.MlKem.X86_64.EncTop
meta import VerifiedGarbage.Proof.MlKem.X86_64.EkFused16
meta import VerifiedGarbage.Proof.MlKem.X86_64.EncTop
public import VerifiedGarbage.Proof.MlKem.X86_64.Kg16
meta import VerifiedGarbage.Proof.MlKem.X86_64.Kg16
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
meta import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
public import VerifiedGarbage.Proof.MlKem.X86_64.KgRow
public import VerifiedGarbage.Proof.MlKem.X86_64.Kg512
meta import VerifiedGarbage.Proof.MlKem.X86_64.Kg512
import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgRow

/-! ### `MlKem.X86_64.KgRowV`, which only this module used -/

section

/-!
# ML-KEM on x86-64: `vg_mlkem768_kpke_keygen_row`, verified

The proof of `KgRow.lean` with AVX2, its constant time (every address is
the entry's pointers plus constants), and its contract implying the shared
one of `Proof/MlKem/KpkeKgRowsContract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

/-- How `M`'s halves of K-PKE key generation keep `ŝ` and `ê`. -/
def kgRep : KMul → KgRep
  | .avx2 => .u32
  | .avx512 => Z.kgRep

theorem kgRow768_ct (M : KMul) :
    ConstantTime isa (kgRowK (kgRep M) 3).pre (kgRowK (kgRep M) 3).pub (M.kgRow kem768) := by
  cases M
  all_goals exact RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono
    (RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp])
      (fun x y h => X86_64.Taint.agree_ofRegs fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2])
      [] (by taint_decide)) (fun _ _ h => h) fun _ _ _ => trivial)

theorem kgRow768_correct (M : KMul) (s : State) (hp : (kgRowK (kgRep M) 3).pre s) :
    ∃ t s', Exec isa (M.kgRow kem768) s t s' ∧ abiPreserved s s' ∧ (kgRowK (kgRep M) 3).post s s' := by
  have h : WP isa (M.kgRow kem768) s fun s' => gprPreserved s s' ∧ (kgRowK (kgRep M) 3).post s s' := by
    cases M with
    | avx2 => exact KgRow.kgRow_wp PrimsOk.avx2 (by lit_decide) (L := kem768) (.inl rfl) hp
    | avx512 => exact Z.wp_kgRow (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl (by cases M <;> lit_decide) he hg, hq⟩

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.KgNttV`, which only this module used -/

section

/-!
# ML-KEM on x86-64: `vg_mlkem768_kpke_keygen_ntt`, verified

The proof of `KgNtt.lean` with AVX2, its constant time (every address is
the entry's pointers plus constants), and its contract implying the shared
one of `Proof/MlKem/KpkeKgRowsContract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem kgNtt768_ct (M : KMul) :
    ConstantTime isa (kgNttK (kgRep M) 3).pre (kgNttK (kgRep M) 3).pub (M.kgNtt kem768) := by
  cases M
  all_goals exact RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono
    (RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp])
      (fun x y h => X86_64.Taint.agree_ofRegs fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2])
      [] (by taint_decide)) (fun _ _ h => h) fun _ _ _ => trivial)

theorem kgNtt768_correct (M : KMul) (s : State) (hp : (kgNttK (kgRep M) 3).pre s) :
    ∃ t s', Exec isa (M.kgNtt kem768) s t s' ∧ abiPreserved s s' ∧ (kgNttK (kgRep M) 3).post s s' := by
  have h : WP isa (M.kgNtt kem768) s fun s' => gprPreserved s s' ∧ (kgNttK (kgRep M) 3).post s s' := by
    cases M with
    | avx2 => exact KgNtt.kgNtt_wp PrimsOk.avx2 (by lit_decide) (L := kem768) (.inl rfl) hp
    | avx512 => exact Z.wp_kgNtt (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl (by cases M <;> lit_decide) he hg, hq⟩

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.KgH16Sel`, which this module and modules that import it used -/

section

/-!
# ML-KEM-768 on x86-64: key generation of each implementation

An implementation `v` with the fragments that absorb `m` blocks of `H`'s
sponge (`Callee4.batchHM16`) runs ML-KEM-768's key generation hashing `ek`
in the rows (`kemKeyGenH16`); any other, `kemKeyGenSel` (`Sel16.lean`).
`kgh_ctl` and `kgh_sp` take the control flow and the stack pointer of the
calls of `vg_mlkem768_kpke_keygen_ntt` and `vg_mlkem768_kpke_keygen_row` from
their proofs (`KgRowsOk`), and of the fragments from theirs (`BatchHMOk16`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64

open Lean Elab Tactic in
/-- Fails if the goal mentions the variable `v`, `b` or `p`, or a part that
calls the halves of K-PKE key generation: the kernel evaluates only the
parts that call neither the samplers nor those functions. -/
elab "closedH_in " v:ident b:ident p:ident : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  for x in [v, b, p] do
    let e ← elabTerm x none
    if g.containsFVar e.fvarId! then throwError "the goal mentions {e}"
  let calls := [``Impl.MlKem.X86_64.kemKeyGenH16, ``Impl.MlKem.X86_64.KeyGenH16.rows,
    ``Impl.MlKem.X86_64.KeyGenH16.nttAt, ``Impl.MlKem.X86_64.KeyGenH16.rowAt,
    ``Impl.MlKem.X86_64.Kem.kgNttAt, ``Impl.MlKem.X86_64.Kem.kgRowAt,
    ``Impl.MlKem.X86_64.KpkeKgRows.kgNtt, ``Impl.MlKem.X86_64.KpkeKgRows.kgRow,
    ``Impl.MlKem.X86_64.KMul.kgNtt, ``Impl.MlKem.X86_64.KMul.kgRow]
  if (g.find? fun e => e.isConst && calls.contains e.constName!).isSome then
    throwError "the goal calls the halves of K-PKE key generation"

/-- `ctlOk` of key generation hashing `ek` in the rows, of the implementation
`v` with the fragments `b` (`B`) and `p` (`P`), calling the halves of K-PKE
key generation (`hR : KgRowsOk L`). -/
tactic_template "kgh_ctl " v:ident b:ident p:ident B:ident P:ident hR:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact batchH_call_ctl (hashBlocks_batch $v $B (by decide))
    | with_reducible exact ($P).ctl
    | with_reducible exact ($hR).ntt.ctl | with_reducible exact ($hR).row.ctl
    | with_reducible exact ($v).kabs_ctl | with_reducible exact ($v).kpad_ctl | with_reducible exact ($v).ksqz_ctl
    | with_reducible exact ($v).kperm_ctl _
    | (closedH_in $v $b $p; decide +kernel) | (code_whnf; closedH_in $v $b $p; decide +kernel)
    | with_reducible exact ($v).prfs_ctl _ _ _ _ | with_reducible exact ($v).arith.cbd16.ctl
    | (code_whnf; with_reducible apply ctlOk_seq) | (code_whnf; with_reducible apply ctlOk_ite)
    | (code_whnf; with_reducible apply ctlOk_call)))

/-- That key generation hashing `ek` in the rows never writes the stack pointer. -/
tactic_template "kgh_sp " v:ident b:ident p:ident B:ident P:ident hR:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact batchH_call_sp (hashBlocks_batch $v $B (by decide))
    | with_reducible exact ($P).sp
    | with_reducible exact ($hR).ntt.sp | with_reducible exact ($hR).row.sp
    | with_reducible exact ($v).kabs_sp | with_reducible exact ($v).kpad_sp | with_reducible exact ($v).ksqz_sp
    | with_reducible exact ($v).kperm_sp _
    | (closedH_in $v $b $p; exact Code.all_of_spTest (by decide +kernel))
    | (code_whnf; closedH_in $v $b $p; exact Code.all_of_spTest (by decide +kernel))
    | with_reducible exact ($v).prfs_sp _ _ _ _ | with_reducible exact ($v).arith.cbd16.sp
    | (code_whnf; with_reducible apply all_seq) | (code_whnf; with_reducible apply all_ite)
    | (code_whnf; with_reducible apply all_call)))

open KeyGenH in
theorem keyGenHSel_verified (v : Sample4Impl) {V : KgRep} (hR : KgRowsOk V kem768w.L v.callee.mul) (WH : KgH16Wf kem768w) (T : KgH16T kem768w)
    (hK : KpkeOk kem768w.L) (W16 : KeyGen16.Kg16Wf kem768w) (W : KeyGen.KgWf kem768w.L) {k : Contract isa}
    (hk : (keyGenK kem768w.L).Implies k)
    (hctlH : ∀ (b : Nat → Prog isa) (p : Prog isa), (∀ m ≤ 3, BatchHMOk16 m (b m)) →
      BatchPOk16 p →
      ctlOk (kemKeyGenH16 kem768w v.callee b p) = true)
    (hctl16 : ∀ n c, S16Ok c → ctlOk (kemKeyGen16 kem768w v.callee (n, c)) = true)
    (hctl : ctlOk (kemKeyGen kem768w.L v.callee) = true) :
    Verified X86_64.target (kemKeyGenHSel v.callee) k := by
  unfold kemKeyGenHSel
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    exact Verified.of_correct (kemKeyGenH16_correct v hR WH hb hpb (hctlH b p (v.batchHM16 b hb) (v.batchP16 p hpb)))
      (kemKeyGenH16_ct v hR WH T hb hpb) hk
  | none, _ => exact keyGenSel_verified (n := kem768w.L.scr) (Nat.le_refl _) hK v W16 W hk hctl16 hctl
  | some _, none => exact keyGenSel_verified (n := kem768w.L.scr) (Nat.le_refl _) hK v W16 W hk hctl16 hctl

/-- No instruction of `kemKeyGenHSel c` writes the stack pointer, if none of
the functions it may run does. -/
theorem keyGenHSel_sp (v : Sample4Impl) {q : Instr → Bool}
    (hH : ∀ (b : Nat → Prog isa) (p : Prog isa), (∀ m ≤ 3, BatchHMOk16 m (b m)) →
      BatchPOk16 p →
      (kemKeyGenH16 kem768w v.callee b p).all q = true)
    (h : (kemKeyGenSel kem768w v.callee).all q = true) : (kemKeyGenHSel v.callee).all q = true := by
  unfold kemKeyGenHSel
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p => exact hH b p (v.batchHM16 b hb) (v.batchP16 p hpb)
  | none, _ => exact h
  | some _, none => exact h

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.EcP16`, which this module and modules that import it used -/

section

/-!
# ML-KEM-768 on x86-64: encapsulation with `H(ek)` given, `G` and `PRF₂` in the matrix's fragments

`kemEncapsHP16 K c g p` (`Impl/MlKem/X86_64/EncapsHP16.lean`) is
`kemEncapsH16` but for `G` and K-PKE.Encrypt's matrix and noise
(`EncapsHP16.encrypt`). The memory at `G` holds `m ‖ H(ek)` (`gI`) until the
first row's fragment, or the first two rows' at once, has computed
`(K, r) = G(m ‖ H(ek))` (`ecG`), which is then copied there (`kr_ok`): what
holds throughout (`EI`, `FE`) is stated for either. Before the fragment of row
`i` (`FP i`), `ρ` is at `SB`, the first `3 i` entries of `Â` are sampled
(`MatB16`), and the polynomials `dnL i` of `y ‖ e₁ ‖ e₂`. The fragment copies
its fourth state's input to the samplers' working space, writes the seeds, and
calls `g` or `p`, which meet `samplePK` (`BatchPOk16`): three entries of `Â`,
and the outputs of `PRF₂` from which `cbdP i j` samples polynomial `pf i + j`
(`FM`). The first two rows at once (`pair`) end as the second's fragment does
(`pair_ok`). After the three rows, every entry and every polynomial is
sampled, and K-PKE.Encrypt's tail runs as for `kemEncapsH16`
(`Enc16.tail_okT`) if every `SampleNTT` succeeded: `kemEncapsHP16_correct`.
The layout's checks (`EcP16Wf`) are evaluated for ML-KEM-768.

Constant time (`kemEncapsHP16_ct`): every piece but the fragments and the
branch on their results leaks only the pointers; the fragments sample from
the seeds of `ρ` (`samplePAt_tr`), and the branch tests `r15`, which only
`ρ` decides. `m`, `K` and `r` flow only to fixed addresses.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

namespace EncP16

open Encaps (ecR ecW ecB ecB_bases ecChk eckChk ecRH EcWfB ecC ecCg ecCA EC ecEk ecMs ecG EIn.any)
open Enc (EIn inKeep rhoE)
open VG.Impl.MlKem.X86_64.Top16 (aP rP)
open VG.Impl.MlKem.X86_64.EncapsHP16 (pf pn p0 cbdP frag frag0)

variable (K : Kem16)

/-- The input of the fourth state in the samplers' working space. -/
abbrev psP : Ptr := sc (K.oW + Sample4.oPS)
/-- Output `j` of `PRF₂` of the fragment. -/
abbrev poP (j : Nat) : Ptr := sc (K.oW + Sample4.oPO + 128 * j)

/-- The input of the fourth state of row `i`: `m ‖ H(ek)`, or `r`. -/
def psS (i : Nat) : Ptr := if i = 0 then sc oG else sigP
/-- Its length. -/
def pw (i : Nat) : Nat := if i = 0 then 64 else 32

/-- The polynomials 3 to `2 + c`. -/
def pl (c : Nat) : List Nat := (List.range c).map (3 + ·)

/-- The polynomials of `y ‖ e₁ ‖ e₂` the fragments before row `i ≤ 3` sampled:
two in each of the first two rows, from 3, and all seven after the last. -/
def dnL (i : Nat) : List Nat := if i < 3 then pl (2 * i) else List.range 7

/-- ... and the first `j` of row `i`. -/
def dl (i j : Nat) : List Nat := dnL i ++ (List.range j).map (pf i + ·)

/-! ## The checks of the layout -/

/-- A piece writing `ws` keeps `ρ` at `SB`, the first `e` entries
of `Â` and the polynomials `ns` of `y ‖ e₁ ‖ e₂`. -/
def mkeep (ws : List (Ptr × Nat)) (e : Nat) (ns : List Nat) : Bool :=
  keepB (ecB K.L) ws (sc oSB) 32 && ((List.range e).all fun e' => keepB (ecB K.L) ws (aP K e') 512) &&
    ns.all fun N => keepB (ecB K.L) ws (rP K N) 512

/-- A piece writing `ws` keeps the inputs too. -/
def pkeep (ws : List (Ptr × Nat)) (e : Nat) (ns : List Nat) : Bool :=
  inKeep K.L (ecB K.L) (eckChk K.L) (.r14, 0) ws && mkeep K ws e ns

/-- The copy of the fourth state's input of row `i`. -/
def psChk (i : Nat) : Bool :=
  copyChk (ecB K.L) (ecW K.L) (psP K) (psS i) (pw i) && pkeep K [(psP K, pw i)] (3 * i) (dnL i)

/-- The seeds of row `i`. -/
def sdChk (i : Nat) : Bool :=
  (List.range 4).all fun J => seedsChk (ecB K.L) (ecW K.L) J && pkeep K (seedW J) (3 * i) (dnL i) &&
    keepB (ecB K.L) (seedW J) (psP K) (pw i)

/-- The fragment of row `i`. -/
def smChk (i : Nat) : Bool :=
  s4_16Chk (ecB K.L) (ecW K.L) (K.oA + 512 * (3 * i)) K.oW &&
    pkeep K [(sc (K.oA + 512 * (3 * i)), 2048), (sc K.oW, 8192)] (3 * i) (dnL i)

/-- The copy of `(K, r)`, from `o`, to `G`. -/
def krChk (o e : Nat) (ns : List Nat) : Bool :=
  copyChk (ecB K.L) (ecW K.L) (sc oG) (sc o) 64 && mkeep K [(sc oG, 64)] e ns && (ecChk K.L [(sc oG, 64)] &&
    keepB (ecB K.L) [(sc oG, 64)] (.r14, 0) K.L.ekLen && keepB (ecB K.L) [(sc oG, 64)] (sc oM) 32)

/-- Polynomial `pf i + j`, from output `p0 i + j`. -/
def cbChk (i j : Nat) : Bool :=
  twoChk (ecB K.L) (ecW K.L) (poP K (p0 i + j)) 128 (rP K (pf i + j)) 512 &&
    pkeep K [(rP K (pf i + j), 512)] (3 * i + 3) (dl i j) &&
    (List.range 4).all fun j' => keepB (ecB K.L) [(rP K (pf i + j), 512)] (poP K j') 128

/-- A piece of the first two rows' samples at once keeps the eight seeds. -/
def s8keep (ws : List (Ptr × Nat)) : Bool := (List.range 8).all fun k => keepB (ecB K.L) ws (sc (34 * k)) 34

/-- ... the inputs, the eight seeds, the first
`e` entries and the polynomials 3 to `2 + c`. -/
def qkeep (ws : List (Ptr × Nat)) (e c : Nat) : Bool := pkeep K ws e (pl c) && s8keep K ws

/-- The output of `PRF₂` that polynomial `3 + j` is sampled from. -/
abbrev pqP (j : Nat) : Ptr := sc (K.oW + 8192 * (j / 2) + (Sample4.oBuf + 504 * 3 + 168 * (1 + j % 2)))

/-- The working spaces of the two groups of three seeds. -/
abbrev wA : Ptr := sc K.oW
abbrev wB : Ptr := sc (K.oW + 8192)

/-- Polynomial `3 + j` of the first two rows. -/
def cqChk (j : Nat) : Bool :=
  twoChk (ecB K.L) (ecW K.L) (pqP K j) 128 (rP K (3 + j)) 512 && qkeep K [(rP K (3 + j), 512)] 0 j &&
    (keepB (ecB K.L) [(rP K (3 + j), 512)] (wA K) 4384 && keepB (ecB K.L) [(rP K (3 + j), 512)] (wB K) 4384)

/-- The first two rows at once. -/
structure PairWf : Prop where
  sd : ∀ k < 8, seedsChk (ecB K.L) (ecW K.L) k = true
  sk : pkeep K [(sc 0, 272)] 0 [] = true
  a : s4_16Chk (ecB K.L) (ecW K.L) K.oA K.oW = true
  b : s4_16Chk (ecB K.L) (ecW K.L) (K.oA + 1536) (K.oW + 8192) 102 = true
  ak : qkeep K (halfW K.oA K.oW) 0 4 = true
  bk : qkeep K (halfW (K.oA + 1536) (K.oW + 8192)) 3 4 = true
  aB : keepB (ecB K.L) (halfW K.oA K.oW) (wB K) 4384 = true
  bA : keepB (ecB K.L) (halfW (K.oA + 1536) (K.oW + 8192)) (wA K) 4384 = true
  q : sqPChk (ecB K.L) (ecW K.L) K.oW oG = true
  qk : qkeep K (sqW K.oW) 0 0 = true
  kr : krChk K (K.oW + (Sample4.oBuf + 504 * 3)) 0 [] = true
  krK : s8keep K [(sc oG, 64)] = true
  krA : keepB (ecB K.L) [(sc oG, 64)] (wA K) 4384 = true
  krB : keepB (ecB K.L) [(sc oG, 64)] (wB K) 4384 = true
  c : ∀ j < 4, cqChk K j = true

/-- What the matrix and the noise need of the layout, evaluated for ML-KEM-768. -/
structure EcP16Wf : Prop extends Encaps16.Ec16Wf K where
  k3 : K.L.k = 3
  -- the inputs
  i₁ : copyChk (ecRH K.L ++ ecW K.L) (ecW K.L) sigP (.rsi, 0) 32 = true
  i₁K : ecChk K.L [(sigP, 32)] = true
  i₂S : keepB (ecB K.L) [(sc oM, 32)] sigP 32 = true
  i₃ : copyChk (ecB K.L) (ecW K.L) (sc oG) (.rbp, 0) 32 = true
  i₃K : ecChk K.L [(sc oG, 32)] = true
  i₃M : keepB (ecB K.L) [(sc oG, 32)] (sc oM) 32 = true
  i₃S : keepB (ecB K.L) [(sc oG, 32)] sigP 32 = true
  -- the rows
  ps : ∀ i < 3, psChk K i = true
  sd : ∀ i < 3, sdChk K i = true
  sm : ∀ i < 3, smChk K i = true
  kr : krChk K (K.oW + Sample4.oPO) 3 [] = true
  krP : ∀ j < 3, keepB (ecB K.L) [(sc oG, 64)] (poP K j) 128 = true
  cb : ∀ i < 3, ∀ j < pn i, cbChk K i j = true
  fK : pkeep K [] 9 (dnL 3) = true
  pr : PairWf K
  -- constant time
  rT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r14]) (copy (sc oSB) (.r14, 0 + 384 * K.L.k) 32)
    h).isSome = true
  psT₀ : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r14]) (copy (psP K) (sc oG) 64)
    h).isSome = true
  psT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r14]) (copy (psP K) sigP 32)
    h).isSome = true
  krT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r14]) (copy (sc oG) (sc (K.oW + Sample4.oPO)) 64)
    h).isSome = true
  krT₈ : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r14])
    (copy (sc oG) (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64) h).isSome = true

variable {K}

theorem pn_spec : ∀ i < 3, p0 i + pn i ≤ 3 ∧ pf i + 3 ≤ 256 ∧ ∀ N ∈ dnL (i + 1), N ∈ dl i (pn i) := by
  decide

theorem dl_succ (i j : Nat) : dl i (j + 1) = dl i j ++ [pf i + j] := by
  simp only [dl, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

theorem pl_succ (c : Nat) : pl (c + 1) = pl c ++ [3 + c] := by
  simp only [pl, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem dnL_three : ∀ N < 7, N ∈ dnL 3 := by decide

/-! ## What the pieces keep -/

/-- `m ‖ H(ek)`, the input of `G`. -/
abbrev gI (K : Kem16) (σ : State) : List Byte × List Byte := (ecMs σ, H (ecEk K.L σ))

/-- `ρ` of the key. -/
abbrev ρE (K : Kem16) (σ : State) : List Byte := rhoE K.L (ecEk K.L σ)

section
variable (W : EcWfB K.L) (σ : State) (g : List Byte × List Byte)

/-- The inputs, from a run from `σ`, with `g` at `G`. -/
abbrev EI (s : State) : Prop := EIn K.L (ecCg W σ g.1) (.r14, 0) (ecEk K.L σ) (ecMs σ) g.2 s

/-- With `ρ` at `SB`, the first `e` entries of `Â` and the polynomials `ns`. -/
structure FE (e : Nat) (ns : List Nat) (s : State) : Prop where
  ei : EI W σ g s
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = ρE K σ
  mat : MatB16 K.L.k K.oA (ρE K σ) e s
  rr : ∀ N ∈ ns, PolyIsW 16 s.mem (pa s (rP K N)) (cbd g.2 N)

/-- Before the fragment of row `i`. -/
abbrev FP (i : Nat) (s : State) : Prop := FE W σ g (3 * i) (dnL i) s

/-- What the fourth state of row `i` absorbs, with `g` at `G`. -/
def pb (i : Nat) : List Byte := if i = 0 then g.1 ++ g.2 else g.2

/-- After the copy of it and the first `J` seeds of row `i`. -/
structure FS (i J : Nat) (s : State) : Prop where
  fp : FP W σ g i s
  ps : bytesAt s.mem (pa s (psP K)) (pw i) = pb g i
  sd : SeedsIs (ρE K σ) K.L.k (3 * i) J s

/-- After the fragment of row `i` and the first `j` of its polynomials. -/
structure FM (i j : Nat) (s : State) : Prop where
  fe : FE W σ (ecG K.L σ) (3 * i + 3) (dl i j) s
  po : ∀ j' < pn i, bytesAt s.mem (pa s (poP K (p0 i + j'))) 128 = prf 2 (ecG K.L σ).2 (BitVec.ofNat 8 (pf i + j'))

/-- After the fragment of the first row: `(K, r)` and the outputs of `PRF₂`. -/
structure FN (s : State) : Prop where
  fe : FE W σ (gI K σ) 3 [] s
  k : bytesAt s.mem (pa s (sc (K.oW + Sample4.oPO))) 32 = (ecG K.L σ).1
  r : bytesAt s.mem (pa s (sc (K.oW + Sample4.oPO + 32))) 32 = (ecG K.L σ).2
  po : ∀ j' < 2, bytesAt s.mem (pa s (poP K (1 + j'))) 128 = prf 2 (ecG K.L σ).2 (BitVec.ofNat 8 (3 + j'))

end

section
variable {W : EcWfB K.L} {σ : State} {g : List Byte × List Byte}

theorem mkeep_spec {ws : List (Ptr × Nat)} {e : Nat} {ns : List Nat} (hc : mkeep K ws e ns = true) :
    keepB (ecB K.L) ws (sc oSB) 32 = true ∧
      (∀ e' < e, keepB (ecB K.L) ws (aP K e') 512 = true) ∧ ∀ N ∈ ns, keepB (ecB K.L) ws (rP K N) 512 = true := by
  simp only [mkeep, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

theorem pkeep_spec {ws : List (Ptr × Nat)} {e : Nat} {ns : List Nat} (hc : pkeep K ws e ns = true) :
    inKeep K.L (ecB K.L) (eckChk K.L) (.r14, 0) ws = true ∧ keepB (ecB K.L) ws (sc oSB) 32 = true ∧
      (∀ e' < e, keepB (ecB K.L) ws (aP K e') 512 = true) ∧ ∀ N ∈ ns, keepB (ecB K.L) ws (rP K N) 512 = true := by
  rw [pkeep, Bool.and_eq_true] at hc
  exact ⟨hc.1, mkeep_spec hc.2⟩

theorem FE.lay {e : Nat} {ns : List Nat} {s : State} (h : FE W σ g e ns s) : Lay (ecR K.L) (ecW K.L) s :=
  (ecCg W σ g.1).lay h.ei.out

theorem FE.ec {e : Nat} {ns : List Nat} {s : State} (h : FE W σ g e ns s) : (encapsK K.L).pre σ ∧ EC K.L σ s :=
  ⟨h.ei.out.1, h.ei.out.2.ec⟩

/-- A piece writing `ws` and keeping `r15` keeps `FE`. -/
theorem FE.keep {e e' : Nat} {ns ns' : List Nat} {s s' : State} (h : FE W σ g e ns s) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (h15 : s'.gpr .r15 = s.gpr .r15) (hc : pkeep K ws e' ns' = true) (he : e ≤ e')
    (hn : ∀ N ∈ ns, N ∈ ns') : FE W σ g e ns s' := by
  obtain ⟨hE, hS, hA, hR⟩ := pkeep_spec hc
  have L₀ := h.lay
  exact ⟨h.ei.keep hP hE, by rw [L₀.keepBytes hP hS]; exact h.sb,
    ⟨by rw [h15]; exact h.mat.r15,
      fun e he' f hf => L₀.keepPoly16 hP (hA e (Nat.lt_of_lt_of_le he' he)) (h.mat.mat e he' f hf)⟩,
    fun N hN => L₀.keepPoly16 hP (hR N (hn N hN)) (h.rr N hN)⟩

/-- Three more entries. -/
theorem FE.three {e : Nat} {ns : List Nat} {s s' : State} (h : FE W σ g e ns s) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (hc : pkeep K ws e ns = true) (m : MatB16 K.L.k K.oA (ρE K σ) (e + 3) s') :
    FE W σ g (e + 3) ns s' := by
  obtain ⟨hE, hS, _, hR⟩ := pkeep_spec hc
  have L₀ := h.lay
  exact ⟨h.ei.keep hP hE, by rw [L₀.keepBytes hP hS]; exact h.sb, m, fun N hN => L₀.keepPoly16 hP (hR N hN) (h.rr N hN)⟩

/-- A polynomial of `y ‖ e₁ ‖ e₂`. -/
theorem FE.cbd {A : Arith} (hA : ArithOk A) {e o N : Nat} {ns : List Nat} {s : State} (h : FE W σ g e ns s)
    (hc : twoChk (ecB K.L) (ecW K.L) (sc o) 128 (rP K N) 512 = true) (hk : pkeep K [(rP K N, 512)] e ns = true)
    (hb : bytesAt s.mem (pa s (sc o)) 128 = prf 2 g.2 (BitVec.ofNat 8 N)) :
    WP isa (cbd2_16At A (sc o) (rP K N)) s fun s' => PPost s s' [(rP K N, 512)] ∧ FE W σ g e (ns ++ [N]) s' := by
  refine WP.mono (cbd2_16At_okL hA h.lay rbx_na hc) fun s' ⟨hP, hp⟩ => ⟨hP, ?_⟩
  have k := h.keep hP.b (hP.cs .r15 (by decide)) hk (Nat.le_refl _) fun _ h => h
  refine ⟨k.ei, k.sb, k.mat, fun N' hN => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hN
  rcases hN with hN' | rfl
  · exact k.rr N' hN'
  · rw [hb, ← hP.pa rbx_cs] at hp; exact hp

theorem EI.at {s : State} (h : EI W σ g s) : bytesAt s.mem (pa s (sc oG)) 64 = g.1 ++ g.2 := by
  rw [show 64 = 32 + 32 from rfl, VG.Proof.MlKem.bytesAt_add, h.out.2.k, ← h.r, pa, pa, off_add]

/-- The copy of `(K, r)` to `G`. -/
theorem FE.kr {o e : Nat} {s : State} (h : FE W σ (gI K σ) e [] s) (hc : krChk K o e [] = true)
    (hk : bytesAt s.mem (pa s (sc o)) 32 = (ecG K.L σ).1) (hr : bytesAt s.mem (pa s (sc (o + 32))) 32 = (ecG K.L σ).2) :
    WP isa (copy (sc oG) (sc o) 64) s fun s' => PPost s s' [(sc oG, 64)] ∧ FE W σ (ecG K.L σ) e [] s' := by
  simp only [krChk, Bool.and_eq_true] at hc
  obtain ⟨⟨hcp, hm⟩, ⟨hE, hek⟩, hM⟩ := hc
  obtain ⟨hS, hA, _⟩ := mkeep_spec hm
  have L₀ := h.lay
  refine WP.mono (copy_okL L₀ (dst := sc oG) (src := sc o) (n := 64) (show Reg.rbx ≠ .rdi by decide) hcp) fun s' ⟨hP, hb⟩ => ⟨hP, ?_⟩
  rw [← hP.pa rbx_cs] at hb
  have hK : bytesAt s'.mem (pa s' (sc oG)) 32 = (ecG K.L σ).1 := by
    rw [← bytesAt_take _ _ (show 32 ≤ 64 by decide), hb, bytesAt_take _ _ (show 32 ≤ 64 by decide), hk]
  have hR : bytesAt s'.mem (pa s' sigP) 32 = (ecG K.L σ).2 := by
    have e := congrArg (List.drop 32) hb
    rw [bytesAt_drop _ _ (show 32 ≤ 64 by decide), bytesAt_drop _ _ (show 32 ≤ 64 by decide), pa, pa, off_add, off_add] at e
    rw [← hr]; exact e
  exact ⟨⟨⟨h.ei.out.1, h.ei.out.2.ec.step W h.ei.out.1 hP.b hE, hK⟩, by rw [L₀.keepBytes hP.b hek]; exact h.ei.ek,
      by rw [L₀.keepBytes hP.b hM]; exact h.ei.m, hR⟩, by rw [L₀.keepBytes hP.b hS]; exact h.sb,
    ⟨by rw [hP.cs .r15 (by decide)]; exact h.mat.r15, fun e he f hf => L₀.keepPoly16 hP.b (hA e he) (h.mat.mat e he f hf)⟩,
    fun _ h => absurd h List.not_mem_nil⟩

end

/-! ## The first two rows at once -/

open S8 (Sq3 PO KO) in
section

/-- With the eight seeds written, the first `e` entries and the polynomials 3 to `2 + c`. -/
structure FQ (W : EcWfB K.L) (σ : State) (g : List Byte × List Byte) (e c : Nat) (s : State) : Prop where
  fe : FE W σ g e (pl c) s
  sd : SeedsIs (ρE K σ) 3 0 8 s

/-- The seeds of the two groups. -/
abbrev sB (K : Kem16) (σ : State) (e k : Nat) : List Byte := sd4 (ρE K σ) 3 e k

theorem rhoE_length (W : EcWfB K.L) {σ s : State} {g : List Byte × List Byte} {e c : Nat} (h : FQ W σ g e c s) :
    (ρE K σ).length = 32 := by
  rw [← h.sd.sb]; simp only [bytesAt, List.length_map, List.length_range]

theorem sd4_length {ρ : List Byte} (h : ρ.length = 32) (n e k : Nat) : (sd4 ρ n e k).length = 34 := by
  simp only [matSeed, List.length_append, h, List.length_cons, List.length_nil]

variable {W : EcWfB K.L} {σ : State} {g : List Byte × List Byte}

/-- A piece writing `ws` keeps the seeds. -/
theorem seeds_keep {s s' : State} (L : Lay (ecR K.L) (ecW K.L) s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) {ρ : List Byte}
    (h : SeedsIs ρ 3 0 8 s) (hs : keepB (ecB K.L) ws (sc oSB) 32 = true) (hc : s8keep K ws = true) : SeedsIs ρ 3 0 8 s' := by
  simp only [s8keep, List.all_eq_true, List.mem_range] at hc
  exact ⟨by rw [L.keepBytes hP hs]; exact h.sb, fun k hk => by rw [L.keepBytes hP (hc k hk)]; exact h.seeds k hk⟩

/-- A piece writing `ws` and keeping `r15` keeps `FQ`. -/
theorem FQ.keep {e c e' c' : Nat} {s s' : State} (h : FQ W σ g e c s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : qkeep K ws e' c' = true) (he : e ≤ e') (hcc : c ≤ c') : FQ W σ g e c s' := by
  rw [qkeep, Bool.and_eq_true] at hc
  exact ⟨h.fe.keep hP h15 hc.1 he fun N hN => by
      simp only [pl, List.mem_map, List.mem_range] at hN ⊢
      obtain ⟨j, hj, e⟩ := hN; exact ⟨j, Nat.lt_of_lt_of_le hj hcc, e⟩,
    seeds_keep h.fe.lay hP h.sd (pkeep_spec hc.1).2.1 hc.2⟩

theorem FQ.seed {e c : Nat} {s : State} (h : FQ W σ g e c s) {b : Nat} (hb : b + 4 ≤ 8) :
    ∀ k < 4, seed4 s.mem (pa s (sc (34 * b))) k = sB K σ b k := fun k hk => by
  unfold seed4
  rw [pa, off_add, show 34 * b + 34 * k = 34 * (b + k) by omega_using []]
  have := h.sd.seeds (b + k) (by omega_using [hb, hk])
  rwa [Nat.zero_add] at this

/-- With the two groups' states, after `n` squeezes. -/
structure FR (W : EcWfB K.L) (σ : State) (g : List Byte × List Byte) (n c : Nat) (s : State) : Prop where
  q : FQ W σ g 0 c s
  a : Sq3 s.mem (pa s (wA K)) (sB K σ 0) n
  b : Sq3 s.mem (pa s (wB K)) (sB K σ 3) n

/-- With the outputs of `PRF₂` too. -/
structure FT (W : EcWfB K.L) (σ : State) (g : List Byte × List Byte) (c : Nat) (s : State) : Prop extends FR W σ g 3 c s where
  pA : PO s.mem (pa s (wA K)) (ecG K.L σ).2 2 3
  pB : PO s.mem (pa s (wB K)) (ecG K.L σ).2 4 3

theorem Lay.keepPO {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay rbs wbs s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) {p : Ptr}
    (hc : keepB (rbs ++ wbs) ws p 4384 = true) {sg : List Byte} {N : Nat} (h : PO s.mem (pa s p) sg N 3) :
    PO s'.mem (pa s' p) sg N 3 := by
  rw [hP.pa (keepB_cs hc)]
  exact h.frame (Nat.le_refl _) hP.frame fun r hr => (L.fdisj hc r hr).sub_left (Offset.sub_base _ (by decide))

variable (V : EcP16Wf K)
include V

theorem seedsQ_ok {s : State} (h : FP V.toEcWfB σ g 0 s) :
    WP isa (seqR (fun k => seedAt k (k / 3) (k % 3)) 0 8) s (FQ V.toEcWfB σ g 0 0) := by
  have := seeds_ok (n := 3) (e := 0) (ecB_bases K.L) V.pr.sd (by decide) h.lay h.sb
  simp only [Nat.zero_add] at this
  exact WP.mono this fun s' ⟨hP, hS⟩ =>
    ⟨h.keep hP.b (hP.cs .r15 (by decide)) V.pr.sk (Nat.le_refl _) fun _ h => h, hS.sd⟩

theorem startQA_ok {s : State} (h : FQ V.toEcWfB σ g 0 0 s) : WP isa (start16 0 K.oA K.oW) s fun s' =>
    FQ V.toEcWfB σ g 0 0 s' ∧ Sq3 s'.mem (pa s' (wA K)) (sB K σ 0) 0 :=
  WP.mono (start16_ok (by decide) (S4H16.of h.fe.lay V.pr.a) (h.seed (b := 0) (by decide))) fun _ ⟨hP, q⟩ =>
    ⟨h.keep hP.b (hP.cs .r15 (by decide)) V.pr.ak (Nat.le_refl _) (Nat.zero_le _), q.three⟩

theorem startQB_ok {s : State} (h : FQ V.toEcWfB σ g 0 0 s) (q : Sq3 s.mem (pa s (wA K)) (sB K σ 0) 0) :
    WP isa (start16 102 (K.oA + 1536) (K.oW + 8192)) s (FR V.toEcWfB σ g 0 0) :=
  WP.mono (start16_ok (by decide) (S4H16.of h.fe.lay V.pr.b) (h.seed (b := 3) (by decide))) fun _ ⟨hP, q'⟩ =>
    ⟨h.keep hP.b (hP.cs .r15 (by decide)) V.pr.bk (Nat.zero_le _) (Nat.zero_le _),
      h.fe.lay.keepSq hP.b V.pr.bA (by decide) (by decide) q, q'.three⟩

/-- The squeezes compute `(K, r)` and the outputs of `PRF₂(r, ·)`. -/
theorem squeezeQ_ok {s : State} (h : FR V.toEcWfB σ (gI K σ) 0 0 s) : WP isa (squeezeG16 K.oW oG) s fun s' =>
    FT V.toEcWfB σ (gI K σ) 0 s' ∧ KO s'.mem (pa s' (wA K)) (ecMs σ ++ H (ecEk K.L σ)) :=
  have hl := sd4_length (rhoE_length V.toEcWfB h.q) 3
  WP.mono (squeezeG16_ok (.of h.q.fe.lay V.pr.q) (hl 0) (hl 3) h.a h.b) fun _ ⟨hP, q, k, p⟩ => by
    rw [EI.at h.q.fe.ei] at k p
    exact ⟨⟨⟨h.q.keep hP.b (hP.cs .r15 (by decide)) V.pr.qk (Nat.le_refl _) (Nat.le_refl _), q.1, q.2⟩, p.1, p.2⟩, k⟩

theorem krQ_ok {s : State} (h : FT V.toEcWfB σ (gI K σ) 0 s) (k : KO s.mem (pa s (wA K)) (ecMs σ ++ H (ecEk K.L σ))) :
    WP isa (copy (sc oG) (sc (K.oW + (Sample4.oBuf + 504 * 3))) 64) s (FT V.toEcWfB σ (ecG K.L σ) 0) := by
  have L₀ := h.q.fe.lay
  refine WP.mono (h.q.fe.kr V.pr.kr (by have := k.1; rwa [pa, off_add] at this)
    (by have := k.2; rwa [pa, off_add, ← Nat.add_assoc] at this)) fun s' ⟨hP, f⟩ => ?_
  have hs := V.pr.kr
  simp only [krChk, Bool.and_eq_true] at hs
  exact ⟨⟨⟨f, seeds_keep L₀ hP.b h.q.sd (mkeep_spec hs.1.2).1 V.pr.krK⟩, L₀.keepSq hP.b V.pr.krA (by decide) (by decide) h.a,
    L₀.keepSq hP.b V.pr.krB (by decide) (by decide) h.b⟩, Lay.keepPO L₀ hP.b V.pr.krA h.pA, Lay.keepPO L₀ hP.b V.pr.krB h.pB⟩

theorem cbdQ_ok {A : Arith} (hA : ArithOk A) {j : Nat} (hj : j < 4) {s : State} (h : FT V.toEcWfB σ (ecG K.L σ) j s) :
    WP isa (EncapsHP16.cbd8 K A j) s (FT V.toEcWfB σ (ecG K.L σ) (j + 1)) := by
  have hc := V.pr.c j hj
  simp only [cqChk, qkeep, Bool.and_eq_true] at hc
  obtain ⟨⟨hcb, hk, hs⟩, kA, kB⟩ := hc
  have L₀ := h.q.fe.lay
  have e : bytesAt s.mem (pa s (pqP K j)) 128 = prf 2 (ecG K.L σ).2 (BitVec.ofNat 8 (3 + j)) := by
    rcases (by omega_using [hj] : j < 2 ∨ 2 ≤ j ∧ j - 2 < 2) with h3 | ⟨h3, h3'⟩
    · have := h.pA (1 + j) (by omega_using [h3]) (by omega_using [])
      rw [pa, off_add, show 2 + (1 + j) = 3 + j by omega_using []] at this
      rwa [pqP, Nat.div_eq_of_lt h3, Nat.mod_eq_of_lt h3, Nat.mul_zero, Nat.add_zero]
    · have := h.pB (1 + (j - 2)) (by omega_using [h3']) (by omega_using [])
      rw [pa, off_add, show 4 + (1 + (j - 2)) = 3 + j by omega_using [h3]] at this
      rwa [pqP, show j / 2 = 1 by omega_using [h3, hj], show j % 2 = j - 2 by omega_using [h3, hj], Nat.mul_one]
  refine WP.mono (h.q.fe.cbd hA hcb hk e) fun s' ⟨hP, f⟩ => ?_
  rw [← pl_succ] at f
  exact ⟨⟨⟨f, seeds_keep L₀ hP.b h.q.sd (pkeep_spec hk).2.1 hs⟩, L₀.keepSq hP.b kA (by decide) (by decide) h.a,
    L₀.keepSq hP.b kB (by decide) (by decide) h.b⟩, Lay.keepPO L₀ hP.b kA h.pA, Lay.keepPO L₀ hP.b kB h.pB⟩

theorem finQA_ok {cm : Bool} {s : State} (h : FT V.toEcWfB σ g 4 s) : WP isa (fin3At 0 K.oA K.oW cm) s fun s' =>
    FQ V.toEcWfB σ g 3 4 s' ∧ Sq3 s'.mem (pa s' (wB K)) (sB K σ 3) 3 := by
  have hB := h.q.seed (b := 0) (by decide)
  have hc := V.pr.ak
  rw [qkeep, Bool.and_eq_true] at hc
  have L₀ := h.q.fe.lay
  exact WP.mono (fin3At_ok (by decide) (S4H16.of L₀ V.pr.a) hB h.a) fun s' hP => ⟨⟨h.q.fe.three hP.b hc.1
      (EkF16.MatB16.three (K := K) h.q.fe.mat L₀ hP.b (pkeep_spec hc.1).2.2.1 (by rw [V.k3]; exact hP.r15) (by rw [V.k3]; exact hP.res)),
    seeds_keep L₀ hP.b h.q.sd (pkeep_spec hc.1).2.1 hc.2⟩, L₀.keepSq hP.b V.pr.aB (by decide) (by decide) h.b⟩

theorem finQB_ok {cm : Bool} {s : State} (h : FQ V.toEcWfB σ g 3 4 s) (q : Sq3 s.mem (pa s (wB K)) (sB K σ 3) 3) :
    WP isa (fin3At 102 (K.oA + 1536) (K.oW + 8192) cm) s (FP V.toEcWfB σ g 2) := by
  have hB := h.seed (b := 3) (by decide)
  have hc := V.pr.bk
  rw [qkeep, Bool.and_eq_true] at hc
  have L₀ := h.fe.lay
  exact WP.mono (fin3At_ok (by decide) (S4H16.of L₀ V.pr.b) hB q) fun s' hP => h.fe.three hP.b hc.1
    (EkF16.MatB16.three (K := K) h.fe.mat L₀ hP.b (pkeep_spec hc.1).2.2.1 (by rw [V.k3]; exact hP.r15) (by rw [V.k3]; exact hP.res))

theorem pair_ok {cm : Bool} {A : Arith} (hA : ArithOk A) {s : State} (h : FP V.toEcWfB σ (gI K σ) 0 s) :
    WP isa (EncapsHP16.pair K A cm) s (FP V.toEcWfB σ (ecG K.L σ) 2) := by
  unfold EncapsHP16.pair
  refine WP.seq (WP.mono (seedsQ_ok V h) fun s₁ h₁ => WP.seq (WP.mono (startQA_ok V h₁) fun s₂ h₂ =>
    WP.seq (WP.mono (startQB_ok V h₂.1 h₂.2) fun s₃ h₃ => WP.seq (WP.mono (squeezeQ_ok V h₃) fun s₄ h₄ =>
      WP.seq (WP.mono (krQ_ok V h₄.1 h₄.2) fun s₅ h₅ => WP.seq
      (WP.mono (seqR_ok (I := FT V.toEcWfB σ (ecG K.L σ)) 4 0 (fun j _ hj s hs => cbdQ_ok V hA (by omega_using [hj]) hs) s₅ h₅)
        fun s₆ h₆ => WP.seq (WP.mono (finQA_ok V h₆) fun s₇ h₇ => finQB_ok V h₇.1 h₇.2)))))))

end

/-! ## A row -/

section
variable (V : EcP16Wf K) {σ : State} {g : List Byte × List Byte}
include V

theorem ps_ok {i : Nat} (hi : i < 3) {s : State} (h : FP V.toEcWfB σ g i s) :
    WP isa (copy (psP K) (psS i) (pw i)) s (FS V.toEcWfB σ g i 0) := by
  have hc := V.ps i hi
  simp only [psChk, Bool.and_eq_true] at hc
  have e : bytesAt s.mem (pa s (psS i)) (pw i) = pb g i := by
    unfold psS pw pb
    split
    · exact EI.at h.ei
    · exact h.ei.r
  refine WP.mono (copy_okL h.lay (by unfold psS; split <;> decide) hc.1) fun s' ⟨hP, hb⟩ => ?_
  have f := h.keep hP.b (hP.cs .r15 (by decide)) hc.2 (Nat.le_refl _) fun _ h => h
  exact ⟨f, by rw [hP.pa rbx_cs, hb, e], ⟨f.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

theorem seedP_ok {i : Nat} (hi : i < 3) {J : Nat} (hJ : J < 4) {s : State} (h : FS V.toEcWfB σ g i J s) :
    WP isa (seedAt J ((3 * i + J) / 3) ((3 * i + J) % 3)) s (FS V.toEcWfB σ g i (J + 1)) := by
  have hsd := V.sd i hi
  simp only [sdChk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hsd
  obtain ⟨⟨hs, hk⟩, hB⟩ := hsd J hJ
  have := seed_step h.fp.lay (ecB_bases K.L) (by omega_using [hi, hJ]) hs h.sd
  rw [V.k3] at this
  refine WP.mono this fun s' ⟨hP, hS⟩ =>
    ⟨h.fp.keep hP.b (hP.cs .r15 (by decide)) hk (Nat.le_refl _) fun _ h => h, ?_, by rw [V.k3]; exact hS⟩
  rw [h.fp.lay.keepBytes hP.b hB]; exact h.ps

/-- The fourth state's input and the seeds of row `i`, before `c`. -/
def preC (K : Kem16) (i : Nat) (c : Prog isa) : Prog isa :=
  .seq (copy (psP K) (psS i) (pw i)) (.seq (seedAt 0 ((3 * i + 0) / 3) ((3 * i + 0) % 3))
    (.seq (seedAt 1 ((3 * i + 1) / 3) ((3 * i + 1) % 3)) (.seq (seedAt 2 ((3 * i + 2) / 3) ((3 * i + 2) % 3))
      (.seq (seedAt 3 ((3 * i + 3) / 3) ((3 * i + 3) % 3)) c))))

theorem preC_ok {i : Nat} (hi : i < 3) {c : Prog isa} {Q : State → Prop} {s : State} (h : FP V.toEcWfB σ g i s)
    (hc : ∀ s', FS V.toEcWfB σ g i 4 s' → WP isa c s' Q) : WP isa (preC K i c) s Q :=
  WP.seq (WP.mono (ps_ok V hi h) fun _ h => WP.seq (WP.mono (seedP_ok V hi (by decide) h) fun _ h =>
    WP.seq (WP.mono (seedP_ok V hi (by decide) h) fun _ h => WP.seq (WP.mono (seedP_ok V hi (by decide) h) fun _ h =>
      WP.seq (WP.mono (seedP_ok V hi (by decide) h) fun s' h => hc s' h)))))

/-- The entries of row `i`, and what the fourth state computes. -/
theorem samp_ok {n : String} {b : Bool} {p : Prog isa} (hp : BatchPOk16 p b) {N : Nat} (hN : N + 3 ≤ 256) {i : Nat}
    (hi : i < 3) {s : State} (h : FS V.toEcWfB σ g i 4 s) :
    WP isa (Encaps.samplePAt n p N (aP K (3 * i)) (sc K.oW)) s fun s' =>
      FE V.toEcWfB σ g (3 * i + 3) (dnL i) s' ∧ (∀ o, pa s' (sc o) = pa s (sc o)) ∧ POut b N (pa s (sc K.oW)) s.mem s'.mem := by
  have hsm := V.sm i hi
  simp only [smChk, Bool.and_eq_true] at hsm
  refine WP.mono (samplePAt_ok hp hN (SHH16.of h.fp.lay hsm.1)) fun s' h' => ⟨h.fp.three h'.b hsm.2 ?_, fun _ => h'.b.pa rbx_bases, h'.pout⟩
  refine EkF16.MatB16.three (K := K) h.fp.mat h.fp.lay h'.b (pkeep_spec hsm.2).2.2.1 ?_ fun t ht f hf => ?_
  · rw [h'.r15, all3_16, range_all_congr fun k hk => congrArg (fun B => (sampleNTT minIterations B).isSome)
      (seed4_eq h.sd (k := k) (by omega_using [hk]))]
  · have := h'.res t ht f (by rw [seed4_eq h.sd (by omega_using [ht])]; exact hf)
    rwa [poly4W, pBytes_true, pa, off_add] at this

theorem cbdP_ok {A : Arith} (hA : ArithOk A) {i : Nat} (hi : i < 3) {j : Nat} (hj : j < pn i) {s : State}
    (h : FM V.toEcWfB σ i j s) : WP isa (cbdP K A i j) s (FM V.toEcWfB σ i (j + 1)) := by
  have hp := (pn_spec i hi).1
  have hc := V.cb i hi j hj
  simp only [cbChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨hcb, hk⟩, hkp⟩ := hc
  refine WP.mono (h.fe.cbd hA hcb hk (h.po j hj)) fun s' ⟨hP, f⟩ => ⟨by rw [dl_succ]; exact f, fun j' hj' => ?_⟩
  rw [h.fe.lay.keepBytes hP.b (hkp (p0 i + j') (by omega_using [hp, hj']))]; exact h.po j' hj'

/-- The polynomials of row `i`. -/
theorem cbds_ok {A : Arith} (hA : ArithOk A) {i : Nat} (hi : i < 3) {s : State} (h : FM V.toEcWfB σ i 0 s) :
    WP isa (seqR (cbdP K A i) 0 (pn i)) s (FP V.toEcWfB σ (ecG K.L σ) (i + 1)) := by
  refine WP.mono (seqR_ok (I := FM V.toEcWfB σ i) (pn i) 0
    (fun j _ hj s hs => cbdP_ok V hA hi (by omega_using [hj]) hs) s h) fun s' h' => ?_
  rw [Nat.zero_add] at h'
  exact ⟨h'.fe.ei, h'.fe.sb, h'.fe.mat, fun N hN => h'.fe.rr N ((pn_spec i hi).2.2 N hN)⟩

/-- The first row's samples. -/
theorem samp0_ok {n : String} {p : Prog isa} (hp : BatchPOk16 p true) {s : State} (h : FS V.toEcWfB σ (gI K σ) 0 4 s) :
    WP isa (Encaps.samplePAt n p 2 (aP K (3 * 0)) (sc K.oW)) s (FN V.toEcWfB σ) :=
  WP.mono (samp_ok V hp (by decide) (by decide) h) fun s' ⟨f, e, o⟩ => by
    have hb : bytesAt s.mem (pa s (psP K)) 64 = ecMs σ ++ H (ecEk K.L σ) := h.ps
    rw [POut, KeyGenH.pa_off, hb] at o
    obtain ⟨⟨k, r⟩, q⟩ := o
    rw [KeyGenH.pa_off, ← e] at k r
    refine ⟨f, k, r, fun j hj => ?_⟩
    have := q (1 + j) (by omega_using [hj]) (by omega_using [])
    rw [KeyGenH.pa_off, ← e, show 2 + (1 + j) = 3 + j by omega_using []] at this
    rw [poP, Nat.add_assoc]; exact this

/-- `(K, r)` of the first row, to `G`. -/
theorem kr0_ok {s : State} (h : FN V.toEcWfB σ s) :
    WP isa (copy (sc oG) (sc (K.oW + Sample4.oPO)) 64) s (FM V.toEcWfB σ 0 0) :=
  WP.mono (h.fe.kr V.kr h.k h.r) fun _ ⟨hP, f⟩ => ⟨f, fun j hj => by
    have hj' : j < 2 := hj
    exact (h.fe.lay.keepBytes hP.b (V.krP (1 + j) (by omega_using [hj']))).trans (h.po j hj')⟩

/-- The samples of another row. -/
theorem sampP_ok {n : String} {p : Prog isa} (hp : BatchPOk16 p) {i : Nat} (hi : i < 3) (h0 : 0 < i) {s : State}
    (h : FS V.toEcWfB σ (ecG K.L σ) i 4 s) :
    WP isa (Encaps.samplePAt n p (pf i) (aP K (3 * i)) (sc K.oW)) s (FM V.toEcWfB σ i 0) :=
  WP.mono (samp_ok V hp (pn_spec i hi).2.1 hi h) fun s' ⟨f, e, o⟩ => by
    have hn : i ≠ 0 := by omega_using [h0]
    have e₀ : p0 i = 0 := ifn hn _ _
    have hps := h.ps
    rw [pw, ifn hn, pb, ifn hn] at hps
    refine ⟨by rw [dl, List.range_zero, List.map_nil, List.append_nil]; exact f, fun j hj => ?_⟩
    have hp3 := (pn_spec i hi).1
    have := o j (by omega_using [hp3, hj])
    rw [KeyGenH.pa_off, KeyGenH.pa_off, hps, ← e] at this
    rw [e₀, Nat.zero_add, poP, Nat.add_assoc]; exact this

end

theorem frag0_eq (A : Arith) (n : String) (p : Prog isa) : frag0 K A n p = preC K 0 (.seq (Encaps.samplePAt n p 2 (aP K (3 * 0)) (sc K.oW))
    (.seq (copy (sc oG) (sc (K.oW + Sample4.oPO)) 64) (seqR (cbdP K A 0) 0 (pn 0)))) := rfl

theorem frag_eq (A : Arith) (n : String) (p : Prog isa) {i : Nat} (hi : i < 3) (h0 : 0 < i) : frag K A n p i =
    preC K i (.seq (Encaps.samplePAt n p (pf i) (aP K (3 * i)) (sc K.oW)) (seqR (cbdP K A i) 0 (pn i))) := by
  rcases (by omega_using [hi, h0] : i = 1 ∨ i = 2) with rfl | rfl <;> rfl

section
variable (V : EcP16Wf K) {σ : State}
include V

theorem frag0_ok {A : Arith} (hA : ArithOk A) {n : String} {p : Prog isa} (hp : BatchPOk16 p true) {s : State}
    (h : FP V.toEcWfB σ (gI K σ) 0 s) : WP isa (frag0 K A n p) s (FP V.toEcWfB σ (ecG K.L σ) 1) :=
  frag0_eq (K := K) A n p ▸ preC_ok V (by decide) h fun _ h => WP.seq (WP.mono (samp0_ok V hp h) fun _ h =>
    WP.seq (WP.mono (kr0_ok V h) fun _ h => cbds_ok V hA (by decide) h))

theorem fragP_ok {A : Arith} (hA : ArithOk A) {n : String} {p : Prog isa} (hp : BatchPOk16 p) {i : Nat} (hi : i < 3) (h0 : 0 < i)
    {s : State} (h : FP V.toEcWfB σ (ecG K.L σ) i s) : WP isa (frag K A n p i) s (FP V.toEcWfB σ (ecG K.L σ) (i + 1)) :=
  frag_eq (K := K) A n p hi h0 ▸ preC_ok V hi h fun _ h => WP.seq (WP.mono (sampP_ok V hp hi h0 h) fun _ h => cbds_ok V hA hi h)

theorem rowsP_ok (v : Sample4Impl) {g p : Prog isa} (hg : BatchPOk16 g true) (hp : BatchPOk16 p) {s : State}
    (h : FP V.toEcWfB σ (gI K σ) 0 s) : WP isa (EncapsHP16.rows K v.callee g p) s (FP V.toEcWfB σ (ecG K.L σ) 3) := by
  unfold EncapsHP16.rows
  split
  · exact WP.seq (WP.mono (pair_ok V v.arith h) fun _ h => fragP_ok V v.arith hp (by decide) (by decide) h)
  · exact WP.seq (WP.mono (frag0_ok V v.arith hg h) fun _ h => WP.seq (WP.mono
      (fragP_ok V v.arith hp (by decide) (by decide) h) fun _ h => fragP_ok V v.arith hp (by decide) (by decide) h))

/-- The inputs: `m ‖ H(ek)` at `G`, and `r15 = 1`. -/
abbrev EncI (W : EcWfB K.L) (σ s : State) : Prop := EI W σ (gI K σ) s ∧ s.gpr .r15 = 1

/-- The inputs, from the prologue. -/
theorem inputs_ok (hp : (encapsK K.L).pre σ) {s : State} (h : Encaps.ProOut K.L σ s) :
    WP isa EncapsHP16.inputs s (EncI V.toEcWfB σ) := by
  have L₀ := Encaps.ecLayH V.toEcWfB hp h.ec.top h.rsi
  unfold EncapsHP16.inputs
  -- `H(ek)` after `m`.
  refine WP.seq (WP.mono (copy_okL L₀ (dst := sigP) (src := (.rsi, 0)) (n := 32) (by decide) V.i₁) fun s₁ ⟨hP₁, hb₁⟩ => ?_)
  have k₁ := h.ec.step V.toEcWfB hp hP₁.b V.i₁K
  have L₁ := k₁.lay V.toEcWfB hp
  rw [← hP₁.pa rbx_cs, pa, pa, h.rsi, add_ofNat_zero, h.h] at hb₁
  -- `m` to `M` and to `G`.
  refine WP.seq (WP.mono (copy_okL L₁ (dst := sc oM) (src := (.rbp, 0)) (n := 32) (by decide) V.h₁) fun s₂ ⟨hP₂, hb₂⟩ => ?_)
  have k₂ := k₁.step V.toEcWfB hp hP₂.b V.h₁K
  have L₂ := k₂.lay V.toEcWfB hp
  rw [← hP₂.pa rbx_cs, k₁.m] at hb₂
  refine WP.mono (copy_okL L₂ (dst := sc oG) (src := (.rbp, 0)) (n := 32) (by decide) V.i₃) fun s₃ ⟨hP₃, hb₃⟩ => ?_
  have k₃ := k₂.step V.toEcWfB hp hP₃.b V.i₃K
  rw [← hP₃.pa rbx_cs, k₂.m] at hb₃
  refine ⟨⟨⟨hp, k₃, hb₃⟩, k₃.ek, by rw [L₂.keepBytes hP₃.b V.i₃M]; exact hb₂, ?_⟩, ?_⟩
  · rw [L₂.keepBytes hP₃.b V.i₃S, L₁.keepBytes hP₂.b V.i₂S]; exact hb₁
  · rw [hP₃.cs .r15 (by decide), hP₂.cs .r15 (by decide), hP₁.cs .r15 (by decide), h.r15]

/-- `ρ` to `SB`, from the inputs. -/
theorem rho_ok {s : State} (h : EncI V.toEcWfB σ s) :
    WP isa (copy (sc oSB) (.r14, 0 + 384 * K.L.k) 32) s (FP V.toEcWfB σ (gI K σ) 0) := by
  have hc := V.enc.mat
  simp only [Enc.matChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  have L₀ := (ecCg V.toEcWfB σ (gI K σ).1).lay h.1.out
  refine WP.mono (copy_okL L₀ hc.1.2 hc.1.1) fun s' ⟨hP, hb⟩ => ?_
  exact ⟨h.1.keep hP.b hc.2, by rw [hP.pa rbx_cs, hb]; exact h.1.rho,
    MatB16.zero _ _ _ (by rw [hP.cs .r15 (by decide), h.2]), fun _ h => absurd h (by simp [dnL, pl])⟩

/-- After the rows, the test of `r15`. -/
theorem FE.flag {s s' : State} (h : FP V.toEcWfB σ (ecG K.L σ) 3 s) (hP : PPost s s' []) : FP V.toEcWfB σ (ecG K.L σ) 3 s' :=
  h.keep hP.b (hP.cs .r15 (by decide)) V.fK (Nat.le_refl _) fun _ h => h

/-- `G` and K-PKE.Encrypt, in the matrix's fragments, to `ct`. -/
theorem encryptP_ok (hK : KpkeOk K.L) (v : Sample4Impl) {g p : Prog isa} (hg : BatchPOk16 g true) (hp : BatchPOk16 p)
    {s : State} (h : EncI V.toEcWfB σ s) :
    WP isa (EncapsHP16.encrypt K v.callee g p (.r14, 0) (.r13, 0)) s (Encaps16.EncO16 V.toEc16Wf σ) := by
  have e9 : 3 * 3 = K.L.k * K.L.k := by rw [V.k3]
  have e7 : ∀ N < 2 * K.L.k + 1, N ∈ dnL 3 := fun N hN => dnL_three N (by rw [V.k3] at hN; exact hN)
  unfold EncapsHP16.encrypt
  refine WP.seq (WP.mono (rho_ok V h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (rowsP_ok V v hg hp h₁) fun s₂ h₂ => ?_)
  have m₂ : MatB16 K.L.k K.oA (ρE K σ) (K.L.k * K.L.k) s₂ := e9 ▸ h₂.mat
  refine ifOk_ok (fun s₃ hP hne => ?_) fun s₃ hP he => ?_
  · have h₃ := FE.flag V h₂ hP
    have m₃ : MatB16 K.L.k K.oA (ρE K σ) (K.L.k * K.L.k) s₃ := e9 ▸ h₃.mat
    have ho := KeyGen.r15_ne m₂.r15 hne
    refine WP.mono (Enc16.tail_okT hK (C := ecC V.toEcWfB σ) (show Reg.r14 ∉ argRegs by decide) (by decide) V.tl
      (s := s₃) ⟨h₃.ei, by rw [m₃.r15, ifp ho], ho,
        fun e he => m₃.mat e he _ (aHat_eq ho (div_lt_k he) (mod_lt_k he)),
        fun N hN => h₃.rr N (e7 N hN)⟩) fun _ ⟨_, hout, h15, hct⟩ =>
      ⟨hout, by rw [h15, ifp ho], fun _ => hct⟩
  · have h₃ := FE.flag V h₂ hP
    have m₃ : MatB16 K.L.k K.oA (ρE K σ) (K.L.k * K.L.k) s₃ := e9 ▸ h₃.mat
    exact ⟨h₃.ei.out, m₃.r15, fun ho => absurd ho (KeyGen.r15_eq m₂.r15 he)⟩

end

/-! ## Constant time -/

section
variable (V : EcP16Wf K)
include V

open Encaps (R ec_lrel rho_pub)

/-- Two runs from `I`, each keeping `EC`, are in the layout. -/
theorem lrelP {I : State → State → Prop} (hI : ∀ σ s, I σ s → (encapsK K.L).pre σ ∧ EC K.L σ s) :
    ∀ σ₁ σ₂ x y, (encapsK K.L).pre σ₁ → (encapsK K.L).pre σ₂ → (encapsK K.L).pub σ₁ σ₂ → I σ₁ x → I σ₂ y →
      LRel (ecR K.L) (ecW K.L) x y :=
  fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ec_lrel V.toEcWfB p₁ p₂ pub (hI _ _ h₁).2 (hI _ _ h₂).2

theorem ps_tr {g : State → List Byte × List Byte} (i : Nat) :
    RelCT isa (R K.L fun σ s => FP V.toEcWfB σ (g σ) i s) (copy (psP K) (psS i) (pw i)) fun _ _ => True := by
  refine rel2_of (Q := LRel (ecR K.L) (ecW K.L)) ?_
    (lrelP V (I := fun σ s => FP V.toEcWfB σ (g σ) i s) fun _ _ h => h.ec)
  unfold psS pw
  split
  · obtain ⟨_, h⟩ := V.psT₀; exact Encaps.trL V.toEcWfB h
  · obtain ⟨_, h⟩ := V.psT; exact Encaps.trL V.toEcWfB h

theorem seedP_tr {g : State → List Byte × List Byte} {i : Nat} (hi : i < 3) {J : Nat} (hJ : J < 4) :
    RelCT isa (R K.L fun σ s => FS V.toEcWfB σ (g σ) i J s) (seedAt J ((3 * i + J) / 3) ((3 * i + J) % 3))
      (R K.L fun σ s => FS V.toEcWfB σ (g σ) i (J + 1) s) := by
  have hsd := V.sd i hi
  simp only [sdChk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hsd
  refine relInv (fun σ s _ h => seedP_ok V hi hJ h) ?_
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => RQ (ecR K.L) (ecW K.L) ρ 3 (3 * i) J x y)
    (Q := fun _ _ => True) fun ρ => RelCT.mono (seed_tr (ecB_bases K.L) (ρ := ρ) (n := 3) (e₀ := 3 * i)
      (K := J) (by omega_using [hi, hJ]) (Nat.lt_of_lt_of_le hJ (by decide)) (by omega_using [hi, hJ]) (by omega_using []) (hsd J hJ).1.1) (fun _ _ h => h)
      fun _ _ _ => trivial) ?_ fun _ _ h => h
  intro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  have s₁ := h₁.sd
  have s₂ := h₂.sd
  rw [V.k3] at s₁ s₂
  refine ⟨ρE K σ₁, lrelP V (I := fun σ s => FS V.toEcWfB σ (g σ) i J s) (fun _ _ h => h.fp.ec) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂, s₁, ?_⟩
  rwa [ρE, ← rho_pub pub] at s₂

theorem preC_tr {g : State → List Byte × List Byte} {i : Nat} (hi : i < 3) {c : Prog isa} {Q : State → State → Prop}
    (hc : RelCT isa (R K.L fun σ s => FS V.toEcWfB σ (g σ) i 4 s) c Q) :
    RelCT isa (R K.L fun σ s => FP V.toEcWfB σ (g σ) i s) (preC K i c) Q :=
  RelCT.seq (relInv (I' := fun σ s => FS V.toEcWfB σ (g σ) i 0 s) (fun _ _ _ h => ps_ok V hi h) (ps_tr V i))
    (RelCT.seq (seedP_tr V hi (by decide)) (RelCT.seq (seedP_tr V hi (by decide)) (RelCT.seq (seedP_tr V hi (by decide))
      (RelCT.seq (seedP_tr V hi (by decide)) hc))))

theorem samp_tr {n : String} {b : Bool} {p : Prog isa} (hp : BatchPOk16 p b) {N : Nat} (hN : N + 3 ≤ 256)
    {g : State → List Byte × List Byte} {i : Nat} (hi : i < 3) :
    RelCT isa (R K.L fun σ s => FS V.toEcWfB σ (g σ) i 4 s) (Encaps.samplePAt n p N (aP K (3 * i)) (sc K.oW)) fun _ _ => True := by
  have hsm := V.sm i hi
  simp only [smChk, Bool.and_eq_true] at hsm
  refine RelCT.mono (samplePAt_tr hp hN) (fun x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ?_) fun _ _ h => h
  have l := lrelP V (I := fun σ s => FS V.toEcWfB σ (g σ) i 4 s) (fun _ _ h => h.fp.ec) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂
  have sd₂ := h₂.sd
  rw [ρE, ← rho_pub pub] at sd₂
  refine ⟨SHH16.of l.1 hsm.1, SHH16.of l.2.1 hsm.1, l.eq V.toEcWfB.inBs.1, l.2.2.2, ?_⟩
  rw [bytesAt136, bytesAt136, seed4_eq h₁.sd (k := 0) (by decide), seed4_eq h₁.sd (k := 1) (by decide),
    seed4_eq h₁.sd (k := 2) (by decide), seed4_eq h₁.sd (k := 3) (by decide), seed4_eq sd₂ (k := 0) (by decide),
    seed4_eq sd₂ (k := 1) (by decide), seed4_eq sd₂ (k := 2) (by decide), seed4_eq sd₂ (k := 3) (by decide)]

theorem cbds_tr {A : Arith} (hA : ArithOk A) {i : Nat} (hi : i < 3) :
    RelCT isa (R K.L fun σ s => FM V.toEcWfB σ i 0 s) (seqR (cbdP K A i) 0 (pn i))
      (R K.L fun σ s => FP V.toEcWfB σ (ecG K.L σ) (i + 1) s) :=
  relInv (fun _ _ _ h => cbds_ok V hA hi h) (RelCT.mono
    (seqR_tr (f := cbdP K A i) (R := fun j => R K.L fun σ s => FM V.toEcWfB σ i j s) (pn i) 0 fun j _ hj => by
      have hc := V.cb i hi j (by omega_using [hj])
      simp only [cbChk, Bool.and_eq_true] at hc
      exact relInv (fun σ s _ h => cbdP_ok V hA hi (by omega_using [hj]) h)
        (rel2_of (cbd2_16At_trL hA rbx_na hc.1.1) (lrelP V fun _ _ h => h.fe.ec)))
    (fun _ _ h => h) fun _ _ _ => trivial)

theorem frag0_tr {A : Arith} (hA : ArithOk A) {n : String} {p : Prog isa} (hp : BatchPOk16 p true) :
    RelCT isa (R K.L fun σ s => FP V.toEcWfB σ (gI K σ) 0 s) (frag0 K A n p) (R K.L fun σ s => FP V.toEcWfB σ (ecG K.L σ) 1 s) := by
  obtain ⟨_, krT⟩ := V.krT
  rw [frag0_eq]
  exact preC_tr V (by decide) (RelCT.seq (relInv (I' := fun σ s => FN V.toEcWfB σ s) (fun _ _ _ h => samp0_ok V hp h)
      (samp_tr V hp (by decide) (by decide)))
    (RelCT.seq (relInv (I' := fun σ s => FM V.toEcWfB σ 0 0 s) (fun _ _ _ h => kr0_ok V h)
      (rel2_of (Encaps.trL V.toEcWfB krT) (lrelP V fun _ _ h => h.fe.ec))) (cbds_tr V hA (by decide))))

theorem fragP_tr {A : Arith} (hA : ArithOk A) {n : String} {p : Prog isa} (hp : BatchPOk16 p) {i : Nat} (hi : i < 3) (h0 : 0 < i) :
    RelCT isa (R K.L fun σ s => FP V.toEcWfB σ (ecG K.L σ) i s) (frag K A n p i)
      (R K.L fun σ s => FP V.toEcWfB σ (ecG K.L σ) (i + 1) s) := by
  rw [frag_eq A n p hi h0]
  exact preC_tr V hi (RelCT.seq (relInv (I' := fun σ s => FM V.toEcWfB σ i 0 s) (fun _ _ _ h => sampP_ok V hp hi h0 h)
    (samp_tr V hp (pn_spec i hi).2.1 hi)) (cbds_tr V hA hi))

omit V in
/-- Two runs with the eight seeds have the same ones. -/
theorem FQ.sd_eq {σ₁ σ₂ : State} {W : EcWfB K.L} {g : List Byte × List Byte} (pub : (encapsK K.L).pub σ₁ σ₂) {e c : Nat}
    {s : State} (h : FQ W σ₂ g e c s) {b : Nat} (hb : b + 4 ≤ 8) :
    ∀ k < 4, seed4 s.mem (pa s (sc (34 * b))) k = sB K σ₁ b k := fun k hk => by
  rw [h.seed hb k hk, sB, sB, ρE, ρE, rho_pub pub]

omit V in
theorem sB_pub {σ₁ σ₂ : State} (pub : (encapsK K.L).pub σ₁ σ₂) (e : Nat) : sB K σ₂ e = sB K σ₁ e := by
  funext k; rw [sB, sB, ρE, ρE, rho_pub pub]

variable {g : State → List Byte × List Byte}

theorem seedsQ_tr : RelCT isa (R K.L fun σ s => FP V.toEcWfB σ (g σ) 0 s) (seqR (fun k => seedAt k (k / 3) (k % 3)) 0 8) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => RQ (ecR K.L) (ecW K.L) ρ 3 0 0 x y) (Q := fun _ _ => True) fun ρ => ?_)
    (fun x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨ρE K σ₁,
      lrelP V (I := fun σ s => FP V.toEcWfB σ (g σ) 0 s) (fun _ _ h => h.ec) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂,
      ⟨h₁.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨by rw [h₂.sb, ρE, ρE, rho_pub pub], fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    fun _ _ h => h
  have := seqR_tr (f := fun k => seedAt k ((0 + k) / 3) ((0 + k) % 3)) (R := fun k => RQ (ecR K.L) (ecW K.L) ρ 3 0 k) 8 0 fun k _ hk =>
    seed_tr (ecB_bases K.L) (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hk]) (by omega_using []) (V.pr.sd k (by omega_using [hk]))
  simp only [Nat.zero_add] at this
  exact RelCT.mono this (fun _ _ h => h) fun _ _ _ => trivial

theorem startQA_tr : RelCT isa (R K.L fun σ s => FQ V.toEcWfB σ (g σ) 0 0 s) (start16 0 K.oA K.oW) fun _ _ => True :=
  rel2_of (half_tr S8.start_fn rfl (by decide) (P := (S4H16 K.oA K.oW · 0)) (fun _ h => h) fun _ _ h hv _ k => s4_16Pre h hv k)
    fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => by
      have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ (g σ) 0 0 s) (fun _ _ h => h.fe.ec) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂
      exact ⟨.of h₁.fe.lay V.pr.a, .of h₂.fe.lay V.pr.a, l.eq (inS V.pr.a), l.2.2.2,
        bytes136_eq (h₁.seed (b := 0) (by decide)) (h₂.sd_eq pub (b := 0) (by decide))⟩

theorem startQB_tr : RelCT isa (R K.L fun σ s => FQ V.toEcWfB σ (g σ) 0 0 s ∧ S8.Sq3 s.mem (pa s (wA K)) (sB K σ 0) 0)
    (start16 102 (K.oA + 1536) (K.oW + 8192)) fun _ _ => True :=
  rel2_of (half_tr S8.start_fn rfl (by decide) (P := (S4H16 (K.oA + 1536) (K.oW + 8192) · 102)) (fun _ h => h)
      fun _ _ h hv _ k => s4_16Pre h hv k) fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => by
    have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ (g σ) 0 0 s) (fun _ _ h => h.fe.ec) σ₁ σ₂ x y p₁ p₂ pub h₁.1 h₂.1
    exact ⟨.of h₁.1.fe.lay V.pr.b, .of h₂.1.fe.lay V.pr.b, l.eq (inS V.pr.b), l.2.2.2,
      bytes136_eq (h₁.1.seed (b := 3) (by decide)) (h₂.1.sd_eq pub (b := 3) (by decide))⟩

theorem squeezeQ_tr : RelCT isa (R K.L fun σ s => FR V.toEcWfB σ (g σ) 0 0 s) (squeezeG16 K.oW oG) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (P := fun (ρ : {ρ : List Byte // ρ.length = 32}) (x y : State) =>
      (SqP K.oW oG x ∧ S8.Sq3 x.mem (pa x (wA K)) (sd4 ρ.1 3 0) 0 ∧ S8.Sq3 x.mem (pa x (wB K)) (sd4 ρ.1 3 3) 0) ∧
      (SqP K.oW oG y ∧ S8.Sq3 y.mem (pa y (wA K)) (sd4 ρ.1 3 0) 0 ∧ S8.Sq3 y.mem (pa y (wB K)) (sd4 ρ.1 3 3) 0) ∧
      x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) (Q := fun _ _ => True) fun ρ =>
        squeezeG16_tr (sd4_length ρ.2 3 0) (sd4_length ρ.2 3 3)) ?_ fun _ _ h => h
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ (g σ) 0 0 s) (fun _ _ h => h.fe.ec) σ₁ σ₂ x y p₁ p₂ pub h₁.q h₂.q
  have a₂ := h₂.a
  have b₂ := h₂.b
  rw [sB_pub pub] at a₂ b₂
  exact ⟨⟨ρE K σ₁, rhoE_length _ h₁.q⟩, ⟨.of h₁.q.fe.lay V.pr.q, h₁.a, h₁.b⟩, ⟨.of h₂.q.fe.lay V.pr.q, a₂, b₂⟩, l.eq (inS V.pr.a), l.2.2.2⟩

theorem finQ_tr {cm : Bool} {I : State → State → Prop} {oa oz b : Nat} (ho : 34 * b < 2 ^ 31) (hb : b + 4 ≤ 8)
    (hc : s4_16Chk (ecB K.L) (ecW K.L) oa oz (34 * b) = true) {e c : Nat}
    (hI : ∀ σ s, I σ s → FQ V.toEcWfB σ (g σ) e c s ∧ S8.Sq3 s.mem (pa s (sc oz)) (sB K σ b) 3) :
    RelCT isa (R K.L I) (fin3At (34 * b) oa oz cm) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (Q := fun _ _ => True) fun (B : Nat → List Byte) => fin3At_tr ho (B := B)) ?_ fun _ _ h => h
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  obtain ⟨q₁, a₁⟩ := hI _ _ h₁
  obtain ⟨q₂, a₂⟩ := hI _ _ h₂
  have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ (g σ) e c s) (fun _ _ h => h.fe.ec) σ₁ σ₂ x y p₁ p₂ pub q₁ q₂
  rw [sB_pub pub] at a₂
  exact ⟨sB K σ₁ b, ⟨.of q₁.fe.lay hc, q₁.seed hb, a₁⟩, ⟨.of q₂.fe.lay hc, q₂.sd_eq pub hb, a₂⟩, l.eq (inS hc), l.2.2.2⟩

theorem pair_tr {cm : Bool} {A : Arith} (hA : ArithOk A) : RelCT isa (R K.L fun σ s => FP V.toEcWfB σ (gI K σ) 0 s) (EncapsHP16.pair K A cm)
    (R K.L fun σ s => FP V.toEcWfB σ (ecG K.L σ) 2 s) := by
  obtain ⟨_, krT⟩ := V.krT₈
  unfold EncapsHP16.pair
  refine RelCT.seq (relInv (fun σ s _ h => seedsQ_ok V h) (seedsQ_tr V)) ?_
  refine RelCT.seq (relInv (fun σ s _ h => startQA_ok V h) (startQA_tr V)) ?_
  refine RelCT.seq (relInv (fun σ s _ h => startQB_ok V h.1 h.2) (startQB_tr V)) ?_
  refine RelCT.seq (relInv (fun σ s _ h => squeezeQ_ok V h) (squeezeQ_tr V)) ?_
  refine RelCT.seq (relInv (fun σ s _ h => krQ_ok V h.1 h.2) (rel2_of (Encaps.trL V.toEcWfB krT) (lrelP V fun _ _ h => h.1.q.fe.ec))) ?_
  refine RelCT.seq (seqR_tr (f := EncapsHP16.cbd8 K A) (R := fun j => R K.L fun σ s => FT V.toEcWfB σ (ecG K.L σ) j s) 4 0 fun j _ hj => by
    have hc := V.pr.c j (by omega_using [hj])
    simp only [cqChk, Bool.and_eq_true] at hc
    exact relInv (fun σ s _ h => cbdQ_ok V hA (by omega_using [hj]) h) (rel2_of (cbd2_16At_trL hA rbx_na hc.1.1)
      (lrelP V fun _ _ h => h.q.fe.ec))) ?_
  refine RelCT.seq (relInv (fun σ s _ h => finQA_ok V h)
    (finQ_tr V (b := 0) (by decide) (by decide) V.pr.a (e := 0) (c := 4) fun _ _ h => ⟨h.q, h.a⟩)) ?_
  exact relInv (fun σ s _ h => finQB_ok V h.1 h.2) (finQ_tr V (b := 3) (by decide) (by decide) V.pr.b (e := 3) (c := 4) fun _ _ h => h)

theorem rowsP_tr (v : Sample4Impl) {g p : Prog isa} (hg : BatchPOk16 g true) (hp : BatchPOk16 p) :
    RelCT isa (R K.L fun σ s => FP V.toEcWfB σ (gI K σ) 0 s) (EncapsHP16.rows K v.callee g p)
      (R K.L fun σ s => FP V.toEcWfB σ (ecG K.L σ) 3 s) := by
  unfold EncapsHP16.rows
  split
  · exact RelCT.seq (pair_tr V v.arith) (fragP_tr V v.arith hp (by decide) (by decide))
  · exact RelCT.seq (frag0_tr V v.arith hg) (RelCT.seq (fragP_tr V v.arith hp (by decide) (by decide))
      (fragP_tr V v.arith hp (by decide) (by decide)))

omit V in
theorem inputs_tr : RelCT isa (R K.L (Encaps.ProOut K.L)) EncapsHP16.inputs fun _ _ => True :=
  taintRel [.rbx, .rbp, .rsi] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h₁.ec.top.regs (.rbx, .r9) (by decide), h₂.ec.top.regs (.rbx, .r9) (by decide), pub.2.2.2.2.2.1]
    · rw [h₁.ec.top.regs (.rbp, .rdx) (by decide), h₂.ec.top.regs (.rbp, .rdx) (by decide), pub.2.2.1]
    · rw [h₁.rsi, h₂.rsi, pub.2.1]) (by taint_decide)

theorem encryptP_tr (hK : KpkeOk K.L) (v : Sample4Impl) {g p : Prog isa} (hg : BatchPOk16 g true) (hp : BatchPOk16 p) :
    RelCT isa (R K.L (EncI V.toEcWfB)) (EncapsHP16.encrypt K v.callee g p (.r14, 0) (.r13, 0)) fun _ _ => True := by
  have Wb := V.toEcWfB
  have e9 : 3 * 3 = K.L.k * K.L.k := by rw [V.k3]
  have e7 : ∀ N < 2 * K.L.k + 1, N ∈ dnL 3 := fun N hN => dnL_three N (by rw [V.k3] at hN; exact hN)
  unfold EncapsHP16.encrypt
  obtain ⟨_, rT⟩ := V.rT
  refine RelCT.seq (relInv (I' := fun σ s => FP V.toEcWfB σ (gI K σ) 0 s) (fun σ s _ h => rho_ok V h)
    (rel2_of (Encaps.trL Wb rT) (lrelP V fun σ s (h : EncI Wb σ s) => ⟨h.1.out.1, h.1.out.2.ec⟩))) ?_
  refine RelCT.seq (rowsP_tr V v hg hp) ?_
  refine ifOk_tr (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      rw [h₁.mat.r15, h₂.mat.r15, ρE, ρE, rho_pub pub]) ?_ fun _ _ _ => trivial
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => LRel (ecR K.L) (ecW K.L) x y ∧
      Enc16.ERT16ρ K (ecCA Wb) (.r14, 0) ρ x ∧ Enc16.ERT16ρ K (ecCA Wb) (.r14, 0) ρ y)
    (Q := fun _ _ => True) fun ρ => RelCT.mono (Enc16.tail_trT hK (C := ecCA Wb) (show Reg.r14 ∉ argRegs by decide)
      (by decide) V.tl (ρ := ρ)) (fun _ _ h => h) fun _ _ _ => trivial) ?_ fun _ _ h => h
  rintro x y ⟨x₀, y₀, ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, hx, hy, hne⟩
  have m₁ : MatB16 K.L.k K.oA (ρE K σ₁) (K.L.k * K.L.k) x₀ := e9 ▸ h₁.mat
  have m₂ : MatB16 K.L.k K.oA (ρE K σ₂) (K.L.k * K.L.k) y₀ := e9 ▸ h₂.mat
  have o₁ := KeyGen.r15_ne m₁.r15 hne
  have o₂ : allOk K.L.k (ρE K σ₂) (K.L.k * K.L.k) := by rw [ρE, ← rho_pub pub]; exact o₁
  have k₁ := FE.flag V h₁ hx
  have k₂ := FE.flag V h₂ hy
  have n₁ : MatB16 K.L.k K.oA (ρE K σ₁) (K.L.k * K.L.k) x := e9 ▸ k₁.mat
  have n₂ : MatB16 K.L.k K.oA (ρE K σ₂) (K.L.k * K.L.k) y := e9 ▸ k₂.mat
  have l := (ec_lrel Wb p₁ p₂ pub h₁.ei.out.2.ec h₂.ei.out.2.ec).post (ecB_bases K.L) hx.b hy.b
  refine ⟨ρE K σ₁, l, ⟨_, _, _, rfl, ⟨EIn.any k₁.ei, by rw [n₁.r15, ifp o₁], o₁,
      fun e he => n₁.mat e he _ (aHat_eq o₁ (div_lt_k he) (mod_lt_k he)), fun N hN => k₁.rr N (e7 N hN)⟩⟩,
    ⟨_, _, _, (rho_pub pub).symm, ⟨EIn.any k₂.ei, by rw [n₂.r15, ifp o₂], o₂,
      fun e he => n₂.mat e he _ (aHat_eq o₂ (div_lt_k he) (mod_lt_k he)), fun N hN => k₂.rr N (e7 N hN)⟩⟩⟩

end

end EncP16

open Encaps Encaps16 in
theorem kemEncapsHP16_ct {K : Kem16} (hK : KpkeOk K.L) (v : Sample4Impl) (V : EncP16.EcP16Wf K)
    {g p : Prog isa} (hg : BatchPOk16 g true) (hp : BatchPOk16 p) :
    ConstantTime isa (encapsK K.L).pre (encapsK K.L).pub (kemEncapsHP16 K v.callee g p) := by
  have W := V.toEc16Wf
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemEncapsHP16
  refine RelCT.seq (relInv (I' := ProOut K.L) (fun σ s hp hs => by subst hs; exact pro_ok W.toEcWfB hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := EncP16.EncI W.toEcWfB) (fun σ s hp hs => EncP16.inputs_ok V hp hs) EncP16.inputs_tr) ?_
  refine RelCT.seq (relInv (I' := EncO16 W) (fun σ s _ hi => EncP16.encryptP_ok V hK v hg hp hi)
    (EncP16.encryptP_tr V hK v hg hp)) ?_
  refine RelCT.seq (relInv (I' := ECEnd K.L) (fun σ s _ hi => out_ok W hi) (out_tr W)) ?_
  exact RelCT.mono epi_tr (fun _ _ h => h) fun _ _ _ => trivial

open Encaps Encaps16 in
theorem kemEncapsHP16_correct {K : Kem16} (hK : KpkeOk K.L) (v : Sample4Impl) (V : EncP16.EcP16Wf K)
    {g p : Prog isa} (hg : BatchPOk16 g true) (hpb : BatchPOk16 p) (hctl : ctlOk (kemEncapsHP16 K v.callee g p) = true)
    (σ : State) (hp : (encapsK K.L).pre σ) :
    ∃ t s', Exec isa (kemEncapsHP16 K v.callee g p) σ t s' ∧ abiPreserved σ s' ∧ (encapsK K.L).post σ s' := by
  have W := V.toEc16Wf
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok W.toEcWfB hp) fun s₁ h₁ =>
    WP.seq (WP.mono (EncP16.inputs_ok V hp h₁) fun s₃ h₃ =>
      WP.seq (WP.mono (EncP16.encryptP_ok V hK v hg hpb h₃) fun s₄ h₄ =>
        WP.seq (WP.mono (out_ok W h₄) fun s₅ h₅ =>
          WP.mono (topEpi_ok h₅.ec.top (h₅.hin W.toEcWfB hp)) fun s₆ ⟨hr, hg, hm⟩ =>
            (⟨hg, post_of W.toEcWfB h₅ hr hm⟩ : gprPreserved σ s₆ ∧ (encapsK K.L).post σ s₆)))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

/-! ## Each implementation -/

open Lean Elab Tactic in
/-- Fails if the goal mentions the variable `v`, `g` or `p`, or a part that calls
the K-PKE functions: the kernel evaluates only the parts that call neither
the fragments nor those functions. -/
elab "closedP_in " v:ident g:ident p:ident : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  for x in [v, g, p] do
    let e ← elabTerm x none
    if t.containsFVar e.fvarId! then throwError "the goal mentions {e}"
  let calls := [``Impl.MlKem.X86_64.kemEncapsHP16, ``Impl.MlKem.X86_64.EncapsHP16.encrypt,
    ``Impl.MlKem.X86_64.Kem.kpkeEncAt, ``Impl.MlKem.X86_64.kpkeEnc, ``Impl.MlKem.X86_64.KMul.enc]
  if (t.find? fun e => e.isConst && calls.contains e.constName!).isSome then
    throwError "the goal calls the K-PKE functions"

/-- What holds of both ways to sample the rows holds of the one taken. -/
theorem rows_of {K : Kem16} {c : Callee4} {g p : Prog isa} {P : Prog isa → Prop}
    (h₁ : P (.seq (EncapsHP16.pair K c.arith c.cmp) (EncapsHP16.frag K c.arith c.prfName p 2)))
    (h₂ : P (.seq (EncapsHP16.frag0 K c.arith c.gName g)
      (.seq (EncapsHP16.frag K c.arith c.prfName p 1) (EncapsHP16.frag K c.arith c.prfName p 2)))) :
    P (EncapsHP16.rows K c g p) := by
  unfold EncapsHP16.rows; split
  · exact h₁
  · exact h₂

/-- `ctlOk` of the encapsulation computing `G` and `PRF₂` in the fragments `g` and `p`
(`G`, `P`) of the implementation `v`, calling the K-PKE functions (`hK`). -/
tactic_template "ecp_ctl " v:ident g:ident p:ident G:ident P:ident hK:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact ($G).ctl | with_reducible exact ($P).ctl | with_reducible exact ($hK).enc.ctl
    | with_reducible exact ($v).kabs_ctl | with_reducible exact ($v).kpad_ctl | with_reducible exact ($v).ksqz_ctl
    | with_reducible exact ($v).kperm_ctl _
    | with_reducible apply rows_of (P := fun c => ctlOk c = true)
    | (closedP_in $v $g $p; decide +kernel) | (code_whnf; closedP_in $v $g $p; decide +kernel)
    | with_reducible exact ($v).arith.cbd16.ctl
    | with_reducible exact S8.fin_ctl _ | with_reducible exact S8.fin3_ctl _
    | (code_whnf; with_reducible apply ctlOk_seq) | (code_whnf; with_reducible apply ctlOk_ite)
    | (code_whnf; with_reducible apply ctlOk_call)))

/-- That the encapsulation computing `G` and `PRF₂` in the fragments never writes the stack pointer. -/
tactic_template "ecp_sp " v:ident g:ident p:ident G:ident P:ident hK:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact ($G).sp | with_reducible exact ($P).sp | with_reducible exact ($hK).enc.sp
    | with_reducible exact ($v).kabs_sp | with_reducible exact ($v).kpad_sp | with_reducible exact ($v).ksqz_sp
    | with_reducible exact ($v).kperm_sp _
    | with_reducible apply rows_of (P := fun c : Prog isa => c.all _ = true)
    | (closedP_in $v $g $p; exact Code.all_of_spTest (by decide +kernel))
    | (code_whnf; closedP_in $v $g $p; exact Code.all_of_spTest (by decide +kernel))
    | with_reducible exact ($v).arith.cbd16.sp
    | with_reducible exact S8.fin_sp _ | with_reducible exact S8.fin3_sp _
    | (code_whnf; with_reducible apply all_seq) | (code_whnf; with_reducible apply all_ite)
    | (code_whnf; with_reducible apply all_call)))

/-- What holds of each code `kemEncapsHPSel` chooses among holds of the one chosen. -/
theorem encapsHPSel_of (v : Sample4Impl) {P : Prog isa → Prop}
    (hP : ∀ g p : Prog isa, BatchPOk16 g true → BatchPOk16 p → P (kemEncapsHP16 kem768w v.callee g p))
    (h : P (kemEncapsHSel kem768w v.callee)) : P (kemEncapsHPSel v.callee) := by
  unfold kemEncapsHPSel
  split
  · rename_i g p _ hg hp
    exact hP g p (v.batchG16 g hg) (v.batchP16 p hp)
  · exact h

theorem encapsHPSel_verified (hK : KpkeOk kem768w.L) (v : Sample4Impl) (V : EncP16.EcP16Wf kem768w)
    (W16 : Encaps16.Ec16Wf (narrowK kem768w kem768w.L.scr)) (W : Encaps.EcWf kem768w.L) {wc wd : List Nat}
    (C : KemCalls kem768w.L wc wd) {k : Contract isa} (hk : (encapsK kem768w.L).Implies k)
    (hctlP : ∀ g p : Prog isa, BatchPOk16 g true → BatchPOk16 p →
      ctlOk (kemEncapsHP16 kem768w v.callee g p) = true)
    (hctl16 : ∀ n c, S16Ok c → ctlOk (kemEncapsH16 kem768w v.callee (n, c)) = true)
    (hctl : ctlOk (kemEncapsH kem768w.L v.callee) = true) :
    Verified X86_64.target (kemEncapsHPSel v.callee) k :=
  encapsHPSel_of (P := fun c => Verified X86_64.target c k) v
    (fun g p hg hp => Verified.of_correct (kemEncapsHP16_correct hK v V hg hp (hctlP g p hg hp))
      (kemEncapsHP16_ct hK v V hg hp) hk)
    (encapsHSel_verified (n := kem768w.L.scr) (Nat.le_refl _) hK v W16 W C hk hctl16 hctl)

/-- No instruction of `kemEncapsHPSel c` writes the stack pointer, if none of
the functions it may run does. -/
theorem encapsHPSel_sp (v : Sample4Impl) {q : Instr → Bool}
    (hP : ∀ g p : Prog isa, BatchPOk16 g true → BatchPOk16 p →
      (kemEncapsHP16 kem768w v.callee g p).all q = true)
    (h : (kemEncapsHSel kem768w v.callee).all q = true) : (kemEncapsHPSel v.callee).all q = true :=
  encapsHPSel_of (P := fun c => c.all q = true) v hP h

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.KpkeOk`, which only this module used -/

section

/-! # ML-KEM on x86-64: the K-PKE functions of ML-KEM-768, safe to call -/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64

/-- `CalleeOk` from its proofs and the checks of every instruction, which
the kernel evaluates in one walk of the code, with one match for each
instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem calleeOk_of {k : Contract isa} {c : Prog isa}
    (ok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (ct : ConstantTime isa k.pre k.pub c)
    (h : (c.allInstrs (hasBits (bSp + bNs)) && c.depth == 0 && ctlOk c) = true) : CalleeOk k c := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨ok, ct, nosp_of (Code.noRsp_of_bits (m := bSp + bNs) rfl h.1.1), h.1.2, h.2,
    Code.spSafe_of_bits (m := bSp + bNs) rfl h.1.1⟩

/-- The three functions' checks, in one declaration: the kernel evaluates the
code they share once. -/
theorem kpke768_checks :
    ((KMul.avx2.kg kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.kg kem768).depth == 0 && ctlOk (KMul.avx2.kg kem768)) = true ∧
    ((KMul.avx512.kg kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.kg kem768).depth == 0 && ctlOk (KMul.avx512.kg kem768)) = true ∧
    ((KMul.avx2.enc kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.enc kem768).depth == 0 && ctlOk (KMul.avx2.enc kem768)) = true ∧
    ((KMul.avx512.enc kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.enc kem768).depth == 0 && ctlOk (KMul.avx512.enc kem768)) = true ∧
    ((KMul.avx2.dec kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.dec kem768).depth == 0 && ctlOk (KMul.avx2.dec kem768)) = true ∧
    ((KMul.avx512.dec kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.dec kem768).depth == 0 && ctlOk (KMul.avx512.dec kem768)) = true := by
  lit_decide

theorem KpkeOk.k768 : KpkeOk kem768 where
  kg := fun {M} => calleeOk_of (kpkeKg768_correct M) (kpkeKg768_ct M) (match M with
    | .avx2 => kpke768_checks.1
    | .avx512 => kpke768_checks.2.1)
  enc := fun {M} => calleeOk_of (kpkeEnc768_correct M) (kpkeEnc768_ct M) (match M with
    | .avx2 => kpke768_checks.2.2.1
    | .avx512 => kpke768_checks.2.2.2.1)
  dec := fun {M} => calleeOk_of (kpkeDec768_correct M) (kpkeDec768_ct M) (match M with
    | .avx2 => kpke768_checks.2.2.2.2.1
    | .avx512 => kpke768_checks.2.2.2.2.2)

end VG.Proof.MlKem.X86_64

end

end

/-!
# ML-KEM-768 on x86-64: `vg_mlkem768_keygen`, `vg_mlkem768_encaps_h` and `vg_mlkem768_decaps`

The proofs for any parameter set (`KgTop.lean`, `EcTop.lean`, `DcTop.lean`)
for ML-KEM-768 (`kem768`): its layout passes their checks, evaluated here,
it calls `vg_mlkem_compress_encode` and `vg_mlkem_decode_decompress` for its
widths, and the shared contracts imply the contracts the proofs are written
against.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem kemWf768 : KemWf kem768 := by kem_wf

theorem kgWf768 : KeyGen.KgWf kem768 := by kem_wf kemWf768
theorem ecWf768 : Encaps.EcWf kem768 := by kem_wf kemWf768
theorem dcWf768 : Decaps.DcWf kem768 := by kem_wf kemWf768
theorem kpke768 : KpkeOk kem768w.L := KpkeOk.k768
theorem kg16Wf768 : KeyGen16.Kg16Wf kem768w := by kem_wf kemWf768
theorem ec16Wf768 : Encaps16.Ec16Wf kem768w := by kem_wf kemWf768
theorem ecP16Wf768 : EncP16.EcP16Wf kem768w := by kem_wf ec16Wf768
theorem dc16Wf768 : Decaps16.Dc16Wf kem768w := by kem_wf kemWf768
theorem ekWf768 : Ek.EkWf kem768 := by kem_wf ecWf768

theorem ek16FWf768 : EkF16.Ek16FWf kem768w := by kem_wf ec16Wf768.toEcWfB
theorem ek16HWf768 : EkF16.Ek16HWf kem768w := by kem_wf ek16FWf768
theorem djFWf768 : DjF16.DjFWf kem768w := by kem_wf dc16Wf768
theorem djHWf768 : DjF16.DjHWf kem768w := by kem_wf djFWf768

/-- The taint checks of the pieces of the decapsulation hashing `z ‖ c` in the fragments. -/
theorem djtWf768 : DjF16.DjTWf kem768w where
  rbpIn := by decide
  zT := ⟨_, by taint_decide⟩
  jT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by rw [show Encaps.nb kem768w.L = 3 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  kT := ⟨_, by taint_decide⟩
  ij := by decide +kernel

/-- The layout of the decapsulation with eight Keccak states. -/
theorem d8Ok768 : DjP16.D8Ok kem768w where
  wf := by kem_wf dc16Wf768
  snd h := absurd h (by decide)
  jT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by rw [show Encaps.nb kem768w.L = 3 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

/-- The taint checks of the fused encapsulation's pieces, with 16-bit polynomials. -/
theorem ekt16Wf768 : EkF16.EkT16Wf kem768w where
  rT := ⟨_, by taint_decide⟩
  zT := ⟨_, by taint_decide⟩
  hT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by rw [show Encaps.nb kem768w.L = 3 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  hcT := ⟨_, by taint_decide⟩
  ij := by decide +kernel

/-- The compressions it calls. -/
theorem calls768 : KemCalls kem768 compressWidths compressWidths := ⟨Codecs.ceI, Codecs.ddI, by decide, by decide⟩

/-- States satisfying the shared contracts' preconditions. -/
def keyGenSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x2000, 1184⟩, ⟨0x3000, 2400⟩, ⟨0x10000, 32768⟩]

def decapsSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 2400⟩, ⟨0x2000, 1088⟩]
  wr := [⟨0x3000, 32⟩, ⟨0x10000, 32768⟩]

/-- The shared contract of `keyGen`, from the contract its proofs are written against. -/
theorem keyGenImp768 : (keyGenK kem768).Implies (Proof.MlKem.Scrubbed.keyGenBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768] [keyGenSat]
        using keyGenSat }

/-- The halves of K-PKE key generation of ML-KEM-768, safe to call. -/
theorem kgRows768 {M : KMul} : KgRowsOk (kgRep M) kem768w.L M where
  ntt := calleeOk_of (kgNtt768_correct M) (kgNtt768_ct M) (by cases M <;> lit_decide)
  row := calleeOk_of (kgRow768_correct M) (kgRow768_ct M) (by cases M <;> lit_decide)

theorem kgH16Wf768 : KeyGenH.KgH16Wf kem768w :=
  { kgWf768.toKgWfB with
    k3 := by decide, ek := by decide, pr := by decide +kernel, se := by decide +kernel, nt := by decide +kernel,
    hz := by decide +kernel, c0 := by decide +kernel, sd0 := by decide +kernel, sm0 := by decide +kernel,
    cP := by decide +kernel, cp := by decide +kernel, sd := by decide +kernel, sm := by decide +kernel,
    rw := by decide +kernel, flg := by decide +kernel, tS := by decide +kernel, tC := by decide +kernel,
    tH := by decide +kernel }

/-- The taint checks of the pieces of key generation hashing `ek` in the rows. -/
theorem kgH16T768 : KeyGenH.KgH16T kem768w where
  zT := ⟨_, by taint_decide⟩
  cT := by
    intro i hi h0
    have : i = 1 ∨ i = 2 := by
      rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact absurd rfl h0
      · exact .inl rfl
      · exact .inr rfl
    rcases this with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  sT := ⟨_, by taint_decide⟩
  pT := ⟨_, by taint_decide⟩

theorem keyGen_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGen v.callee) (Proof.MlKem.Scrubbed.keyGenBodyContract X86_64.abi 32) :=
  keyGenHSel_verified v kgRows768 kgH16Wf768 kgH16T768 kpke768 kg16Wf768 kgWf768 keyGenImp768
    (fun b p B P => by kgh_ctl v b p B P kgRows768) (fun _ c S => by s16_ctl v c S kpke768) (by s4_ctl v)

/-- The shared contract of `encapsH`, from the contract its proofs are written against. -/
theorem encapsHImp768 : (encapsK kem768).Implies (Proof.MlKem.Scrubbed.encapsHBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8, h9⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp, map_toNat_inj hb⟩
      sat := by
        refine ⟨encapsHSat 1184 1088 32768, ?_⟩
        sig_pre [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
        sig_and_intros
        all_goals first
          | exact encapsHSat_h (ekLen := 1184) (ctLen := 1088) (scr := 32768) (by decide)
          | rfl
          | decide
          | exact Region.disjoint_of_sep (by decide) }

theorem encapsH_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.encapsH v.callee) (Proof.MlKem.Scrubbed.encapsHBodyContract X86_64.abi 32) :=
  encapsHPSel_verified kpke768 v ecP16Wf768 ec16Wf768 ecWf768 calls768 encapsHImp768
    (fun g p G P => by ecp_ctl v g p G P kpke768) (fun _ c S => by s16_ctl v c S kpke768) (by s4_ctl v)

theorem encaps_ctl (v : Sample4Impl) : ctlOk (kemEncaps kem768 v.callee) = true := by
  s4_ctl v

/-- The shared contract of `encaps`, from the contract its proofs are written against. -/
theorem encapsImp768 : (encK kem768).Implies (Proof.MlKem.Scrubbed.encapsBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, h8, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768] [encapsSat]
        using encapsSat 1184 1088 32768 }

theorem encaps_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.encaps v.callee) (Proof.MlKem.Scrubbed.encapsBodyContract X86_64.abi 32) :=
  encapsSel_verified (n := kem768.scr) (Nat.le_refl _) kpke768 v ek16HWf768 ekt16Wf768 (fun h => absurd h (by decide)) ekWf768 calls768 encapsImp768
    (fun _ c b S B => encapsE_of (P := fun c => ctlOk c = true) (fun h => absurd h (by decide)) (by ek16_ctl v c b S B kpke768)) (encaps_ctl v)

/-- The shared contract of `decaps`, from the contract its proofs are written against. -/
theorem decapsImp768 : (decapsK kem768).Implies (Proof.MlKem.Scrubbed.decapsBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768] [decapsSat]
        using decapsSat }

theorem decaps_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.decaps v.callee) (Proof.MlKem.Scrubbed.decapsBodyContract X86_64.abi 32) :=
  decapsSel_verified (n := kem768.scr) (Nat.le_refl _) kpke768 v djHWf768 djtWf768 d8Ok768 dcWf768 calls768 decapsImp768
    (fun _ c b S B => decapsJ_of (P := fun c => ctlOk c = true) (by ek16_ctl v b b B B kpke768) (by ek16_ctl v c b S B kpke768)) (by s4_ctl v)

end VG.Proof.MlKem.X86_64
