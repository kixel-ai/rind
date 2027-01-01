module
public import Rind.X86_64.AesGcmAvx512Main
public import Rind.X86_64.HashBlocksLayout
public import Rind.X86_64.Mul4xRun
public import Rind.X86_64.Taint
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale rind.simd
open rind.x86_64.mul4x (store128_of)
open rind.x86_64.hashBlocks (blocks)
open rind.x86_64.taint hiding step

/-!
# The 512-bit GHASH, proven

`hash_update_correct`: `hashUpdate`, the body of rind's naked function
`low::x86_64::aes_gcm_vaes::gcm_hash_update_avx512` before its `ret`, continues
GHASH from the state at `rdi` over the `n` blocks at `rdx`, a nonzero multiple
of sixteen, for any key whose sixteen powers are at `rsi`. It writes only the
state, and its time depends on its pointers and `n` alone.

Each pass loads sixteen blocks and folds them by BoringSSL's
`ghash_last_ciphertext_4x`, which `ghash_last` proves for the update kernels.
-/

namespace rind.x86_64.aesgcmavx512asm

/-- Rust's entry: the sixteen powers of `h` at `rsi`, `n` blocks at `rdx`, and the state at `rdi`. -/
structure HashPre (n : Nat) (h : Quad32) (s : S) : Prop where
  state : InRegions s.vg.wr (s.vg.gpr .rdi) 16
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) 256
  data : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdx) (16 * n)
  len : s.vg.gpr .rcx = BitVec.ofNat 64 n
  pos : 0 < n
  whole : n % 16 = 0
  small : n < 2 ^ 64
  powers : ∀ k < 16, s.vg.mem.readW (s.vg.gpr .rsi + BitVec.ofNat 64 (16 * k)) 128 = pz h (16 - k)

/-- The state at `rdi` is the hash continued over the blocks, and nothing else in memory changes. -/
structure HashPost (n : Nat) (h : Quad32) (s u : S) : Prop where
  gpr : ∀ r ∉ [Reg.rdx, .rcx], u.vg.gpr r = s.vg.gpr r
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  k : u.k = s.k
  mxcsr : u.vg.mxcsr = s.vg.mxcsr
  mem : ∃ x, u.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) x ∧
    toPoly (reverseBytesQuad32 x) =
      ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .rdi) 128)))
        ((blocks s.vg.mem (s.vg.gpr .rdx) n).map toPoly)

/-! ## The blocks of instructions -/

theorem hash_entry_eq : HashUpdate.hashEntry = HashUpdate.hashEntry.take 4 ++ zloads .rsi (vectors powRegs) := by
  decide

theorem hash_load_eq : HashUpdate.hashLoad = zloads .rdx (vectors dataRegs) := by decide

theorem hash_fold_eq : HashUpdate.ghashLastCiphertext4x = EncUpdate.ghashLastCiphertext4x := rfl

/-- The constants and the state, before the powers. -/
theorem hash_setup (s : S) (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16) :
    ∃ out tr, execBlock I (HashUpdate.hashEntry.take 4) s = some (out, tr) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem ∧ (∀ i < 4, out.vg.vz r8 i = counterMask) ∧ (∀ i < 4, out.vg.vz r31 i = gfv) ∧
      out.vg.vz r10 0 = reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .rdi) 128) ∧
      ∀ i, 1 ≤ i → i < 4 → out.vg.vz r10 i = 0 := by
  have mask : Rind.X86_64.static128 bswapMask = some counterMask := rfl
  have poly : Rind.X86_64.static128 gfpoly = some gfv := rfl
  have frame (g : G) (a b c d : Quad32) : (g.setZH .xmm31 a b c d).gpr = g.gpr ∧
      (g.setZH .xmm31 a b c d).rd = g.rd ∧ (g.setZH .xmm31 a b c d).wr = g.wr ∧
      (g.setZH .xmm31 a b c d).mem = g.mem ∧ (g.setZH .xmm31 a b c d).mxcsr = g.mxcsr := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have zh (g : G) (a b c d : Quad32) (r : XReg) (i : Nat) :
      (g.setZH .xmm31 a b c d).zlane r i = g.zlane r i := rfl
  have lh (g : G) (a b c d : Quad32) (r : XReg) (i : Nat) :
      (g.setZH .xmm31 a b c d).lane r i = g.lane r i := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [HashUpdate.hashEntry, List.take_succ_cons, List.take_zero, m, v, State.ea, mask, poly,
      show BitVec.ofInt 64 0 = 0#64 from rfl, show ∀ x : BitVec 64, x + 0#64 = x from BitVec.add_zero,
      Option.bind_some, State.load128, setZ_gpr, setZ_rd, setZ_wr, setZ_mem, (frame _ _ _ _ _).1,
      (frame _ _ _ _ _).2.1, (frame _ _ _ _ _).2.2.1, (frame _ _ _ _ _).2.2.2.1, h, ite_true]
    rfl
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun i hi => ?_, fun i hi => ?_, ?_, fun i h₁ h₄ => ?_⟩
    · interval_cases i <;> zlanes [zh, lh]
    · change (s.vg.setZH .xmm31 gfv gfv gfv gfv).zlaneH .xmm31 i = gfv
      interval_cases i <;>
        simp only [State.zlaneH, State.setZH, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceMul,
          ext_lo128, ext_hi128]
    · zlanes [zh, lh, counterMask, vaes.pshufb_bswap]
    · interval_cases i <;>
        zlanes [zh, lh, zlane_setV_128_hi _ _ _ _ 1 (by decide), zlane_setV_128_hi _ _ _ _ 2 (by decide),
          zlane_setV_128_hi _ _ _ _ 3 (by decide)]

/-- The step to the next sixteen blocks. -/
theorem hash_next (s : S) :
    ∃ out, execBlock I HashUpdate.hashNext s = some (out, []) ∧
      out.vg.gpr .rdx = s.vg.gpr .rdx + 256#64 ∧ out.vg.gpr .rcx = s.vg.gpr .rcx - 16#64 ∧
      (∀ r ∉ [Reg.rdx, .rcx], out.vg.gpr r = s.vg.gpr r) ∧ out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧
      out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧ out.k = s.k ∧
      (∀ r i, out.vg.vz r i = s.vg.vz r i) ∧
      I.eval (.vg .ne) out = some (!(s.vg.gpr .rcx - 16#64 == 0)) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [HashUpdate.hashNext, readSrc, srcAddrs, execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq,
      ite_false, ite_true]
    rfl
  · refine ⟨rfl, rfl, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setReg, gpr_arithFlags, hr.1, hr.2, ite_false]

/-- The store of the state, its bytes reversed back. -/
theorem hash_store (s : S) (hm : s.vg.lane .xmm8 0 = counterMask) (h : InRegions s.vg.wr (s.vg.gpr .rdi) 16) :
    ∃ out tr, execBlock I HashUpdate.hashStore s = some (out, tr) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) (reverseBytesQuad32 (s.vg.lane .xmm10 0)) := by
  let x := reverseBytesQuad32 (s.vg.lane .xmm10 0)
  let a : G := s.vg.setV .l128 .xmm10 x 0
  have hv : (VOp.vbin .vpshufb .l128 .xmm10 .xmm10 .xmm8).exec s.vg = a := by
    change s.vg.setV .l128 .xmm10 (XBinOp.eval .pshufb (s.vg.lane .xmm10 0) (s.vg.lane .xmm8 0)) 0 = a
    rw [hm, counterMask, vaes.pshufb_bswap]
  have hs : a.store128 (a.ea (m .rdi 0)) x = some (setMem a (s.vg.mem.writeW (s.vg.gpr .rdi) x)) := by
    simpa [a, m, State.ea] using store128_of a (v := x) (by simpa [a] using h)
  have hx : a.xmm .xmm10 = x := by simp [a, xmm_lane]
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [HashUpdate.hashStore, v, hv, hs, hx]
    rfl
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-! ## The loop -/

/-- After `t` passes from the entry `e`, the accumulator holds the hash of `16 t` blocks. -/
structure HashInv (n : Nat) (h : Quad32) (e : S) (t : Nat) (s : S) : Prop where
  rdx : s.vg.gpr .rdx = e.vg.gpr .rdx + BitVec.ofNat 64 (256 * t)
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (n - 16 * t)
  gpr : ∀ r ∉ [Reg.rdx, .rcx], s.vg.gpr r = e.vg.gpr r
  rd : s.vg.rd = e.vg.rd
  wr : s.vg.wr = e.vg.wr
  lo : s.lo = e.lo
  k : s.k = e.k
  mxcsr : s.vg.mxcsr = e.vg.mxcsr
  mem : s.vg.mem = e.vg.mem
  mask : ∀ i < 4, s.vg.vz r8 i = counterMask
  poly : ∀ i < 4, s.vg.vz r31 i = gfv
  powers : ∀ k < 16, s.vg.vz (powRegs.getD (k / 4) r0) (k % 4) = pz h (16 - k)
  acc : toPoly (s.vg.vz r10 0) =
    ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 (e.vg.mem.readW (e.vg.gpr .rdi) 128)))
      ((blocks e.vg.mem (e.vg.gpr .rdx) (16 * t)).map toPoly)
  acc₁ : ∀ i, 1 ≤ i → i < 4 → s.vg.vz r10 i = 0

/-- A pass of the loop. -/
def hashBody : Prog I :=
  seqs [.block [.align 16], .block HashUpdate.hashLoad, .block HashUpdate.ghashLastCiphertext4x,
    .block HashUpdate.hashNext]

theorem hash_pow_regs (v : Nat) (hv : v < 4) : powRegs.getD v r0 ∉ dataRegs ++ ghashRegs := by
  interval_cases v <;> decide

theorem hash_step {n : Nat} {h : Quad32} {e : S} (he : HashPre n h e) {t : Nat} {s : S} (hs : HashInv n h e t s)
    (ht : 16 * (t + 1) ≤ n) :
    ∃ out tr, Exec I hashBody s tr out ∧ I.eval (.vg .ne) out = some (decide (16 * (t + 2) ≤ n)) ∧
      HashInv n h e (t + 1) out := by
  have whole := he.whole
  have small := he.small
  obtain ⟨a, ta, xa, ka, kka, ma, fa, la⟩ := load_vectors s .rdx (rs := dataRegs) rfl (by decide) (by
    rw [hs.rd, hs.wr, hs.rdx]
    exact inRegions_sub he.data (by omega))
  have keep (r : VReg) (hr : r ∉ dataRegs) (i : Nat) : a.vg.vz r i = s.vg.vz r i := fa r hr i
  obtain ⟨b, xb, kb, kkb, mb, fb, b0, b1⟩ := ghash_last a
    (fun i hi => by rw [keep _ (by decide)]; exact hs.mask i hi)
    (fun i hi => by rw [keep _ (by decide)]; exact hs.poly i hi)
  obtain ⟨c, xc, cdx, ccx, cg, mc, crd, cwr, cmx, clo, ck, cv, ce⟩ := hash_next b
  have g (r : Reg) : b.vg.gpr r = s.vg.gpr r := by rw [kb.gpr, ka.gpr]
  have vz (r : VReg) (h₁ : r ∉ dataRegs) (h₂ : r ∉ ghashRegs) (i : Nat) : c.vg.vz r i = s.vg.vz r i := by
    rw [cv, fb r h₂, keep r h₁]
  have count : s.vg.gpr .rcx - 16#64 = BitVec.ofNat 64 (n - 16 * (t + 1)) := by
    rw [hs.rcx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨c, _, Exec.seq (Exec.block rfl) (Exec.seq (Exec.block (by rw [hash_load_eq]; exact xa))
    (Exec.seq (Exec.block (by rw [hash_fold_eq]; exact xb)) (Exec.block xc))), ?_, ?_⟩
  · rw [ce, g, count]
    refine congrArg some ?_
    rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  · exact
      { rdx := by
          rw [cdx, g, hs.rdx, show 256#64 = BitVec.ofNat 64 256 from rfl, addr_add, show 256 * t + 256 = 256 * (t + 1) by ring]
        rcx := by rw [ccx, g, count]
        gpr := fun r hr => by rw [cg r hr, g, hs.gpr r hr]
        rd := by rw [crd, kb.rd, ka.rd, hs.rd]
        wr := by rw [cwr, kb.wr, ka.wr, hs.wr]
        lo := by rw [clo, kb.lo, ka.lo, hs.lo]
        k := by rw [ck, kkb, kka, hs.k]
        mxcsr := by rw [cmx, kb.mxcsr, ka.mxcsr, hs.mxcsr]
        mem := by rw [mc, mb, ma, hs.mem]
        mask := fun i hi => by rw [vz _ (by decide) (by decide)]; exact hs.mask i hi
        poly := fun i hi => by rw [vz _ (by decide) (by decide)]; exact hs.poly i hi
        powers := fun k hk => by
          have hp := hash_pow_regs (k / 4) (by omega)
          rw [List.mem_append, not_or] at hp
          rw [vz _ hp.1 hp.2]
          exact hs.powers k hk
        acc := by
          rw [cv, b0, ghashSum_poly a.vg h _ rfl (fun i h₁ h₄ => by rw [keep _ (by decide)]; exact hs.acc₁ i h₁ h₄)
              (fun k hk => by
                have hp := hash_pow_regs (k / 4) (by omega)
                rw [List.mem_append, not_or] at hp
                rw [keep _ hp.1]
                exact hs.powers k hk),
            keep _ (by decide), hs.acc, ← ghashPoly_append, show 16 * (t + 1) = 16 * t + 16 by ring, blocks, blocks,
            List.range_add, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
          refine congrArg (ghashPoly _ _) (congrArg (_ ++ ·) (List.map_congr_left fun k hk => ?_))
          rw [List.mem_range] at hk
          rw [la k hk, hs.mem, hs.rdx, addr_add, show 256 * t + 16 * k = 16 * (16 * t + k) by ring]
          rfl
        acc₁ := fun i h₁ h₄ => by rw [cv]; exact b1 i h₁ h₄ }

theorem hash_update_run {n : Nat} {h : Quad32} {s : S} (he : HashPre n h s) :
    ∃ tr u, Exec I hashUpdate s tr u ∧ HashPost n h s u := by
  have whole := he.whole
  have pos := he.pos
  obtain ⟨a, ta, xa, ka, kka, ma, mask, poly, acc, acc₁⟩ := hash_setup s
    (by obtain ⟨r, hr, hc⟩ := he.state; exact ⟨r, List.mem_append_right _ hr, hc⟩)
  obtain ⟨b, tb, xb, kb, kkb, mb, fb, lb⟩ := load_vectors a .rsi (rs := powRegs) rfl (by decide)
    (by rw [ka.rd, ka.wr, ka.gpr]; exact he.table)
  have inv : HashInv n h s 0 b :=
    { rdx := by rw [kb.gpr, ka.gpr]; exact (BitVec.add_zero _).symm
      rcx := by rw [kb.gpr, ka.gpr, he.len]; rfl
      gpr := fun r _ => by rw [kb.gpr, ka.gpr]
      rd := by rw [kb.rd, ka.rd]
      wr := by rw [kb.wr, ka.wr]
      lo := by rw [kb.lo, ka.lo]
      k := by rw [kkb, kka]
      mxcsr := by rw [kb.mxcsr, ka.mxcsr]
      mem := by rw [mb, ma]
      mask := fun i hi => by rw [fb _ (by decide)]; exact mask i hi
      poly := fun i hi => by rw [fb _ (by decide)]; exact poly i hi
      powers := fun k hk => by rw [lb k hk, ma, ka.gpr]; exact he.powers k hk
      acc := by rw [fb _ (by decide), acc]; rfl
      acc₁ := fun i h₁ h₄ => by rw [fb _ (by decide)]; exact acc₁ i h₁ h₄ }
  obtain ⟨c, tc, xc, hc⟩ := loop_run (body := hashBody) (c := .vg .ne) (HashInv n h s)
    (fun t => 16 * (t + 1) ≤ n) (fun t => decide (16 * (t + 2) ≤ n)) (fun t u hu ht => hash_step he hu ht)
    (n / 16 - 1) 0 b inv (fun i hi => by omega) (fun i hi => by rw [decide_eq_true_eq]; omega)
    (by rw [decide_eq_false_iff_not]; omega)
  rw [show 0 + (n / 16 - 1) + 1 = n / 16 by omega] at hc
  have hdi : c.vg.gpr .rdi = s.vg.gpr .rdi := hc.gpr _ (by decide)
  obtain ⟨u, tu, xu, ku, kku, mu⟩ := hash_store c (hc.mask 0 (by decide))
    (by rw [hc.wr, hdi]; exact he.state)
  refine ⟨_, u, Exec.seq (Exec.block (by rw [hash_entry_eq]; exact execBlock_app xa xb)) (Exec.seq xc (Exec.block xu)),
    { gpr := fun r hr => by rw [ku.gpr, hc.gpr r hr]
      rd := by rw [ku.rd, hc.rd]
      wr := by rw [ku.wr, hc.wr]
      lo := by rw [ku.lo, hc.lo]
      k := by rw [kku, hc.k]
      mxcsr := by rw [ku.mxcsr, hc.mxcsr]
      mem := ⟨_, by rw [mu, hc.mem, hdi], ?_⟩ }⟩
  have acc := hc.acc
  rw [show 16 * (n / 16) = n by omega] at acc
  rw [reverseBytesQuad32_involutive]
  exact acc

/-! ## Constant time -/

/-- The pointers and the number of blocks are public. The state, the powers and the blocks are not. -/
def HashPublic (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
    s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx

theorem check_hash_update : (check [] hashUpdate (entry [.rdi, .rsi, .rdx, .rcx])).isSome = true := by decide +kernel

theorem hash_update_constant_time : ConstantTime I (fun _ => True) HashPublic hashUpdate := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_hash_update
  refine fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ ⟨hdi, hsi, hdx, hcx⟩ e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial
      (Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide), fun hf => absurd hf (by decide),
        fun _ hn => absurd hn (by simp)⟩ rfl) e₁ e₂
  cases r <;> first | assumption | exact absurd hr (by decide)

end rind.x86_64.aesgcmavx512asm

/-- info: 'rind.x86_64.aesgcmavx512asm.hash_update_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx512asm.hash_update_run

/-- info: 'rind.x86_64.aesgcmavx512asm.hash_update_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx512asm.hash_update_constant_time
