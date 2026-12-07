module
public import Rind.X86_64.AesGcmAvx2Loop
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 kernels' main loop, all passes

Both kernels cipher their buffer in place, 128 bytes a pass. After `t`
passes the first `t` batches hold their GCTR output and the rest their
input, and GHASH has absorbed every batch but, when encrypting, the last.
-/

namespace rind.x86_64.aesgcmavx2asm

/-! ## Memory after whole batches -/

/-- `mem₀` with pair `k` of each batch `u < t` overwritten by `f u k`. -/
def writeBatches (mem₀ : Mem) (buf : Addr) (f : Nat → Nat → BitVec 256) : Nat → Mem
  | 0 => mem₀
  | t + 1 => (List.range 4).foldl (fun mem k => mem.writeW (buf + BitVec.ofNat 64 (128 * t + 32 * k)) (f t k))
      (writeBatches mem₀ buf f t)

theorem offset_sub (buf : Addr) (x o : Nat) (hx : x ≤ o) (ho : o < 2 ^ 64) :
    (buf + BitVec.ofNat 64 o - (buf + BitVec.ofNat 64 x)).toNat = o - x := by
  rw [add_sub_add_left_eq_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem readW_writeW_apart (mem : Mem) (buf : Addr) (x o : Nat) {n : Nat} (v : BitVec n) (w : Nat)
    (h : x + n / 8 ≤ o ∨ o + w / 8 ≤ x) (hn : 0 < n / 8) (hw : 0 < w / 8)
    (hx : x + n / 8 ≤ 2 ^ 64) (ho : o + w / 8 ≤ 2 ^ 64) :
    (mem.writeW (buf + BitVec.ofNat 64 x) v).readW (buf + BitVec.ofNat 64 o) w =
      mem.readW (buf + BitVec.ofNat 64 o) w := by
  apply readW_writeW_disj
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, BitVec.toNat_sub, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Reads at or above the batches written are of the original memory. -/
theorem readW_writeBatches (mem₀ : Mem) (buf : Addr) (f : Nat → Nat → BitVec 256) (t o w : Nat)
    (ht : 128 * t ≤ o) (hw : 0 < w / 8) (ho : o + w / 8 ≤ 2 ^ 64) :
    (writeBatches mem₀ buf f t).readW (buf + BitVec.ofNat 64 o) w = mem₀.readW (buf + BitVec.ofNat 64 o) w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [writeBatches, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
    rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho,
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho,
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho,
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho, ih (by omega)]

/-- The last batch written reads back. -/
theorem readW_lastBatch (mem₀ : Mem) (buf : Addr) (f : Nat → Nat → BitVec 256) (t k : Nat) (hk : k < 4)
    (hb : 128 * (t + 1) ≤ 2 ^ 64) :
    (writeBatches mem₀ buf f (t + 1)).readW (buf + BitVec.ofNat 64 (128 * t + 32 * k)) 256 = f t k := by
  have self (mem : Mem) (a : Addr) (v : BitVec 256) : (mem.writeW a v).readW a 256 = v :=
    Mem.readW_writeW_self mem a 32 v (by decide)
  simp only [writeBatches, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
  interval_cases k
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega),
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega),
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega), self]
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega),
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega), self]
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega), self]
  · rw [self]

theorem inRegions_sub {rs : List Region} {buf : Addr} {len o n : Nat} (h : InRegions rs buf len)
    (ho : o + n ≤ len) : InRegions rs (buf + BitVec.ofNat 64 o) n := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold Region.Contains at hc ⊢
  rw [add_sub_right_comm, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ea_pair (g : G) (r : Reg) (buf : Addr) (o k : Nat) (h : g.gpr r = buf + BitVec.ofNat 64 o) :
    g.ea (m r (32 * (k : Int))) = buf + BitVec.ofNat 64 (o + 32 * k) := by
  change g.gpr r + BitVec.ofInt 64 (32 * (k : Int)) = _
  rw [h, show (32 * (k : Int)) = ((32 * k : Nat) : Int) by push_cast; ring, BitVec.ofInt_natCast,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem extract_pair (a b : Quad32) (i : Nat) (hi : i < 2) :
    (a ++ b).extractLsb' (128 * i) 128 = if i = 0 then b else a := by
  interval_cases i
  · simp only [Nat.mul_zero, ite_true]; bv_decide
  · simp only [Nat.mul_one, one_ne_zero, ite_false]; bv_decide

/-! ## Loops with any trace -/

/-- A loop that runs `n + 1` times from index `t`, each pass in range keeping `Inv`. -/
theorem loop_run {body : Prog I} {c : Rind.X86_64.Cond} (Inv : Nat → S → Prop) (R : Nat → Prop) (go : Nat → Bool)
    (hstep : ∀ t s, Inv t s → R t → ∃ s' tr, Exec I body s tr s' ∧ I.eval c s' = some (go t) ∧ Inv (t + 1) s') :
    ∀ n t s, Inv t s → (∀ i ≤ n, R (t + i)) → (∀ i < n, go (t + i) = true) → go (t + n) = false →
      ∃ s' tr, Exec I (.loop body c) s tr s' ∧ Inv (t + n + 1) s' := by
  intro n
  induction n with
  | zero =>
    intro t s hI hR _ hg
    obtain ⟨s', tr, hx, hc, hI'⟩ := hstep t s hI (hR 0 (Nat.le_refl 0))
    exact ⟨s', _, Exec.loopExit hx (by rw [hc]; simpa using hg), hI'⟩
  | succ n ih =>
    intro t s hI hR hgo hg
    obtain ⟨s₁, tr, hx, hc, hI₁⟩ := hstep t s hI (by simpa using hR 0 (by omega))
    obtain ⟨s', tr', hx', hI'⟩ := ih (t + 1) s₁ hI₁
      (fun i hi => by have := hR (i + 1) (by omega); rwa [show t + (i + 1) = t + 1 + i by omega] at this)
      (fun i hi => by have := hgo (i + 1) (by omega); rwa [show t + (i + 1) = t + 1 + i by omega] at this)
      (by rwa [show t + (n + 1) = t + 1 + n by omega] at hg)
    exact ⟨s', _, Exec.loopNext hx (by rw [hc]; simpa using hgo 0 (by omega)) hx',
      by rwa [show t + (n + 1) + 1 = t + 1 + n + 1 by omega]⟩

/-! ## The invariant -/

/-- Block `n` of the buffer at `buf`, as the kernels load it. -/
def inBlock (mem₀ : Mem) (buf : Addr) (n : Nat) : Quad32 :=
  (mem₀.readW (buf + BitVec.ofNat 64 (32 * (n / 2))) 256).extractLsb' (128 * (n % 2)) 128

/-- Block `n` of the GCTR output from the counter block `icb`. -/
def outBlock (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr) (n : Nat) : Quad32 :=
  aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb n)) ^^^ inBlock mem₀ buf n

/-- Pair `k` of the output of batch `u`, as a pass stores it. -/
def outPair (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr) (u k : Nat) :
    BitVec 256 :=
  outBlock alg kw icb mem₀ buf (8 * u + 2 * k + 1) ++ outBlock alg kw icb mem₀ buf (8 * u + 2 * k)

/-- Block `n` as GHASH absorbs it: the ciphertext, byte-reversed. -/
def hashBlock (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr)
    (n : Nat) : Quad32 :=
  reverseBytesQuad32 (if ENC then outBlock alg kw icb mem₀ buf n else inBlock mem₀ buf n)

/-- The passes GHASH trails the cipher by: one when encrypting, which hashes
the ciphertext it wrote on the previous pass. -/
def lag (ENC : Bool) : Nat := if ENC then 1 else 0

/-- What the main loop needs of its entry state `s₀`, the buffer's `len`
bytes at `buf`, and the original memory `mem₀`. The key schedule and the
GHASH powers lie outside the buffer. -/
structure LoopCtx (s₀ : S) (mem₀ : Mem) (buf : Addr) (len : Nat) (base : Addr) (alg : Algorithm)
    (kw : List (BitVec 32)) (h : Quad32) : Prop where
  len_lt : len < 2 ^ 64
  r10 : s₀.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg)
  r11 : s₀.vg.gpr .r11 = roundAddr base (nr alg)
  keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s₀.vg.rd ++ s₀.vg.wr) (roundAddr base k) 16
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr base k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  keyAt : ∀ k, 1 ≤ k → k < nr alg → mem₀.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!
  keyFirst : ∀ i < 2, s₀.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]!
  keyLast : ∀ i < 2, s₀.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!
  mask : ∀ i < 2, s₀.vg.lane .xmm0 i = counterMask
  region : InRegions s₀.vg.wr buf len
  table : ∀ k < 4, InRegions (s₀.vg.rd ++ s₀.vg.wr) (s₀.vg.ea (m .r9 (bulkOffset k))) 32
  tableOff : ∀ k < 4,
    ∃ o, s₀.vg.ea (m .r9 (bulkOffset k)) = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 32 ≤ 2 ^ 64
  halves : ∀ i < 2, ∀ k < 4,
    let p := (mem₀.readW (s₀.vg.ea (m .r9 (bulkOffset k))) 256).extractLsb' (128 * i) 128
    (if k < 2 then
      if k = 0 then lo (s₀.vg.lane .xmm7 i) else hi (s₀.vg.lane .xmm7 i)
    else
      if k = 2 then lo (s₀.vg.lane .xmm8 i) else hi (s₀.vg.lane .xmm8 i)) = hi p ^^^ lo p
  powers : ∀ i < 2, ∀ k < 4,
    (mem₀.readW (s₀.vg.ea (m .r9 (bulkOffset k))) 256).extractLsb' (128 * i) 128 = pw h (8 - (2 * k + i))

/-- The state after `t` passes over the buffer: batches below `t` hold their
GCTR output, and GHASH has absorbed those below `t - lag ENC` from `c₀`. -/
structure Pass (ENC : Bool) (s₀ : S) (mem₀ : Mem) (buf : Addr) (len : Nat) (alg : Algorithm)
    (kw : List (BitVec 32)) (icb h c₀ : Quad32) (t : Nat) (s : S) : Prop where
  rdi : s.vg.gpr .rdi = buf + BitVec.ofNat 64 (128 * t)
  rsi : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (128 * (t - lag ENC))
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 (len - 128 * t)
  gpr : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → s.vg.gpr r = s₀.vg.gpr r
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  lanes : ∀ r ∈ [XReg.xmm0, .xmm7, .xmm8, .xmm9, .xmm10], ∀ i, s.vg.lane r i = s₀.vg.lane r i
  ctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (8 * t + i)
  acc : toPoly (s.vg.lane .xmm1 0) = ghashPoly (toPoly h) (toPoly c₀)
    ((List.range (8 * (t - lag ENC))).map fun n => toPoly (hashBlock ENC alg kw icb mem₀ buf n))
  acc₁ : s.vg.lane .xmm1 1 = 0
  mem : s.vg.mem = writeBatches mem₀ buf (outPair alg kw icb mem₀ buf) t

/-! ## The passes -/

theorem pass_step (ENC : Bool) (s₀ : S) (mem₀ : Mem) (buf base : Addr) (len : Nat) (alg : Algorithm)
    (kw : List (BitVec 32)) (icb h c₀ : Quad32) (C : LoopCtx s₀ mem₀ buf len base alg kw h)
    (t : Nat) (s : S) (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (ht : lag ENC ≤ t)
    (hroom : 128 * (t + 1) ≤ len) :
    ∃ out tr, Exec I (loopBody ENC) s tr out ∧ I.eval .a out = some (decide (128 * (t + 2) ≤ len)) ∧
      Pass ENC s₀ mem₀ buf len alg kw icb h c₀ (t + 1) out := by
  have hlen := C.len_lt
  have keep (r : Reg) (h₁ : r ≠ .rdi) (h₂ : r ≠ .rsi) (h₃ : r ≠ .rdx) := hs.gpr r h₁ h₂ h₃
  have l (r : XReg) (hr : r ∈ [XReg.xmm0, .xmm7, .xmm8, .xmm9, .xmm10]) (i : Nat) := hs.lanes r hr i
  have input (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 2) :
      pairLane s.vg .rdi (pairOffset k) i = inBlock mem₀ buf (8 * t + 2 * k + i) := by
    simp only [pairLane, pairOffset]
    rw [ea_pair _ _ _ _ _ hs.rdi, hs.mem, readW_writeBatches _ _ _ _ _ _ (by omega) (by decide) (by omega)]
    simp only [inBlock]
    rw [show (8 * t + 2 * k + i) / 2 = 4 * t + k by omega, show (8 * t + 2 * k + i) % 2 = i by omega,
      show 32 * (4 * t + k) = 128 * t + 32 * k by ring]
  have r9 : s.vg.gpr .r9 = s₀.vg.gpr .r9 := keep _ (by decide) (by decide) (by decide)
  have e9 (k : Nat) : s.vg.ea (m .r9 (bulkOffset k)) = s₀.vg.ea (m .r9 (bulkOffset k)) := by
    change s.vg.gpr .r9 + _ = s₀.vg.gpr .r9 + _; rw [r9]
  have tab (k : Nat) (hk : k < 4) (i : Nat) : pairLane s.vg .r9 (bulkOffset k) i =
      (mem₀.readW (s₀.vg.ea (m .r9 (bulkOffset k))) 256).extractLsb' (128 * i) 128 := by
    obtain ⟨o, ho, hl, hb⟩ := C.tableOff k hk
    simp only [pairLane]
    rw [e9, hs.mem, ho, readW_writeBatches _ _ _ _ _ _ (by omega) (by decide) (by omega)]
  have hdata : ∀ i < 2, ∀ k < 4, reverseBytesQuad32 (pairLane s.vg (ghashSrc ENC) (bulkOffset k) i) =
      hashBlock ENC alg kw icb mem₀ buf (8 * (t - lag ENC) + (2 * k + i)) := by
    intro i hi k hk
    cases ENC with
    | false =>
      simp only [ghashSrc, Bool.false_eq_true, ite_false, hashBlock, lag, Nat.sub_zero]
      rw [show bulkOffset k = pairOffset k from rfl, input k hk i hi, Nat.add_assoc]
    | true =>
      simp only [lag, ite_true] at ht
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have hr : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (128 * u) := by rw [hs.rsi]; simp [lag]
      simp only [ghashSrc, ite_true, hashBlock, lag, Nat.add_sub_cancel, pairLane, bulkOffset]
      rw [ea_pair _ _ _ _ _ hr, hs.mem, readW_lastBatch _ _ _ _ _ hk (by omega), outPair, extract_pair _ _ _ hi]
      interval_cases i <;> rfl
  have hio : (if ENC then s.vg.gpr .rsi + 128#64 else s.vg.gpr .rsi) = s.vg.gpr .rdi := by
    rw [hs.rsi, hs.rdi]
    cases ENC
    · simp [lag]
    · simp only [lag, ite_true] at ht ⊢
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 128 * (t - 1) + 128 = 128 * t by omega]
  have hw (k : Nat) (hk : k < 4) : InRegions s.vg.wr (s.vg.ea (m .rdi (pairOffset k))) 32 := by
    rw [show pairOffset k = 32 * (k : Int) from rfl, ea_pair _ _ _ _ _ hs.rdi, hs.wr]
    exact inRegions_sub C.region (by omega)
  have hread : ∀ k < 4, ∀ r ∈ [ghashSrc ENC, .r9],
      InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r (bulkOffset k))) 32 := by
    intro k hk r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · cases ENC
      · simp only [ghashSrc, Bool.false_eq_true, ite_false, bulkOffset]
        rw [ea_pair _ _ _ _ _ hs.rdi, hs.rd, hs.wr]
        exact inRegions_wr (inRegions_sub C.region (by omega))
      · simp only [lag, ite_true] at ht
        have hr : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (128 * (t - 1)) := by rw [hs.rsi]; simp [lag]
        simp only [ghashSrc, ite_true, bulkOffset]
        rw [ea_pair _ _ _ _ _ hr, hs.rd, hs.wr]
        exact inRegions_wr (inRegions_sub C.region (by omega))
    · rw [hs.rd, hs.wr, e9]
      exact C.table k hk
  obtain ⟨out, tr, hx, di, si, dx, go, rd, wr, mx, lo, lanes, ctr, acc, acc₁, mem, cond⟩ :=
    loop_body ENC s base alg kw icb (8 * t) h (s.vg.lane .xmm1 0)
      (fun n => hashBlock ENC alg kw icb mem₀ buf (8 * (t - lag ENC) + n))
      (by rw [keep .r10 (by decide) (by decide) (by decide)]; exact C.r10)
      (by rw [keep .r11 (by decide) (by decide) (by decide)]; exact C.r11)
      (fun k h₁ h₂ => by rw [hs.rd, hs.wr]; exact C.keyRegion k h₁ h₂)
      (fun k h₁ h₂ => by
        obtain ⟨o, ho, hl, hb⟩ := C.keyOff k h₁ h₂
        rw [hs.mem, ho, readW_writeBatches _ _ _ _ _ _ (by omega) (by decide) (by omega), ← ho]
        exact C.keyAt k h₁ h₂)
      (fun i hi => by rw [l .xmm9 (by decide)]; exact C.keyFirst i hi)
      (fun i hi => by rw [l .xmm10 (by decide)]; exact C.keyLast i hi)
      (fun i hi => by rw [l .xmm0 (by decide)]; exact C.mask i hi)
      hs.ctr hio hw hread
      (fun i hi k hk => by
        simp only [tab k hk i, l .xmm7 (by decide) i, l .xmm8 (by decide) i]; exact C.halves i hi k hk)
      rfl hs.acc₁ hdata
      (fun i hi k hk => by rw [tab k hk i]; exact C.powers i hi k hk)
  refine ⟨out, tr, hx, ?_, ⟨?_, ?_, ?_, fun r h₁ h₂ h₃ => by rw [go r h₁ h₂ h₃, keep r h₁ h₂ h₃],
    rd.trans hs.rd, wr.trans hs.wr, mx.trans hs.mxcsr, lo.trans hs.lo,
    fun r hr i => by rw [lanes r hr i, l r hr i], ?_, ?_, acc₁, ?_⟩⟩
  · rw [cond, hs.rdx]
    have e : (BitVec.ofNat 64 (len - 128 * t) - 128#64).toNat = len - 128 * t - 128 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [e]
    simp only [Option.some.injEq, decide_eq_decide]
    omega
  · rw [di, hs.rdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 128 * t + 128 = 128 * (t + 1) by ring]
  · rw [si, hs.rsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
      show 128 * (t - lag ENC) + 128 = 128 * (t + 1 - lag ENC) by omega]
  · rw [dx, hs.rdx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [ctr i hi, show 8 * t + 8 + i = 8 * (t + 1) + i by ring]
  · rw [acc, hs.acc, ← ghashPoly_append, show 8 * (t + 1 - lag ENC) = 8 * (t - lag ENC) + 8 by omega,
      List.range_add, List.map_append, List.map_map]
    rfl
  · rw [mem, hs.mem]
    simp only [writeBatches]
    apply List.foldl_ext
    intro mm k hk
    have hk4 := List.mem_range.mp hk
    have hp : ctPair alg kw icb (8 * t) s.vg k = outPair alg kw icb mem₀ buf t k := by
      simp only [ctPair, outPair, outBlock, input k hk4 1 (by decide), input k hk4 0 (by decide), Nat.add_zero]
    rw [show s.vg.ea (m .rdi (pairOffset k)) = buf + BitVec.ofNat 64 (128 * t + 32 * k) from
      ea_pair _ _ _ _ _ hs.rdi, hp]

/-- The main loop of either kernel runs until fewer than 128 bytes remain
past its last pass. -/
theorem passes (ENC : Bool) (s₀ : S) (mem₀ : Mem) (buf base : Addr) (len : Nat) (alg : Algorithm)
    (kw : List (BitVec 32)) (icb h c₀ : Quad32) (C : LoopCtx s₀ mem₀ buf len base alg kw h)
    (t : Nat) (s : S) (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (ht : lag ENC ≤ t)
    (hroom : 128 * (t + 1) ≤ len) :
    ∃ out tr, Exec I (.loop (loopBody ENC) .a) s tr out ∧
      Pass ENC s₀ mem₀ buf len alg kw icb h c₀ (len / 128) out := by
  obtain ⟨out, tr, hx, hI⟩ := loop_run (body := loopBody ENC) (c := .a)
    (fun u st => Pass ENC s₀ mem₀ buf len alg kw icb h c₀ u st ∧ lag ENC ≤ u)
    (fun u => 128 * (u + 1) ≤ len) (fun u => decide (128 * (u + 2) ≤ len))
    (fun u st hI hR => by
      obtain ⟨out, tr, hx, hc, hp⟩ := pass_step ENC s₀ mem₀ buf base len alg kw icb h c₀ C u st hI.1 hI.2 hR
      exact ⟨out, tr, hx, hc, hp, by omega⟩)
    (len / 128 - t - 1) t s ⟨hs, ht⟩
    (fun i hi => by omega)
    (fun i hi => by simp only [decide_eq_true_eq]; omega)
    (by simp only [decide_eq_false_iff_not, not_le]; omega)
  rw [show t + (len / 128 - t - 1) + 1 = len / 128 by omega] at hI
  exact ⟨out, tr, hx, hI.1⟩

/-- info: 'rind.x86_64.aesgcmavx2asm.passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.passes

end rind.x86_64.aesgcmavx2asm
