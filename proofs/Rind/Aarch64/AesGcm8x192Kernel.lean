module
public import Rind.Aarch64.AesGcm8x192TailEnd
public import Rind.Aarch64.AesGcm8x192Full
public import Rind.Aarch64.AesGcm8x192Prologue
public import Rind.Aarch64.AesGcm8x192Frame
public import Rind.Aarch64.AesGcm8x192Asm
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n
open rind.aarch64.chacha20poly1305asm (Restored frameRegs read_write_far)

namespace rind.aarch64.gcm8x192

/-!
# The eight-way AES-192-GCM kernels, proven

`kernel_ok`: run in place from a state `KernelPre` holds of, the program
`RindIsa/AArch64/AesGcm8x192.lean` gives as `encProg` or `decProg`, which
`admin/prove lean` checks is the machine code of rind's naked functions
`aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192`, ends in a state
`KernelPost` relates it to: each of the `n` blocks XORed with AES-192 of its
counter block, the tag SP 800-38D's GHASH of the ciphertext from the tag it
held, and the counter block advanced by `n`; memory but the buffer, the
tag, the counter block and the frame is unchanged; and the registers
AAPCS64 makes the callee keep are as they were, with `x29`.

The proof runs the frame's entry (`enter_ok`), the prologue, the full
groups (`full_ok`), the tail's block (`tail_ok`), its chain (`chain_ok`),
the last block (`tailEnd_ok`) and the frame's exit (`leave_ok`).
-/

/-! ## Regions -/

/-- The `n` blocks, in place at `x0`. -/
def bufR (s : S) (n : Nat) : Region := ⟨s.vg.gpr .x0, 16 * n⟩
/-- The tag at `x3`. -/
def xiR (s : S) : Region := ⟨s.vg.gpr .x3, 16⟩
/-- The counter block at `x4`. -/
def ivecR (s : S) : Region := ⟨s.vg.gpr .x4, 16⟩
/-- The 13 round keys at `x5`. -/
def keysR (s : S) : Region := ⟨s.vg.gpr .x5, 208⟩
/-- The 12-entry table at `x6`. -/
def tableR (s : S) : Region := ⟨s.vg.gpr .x6, 192⟩
/-- The 80 bytes below the stack pointer the routine saves `d8` to `d15` and the constant to. -/
def frameR (s : S) : Region := ⟨s.vg.sp - 80#64, 80⟩

/-- Byte `k` of `r₂` is past all of `r₁`. -/
theorem apart {r₁ r₂ : Region} (h : r₁.Disjoint r₂) (k : Nat) (hk : k < r₂.len)
    (hl : r₂.len ≤ 2 ^ 64) : r₁.len ≤ (r₂.base + BitVec.ofNat 64 k - r₁.base).toNat := by
  refine Nat.le_of_not_lt fun hc => h (r₂.base + BitVec.ofNat 64 k) (by simp only [Region.Contains]; omega) ?_
  simp only [Region.Contains, add_sub_left, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem not_contains {r : Region} {a : Addr} (h : ¬ r.Contains a 1) : r.len ≤ (a - r.base).toNat := by
  simp only [Region.Contains] at h; omega

theorem low64 (x : BitVec 128) : ((x.setWidth 64).setWidth 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < 128 := by omega
  simp [hi, this]

/-- A distance past `p` is one less `k` past `p + k`. -/
theorem dist_shift {a p : Addr} {d k : Nat} (h : d + k ≤ (a - p).toNat) (hk : k < 2 ^ 64) :
    d ≤ (a - (p + BitVec.ofNat 64 k)).toNat := by
  rw [show a - (p + BitVec.ofNat 64 k) = (a - p) - BitVec.ofNat 64 k by bv_omega,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  omega

theorem stack_read_far (m : Mem) (a : Addr) (v : VReg → BitVec 128) (b : Addr) (l : Nat)
    (h : ∀ q < l, 80 ≤ (b + BitVec.ofNat 64 q - a).toNat) : (stack m a v).read b l = m.read b l :=
  read_congr _ _ _ _ fun q hq => stack_other _ _ _ _ (h q hq)

/-! ## The contract -/

/-- The theorem's hypotheses: `0 < n < 2^57` blocks in place at `x0`, `x1`
their length in bits, not wrapping the address space; the stack pointer
16-byte aligned; the round keys `k` at `x5` and the table of the twisted
key `H`'s powers at `x6` readable; the blocks, the tag `tag` at `x3` (bytes
reversed), the counter block at `x4`, and the frame writable; the frame
apart from all the others, the blocks from the tag, counter block, keys and
table, and the counter block from the tag and table. -/
structure KernelPre (s : S) (n : Nat) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128)
    (H tag : BitVec 128) : Prop where
  pos : 0 < n
  bound : n < 2 ^ 57
  bits : s.vg.gpr .x1 = BitVec.ofNat 64 (128 * n)
  fit : (s.vg.gpr .x0).toNat + 16 * n < 2 ^ 64
  inPlace : s.vg.gpr .x2 = s.vg.gpr .x0
  sp : s.vg.sp.toNat % 16 = 0
  rd : s.vg.rd = [keysR s, tableR s]
  wr : s.vg.wr = [bufR s n, xiR s, ivecR s, frameR s]
  keys : ∀ i < 13, s.vg.mem.read (s.vg.gpr .x5 + BitVec.ofNat 64 (16 * i)) 16 = k i
  table : ∀ i < 12, s.vg.mem.read (s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16 = tab H i
  ctr : s.vg.mem.read (s.vg.gpr .x4) 16 = ctrLane nonce c
  xi : s.vg.mem.read (s.vg.gpr .x3) 16 = reverseBytesQuad32 tag
  frame : ∀ r ∈ [bufR s n, xiR s, ivecR s, keysR s, tableR s], r.Disjoint (frameR s)
  buf : ∀ r ∈ [xiR s, ivecR s, keysR s, tableR s], (bufR s n).Disjoint r
  ivec : ∀ r ∈ [xiR s, tableR s], (ivecR s).Disjoint r

/-- What the routine ensures: each block XORed with its keystream block,
the tag the GHASH of the ciphertext from `tag`, the counter block advanced
by `n`; memory but the blocks, the tag, the counter block, and the frame
unchanged; and the registers AAPCS64 makes the callee save, with `x29`. -/
structure KernelPost (enc : Bool) (s s' : S) (n : Nat) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128)
    (H tag : BitVec 128) : Prop where
  out : ∀ i < n, s'.vg.mem.read (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 =
    block s.vg.mem (s.vg.gpr .x0) i ^^^ keystream nonce c k i
  tag : s'.vg.mem.read (s.vg.gpr .x3) 16 =
    reverseBytesQuad32 (nistGhash H tag (listOfSeq (hashBlock enc s nonce c k) n))
  ctr : s'.vg.mem.read (s.vg.gpr .x4) 16 = ctrLane nonce (c + n)
  mem : ∀ a, ¬ (bufR s n).Contains a 1 → ¬ (xiR s).Contains a 1 → ¬ (ivecR s).Contains a 1 →
    ¬ (frameR s).Contains a 1 → s'.vg.mem a = s.vg.mem a
  abi : VG.AArch64.abiPreserved s.vg s'.vg
  x29 : s'.x29 = s.x29

/-- Both programs, by direction. -/
def kernelProg (enc : Bool) : Prog I :=
  .ite (.vg (.zero .x .x1)) (.block [.vg (.movz .w .x0 0 0)])
    (.seq (.block AesGcm8x192.enter) <| .seq (.block (if enc then AesGcm8x192.encPrologue else AesGcm8x192.decPrologue)) <|
      .seq (fullProg enc) <| .seq (.block (if enc then AesGcm8x192.encTail else AesGcm8x192.decTail)) <|
      .seq (if enc then AesGcm8x192.encChain else AesGcm8x192.decChain) <|
      .seq (.block (if enc then AesGcm8x192.encLast else AesGcm8x192.decLast)) (.block AesGcm8x192.leave))

theorem encProg_eq : AesGcm8x192.encProg = kernelProg true := rfl
theorem decProg_eq : AesGcm8x192.decProg = kernelProg false := rfl

theorem prologue_ok (enc : Bool) {s : S} {n c : Nat} {nonce : BitVec 96} {k : Nat → BitVec 128} {tag : BitVec 128}
    (pre : Initial s n nonce c k tag) :
    ∃ s' t, execBlock I (if enc then AesGcm8x192.encPrologue else AesGcm8x192.decPrologue) s = some (s', t) ∧
      Streams s' nonce c k ∧ s'.vg.v .v19 = tag ∧
      s'.vg.gpr .x4 = s.vg.gpr .x0 + BitVec.ofNat 64 (16 * n) ∧
      s'.vg.gpr .x5 = s.vg.gpr .x0 + BitVec.ofNat 64 (128 * groups n) ∧
      atTail s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vectors [.x4, .x5, .x15] := by
  cases enc
  · exact decPrologue_ok pre
  · exact encPrologue_ok pre

/-! ## Distances -/

/-- The distances the proof uses, from `KernelPre`'s regions. -/
structure Dist (s : S) (n : Nat) : Prop where
  keysBuf : ∀ q < 208, 16 * n ≤ (s.vg.gpr .x5 + BitVec.ofNat 64 q - s.vg.gpr .x0).toNat
  tableBuf : ∀ q < 192, 16 * n ≤ (s.vg.gpr .x6 + BitVec.ofNat 64 q - s.vg.gpr .x0).toNat
  ivecBuf : ∀ q < 16, 16 * n ≤ (s.vg.gpr .x4 + BitVec.ofNat 64 q - s.vg.gpr .x0).toNat
  frameBuf : ∀ q < 80, 16 * n ≤ (s.vg.sp - 80#64 + BitVec.ofNat 64 q - s.vg.gpr .x0).toNat
  bufFrame : ∀ q < 16 * n, 80 ≤ (s.vg.gpr .x0 + BitVec.ofNat 64 q - (s.vg.sp - 80#64)).toNat
  keysFrame : ∀ q < 208, 80 ≤ (s.vg.gpr .x5 + BitVec.ofNat 64 q - (s.vg.sp - 80#64)).toNat
  tableFrame : ∀ q < 192, 80 ≤ (s.vg.gpr .x6 + BitVec.ofNat 64 q - (s.vg.sp - 80#64)).toNat
  ivecFrame : ∀ q < 16, 80 ≤ (s.vg.gpr .x4 + BitVec.ofNat 64 q - (s.vg.sp - 80#64)).toNat
  xiFrame : ∀ q < 16, 80 ≤ (s.vg.gpr .x3 + BitVec.ofNat 64 q - (s.vg.sp - 80#64)).toNat
  frameIvec : ∀ q < 80, 16 ≤ (s.vg.sp - 80#64 + BitVec.ofNat 64 q - s.vg.gpr .x4).toNat
  frameXi : ∀ q < 80, 16 ≤ (s.vg.sp - 80#64 + BitVec.ofNat 64 q - s.vg.gpr .x3).toNat
  tableIvec : ∀ q < 192, 16 ≤ (s.vg.gpr .x6 + BitVec.ofNat 64 q - s.vg.gpr .x4).toNat
  ivecXi : ∀ q < 16, 16 ≤ (s.vg.gpr .x4 + BitVec.ofNat 64 q - s.vg.gpr .x3).toNat
  bufIvec : ∀ q < 16 * n, 16 ≤ (s.vg.gpr .x0 + BitVec.ofNat 64 q - s.vg.gpr .x4).toNat
  bufXi : ∀ q < 16 * n, 16 ≤ (s.vg.gpr .x0 + BitVec.ofNat 64 q - s.vg.gpr .x3).toNat

theorem KernelPre.dist {s : S} {n : Nat} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128} {H tag : BitVec 128}
    (h : KernelPre s n nonce c k H tag) : Dist s n := by
  have hb := h.bound
  have fb := h.frame (bufR s n) (by simp)
  have fx := h.frame (xiR s) (by simp)
  have fi := h.frame (ivecR s) (by simp)
  have fk := h.frame (keysR s) (by simp)
  have ft := h.frame (tableR s) (by simp)
  have bx := h.buf (xiR s) (by simp)
  have bi := h.buf (ivecR s) (by simp)
  have bk := h.buf (keysR s) (by simp)
  have bt := h.buf (tableR s) (by simp)
  have ix := h.ivec (xiR s) (by simp)
  have it := h.ivec (tableR s) (by simp)
  have sym {r₁ r₂ : Region} (d : r₁.Disjoint r₂) : r₂.Disjoint r₁ := fun a h₂ h₁ => d a h₁ h₂
  exact ⟨fun q hq => apart bk q hq (by simp [keysR]), fun q hq => apart bt q hq (by simp [tableR]),
    fun q hq => apart bi q hq (by simp [ivecR]), fun q hq => apart fb q hq (by simp [frameR]),
    fun q hq => apart (sym fb) q hq (by simp [bufR]; omega), fun q hq => apart (sym fk) q hq (by simp [keysR]),
    fun q hq => apart (sym ft) q hq (by simp [tableR]), fun q hq => apart (sym fi) q hq (by simp [ivecR]),
    fun q hq => apart (sym fx) q hq (by simp [xiR]), fun q hq => apart fi q hq (by simp [frameR]),
    fun q hq => apart fx q hq (by simp [frameR]), fun q hq => apart it q hq (by simp [tableR]),
    fun q hq => apart (sym ix) q hq (by simp [ivecR]), fun q hq => apart (sym bi) q hq (by simp [bufR]; omega),
    fun q hq => apart (sym bx) q hq (by simp [bufR]; omega)⟩

/-! ## The whole routine -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem kernel_ok (enc : Bool) {s : S} {n : Nat} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128}
    {H tag : BitVec 128} (h : KernelPre s n nonce c k H tag) :
    ∃ t s', Exec I (kernelProg enc) s t s' ∧ KernelPost enc s s' n nonce c k H tag := by
  have d := h.dist
  have hn := h.pos
  have hb := h.bound
  have hfit := h.fit
  obtain ⟨hlt, hle⟩ := tail_range hn
  obtain ⟨G, hG⟩ : ∃ G, groups n = G := ⟨_, rfl⟩
  rw [hG] at hlt hle
  obtain ⟨m, hm⟩ : ∃ m, n = 8 * G + m := ⟨n - 8 * G, by omega⟩
  have hm1 : 0 < m := by omega
  have hm8 : m ≤ 8 := by omega
  have rwbuf : ∀ i < n, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 := fun i hi =>
    ⟨bufR s n, by simp [h.wr], by
      simp only [bufR, Region.Contains, add_sub_left, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  -- the frame's entry
  have hfr : InRegions s.vg.wr (s.vg.sp - 80#64) 80 := ⟨frameR s, by simp [h.wr], by simp [frameR, Region.Contains]⟩
  obtain ⟨se, te, ee, me, spe, x9e, x16e, x11e, x10e, gpe, oe, x29e⟩ := enter_ok s h.sp hfr
  have rde : se.vg.rd = s.vg.rd := congrArg (fun o => o.2.1) oe
  have wre : se.vg.wr = s.vg.wr := congrArg (fun o => o.2.2.1) oe
  have ge : ∀ r, r ∉ [.x5, .x9, .x10, .x11, .x16] → se.vg.gpr r = s.vg.gpr r := gpe
  have ini : Initial se n nonce c k tag := by
    refine ⟨hn, hb, by rw [ge .x1 (by decide), h.bits], by rw [x9e, h.bits, bytes_of_bits hb], fun i hi => ?_,
      fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [me, x11e, stack_read_far _ _ _ _ _ fun q hq => by rw [add_ofNat]; exact d.keysFrame _ (by omega)]
      exact h.keys i hi
    · rw [rde, wre, x11e]
      exact ⟨keysR s, by simp [h.rd], by
        simp only [keysR, Region.Contains, add_sub_left, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    · rw [me, x16e, stack_read_far _ _ _ _ _ fun q hq => d.ivecFrame q hq]; exact h.ctr
    · rw [rde, wre, x16e]; exact ⟨ivecR s, by simp [h.wr], by simp [ivecR, Region.Contains]⟩
    · rw [me, ge .x3 (by decide), stack_read_far _ _ _ _ _ fun q hq => d.xiFrame q hq]; exact h.xi
    · rw [rde, wre, ge .x3 (by decide)]; exact ⟨xiR s, by simp [h.wr], by simp [xiR, Region.Contains]⟩
  -- the prologue
  obtain ⟨s1, t1, e1, st1, v19, x41, x51, at1, mem1, fr1⟩ := prologue_ok enc ini
  have g1 : ∀ r, r ∉ [.x4, .x5, .x15] → s1.vg.gpr r = se.vg.gpr r := fr1.gpr
  have p1 : s1.vg.gpr .x0 = s.vg.gpr .x0 := by rw [g1 .x0 (by decide), ge .x0 (by decide)]
  have ls : LoopStatic s1 k H G := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, ?_, by omega,
      fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [mem1, g1 .x11 (by decide)]; exact ini.keys i hi
    · rw [mem1, me, g1 .x6 (by decide), ge .x6 (by decide),
        stack_read_far _ _ _ _ _ fun q hq => by rw [add_ofNat]; exact d.tableFrame _ (by omega)]
      exact h.table i hi
    · rw [mem1, me, g1 .x10 (by decide), x10e]; exact stack_mod _ _ _
    · rw [fr1.rd, fr1.wr, g1 .x11 (by decide)]; exact ini.rkeys i hi
    · rw [fr1.rd, fr1.wr, rde, wre, g1 .x6 (by decide), ge .x6 (by decide)]
      exact ⟨tableR s, by simp [h.rd], by
        simp only [tableR, Region.Contains, add_sub_left, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    · rw [fr1.rd, fr1.wr, rde, wre, g1 .x10 (by decide), x10e]
      exact ⟨frameR s, by simp [h.wr], by simp only [frameR, Region.Contains, add_sub_left]; decide⟩
    · rw [fr1.wr, wre, p1]; exact rwbuf i (by omega)
    · rw [g1 .x2 (by decide), p1, ge .x2 (by decide), h.inPlace]
    · rw [g1 .x11 (by decide), x11e, p1]; have := d.keysBuf q hq; omega
    · rw [g1 .x6 (by decide), ge .x6 (by decide), p1]; have := d.tableBuf q hq; omega
    · rw [g1 .x10 (by decide), x10e, p1, add_ofNat]; have := d.frameBuf (64 + q) (by omega); omega
  have hx : s1.vg.gpr .x5 = s1.vg.gpr .x0 + BitVec.ofNat 64 (128 * G) := by
    rw [x51, g1 .x0 (by decide), hG]
  -- the full groups
  obtain ⟨t2, s2, x2e, F⟩ := full_ok enc st1 v19 ls hx at1 (by rw [p1]; omega)
  have g2 : ∀ r, r ∉ [.x0, .x2] → s2.vg.gpr r = s1.vg.gpr r := F.frame.gpr
  have ent : Entry enc s2 m nonce (c + 8 * G) k H (nistGhash H tag (listOfSeq (hashBlock enc s1 nonce c k) (8 * G))) := by
    refine ⟨hm1, hm8, F.streams, F.acc, by rw [F.x2, F.x0], ?_, fun i hi => ?_, fun i hi => ?_, fun b hb' => ?_,
      fun i hi => ?_⟩
    · rw [g2 .x4 (by decide), x41, F.x0, g1 .x0 (by decide), add_ofNat, hm]; congr 2; ring
    · rw [F.mem, g2 .x6 (by decide), read_storeBlocks_far _ _ _ _ (by omega) _ _ fun b hb' => by
        rw [add_ofNat, g1 .x6 (by decide), ge .x6 (by decide), p1]; have := d.tableBuf (16 * i + b) (by omega); omega]
      exact ls.table i hi
    · rw [F.frame.rd, F.frame.wr, g2 .x6 (by decide)]; exact ls.rtable i hi
    · rw [g2 .x6 (by decide), F.x0, g1 .x6 (by decide), ge .x6 (by decide), p1]
      exact dist_shift (by have := d.tableBuf b hb'; omega) (by omega)
    · rw [F.frame.wr, F.x0, add_ofNat, fr1.wr, wre, p1, show 128 * G + 16 * i = 16 * (8 * G + i) by ring]
      exact rwbuf _ (by omega)
  -- the tail
  obtain ⟨s3, t3, e3, pre3, mem3, fr3⟩ := tail_ok ent
  have g3 : ∀ r, r ∉ [.x0, .x5] → s3.vg.gpr r = s2.vg.gpr r := fr3.gpr
  obtain ⟨t4, s4, x4c, inv4⟩ := chain_ok pre3
  have q3 : s3.vg.gpr .x2 = s.vg.gpr .x0 + BitVec.ofNat 64 (16 * (8 * G)) := by
    rw [g3 .x2 (by decide), F.x2, p1, show 128 * G = 16 * (8 * G) by ring]
  have x63 : s3.vg.gpr .x6 = s.vg.gpr .x6 := by
    rw [g3 .x6 (by decide), g2 .x6 (by decide), g1 .x6 (by decide), ge .x6 (by decide)]
  have x103 : s3.vg.gpr .x10 = s.vg.sp - 80#64 + 64#64 := by
    rw [g3 .x10 (by decide), g2 .x10 (by decide), g1 .x10 (by decide), x10e]
  have x163 : s3.vg.gpr .x16 = s.vg.gpr .x4 := by
    rw [g3 .x16 (by decide), g2 .x16 (by decide), g1 .x16 (by decide), x16e]
  have x33 : s3.vg.gpr .x3 = s.vg.gpr .x3 := by
    rw [g3 .x3 (by decide), g2 .x3 (by decide), g1 .x3 (by decide), ge .x3 (by decide)]
  have rd3 : s3.vg.rd = s.vg.rd := by rw [fr3.rd, F.frame.rd, fr1.rd, rde]
  have wr3 : s3.vg.wr = s.vg.wr := by rw [fr3.wr, F.frame.wr, fr1.wr, wre]
  have st : LastStatic ⟨enc, m, s3, nonce, c + 8 * G, k, nistGhash H tag (listOfSeq (hashBlock enc s1 nonce c k) (8 * G)), H⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · show s3.vg.gpr .x1 &&& _ = _
      rw [g3 .x1 (by decide), g2 .x1 (by decide), g1 .x1 (by decide), ge .x1 (by decide), h.bits]
      exact whole_mask n
    · show s3.vg.mem.read (s3.vg.gpr .x10) 8 = _
      rw [mem3, F.mem, x103, read_storeBlocks_far _ _ _ _ (by omega) _ _ fun b hb' => by
        rw [p1, add_ofNat]; have := d.frameBuf (64 + b) (by omega); omega, mem1, me]
      exact stack_mod _ _ _
    · show InRegions (s3.vg.rd ++ s3.vg.wr) (s3.vg.gpr .x10) 8
      rw [rd3, wr3, x103]
      exact ⟨frameR s, by simp [h.wr], by simp only [frameR, Region.Contains, add_sub_left]; decide⟩
    · show InRegions s3.vg.wr (s3.vg.gpr .x3) 16
      rw [wr3, x33]; exact ⟨xiR s, by simp [h.wr], by simp [xiR, Region.Contains]⟩
    · show InRegions s3.vg.wr (s3.vg.gpr .x16) 16
      rw [wr3, x163]; exact ⟨ivecR s, by simp [h.wr], by simp [ivecR, Region.Contains]⟩
    · show 16 * m ≤ (s3.vg.gpr .x16 + _ - s3.vg.gpr .x2).toNat
      rw [x163, q3]; exact dist_shift (by have := d.ivecBuf i hi; omega) (by omega)
    · show 16 * m ≤ (s3.vg.gpr .x10 + _ - s3.vg.gpr .x2).toNat
      rw [x103, q3, add_ofNat]; exact dist_shift (by have := d.frameBuf (64 + i) (by omega); omega) (by omega)
    · show 16 ≤ (s3.vg.gpr .x6 + _ - s3.vg.gpr .x16).toNat
      rw [x63, x163]; exact d.tableIvec i (by omega)
    · show 16 ≤ (s3.vg.gpr .x10 + _ - s3.vg.gpr .x16).toNat
      rw [x103, x163, add_ofNat]; exact d.frameIvec (64 + i) (by omega)
  obtain ⟨s5, t5, e5, mem5, fr5⟩ := tailEnd_ok pre3 st inv4
  -- the frame's exit
  have sp5 : s5.vg.sp = s.vg.sp - 80#64 := by rw [fr5.sp, fr3.sp, F.frame.sp, fr1.sp, spe]
  have hsp5 : s5.vg.sp.toNat % 16 = 0 := by rw [sp5]; have := h.sp; bv_omega
  have hfr5 : InRegions (s5.vg.rd ++ s5.vg.wr) s5.vg.sp 64 := by
    rw [fr5.rd, fr5.wr, sp5]
    show InRegions (s3.vg.rd ++ s3.vg.wr) _ 64
    rw [rd3, wr3]
    exact inRegions_append ⟨frameR s, by simp [h.wr], by simp [frameR, Region.Contains]⟩
  obtain ⟨s6, t6, e6, mem6, rest6, sp6, -, gp6, -, x296⟩ := leave_ok s5 hsp5 hfr5
  have hz : I.eval (.vg (.zero .x .x1)) s = some false := by
    show VG.AArch64.eval (.zero .x .x1) s.vg = some false
    simp only [VG.AArch64.eval, read_x, h.bits, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change ¬ 128 * n = 0
    omega
  refine ⟨_, s6, Exec.iteF hz (Exec.seq (Exec.block ee) (Exec.seq (Exec.block e1) (Exec.seq x2e
    (Exec.seq (Exec.block e3) (Exec.seq x4c (Exec.seq (Exec.block e5) (Exec.block e6))))))), ?_⟩
  -- the blocks the tail starts from
  have blk : ∀ i < n, block s1.vg.mem (s1.vg.gpr .x0) i = block s.vg.mem (s.vg.gpr .x0) i := fun i hi => by
    rw [block, block, mem1, me, p1, stack_read_far _ _ _ _ _ fun q hq => by
      rw [add_ofNat]; exact d.bufFrame _ (by omega)]
  have ks : ∀ j, keystream nonce (c + 8 * G) k j = keystream nonce c k (8 * G + j) := fun j => by
    simp only [keystream, Nat.add_assoc]
  have inp : ∀ acc, ∀ j < m, (⟨enc, m, s3, nonce, c + 8 * G, k, acc, H⟩ : Tail).inp j =
      block s.vg.mem (s.vg.gpr .x0) (8 * G + j) := fun acc j hj => by
    show block s3.vg.mem (s3.vg.gpr .x2) j = _
    rw [← blk _ (by omega), block, block, q3, mem3, F.mem, p1, add_ofNat, read_storeBlocks_far _ _ _ _ (by omega) _ _
      fun b hb' => by rw [add_ofNat, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
      show 16 * (8 * G) + 16 * j = 16 * (8 * G + j) by ring]
  have hcomb : storeBlocks s3.vg.mem (s3.vg.gpr .x2) (⟨enc, m, s3, nonce, c + 8 * G, k,
      nistGhash H tag (listOfSeq (hashBlock enc s1 nonce c k) (8 * G)), H⟩ : Tail).out m =
      storeBlocks s1.vg.mem (s1.vg.gpr .x0) (fun i => block s1.vg.mem (s1.vg.gpr .x0) i ^^^ keystream nonce c k i) n := by
    rw [mem3, F.mem, q3, ← p1, hm, storeBlocks_append]
    apply storeBlocks_congr
    intro j hj
    rw [Tail.out, inp _ j hj, ks, blk _ (by omega)]
  have frm : ∀ j < 8, s5.vg.mem.read (s5.vg.sp + BitVec.ofNat 64 (8 * j)) 8 =
      (s.vg.v frameRegs[j]!).setWidth 64 := fun j hj => by
    rw [mem5, sp5]
    show (((storeBlocks s3.vg.mem (s3.vg.gpr .x2) _ m).write (s3.vg.gpr .x16) 16 _).write (s3.vg.gpr .x3) 16 _).read _ 8 = _
    rw [read_write_far _ _ _ _ _ _ fun q hq => by rw [x33, add_ofNat]; exact d.frameXi _ (by omega),
      read_write_far _ _ _ _ _ _ fun q hq => by rw [x163, add_ofNat]; exact d.frameIvec _ (by omega), hcomb,
      read_storeBlocks_far _ _ _ _ (by omega) _ _ fun b hb' => by
        rw [p1, add_ofNat]; have := d.frameBuf (8 * j + b) (by omega); omega, mem1, me]
    exact stack_read _ _ _ _ hj
  refine ⟨fun i hi => ?_, ?_, ?_, fun a hab hax hai haf => ?_, ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, ?_⟩
  · rw [mem6, mem5]
    show (((storeBlocks s3.vg.mem (s3.vg.gpr .x2) _ m).write (s3.vg.gpr .x16) 16 _).write (s3.vg.gpr .x3) 16 _).read _ 16 = _
    rw [read_write_far _ _ _ _ _ _ fun q hq => by rw [x33, add_ofNat]; exact d.bufXi _ (by omega),
      read_write_far _ _ _ _ _ _ fun q hq => by rw [x163, add_ofNat]; exact d.bufIvec _ (by omega), hcomb]
    have := read_storeBlocks s1.vg.mem (s1.vg.gpr .x0) (fun i => block s1.vg.mem (s1.vg.gpr .x0) i ^^^ keystream nonce c k i)
      n (by omega) i hi
    rw [block] at this
    rw [← p1, this, blk i hi, p1]
  · rw [mem6, mem5]
    show (((storeBlocks s3.vg.mem (s3.vg.gpr .x2) _ m).write (s3.vg.gpr .x16) 16 _).write (s3.vg.gpr .x3) 16 _).read _ 16 = _
    rw [x33, read_block, ← hash_append, listOfSeq, listOfSeq, hm, List.range_add, List.map_append, List.map_map]
    congr 3
    · apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.1 hi
      simp only [hashBlock, blk i (by omega)]
    · apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.1 hj
      simp only [Function.comp_apply, Tail.ct, Tail.out, inp _ j hj', ks, hashBlock]
  · rw [mem6, mem5]
    show (((storeBlocks s3.vg.mem (s3.vg.gpr .x2) _ m).write (s3.vg.gpr .x16) 16 _).write (s3.vg.gpr .x3) 16 _).read _ 16 = _
    rw [read_write_far _ _ _ _ _ _ fun q hq => by rw [x33]; exact d.ivecXi q hq, x163, read_block]
    show ctrLane nonce (c + 8 * G + m) = _
    rw [hm, Nat.add_assoc]
  · rw [mem6, mem5]
    show (((storeBlocks s3.vg.mem (s3.vg.gpr .x2) _ m).write (s3.vg.gpr .x16) 16 _).write (s3.vg.gpr .x3) 16 _) a = _
    have nb := not_contains hab
    have nx := not_contains hax
    have ni := not_contains hai
    have nf := not_contains haf
    simp only [bufR, xiR, ivecR, frameR] at nb nx ni nf
    rw [write_other _ _ _ _ _ (by rw [x33]; exact nx), write_other _ _ _ _ _ (by rw [x163]; exact ni), hcomb,
      storeBlocks_other _ _ _ _ _ (by omega) (by rw [p1]; exact nb), mem1, me, stack_other _ _ _ _ nf]
  · have hr' : r ∉ [.x0, .x1, .x2, .x4, .x5, .x7, .x8, .x9, .x10, .x11, .x13, .x14, .x15, .x16] := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨h0, h1, h2, h4, h5, h7, h8, h9, h10, h11, h13, h14, h15, h16⟩ := hr'
    rw [gp6 r h0, fr5.gpr r (by simp [h0, h1, h2, h7, h8, h13, h14]), g3 r (by simp [h0, h5]),
      g2 r (by simp [h0, h2]), g1 r (by simp [h4, h5, h15]), ge r (by simp [h5, h9, h10, h11, h16])]
  · rw [sp6, sp5, BitVec.sub_add_cancel]
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 8, frameRegs[j]! = r := by
      simp only [preservedV, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩,
        ⟨4, by omega, rfl⟩, ⟨5, by omega, rfl⟩, ⟨6, by omega, rfl⟩, ⟨7, by omega, rfl⟩]
    rw [rest6 j hj, frm j hj, low64]
  · rw [x296, fr5.x29, fr3.x29, F.frame.x29, fr1.x29, x29e]

/-! ## The precondition holds of some state -/

theorem read_zero (a : Addr) (n : Nat) : Mem.read (fun _ => 0) a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Mem.read, ih]
    apply BitVec.eq_of_toNat_eq
    simp
    exact Nat.zero_mod _

theorem tab_zero : ∀ i < 12, tab 0 i = 0 := by decide +kernel

/-- A state the precondition holds of: one block at 256, the tag at 512, the
counter block at 768, the round keys at 1024, the table at 2048, the stack
pointer at 4096, and memory all zeros, which is the zero tag, counter, keys
and hash key's table. -/
def witness : S where
  vg := { gpr := fun r => if r = .x0 ∨ r = .x2 then 256 else if r = .x1 then 128 else if r = .x3 then 512
            else if r = .x4 then 768 else if r = .x5 then 1024 else if r = .x6 then 2048 else 0,
          sp := 4096, mem := fun _ => 0, rd := [⟨1024, 208⟩, ⟨2048, 192⟩],
          wr := [⟨256, 16 * 1⟩, ⟨512, 16⟩, ⟨768, 16⟩, ⟨4096 - 80#64, 80⟩], syms := fun _ => 0 }
  x29 := 0

theorem witness_pre : KernelPre witness 1 0 0 (fun _ => 0) 0 0 := by
  refine ⟨by omega, by omega, by decide, by decide, rfl, by decide, rfl, rfl, fun i _ => read_zero _ _,
    fun i hi => by rw [tab_zero i hi]; exact read_zero _ _, (read_zero _ _).trans (by decide +kernel),
    (read_zero _ _).trans (by decide +kernel), ?_, ?_, ?_⟩
  · intro r hr a h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp only [bufR, xiR, ivecR, keysR, tableR, frameR, witness, Region.Contains] at h₁ h₂ <;>
      simp at h₁ h₂ <;> bv_omega
  · intro r hr a h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [bufR, xiR, ivecR, keysR, tableR, witness, Region.Contains] at h₁ h₂ <;>
      simp at h₁ h₂ <;> bv_omega
  · intro r hr a h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [ivecR, xiR, tableR, witness, Region.Contains] at h₁ h₂ <;>
      simp at h₁ h₂ <;> bv_omega

/-! ## The routines -/

/-- `encProg` encrypts the blocks in place and hashes the ciphertext into
the tag, keeping what AAPCS64 and its contract require; its trace depends
only on its arguments and the stack pointer; and some state meets its
precondition. -/
theorem enc_correct :
    (∀ s n nonce c k H tag, KernelPre s n nonce c k H tag →
      ∃ t s', Exec Rind.AArch64.isa AesGcm8x192.encProg s t s' ∧ KernelPost true s s' n nonce c k H tag) ∧
      ConstantTime Rind.AArch64.isa (fun _ => True) (rind.aarch64.taint.Agree [] start) AesGcm8x192.encProg ∧
      ∃ s n nonce c k H tag, KernelPre s n nonce c k H tag :=
  ⟨fun _ _ _ _ _ _ _ h => encProg_eq ▸ kernel_ok true h, enc_constant_time, _, _, _, _, _, _, _, witness_pre⟩

/-- `decProg` decrypts the blocks in place and hashes the ciphertext it was
given into the tag, keeping what AAPCS64 and its contract require; its trace
depends only on its arguments and the stack pointer; and some state meets its
precondition. -/
theorem dec_correct :
    (∀ s n nonce c k H tag, KernelPre s n nonce c k H tag →
      ∃ t s', Exec Rind.AArch64.isa AesGcm8x192.decProg s t s' ∧ KernelPost false s s' n nonce c k H tag) ∧
      ConstantTime Rind.AArch64.isa (fun _ => True) (rind.aarch64.taint.Agree [] start) AesGcm8x192.decProg ∧
      ∃ s n nonce c k H tag, KernelPre s n nonce c k H tag :=
  ⟨fun _ _ _ _ _ _ _ h => decProg_eq ▸ kernel_ok false h, dec_constant_time, _, _, _, _, _, _, _, witness_pre⟩


/-- info: 'rind.aarch64.gcm8x192.enc_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.enc_correct

/-- info: 'rind.aarch64.gcm8x192.dec_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.dec_correct

end rind.aarch64.gcm8x192
