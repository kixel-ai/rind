module
public import Rind.X86_64.Powerx5Square
public import Rind.X86_64.Mulx4xInternalSpec
public import Rind.X86_64.Mulx4xiProof
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8xmont

set_option linter.unusedSimpArgs false

/-!
# rind's `bn_powerx5`, proven

`correct`: the routine `RindIsa/X86_64/Powerx5.lean` gives as `prog`, which `admin/prove lean` checks is the
machine code of rind's naked function `low::x86_64::mont_exp::bn_powerx5` as rind's Linux release build emits it,
run in rind's extension of VG's x86_64 model from a state `Pre` holds of, terminates in one that `Post` relates it
to: the `k` words at `rp` times `2^(64k·32)` are `a^32` times the table's entry `power` modulo `n`; nothing changes
but those words and the frame of `40k + 760` bytes below the stack pointer; and the registers the System V ABI makes
the callee save, the stack pointer among them, and the return address are as they were, with `rax` 1. Its trace of
addresses and branches is a function of the arguments, the stack pointer, and the static's address alone
(`ConstantTime`, with `Pub`), not of `power`.

It squares five times by the proven `bn_sqrx8x_internal` and `bn_postx4x_internal` (`Powerx5Square`), and
multiplies by `bn_mulx4x_internal`, through its contract (`mulx4xi.Internal`), which `Mulx4xiProof` proves. Every
theorem rests only on Lean's three axioms.
-/

namespace rind.x86_64.powerx5

/-- The width, `num`, which the routine reads as 32 bits. -/
def width (s : S) : Nat := (s.vg.gpr .r9).toNat % 2 ^ 32

/-- The bytes below the stack pointer the routine may use, for `k` words: its pushes, a call's return address,
and its callees' frame of `2k + 9` words or `k + 43`, which it places up to `40k + 687` bytes lower, 64-byte
aligned, so that it does not share `rp`'s offset in a page. -/
def frameLen (k : Nat) : Nat := 40 * k + 760

/-- `len` bytes at `p`, without wrapping, apart from the frame, the return address, and the stack argument,
`[sp0 - frameLen k, sp0 + 16)`. -/
def OffFrame (p : Addr) (len : Nat) (sp0 : Addr) (k : Nat) : Prop :=
  p.toNat + len ≤ 2 ^ 64 ∧ (p.toNat + len ≤ sp0.toNat - frameLen k ∨ sp0.toNat + 16 ≤ p.toNat)

/-- The address of the masks' increments, the static `mulx4x_internal` reads. -/
abbrev incAddr (s : S) : Addr := s.vg.syms Rind.X86_64.Mulx4xInternal.incName

/-- The table's entry `p`: word `i` of `32k` interleaved. -/
def entry (M : Mem) (tp : Addr) (p i : Nat) : BitVec 64 := M.readW (wa tp (32 * i + p)) 64

/-- The table's entry to multiply by, the stack argument, a 32-bit integer. -/
def power (s : S) : Nat := (s.vg.mem.readW (s.vg.gpr .rsp + 8) 32).toNat

/-- The theorem's hypotheses, `rp = rdi`, `ap = rsi`, `table = rdx`, `np = rcx`, `n0 = r8`, `num = r9`, and
`power` the stack argument: `num` a multiple of eight from eight, below `2^29`; the routine may read `ap`'s and
`np`'s `num` words, the table's `32 num`, the word at `n0`, `power`'s, and the increments' four, and write `rp`'s and
the stack's below the return address, which `lo` bounds to `frameLen num` bytes; the stack pointer is below
`2^63`, as `bn_sqrx8x_internal` needs; none of the arrays overlaps the frame, the return address, or `power`, nor
`rp` `np`, the table, or the increments; the table and the increments are 16-byte aligned; `n0` is `-np⁻¹ mod 2^64`;
and `power` is below 32. `rp` may be `ap`. -/
structure Pre (s : S) : Prop where
  k8 : 8 ≤ width s
  k0 : width s % 8 = 0
  k29 : width s < 2 ^ 29
  wr : ∃ rest, s.vg.wr = ⟨s.vg.gpr .rsp, 8⟩ :: rest ∧ ⟨s.vg.gpr .rdi, 8 * width s⟩ ∈ rest
  rA : ⟨s.vg.gpr .rsi, 8 * width s⟩ ∈ s.vg.rd ++ s.vg.wr
  rN : ⟨s.vg.gpr .rcx, 8 * width s⟩ ∈ s.vg.rd
  rT : ⟨s.vg.gpr .rdx, 256 * width s⟩ ∈ s.vg.rd
  rN0 : ⟨s.vg.gpr .r8, 8⟩ ∈ s.vg.rd
  rW : ⟨s.vg.gpr .rsp + 8, 8⟩ ∈ s.vg.rd
  rI : ⟨incAddr s, 32⟩ ∈ s.vg.rd
  lo : s.lo.toNat + frameLen (width s) ≤ (s.vg.gpr .rsp).toNat
  sp : (s.vg.gpr .rsp).toNat + 16 ≤ 2 ^ 63
  oA : OffFrame (s.vg.gpr .rsi) (8 * width s) (s.vg.gpr .rsp) (width s)
  oN : OffFrame (s.vg.gpr .rcx) (8 * width s) (s.vg.gpr .rsp) (width s)
  oN0 : OffFrame (s.vg.gpr .r8) 8 (s.vg.gpr .rsp) (width s)
  oP : OffFrame (s.vg.gpr .rdi) (8 * width s) (s.vg.gpr .rsp) (width s)
  oT : OffFrame (s.vg.gpr .rdx) (256 * width s + 256) (s.vg.gpr .rsp) (width s)
  oI : OffFrame (incAddr s) 32 (s.vg.gpr .rsp) (width s)
  sepPN : (s.vg.gpr .rdi).toNat + 8 * width s ≤ (s.vg.gpr .rcx).toNat ∨
    (s.vg.gpr .rcx).toNat + 8 * width s ≤ (s.vg.gpr .rdi).toNat
  sepPT : (s.vg.gpr .rdi).toNat + 8 * width s ≤ (s.vg.gpr .rdx).toNat ∨
    (s.vg.gpr .rdx).toNat + 256 * width s ≤ (s.vg.gpr .rdi).toNat
  sepPI : (s.vg.gpr .rdi).toNat + 8 * width s ≤ (incAddr s).toNat ∨ (incAddr s).toNat + 32 ≤ (s.vg.gpr .rdi).toNat
  alT : (s.vg.gpr .rdx).toNat % 16 = 0
  alI : (incAddr s).toNat % 16 = 0
  inc : ∀ i < 4, s.vg.mem.readW (wa (incAddr s) i) 64 = Rind.X86_64.Mulx4xInternal.incWords.getD i 0
  n0 : ((words s.vg.mem (s.vg.gpr .rcx) 0).toNat * (s.vg.mem.readW (s.vg.gpr .r8) 64).toNat + 1) % 2 ^ 64 = 0
  pw : power s < 32

/-- What the routine ensures: `rp`'s words times `2^(64 num · 32)` are `ap`'s to the 32nd times the table's entry
`power` modulo `np`'s; memory but `rp` and the frame is unchanged; the registers the System V ABI makes the callee
save, the stack pointer among them, and the return address are as they were; it returns 1; and its regions are
as they were. -/
structure Post (s s' : S) : Prop where
  mont : val (words s'.vg.mem (s.vg.gpr .rdi)) (width s) * (2 ^ (64 * width s)) ^ 32 %
      val (words s.vg.mem (s.vg.gpr .rcx)) (width s) =
    val (words s.vg.mem (s.vg.gpr .rsi)) (width s) ^ 32 *
      val (entry s.vg.mem (s.vg.gpr .rdx) (power s)) (width s) % val (words s.vg.mem (s.vg.gpr .rcx)) (width s)
  mem : ∀ y, 8 * width s ≤ (y - s.vg.gpr .rdi).toNat →
    frameLen (width s) ≤ (y - (s.vg.gpr .rsp - BitVec.ofNat 64 (frameLen (width s)))).toNat →
    s'.vg.mem y = s.vg.mem y
  abi : abiPreserved s.vg s'.vg
  rax : s'.vg.gpr .rax = 1
  wr : s'.vg.wr = s.vg.wr
  rd : s'.vg.rd = s.vg.rd

/-- What is public: the arguments, the stack pointer, and the static's address. The arrays', `n0`'s, and `power`'s
values are not. -/
def Pub (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧ s₁.vg.gpr .rdx = s₂.vg.gpr .rdx ∧
    s₁.vg.gpr .rcx = s₂.vg.gpr .rcx ∧ s₁.vg.gpr .r8 = s₂.vg.gpr .r8 ∧ width s₁ = width s₂ ∧
    s₁.vg.gpr .rsp = s₂.vg.gpr .rsp ∧ incAddr s₁ = incAddr s₂

/-! ## Values -/

/-- Five Montgomery squares then a Montgomery product: `z·R^32 ≡ a^32·b`. -/
theorem pow_chain (N R a v1 v2 v3 v4 v5 z b : Nat) (h1 : v1 * R % N = a * a % N) (h2 : v2 * R % N = v1 * v1 % N)
    (h3 : v3 * R % N = v2 * v2 % N) (h4 : v4 * R % N = v3 * v3 % N) (h5 : v5 * R % N = v4 * v4 % N)
    (hz : z * R % N = v5 * b % N) : z * R ^ 32 % N = a ^ 32 * b % N := by
  have e1 : v1 * R ≡ a ^ 2 [MOD N] := by rw [sq]; exact h1
  have e2 : v2 * R ^ 3 ≡ a ^ 4 [MOD N] :=
    calc v2 * R ^ 3 = (v2 * R) * R ^ 2 := by ring
      _ ≡ (v1 * v1) * R ^ 2 [MOD N] := Nat.ModEq.mul_right _ h2
      _ = (v1 * R) ^ 2 := by ring
      _ ≡ (a ^ 2) ^ 2 [MOD N] := Nat.ModEq.pow _ e1
      _ = a ^ 4 := by ring
  have e3 : v3 * R ^ 7 ≡ a ^ 8 [MOD N] :=
    calc v3 * R ^ 7 = (v3 * R) * R ^ 6 := by ring
      _ ≡ (v2 * v2) * R ^ 6 [MOD N] := Nat.ModEq.mul_right _ h3
      _ = (v2 * R ^ 3) ^ 2 := by ring
      _ ≡ (a ^ 4) ^ 2 [MOD N] := Nat.ModEq.pow _ e2
      _ = a ^ 8 := by ring
  have e4 : v4 * R ^ 15 ≡ a ^ 16 [MOD N] :=
    calc v4 * R ^ 15 = (v4 * R) * R ^ 14 := by ring
      _ ≡ (v3 * v3) * R ^ 14 [MOD N] := Nat.ModEq.mul_right _ h4
      _ = (v3 * R ^ 7) ^ 2 := by ring
      _ ≡ (a ^ 8) ^ 2 [MOD N] := Nat.ModEq.pow _ e3
      _ = a ^ 16 := by ring
  have e5 : v5 * R ^ 31 ≡ a ^ 32 [MOD N] :=
    calc v5 * R ^ 31 = (v5 * R) * R ^ 30 := by ring
      _ ≡ (v4 * v4) * R ^ 30 [MOD N] := Nat.ModEq.mul_right _ h5
      _ = (v4 * R ^ 15) ^ 2 := by ring
      _ ≡ (a ^ 16) ^ 2 [MOD N] := Nat.ModEq.pow _ e4
      _ = a ^ 32 := by ring
  calc z * R ^ 32 = (z * R) * R ^ 31 := by ring
    _ ≡ (v5 * b) * R ^ 31 [MOD N] := Nat.ModEq.mul_right _ hz
    _ = (v5 * R ^ 31) * b := by ring
    _ ≡ a ^ 32 * b [MOD N] := Nat.ModEq.mul_right _ e5

/-! ## Bytes -/

theorem readW32_bytes {M M' : Mem} {x : Addr} (h : ∀ b < 4, M' (x + BitVec.ofNat 64 b) = M (x + BitVec.ofNat 64 b)) :
    M'.readW x 32 = M.readW x 32 := by
  simp only [Mem.readW]; congr 1; exact read_congr _ _ _ _ h

/-- `bn_mulx4x_internal`'s `Keeps`, by distance from its frame. -/
theorem mulKeeps {M M' : Mem} {fp rp : Addr} {k : Nat} (hK : mulx4xi.Keeps M M' fp rp k)
    (hfp : fp.toNat + 8 * k + 344 ≤ 2 ^ 64) (y : Addr)
    (h : ((y - fp).toNat < 8 ∨ 40 ≤ (y - fp).toNat) ∧ ((y - fp).toNat < 64 ∨ 8 * k + 344 ≤ (y - fp).toNat))
    (hr : 8 * k ≤ (y - rp).toNat) : M' y = M y := by
  apply hK _ _ _ hr
  · simp only [wa, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h ⊢; omega
  · simp only [wa, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h ⊢; omega

/-! ## The routine -/

/-- The routine's trace, of the multiplication's, the arguments, the width, the stack pointer, and the static's
address. -/
def traceOf (mT : Nat → Addr → Addr → Addr → Addr → Addr → Addr → Addr → List Leak)
    (rp ap tp np n0p sp0 incA : Addr) (k : Nat) : List Leak :=
  let wsp := fpOf sp0 rp k
  mulx4x.prologueATrace sp0 n0p ++
    ([Leak.branch (decide (24 * k < (offOf sp0 rp k).toNat))] ++
    ([Leak.addr (pagesOf sp0 wsp + wsp)] ++
    (mulx4x.walkTrace wsp ((pagesOf sp0 wsp).toNat / 4096) ++
    (setupTrace wsp k ++
    (sqTrace k ap np rp wsp ++ (sqTrace k rp np rp wsp ++ (sqTrace k rp np rp wsp ++ (sqTrace k rp np rp wsp ++
    (sqTrace k rp np rp wsp ++
    ([Leak.addr (wa wsp 5)] ++
    (([Leak.addr (wsp - 8)] ++ mT k rp np tp rp sp0 incA (wsp - 8) ++ [Leak.addr (wsp - 8)]) ++
    ([Leak.addr (wa wsp 5)] ++ sqrx8xmont.epilogueTrace sp0))))))))))))

/-- The routine's trace from `s`, a function of what is public. -/
def trace (mT : Nat → Addr → Addr → Addr → Addr → Addr → Addr → Addr → List Leak) (s : S) : List Leak :=
  traceOf mT (s.vg.gpr .rdi) (s.vg.gpr .rsi) (s.vg.gpr .rdx) (s.vg.gpr .rcx) (s.vg.gpr .r8) (s.vg.gpr .rsp)
    (incAddr s) (width s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem correct (mT : Nat → Addr → Addr → Addr → Addr → Addr → Addr → Addr → List Leak)
    (hmul : mulx4xi.Internal mT) (s : S) (h : Pre s) :
    ∃ s', Exec I Rind.X86_64.Powerx5.prog s (trace mT s) s' ∧ Post s s' := by
  obtain ⟨k8, k0, k29, ⟨rest, hwr, hrpw⟩, rA, rN, rT, rN0, rW, rI, hlo, hsp, oA, oN, oN0, oP, oT, oI, sepPN, sepPT,
    sepPI, alT, alI, hinc, hn0, hpw⟩ := id h
  unfold trace
  unfold power at hpw
  generalize hk : width s = k at *
  have hr9 : (s.vg.gpr .r9).toNat % 2 ^ 32 = k := hk
  unfold OffFrame frameLen at *
  generalize hsp0 : s.vg.gpr .rsp = sp0 at *
  generalize hrdi : s.vg.gpr .rdi = rp at *
  generalize hrsi : s.vg.gpr .rsi = ap at *
  generalize hrcx : s.vg.gpr .rcx = np at *
  generalize hrdx : s.vg.gpr .rdx = tp at *
  generalize hr8 : s.vg.gpr .r8 = n0p at *
  generalize hinA : incAddr s = incA at *
  set a := words s.vg.mem ap with ha
  set n := words s.vg.mem np with hn
  set n0' := s.vg.mem.readW n0p 64 with hn0'
  set p := (s.vg.mem.readW (sp0 + 8) 32).toNat with hp
  set b := entry s.vg.mem tp p with hb
  have sp0L := sp0.isLt
  -- The prologue and the walk.
  obtain ⟨s₁, s₂, s₃, s₄, hx1, hx2, hx3, hx4, h_sp, h_ax, h_8, h_9, h_wr, h_mem, h_g, h_oth, h_mx, h_xmm, h_lo⟩ :=
    head_ok s k sp0 rp n0p n0' rest k8 k29 (by omega) (by omega) hsp0 hr9 hr8 hrdi hwr rN0 oN0.1
      (by rcases oN0.2 with h | h <;> omega) hn0'.symm
  obtain ⟨W1, W2, W3⟩ := fpOf_toNat sp0 rp k k8 k29 (by omega)
  simp only [traceOf]
  generalize fpOf sp0 rp k = wsp at *
  have hrd4 : s₄.vg.rd = s.vg.rd := others_rd h_oth
  have g4 : ∀ r, r ∉ [Reg.rsp, .rax, .rbp, .r8, .r9, .r10, .r11] → s₄.vg.gpr r = s.vg.gpr r := h_g
  have hwL : wsp.toNat + 8 * (2 * k + 8) ≤ 2 ^ 64 := by omega
  set L := sp0.toNat + 8 - wsp.toNat with hL
  -- The setup.
  obtain ⟨s₅, hx5, m5, r9_5, r10_5, x0_5, x1_5, x2_5, x3_5, x4_5, wr5, lo5, oth5, g5⟩ :=
    setup_ok s₄ k wsp np rp tp sp0 n0' L rest k29 (by omega) h_wr h_sp h_9 h_8 h_ax
      ((g4 .rcx (by decide)).trans hrcx) ((g4 .rdi (by decide)).trans hrdi) ((g4 .rdx (by decide)).trans hrdx)
  have A4 : (wa wsp 4).toNat = wsp.toNat + 32 := wa_toNat hwL (by omega)
  have A5 : (wa wsp 5).toNat = wsp.toNat + 40 := wa_toNat hwL (by omega)
  have A2k : (wa wsp (2 * k + 6)).toNat = wsp.toNat + 8 * (2 * k + 6) := wa_toNat hwL (by omega)
  -- Bytes outside the frame read after the setup as at the entry.
  have m5b : ∀ y, 16 * k + 72 ≤ (y - wsp).toNat → s₅.vg.mem y = s₄.vg.mem y := by
    intro y hy
    have := y.isLt
    rw [sqrx8xmont.dist] at hy
    rw [m5]
    simp only [Mem.writeW]
    rw [write_other _ _ _ _ _ (by rw [sqrx8xmont.dist, A2k]; omega), write_other _ _ _ _ _ (by rw [sqrx8xmont.dist, A5]; omega),
      write_other _ _ _ _ _ (by rw [sqrx8xmont.dist, A4]; omega)]
  have keepOut : ∀ y, sp0.toNat - wsp.toNat ≤ (y - wsp).toNat → s₅.vg.mem y = s.vg.mem y := fun y hy => by
    rw [m5b y (by omega), h_mem, pushes_byte _ _ _ _ (by omega) (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hy ⊢
      have := y.isLt
      omega)]
  have offB : ∀ (q : Addr) (M i c : Nat), c < 8 → i < M → q.toNat + 8 * M ≤ 2 ^ 64 →
      (q.toNat + 8 * M ≤ sp0.toNat - (40 * k + 760) ∨ sp0.toNat + 16 ≤ q.toNat) →
      sp0.toNat - wsp.toNat ≤ (wa q i + BitVec.ofNat 64 c - wsp).toNat := by
    intro q M i c hc hi hq h
    simp only [BitVec.toNat_sub, BitVec.toNat_add, wa_toNat hq hi, BitVec.toNat_ofNat]
    rcases h with h | h <;> omega
  -- The squares' context and first invariant.
  have hrd5 : s₅.vg.rd = s.vg.rd := by rw [others_rd oth5, hrd4]
  have C : Ctx s₅ k wsp sp0 np rp n n0' rest :=
    ⟨k8, k0, k29, W2, by omega, W1, by rw [lo5, h_lo]; omega, oN.1, by rcases oN.2 with h | h <;> omega,
      by rw [hrd5]; exact rN, oP.1, by rcases oP.2 with h | h <;> omega, hrpw, sepPN, hn0⟩
  have I0 : SqInv s₅ s₅ k wsp sp0 np rp tp n n0' rest ap := by
    refine ⟨(g5 .rsp (by decide)).trans h_sp, by rw [wr5, h_wr], ?_, r9_5, by rw [r10_5]; exact neg8k k k29, x0_5,
      x1_5, x2_5, by rw [x3_5]; exact neg8k k k29, x4_5, ?_, ?_, ?_, ?_, fun i hi => ?_, fun y _ _ => rfl, rfl, rfl,
      rfl, rfl⟩
    · rw [g5 .rsi (by decide), g4 .rsi (by decide), hrsi]
    · rw [m5, readW_writeW_disj _ _ _ _ _ (disj_wa hwL hwL (by omega) (by omega) (by omega)),
        readW_wa_ne _ hwL (by omega) (by omega) (by omega), readW_writeW_self]
    · rw [m5, readW_writeW_disj _ _ _ _ _ (disj_wa hwL hwL (by omega) (by omega) (by omega)), readW_writeW_self]
    · rw [m5, readW_writeW128_lo]; rfl
    · rw [show 2 * k + 7 = (2 * k + 6) + 1 from rfl, wa_succ, m5, readW_writeW128_hi]; rfl
    · exact readW_bytes fun c hc => keepOut _ (offB np k i c hc hi oN.1 oN.2)
  -- Five squares.
  obtain ⟨q₁, xq1, I1, v1⟩ := square_ok s₅ s₅ k wsp sp0 np rp tp ap n a n0' rest C I0 oA.1
    (by rcases oA.2 with h | h <;> omega)
    (by
      rw [hrd5]
      rcases List.mem_append.mp rA with h | h
      · exact List.mem_append_left _ h
      · rw [hwr] at h
        rcases List.mem_cons.mp h with h | h
        · simp only [Region.mk.injEq] at h; exact absurd h.2 (by omega)
        · exact List.mem_append_right _ h)
    fun i hi => readW_bytes fun c hc => keepOut _ (offB ap k i c hc hi oA.1 oA.2)
  have rP' : ⟨rp, 8 * k⟩ ∈ s₅.vg.rd ++ rest := List.mem_append_right _ hrpw
  have oP' : rp.toNat + 8 * k ≤ wsp.toNat - 8 ∨ wsp.toNat + 16 * k + 320 ≤ rp.toNat := by
    rcases oP.2 with h | h <;> omega
  obtain ⟨q₂, xq2, I2, v2⟩ := square_ok s₅ q₁ k wsp sp0 np rp tp rp n (words q₁.vg.mem rp) n0' rest C I1 oP.1 oP' rP'
    fun _ _ => rfl
  obtain ⟨q₃, xq3, I3, v3⟩ := square_ok s₅ q₂ k wsp sp0 np rp tp rp n (words q₂.vg.mem rp) n0' rest C I2 oP.1 oP' rP'
    fun _ _ => rfl
  obtain ⟨q₄, xq4, I4, v4⟩ := square_ok s₅ q₃ k wsp sp0 np rp tp rp n (words q₃.vg.mem rp) n0' rest C I3 oP.1 oP' rP'
    fun _ _ => rfl
  obtain ⟨q₅, xq5, I5, v5⟩ := square_ok s₅ q₄ k wsp sp0 np rp tp rp n (words q₄.vg.mem rp) n0' rest C I4 oP.1 oP' rP'
    fun _ _ => rfl
  -- The multiplication's arguments, and its call.
  obtain ⟨q₆, xq6, a_9, a_di, a_cx, a_dx, a_ax, a_mem, aF⟩ :=
    mulArgs_ok q₅ wsp sp0 L rest (by omega) I5.wr I5.rsp (by omega) I5.s5
  have q6_sp : q₆.vg.gpr .rsp = wsp := (aF.gpr .rsp (by decide)).trans I5.rsp
  have q6_wr : q₆.vg.wr = ⟨wsp, L⟩ :: rest := aF.wr.trans I5.wr
  obtain ⟨m₁, hc1, c_sp, c_wr, c_mem, c_g, c_xmm, c_rd, c_mx, c_sy, c_lo⟩ :=
    call_ok' q₆ wsp L rest q6_sp q6_wr (by rw [aF.lo, I5.lo, lo5, h_lo]; omega)
  obtain ⟨fp, hfp⟩ : ∃ fp, wsp - 8 = fp := ⟨_, rfl⟩
  rw [hfp] at c_sp c_wr c_mem
  rw [hfp]
  have F1 : fp.toNat + 8 = wsp.toNat := by
    rw [← hfp, BitVec.toNat_sub, show (8 : BitVec 64).toNat = 8 from rfl]; omega
  have fp8 : fp + 8 = wsp := by rw [← hfp]; exact BitVec.sub_add_cancel _ _
  have waP : ∀ i, wa fp (i + 1) = wa wsp i := fun i => by rw [← hfp]; exact wa_pred wsp i
  have fpW : fp.toNat + (16 * k + 328) ≤ 2 ^ 63 := by omega
  -- Bytes the call leaves.
  have m1 : ∀ y, 8 ≤ (y - fp).toNat → m₁.vg.mem y = q₅.vg.mem y := fun y hy => by
    rw [c_mem, writeW_byte _ _ _ _ hy, a_mem]
  -- Bytes the squares leave as the setup did: outside the frame's first bytes and `rp`.
  have m1s : ∀ y, 16 * k + 328 ≤ (y - fp).toNat → 8 * k ≤ (y - rp).toNat → m₁.vg.mem y = s₅.vg.mem y :=
    fun y hy hr => by rw [m1 y (by omega), I5.keep y (by rw [hfp]; exact hy) hr]
  have rpOut : ∀ (q : Addr) (M i c : Nat), c < 8 → i < M → q.toNat + 8 * M ≤ 2 ^ 64 →
      (rp.toNat + 8 * k ≤ q.toNat ∨ q.toNat + 8 * M ≤ rp.toNat) → 8 * k ≤ (wa q i + BitVec.ofNat 64 c - rp).toNat :=
    fun q M i c hc hi hq h => off_rp oP.1 (by
      rw [show wa q i + BitVec.ofNat 64 c = wa q i + BitVec.ofNat 64 c from rfl]
      simp only [BitVec.toNat_add, wa_toNat hq hi, BitVec.toNat_ofNat]
      rcases h with h | h
      · left; omega
      · right; omega)
  have slotD : ∀ j c, c < 8 → j < 2 * k + 40 → (wa fp j + BitVec.ofNat 64 c - fp).toNat = 8 * j + c :=
    fun j c hc hj => byte_dist hc (by omega)
  have slotP : ∀ j c, c < 8 → j < 2 * k + 40 → 8 * k ≤ (wa fp j + BitVec.ofNat 64 c - rp).toNat :=
    fun j c hc hj => off_rp oP.1 (by rw [byte_toNat hc (by omega)]; rcases oP' with h | h <;> omega)
  -- The multiplication's precondition.
  have hsy : m₁.vg.syms = s.vg.syms := by
    rw [c_sy, others_syms aF.others, I5.syms, others_syms oth5, others_syms h_oth]
  have hrd1 : m₁.vg.rd = s.vg.rd := by rw [c_rd, others_rd aF.others, I5.rd, hrd5]
  have hinA' : m₁.vg.syms Rind.X86_64.Mulx4xInternal.incName = incA := by rw [hsy]; exact hinA
  have inRd : ∀ r, r ∈ s.vg.rd → r ∈ m₁.vg.rd ++ m₁.vg.wr := fun r hr => by
    rw [hrd1]; exact List.mem_append_left _ hr
  have hW8 : (sp0 + 8).toNat = sp0.toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [show (8 : BitVec 64).toNat = 8 from rfl]; omega
  have mpre : mulx4xi.InPre m₁ k rp np tp rp sp0 fp (words q₅.vg.mem rp) n b n0' p := by
    refine ⟨k8, k0, k29, ⟨by omega, by omega, ⟨oP.1, by rcases oP' with h | h <;> omega⟩,
      ⟨oN.1, by rcases oN.2 with h | h <;> omega⟩, ⟨by omega, by rcases oT.2 with h | h <;> omega⟩,
      ⟨oP.1, by rcases oP' with h | h <;> omega⟩, ⟨by rw [hW8]; omega, ?_⟩, ⟨?_, ?_⟩, sepPN,
      by rw [c_wr]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hrpw), inRd _ rN, inRd _ rT, inRd _ rW,
      by rw [hinA']; exact inRd _ rI, by rw [c_wr]; exact List.mem_cons_of_mem _ hrpw,
      ⟨L + 8, by omega, by rw [c_wr]; exact List.mem_cons_self⟩⟩,
      c_sp, ?_, ?_, ?_, ?_, ?_, ?_, by omega, alT, by rw [hinA']; exact alI, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_, ?_, hn0, ?_, hpw⟩
    · right; rw [hW8]; omega
    · rw [hinA']; exact oI.1
    · rw [hinA']; rcases oI.2 with h | h <;> omega
    · rw [c_g .r9 (by decide), a_9, I5.r10]
    · rw [c_g .rsi (by decide), aF.gpr .rsi (by decide), I5.rsi]
    · rw [c_g .rdi (by decide), a_di, I5.rsi]
    · rw [c_g .rcx (by decide), a_cx, I5.x2]
    · rw [c_g .rdx (by decide), a_dx, I5.x4]
    · rw [c_g .rax (by decide), a_ax]
    · exact readW_bytes fun c hc => m1 _ (far_byte hc hi oP.1 (by omega : fp.toNat + 8 ≤ 2 ^ 63) (by
        rcases oP' with h | h <;> omega))
    · rw [readW_bytes fun c hc => m1s _ (far_byte hc hi oN.1 fpW (by rcases oN.2 with h | h <;> omega))
        (rpOut np k i c hc hi oN.1 (by rcases sepPN with h | h <;> omega))]
      exact I0.hN i hi
    · have hi' : 32 * i + p < 32 * k := by omega
      have hT' : tp.toNat + 8 * (32 * k) ≤ 2 ^ 64 := by omega
      rw [readW_bytes fun c hc => m1s _ (far_byte hc hi' hT' fpW (by rcases oT.2 with h | h <;> omega))
        (rpOut tp (32 * k) _ c hc hi' hT' (by rcases sepPT with h | h <;> omega)),
        readW_bytes fun c hc => keepOut _ (offB tp (32 * k) _ c hc hi' hT' (by rcases oT.2 with h | h <;> omega))]
      rfl
    · rw [hinA']
      have hI' : incA.toNat + 8 * 4 ≤ 2 ^ 64 := by have := oI.1; omega
      rw [readW_bytes fun c hc => m1s _ (far_byte hc hi hI' fpW (by rcases oI.2 with h | h <;> omega))
        (rpOut incA 4 i c hc hi hI' (by rcases sepPI with h | h <;> omega)),
        readW_bytes fun c hc => keepOut _ (offB incA 4 i c hc hi hI' (by rcases oI.2 with h | h <;> omega))]
      exact hinc i hi
    · rw [readW_bytes (x := wa fp 5) fun c hc => m1 _ (by rw [slotD 5 c hc (by omega)]; omega), waP 4]
      exact I5.s4
    · rw [hp]
      congr 1
      refine readW32_bytes fun c hc => ?_
      have e : (sp0 + 8 + BitVec.ofNat 64 c).toNat = sp0.toNat + 8 + c := by
        rw [BitVec.toNat_add, hW8, BitVec.toNat_ofNat]; omega
      have := (sp0 + 8 + BitVec.ofNat 64 c).isLt
      rw [m1s _ (by rw [BitVec.toNat_sub, e]; omega) (off_rp oP.1 (by
          rw [e]
          rcases oP.2 with h | h
          · left; omega
          · right; omega)),
        keepOut _ (by rw [BitVec.toNat_sub, e]; omega)]
  -- The multiplication, and its return.
  obtain ⟨m₂, hxm, mpost⟩ := hmul m₁ k rp np tp rp sp0 fp _ n b n0' p mpre
  have K2 : ∀ y, (((y - fp).toNat < 8 ∨ 40 ≤ (y - fp).toNat) ∧ ((y - fp).toNat < 64 ∨
      8 * k + 344 ≤ (y - fp).toNat)) → 8 * k ≤ (y - rp).toNat → m₂.vg.mem y = m₁.vg.mem y :=
    mulKeeps mpost.keeps (by omega)
  have hF2 := mpost.frame
  have m2_sp : m₂.vg.gpr .rsp = fp := (hF2.gpr .rsp (by decide)).trans c_sp
  have hm2 : m₂.vg.mem.readW fp 64 = m₁.vg.mem.readW fp 64 := readW_bytes fun c hc => K2 _ (by
      have := slotD 0 c hc (by omega)
      rw [wa_zero] at this
      omega) (by have := slotP 0 c hc (by omega); rw [wa_zero] at this; exact this)
  obtain ⟨m₃, hret, r_sp, r_wr, r_mem, r_g, r_xmm, r_rd, r_mx, r_sy, r_lo⟩ :=
    ret_ok' m₁ m₂ fp (L + 8) rest c_sp m2_sp hm2 (by rw [hF2.wr, c_wr]) (by omega) (by omega)
  rw [hinA'] at hxm
  have hxc : Exec I (.call Rind.X86_64.Powerx5.mul Rind.X86_64.Mulx4xInternal.prog) q₆
      ([.addr fp] ++ mT k rp np tp rp sp0 incA fp ++ [.addr fp]) m₃ := by
    have e := Exec.call (M := I) (name := Rind.X86_64.Powerx5.mul) hc1 hxm hret
    have h1 : (I.callAddrs q₆).map Leak.addr = [.addr fp] := by
      show [Leak.addr (q₆.vg.gpr .rsp - 8)] = _; rw [q6_sp, hfp]
    have h2 : (I.retAddrs m₂).map Leak.addr = [.addr fp] := by
      show [Leak.addr (m₂.vg.gpr .rsp)] = _; rw [m2_sp]
    rwa [h1, h2] at e
  have m3_sp : m₃.vg.gpr .rsp = wsp := by rw [r_sp, fp8]
  have m3_wr : m₃.vg.wr = ⟨wsp, L⟩ :: rest := by rw [r_wr, fp8, Nat.add_sub_cancel]
  -- Bytes after the multiplication's return: past its frame and apart from `rp`, as the setup left them.
  have m3 : ∀ y, 8 ≤ (y - fp).toNat → m₃.vg.mem y = m₂.vg.mem y := fun y hy => by
    rw [r_mem, lose_byte _ _ _ _ _ hy]
  have m3s : ∀ y, 16 * k + 328 ≤ (y - fp).toNat → 8 * k ≤ (y - rp).toNat → m₃.vg.mem y = s₅.vg.mem y :=
    fun y hy hr => by rw [m3 y (by omega), K2 y ⟨Or.inr (by omega), Or.inr (by omega)⟩ hr, m1s y hy hr]
  -- The epilogue.
  have h53 : m₃.vg.mem.readW (wa wsp 5) 64 = sp0 := by
    rw [← show wa fp 6 = wa wsp 5 from waP 5]
    rw [readW_bytes (x := wa fp 6) fun c hc => (m3 _ (by rw [slotD 6 c hc (by omega)]; omega)).trans
      ((K2 _ ⟨Or.inr (by rw [slotD 6 c hc (by omega)]; omega), Or.inl (by rw [slotD 6 c hc (by omega)]; omega)⟩
        (slotP 6 c hc (by omega))).trans (m1 _ (by rw [slotD 6 c hc (by omega)]; omega)))]
    rw [waP 5]; exact I5.s5
  obtain ⟨m₄, hx4', l_si, l_mem, lF⟩ := loadSp_ok m₃ wsp sp0 L rest (by omega) m3_wr m3_sp (by omega) h53
  have hsave : ∀ c, 8 ≤ c → c ≤ 48 →
      m₄.vg.mem.readW (sp0 - BitVec.ofNat 64 c) 64 = s₄.vg.mem.readW (sp0 - BitVec.ofNat 64 c) 64 := by
    intro c c1 c2
    refine readW_bytes fun b hb => ?_
    have o1 : 8 * k ≤ (sp0 - BitVec.ofNat 64 c + BitVec.ofNat 64 b - rp).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; rcases oP.2 with h | h <;> omega
    have o2 : 16 * k + 328 ≤ (sp0 - BitVec.ofNat 64 c + BitVec.ofNat 64 b - fp).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have o3 : 16 * k + 72 ≤ (sp0 - BitVec.ofNat 64 c + BitVec.ofNat 64 b - wsp).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [l_mem, m3s _ o2 o1, m5b _ o3]
  have hsp48 : 48 ≤ sp0.toNat := by omega
  obtain ⟨v15, v14, v13, v12, vbp, vbx⟩ := pushes_saved s.vg.mem sp0 s.vg.gpr hsp48
  rw [← h_mem] at v15 v14 v13 v12 vbp vbx
  obtain ⟨m₅, hx8, e_sp, e_ax, e15, e14, e13, e12, ebp, ebx, ewr, erd, emx, elo, emem⟩ :=
    epilogue_ok m₄ L wsp sp0 _ _ _ _ _ _ rest (by omega) ((lF.gpr .rsp (by decide)).trans m3_sp) l_si
      (by rw [lF.wr, m3_wr]) rfl
      ((hsave 48 (by omega) le_rfl).trans v15) ((hsave 40 (by omega) (by omega)).trans v14)
      ((hsave 32 (by omega) (by omega)).trans v13) ((hsave 24 (by omega) (by omega)).trans v12)
      ((hsave 16 (by omega) (by omega)).trans vbp) ((hsave 8 le_rfl (by omega)).trans vbx)
  have hxE : execBlock I Rind.X86_64.Powerx5.epilogue m₃ = some (m₅, [.addr (wa wsp 5)] ++ sqrx8xmont.epilogueTrace sp0) := by
    rw [epilogue_split, execBlock_append, hx4']
    simp only [Option.bind_some, hx8, Option.map_some]
  have epi : ∀ y, sp0.toNat - wsp.toNat ≤ (y - wsp).toNat → m₅.vg.mem y = m₃.vg.mem y := fun y hy => by
    have := y.isLt
    rw [emem, lose_byte _ _ _ _ _ (by rw [sqrx8xmont.dist]; rw [sqrx8xmont.dist] at hy; omega), l_mem]
  -- The result.
  have hmemP : ∀ y, 8 * k ≤ (y - rp).toNat → 40 * k + 760 ≤ (y - (sp0 - BitVec.ofNat 64 (40 * k + 760))).toNat →
      m₅.vg.mem y = s.vg.mem y := by
    intro y h1 h2
    have f1 : sp0.toNat - wsp.toNat ≤ (y - wsp).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h2 ⊢
      have := y.isLt
      omega
    have f2 : 16 * k + 328 ≤ (y - fp).toNat := by
      rw [← hfp]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl] at h2 ⊢
      have := y.isLt
      omega
    rw [epi y f1, m3s y f2 h1, keepOut y f1]
  have hRv : val (words m₅.vg.mem rp) k = val (fun i => m₂.vg.mem.readW (wa rp i) 64) k :=
    val_congr fun i hi => by
      unfold words
      refine readW_bytes fun c hc => ?_
      rw [epi _ (offB rp k i c hc hi oP.1 oP.2), m3 _ (far_byte hc hi oP.1 (by omega : fp.toNat + 8 ≤ 2 ^ 63)
        (by rcases oP' with h | h <;> omega))]
  refine ⟨m₅, Exec.seq hx1 (Exec.seq hx2 (Exec.seq hx3 (Exec.seq hx4 (Exec.seq (Exec.block hx5)
    (Exec.seq xq1 (Exec.seq xq2 (Exec.seq xq3 (Exec.seq xq4 (Exec.seq xq5 (Exec.seq (Exec.block xq6)
    (Exec.seq hxc (Exec.block hxE)))))))))))), ?_⟩
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, e_ax, by rw [ewr, hwr], ?_⟩
  · rw [hrdi, hrcx, hrsi, hrdx, hk, hRv]
    unfold power
    rw [hsp0]
    exact pow_chain _ _ _ _ _ _ _ _ _ _ v1 v2 v3 v4 v5 mpost.mont
  · intro y h1 h2
    rw [hrdi, hk] at h1
    unfold frameLen at h2
    rw [hk, hsp0] at h2
    exact hmemP y h1 h2
  · intro r hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ebx
    · exact ebp
    · rw [e_sp, hsp0]
    · exact e12
    · exact e13
    · exact e14
    · exact e15
  · rw [hsp0]
    refine readW_bytes fun c hc => ?_
    refine hmemP _ ?_ ?_
    · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; rcases oP.2 with h | h <;> omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [emx, others_mxcsr lF.others, r_mx, others_mxcsr hF2.others, c_mx, others_mxcsr aF.others, I5.mx,
      others_mxcsr oth5, h_mx]
  · rw [erd, others_rd lF.others, r_rd, others_rd hF2.others, hrd1]

theorem constant_time (mT : Nat → Addr → Addr → Addr → Addr → Addr → Addr → Addr → List Leak)
    (hmul : mulx4xi.Internal mT) : ConstantTime I Pre Pub Rind.X86_64.Powerx5.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := correct mT hmul s₁ h₁
  obtain ⟨_, y₂, -⟩ := correct mT hmul s₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  simp only [trace, e0, e1, e2, e3, e4, e5, e6, e7]

/-- Given `bn_mulx4x_internal`'s contract, the routine raises `ap` to the 32nd and multiplies by the table's entry
`power`, in Montgomery form, keeping what the System V ABI and its contract require; and its trace depends only on
its arguments, the stack pointer, and the static's address. -/
theorem bn_powerx5_correct_of (mT : Nat → Addr → Addr → Addr → Addr → Addr → Addr → Addr → List Leak)
    (hmul : mulx4xi.Internal mT) :
    (∀ s, Pre s → ∃ t s', Exec I Rind.X86_64.Powerx5.prog s t s' ∧ Post s s') ∧
      ConstantTime I Pre Pub Rind.X86_64.Powerx5.prog :=
  ⟨fun s h => let ⟨s', e, p⟩ := correct mT hmul s h; ⟨_, s', e, p⟩, constant_time mT hmul⟩

end rind.x86_64.powerx5

/-- info: 'rind.x86_64.powerx5.bn_powerx5_correct_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.powerx5.bn_powerx5_correct_of

namespace rind.x86_64.powerx5

/-! ## The precondition holds of some state -/

/-- Memory holding the modulus 1 at `0x204000`, `n0 = -1` at `0x205000`, and the increments at `0x206000`, and
zeros elsewhere, so `power` is 0. -/
def witnessMem : Mem := fun x =>
  if x = 0x204000#64 then 1 else if (x - 0x205000#64).toNat < 8 then 0xFF
  else if (x - 0x206000#64).toNat < 32 then
    let d := (x - 0x206000#64).toNat
    (Rind.X86_64.Mulx4xInternal.incWords.getD (d / 8) 0 >>> (8 * (d % 8))).setWidth 8
  else 0

/-- A state the precondition holds of, as `power5` calls the routine: eight words, `rp` at `0x200000`, `ap`, the
table, `np`, `n0`, and the increments after it, the stack pointer at `0x100000`. -/
def witness : S where
  vg := { gpr := fun r => if r = .rdi then 0x200000#64 else if r = .rsi then 0x201000#64
            else if r = .rdx then 0x202000#64 else if r = .rcx then 0x204000#64 else if r = .r8 then 0x205000#64
            else if r = .r9 then 8#64 else if r = .rsp then 0x100000#64 else 0,
          cf := none, zf := none, sf := none, of := none,
          mem := witnessMem,
          syms := fun _ => 0x206000#64,
          rd := [⟨0x201000#64, 64⟩, ⟨0x202000#64, 2048⟩, ⟨0x204000#64, 64⟩, ⟨0x205000#64, 8⟩,
            ⟨0x100008#64, 8⟩, ⟨0x206000#64, 32⟩],
          wr := [⟨0x100000#64, 8⟩, ⟨0x200000#64, 64⟩] }
  lo := 0

set_option exponentiation.threshold 512 in
set_option maxRecDepth 8192 in
theorem pre_witness : Pre witness := by
  have hk : width witness = 8 := by decide
  refine ⟨?_, ?_, ?_, ⟨[⟨0x200000#64, 64⟩], rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hk, OffFrame, frameLen]) <;> decide

/-- The routine raises `ap` to the 32nd and multiplies by the table's entry `power`, in Montgomery form, keeping what
the System V ABI requires; its trace depends only on its arguments, the stack pointer, and the static's address;
and some state meets its precondition. -/
theorem bn_powerx5_correct :
    (∀ s, Pre s → ∃ t s', Exec I Rind.X86_64.Powerx5.prog s t s' ∧ Post s s') ∧
      ConstantTime I Pre Pub Rind.X86_64.Powerx5.prog ∧ ∃ s, Pre s :=
  let ⟨c, t⟩ := bn_powerx5_correct_of mulx4xi.mT mulx4xi.internal_correct
  ⟨c, t, _, pre_witness⟩

end rind.x86_64.powerx5

/-- info: 'rind.x86_64.powerx5.bn_powerx5_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.powerx5.bn_powerx5_correct
