module
public import Rind.X86_64.MontNohwPass
public import Rind.X86_64.MontNohwFinal
public import Rind.X86_64.Mul4xProof
@[expose] public section

/-! System V contract for the byte-checked scalar Montgomery product.
The public values are the five pointers, width and entry stack pointer.
The trace also covers the stack probes and both mid-loop entries. -/

open VG VG.X86_64 Rind.X86_64.MontNohw rind.x86_64.asm rind.x86_64.mul4x

namespace rind.x86_64.montNohw

/-- Six pushes, k + 1 accumulator words, the saved stack pointer and alignment. -/
def frameLen (k : Nat) : Nat := 8 * k + 1088

/-- `len` bytes at `p`, without wrapping, apart from the frame, `[sp0 - frameLen k, sp0)`. -/
def OffFrame (p : Addr) (len : Nat) (sp0 : Addr) (k : Nat) : Prop :=
  p.toNat + len ≤ 2 ^ 64 ∧ (p.toNat + len ≤ sp0.toNat - frameLen k ∨ sp0.toNat ≤ p.toNat)

/-- The theorem's hypotheses, `rp = rdi`, `ap = rsi`, `bp = rdx`, `np = rcx`, `n0 = r8`, and `num = r9`: `num` at
least two, below `2^32`; the routine may read `ap`, `bp`, and `np`'s `num` words and the word at `n0`, and write `rp`'s
and the stack's below the return address, which `lo` bounds to `frameLen num` bytes, whether or not the caller lends it
more of the stack from there up; none of the arrays overlaps that frame, nor `rp` the return address or `np`; `n0` is
`-np⁻¹ mod 2^64`; and `ap`'s value is below `np`'s. The arrays may overlap each other but `rp` and `np`, since the
routine writes `rp` only after its last read of `ap` and `bp`. -/
structure Pre (s : S) : Prop where
  k2 : 2 ≤ num s
  k32 : num s < 2 ^ 32
  wr : ∃ lent rest, s.vg.wr = ⟨s.vg.gpr .rsp, lent⟩ :: rest ∧ ⟨s.vg.gpr .rdi, 8 * num s⟩ ∈ rest
  rA : ⟨s.vg.gpr .rsi, 8 * num s⟩ ∈ s.vg.rd
  rB : ⟨s.vg.gpr .rdx, 8 * num s⟩ ∈ s.vg.rd
  rN : ⟨s.vg.gpr .rcx, 8 * num s⟩ ∈ s.vg.rd
  rN0 : ⟨s.vg.gpr .r8, 8⟩ ∈ s.vg.rd
  lo : s.lo.toNat + frameLen (num s) ≤ (s.vg.gpr .rsp).toNat
  sp : (s.vg.gpr .rsp).toNat + 8 ≤ 2 ^ 64
  oA : OffFrame (s.vg.gpr .rsi) (8 * num s) (s.vg.gpr .rsp) (num s)
  oB : OffFrame (s.vg.gpr .rdx) (8 * num s) (s.vg.gpr .rsp) (num s)
  oN : OffFrame (s.vg.gpr .rcx) (8 * num s) (s.vg.gpr .rsp) (num s)
  oN0 : OffFrame (s.vg.gpr .r8) 8 (s.vg.gpr .rsp) (num s)
  oP : OffFrame (s.vg.gpr .rdi) (8 * num s) (s.vg.gpr .rsp) (num s)
  sepPR : (s.vg.gpr .rdi).toNat + 8 * num s ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat + 8 ≤ (s.vg.gpr .rdi).toNat
  sepPN : (s.vg.gpr .rdi).toNat + 8 * num s ≤ (s.vg.gpr .rcx).toNat ∨
    (s.vg.gpr .rcx).toNat + 8 * num s ≤ (s.vg.gpr .rdi).toNat
  n0 : ((words s.vg.mem (s.vg.gpr .rcx) 0).toNat * (s.vg.mem.readW (s.vg.gpr .r8) 64).toNat + 1) % 2 ^ 64 = 0
  lt : val (words s.vg.mem (s.vg.gpr .rsi)) (num s) < val (words s.vg.mem (s.vg.gpr .rcx)) (num s)

/-- What the routine ensures: `rp`'s words are below `np`'s and, times `2^(64 num)`, are `ap`'s times `bp`'s modulo
`np`'s; memory but `rp` and the frame is unchanged; the registers the System V ABI makes the callee save, the stack
pointer among them, and the return address are as they were; it returns 1; and its regions are as they were. -/
structure Post (s s' : S) : Prop where
  lt : val (words s'.vg.mem (s.vg.gpr .rdi)) (num s) < val (words s.vg.mem (s.vg.gpr .rcx)) (num s)
  mont : val (words s'.vg.mem (s.vg.gpr .rdi)) (num s) * 2 ^ (64 * num s) % val (words s.vg.mem (s.vg.gpr .rcx)) (num s) =
    val (words s.vg.mem (s.vg.gpr .rsi)) (num s) * val (words s.vg.mem (s.vg.gpr .rdx)) (num s) %
      val (words s.vg.mem (s.vg.gpr .rcx)) (num s)
  mem : ∀ y, 8 * num s ≤ (y - s.vg.gpr .rdi).toNat →
    frameLen (num s) ≤ (y - (s.vg.gpr .rsp - BitVec.ofNat 64 (frameLen (num s)))).toNat → s'.vg.mem y = s.vg.mem y
  abi : abiPreserved s.vg s'.vg
  rax : s'.vg.gpr .rax = 1
  wr : s'.vg.wr = s.vg.wr
  rd : s'.vg.rd = s.vg.rd

/-- Every branch and address is determined at entry. -/
def traceOf (rp ap bp np n0p sp0 : Addr) (k : Nat) : List Leak :=
  let tp := scratchOf sp0 k 16
  headTrace sp0 k ++
    ([.addr (wa tp (k + 1))] ++
    (startTrace ap bp np n0p ++
    (chainTrace true ap np tp 0 (k - 2) ++
    (loopTrace (passTrace ap bp np tp k) 1 1 (k - 2) ++
    ([.addr tp] ++
    (loopTrace (subtractTrace np tp rp) 1 0 (k - 1) ++
    ([] ++ (loopTrace (selectTrace tp rp) 1 0 (k - 1) ++ epilogueTrace tp sp0 k))))))))

/-- The routine's trace from `s`, a function of what is public. -/
def trace (s : S) : List Leak :=
  traceOf (s.vg.gpr .rdi) (s.vg.gpr .rsi) (s.vg.gpr .rdx) (s.vg.gpr .rcx) (s.vg.gpr .r8) (s.vg.gpr .rsp) (num s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem correct (s : S) (h : Pre s) : ∃ s', Exec I prog s (trace s) s' ∧ Post s s' := by
  obtain ⟨k2, k32, ⟨lent, rest, hwr, hrpw⟩, rA, rB, rN, rN0, hlo, hsp, oA, oB, oN, oN0, oP, sepPR, sepPN, hn0, hlt⟩ := h
  have hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (num s) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; unfold num; omega
  unfold trace
  generalize hk : num s = k at *
  unfold frameLen at hlo
  unfold OffFrame frameLen at oA oB oN oN0 oP
  generalize hsp0 : s.vg.gpr .rsp = sp0 at *
  generalize hrdi : s.vg.gpr .rdi = rp at *
  generalize hrsi : s.vg.gpr .rsi = ap at *
  generalize hrdx : s.vg.gpr .rdx = bp at *
  generalize hrcx : s.vg.gpr .rcx = np at *
  generalize hr8 : s.vg.gpr .r8 = n0p at *
  replace oP : rp.toNat + 8 * k ≤ 2 ^ 64 ∧ (rp.toNat + 8 * k ≤ sp0.toNat - (8 * k + 1088) ∨ sp0.toNat + 8 ≤ rp.toNat) :=
    ⟨oP.1, by omega⟩
  set a := words s.vg.mem ap with ha
  set bw := words s.vg.mem bp with hb
  set n := words s.vg.mem np with hn
  set n0' := s.vg.mem.readW n0p 64 with hn0'
  obtain ⟨s₂, hx1, h_sp, h_ax, h_9, h_wr, h_mem, h_g, h_oth, h_mx, -⟩ :=
    head_ok s k sp0 rest k32 hlo hsp hsp0 hr9 hwr
  have T := scratch_bounds sp0 k (by omega)
  dsimp only [traceOf] at T ⊢
  generalize scratchOf sp0 k 16 = tp at *
  obtain ⟨T1, T2⟩ := T
  have hmem2 : s₂.vg.mem = pushes s.vg.mem sp0 s.vg.gpr := h_mem
  have hsp48 : 48 ≤ sp0.toNat := by omega
  -- An array word apart from the frame reads as it did.
  have off2 : ∀ (p : Addr) (L i : Nat), p.toNat + 8 * L ≤ 2 ^ 64 →
      (p.toNat + 8 * L ≤ sp0.toNat - (8 * k + 1088) ∨ sp0.toNat ≤ p.toNat) → i < L →
      s₂.vg.mem.readW (wa p i) 64 = s.vg.mem.readW (wa p i) 64 := by
    intro p L i hp hoff hi
    rw [hmem2]
    apply pushes_readW _ _ _ _ hsp48
    intro c hc
    rw [BitVec.toNat_sub, BitVec.toNat_add, wa_toNat hp hi, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hoff with h | h <;> omega
  have rd2 : s₂.vg.rd = s.vg.rd := others_rd h_oth
  have sepX : ∀ (p : Addr) (L : Nat), (p.toNat + L ≤ sp0.toNat - (8 * k + 1088) ∨ sp0.toNat ≤ p.toNat) →
      p.toNat + L ≤ tp.toNat ∨ tp.toNat + 8 * (k + 3) ≤ p.toNat := fun p L h => by omega
  have ar2 : Arrays s₂ k ap bp np n0p tp :=
    ⟨k32, oA.1, oB.1, oN.1, oN0.1, by omega, sepX _ _ oA.2, sepX _ _ oB.2, sepX _ _ oN.2, sepX _ _ oN0.2,
      by rw [rd2]; exact List.mem_append_left _ rA, by rw [rd2]; exact List.mem_append_left _ rB,
      by rw [rd2]; exact List.mem_append_left _ rN, by rw [rd2]; exact List.mem_append_left _ rN0,
      sp0.toNat + lent - tp.toNat, by omega, by rw [h_wr]; exact List.mem_cons_self⟩
  have out2 : Out s₂ k np tp rp := ⟨oP.1, sepX _ _ (by omega), sepPN, by rw [h_wr]; exact List.mem_cons_of_mem _ hrpw⟩
  have hA2 : ∀ i < k, s₂.vg.mem.readW (wa ap i) 64 = a i := fun i hi => off2 ap k i oA.1 oA.2 hi
  have hB2 : ∀ i < k, s₂.vg.mem.readW (wa bp i) 64 = bw i := fun i hi => off2 bp k i oB.1 oB.2 hi
  have hN2 : ∀ i < k, s₂.vg.mem.readW (wa np i) 64 = n i := fun i hi => off2 np k i oN.1 oN.2 hi
  have hn02 : s₂.vg.mem.readW n0p 64 = n0' := by
    have := off2 n0p 1 0 (by omega) (by omega) (by omega); rwa [wa_zero] at this
  have g2 : ∀ r, r ∉ [Reg.rsp, .rax, .r9, .r10, .r11] → s₂.vg.gpr r = s.vg.gpr r := h_g
  have hn0w : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0 := hn0
  -- Only the saved stack pointer lies between the accumulator and the pushes.
  obtain ⟨s₃, hx2, m3, F3⟩ := spill_ok s₂ k ap bp np n0p tp sp0 ar2 h_sp h_9 h_ax
  have ag3 : Agree s₂.vg.mem s₃.vg.mem tp (k + 2) := by
    rw [m3]; exact (Agree.refl _ _ _).writeW _
  have hNpos : 0 < val n k := by omega
  have g3 := F3.gpr
  obtain ⟨s₄, s₅, hx3, hx4, p12, p8, ag5, F5, hI1⟩ :=
    firstPass_ok s₃ k ap bp np n0p tp n0' a bw n k2 (ar2.frame F3)
      ((g3 .rsi (by decide)).trans ((g2 .rsi (by decide)).trans hrsi))
      ((g3 .rdx (by decide)).trans ((g2 .rdx (by decide)).trans hrdx))
      ((g3 .rcx (by decide)).trans ((g2 .rcx (by decide)).trans hrcx))
      ((g3 .r8 (by decide)).trans ((g2 .r8 (by decide)).trans hr8))
      ((g3 .rsp (by decide)).trans h_sp) ((g3 .r9 (by decide)).trans h_9)
      (fun l hl => (ag3.arr (by omega) ar2.htp oA.1 ar2.sepA hl).trans (hA2 l hl))
      (fun l hl => (ag3.arr (by omega) ar2.htp oN.1 ar2.sepN hl).trans (hN2 l hl))
      (fun l hl => (ag3.arr (by omega) ar2.htp oB.1 ar2.sepB hl).trans (hB2 l hl))
      ((ag3.word (by omega) ar2.htp oN0.1 ar2.sepN0).trans hn02) hn0w hNpos
  have pAg := ag3.trans (ag5.mono (show k + 1 ≤ k + 2 by omega)) le_rfl
  have pF := (F3.mono (gs' := passRegs) (by decide)).trans F5
  have ar5 := ar2.frame pF
  have pS : s₅.vg.mem.readW (wa tp (k + 1)) 64 = sp0 := by
    rw [ag5.tp le_rfl (by omega) ar2.htp, m3, readW_writeW_self]
  have hr9_5 : s₅.vg.gpr .r9 = BitVec.ofNat 64 k := (pF.gpr .r9 (by decide)).trans h_9
  have hA5 : ∀ i < k, s₅.vg.mem.readW (wa ap i) 64 = a i := fun i hi =>
    (pAg.arr (by omega) ar2.htp oA.1 ar2.sepA hi).trans (hA2 i hi)
  have hB5 : ∀ i < k, s₅.vg.mem.readW (wa bp i) 64 = bw i := fun i hi =>
    (pAg.arr (by omega) ar2.htp oB.1 ar2.sepB hi).trans (hB2 i hi)
  have hN5 : ∀ i < k, s₅.vg.mem.readW (wa np i) 64 = n i := fun i hi =>
    (pAg.arr (by omega) ar2.htp oN.1 ar2.sepN hi).trans (hN2 i hi)
  -- The other passes.
  obtain ⟨s₆, hx6, hI6, di6⟩ := outer_ok s₅ k ap bp np n0p tp n0' a bw n k2 ar5
    ((pF.gpr .rsi (by decide)).trans ((g2 .rsi (by decide)).trans hrsi))
    ((pF.gpr .rcx (by decide)).trans ((g2 .rcx (by decide)).trans hrcx))
    ((pF.gpr .rsp (by decide)).trans h_sp) p12 p8 hr9_5 hA5 hN5 hB5 hn0w hI1
  obtain ⟨F6, -, -, ag6, t, hT6, hV, Q, hQ⟩ := hI6
  have ar6 := ar5.frame F6
  have out6 := (out2.frame pF).frame F6
  have hN6 : ∀ i < k, s₆.vg.mem.readW (wa np i) 64 = n i := fun i hi =>
    (ag6.arr (by omega) ar2.htp oN.1 ar2.sepN hi).trans (hN5 i hi)
  have F26 : Frame s₂ s₆ (.rdi :: passRegs) := (pF.mono (by decide)).trans (F6.mono (by decide))
  have g6 := F26.gpr
  have hrp6 := di6.trans ((pF.gpr .rdi (by decide)).trans ((g2 .rdi (by decide)).trans hrdi))
  obtain ⟨s₇, s₈, hx7, hx8, sub⟩ :=
    subLoop_ok s₆ k ap bp np n0p tp rp t n k2 ar6 out6 hrp6
      ((g6 .rcx (by decide)).trans ((g2 .rcx (by decide)).trans hrcx))
      ((g6 .rsp (by decide)).trans h_sp) ((g6 .r9 (by decide)).trans h_9) hN6 hT6
  obtain ⟨s₉, hx9, ax9, bx9, i9, j9, m9, f9⟩ :=
    masks_ok s₈ k t n ((sub.frame.gpr .r9 (by decide)).trans ((g6 .r9 (by decide)).trans h_9)) sub.ax sub.cf
  have F9 := (sub.frame.mono (gs' := [.rax, .rbx, .r14, .r15]) (by decide)).trans f9
  have ag9 : Agree s₆.vg.mem s₉.vg.mem rp k := by rw [m9]; exact sub.agree
  obtain ⟨hmask, hsel_lt, hsel_mod⟩ := select_nat t n k hNpos (by omega)
  have T9 := (out_reads ar6 out6 ag9 le_rfl hN6 hT6).2
  obtain ⟨s₁₀, hx10, hC⟩ :=
    selectLoop_ok s₉ k ap bp np n0p tp rp t n k2 (ar6.frame F9) (out6.frame F9)
      ((F9.gpr .rdi (by decide)).trans hrp6)
      ((F9.gpr .rsp (by decide)).trans ((g6 .rsp (by decide)).trans h_sp))
      ((F9.gpr .r9 (by decide)).trans ((g6 .r9 (by decide)).trans h_9)) ax9 bx9 i9 j9 hmask
      (by rw [m9]; exact sub.words) (fun l hl => T9 l hl.le)
  -- Bytes past `tp`'s `k + 1` words and apart from `rp`'s keep the values the first pass left.
  have keep5 : ∀ y, 8 * (k + 1) ≤ (y - tp).toNat → 8 * k ≤ (y - rp).toNat → s₁₀.vg.mem y = s₅.vg.mem y :=
    fun y h1 h2 => (hC.agree y (by omega) h2).trans ((ag9 y h2).trans (ag6 y h1))
  have keepW : ∀ x, (∀ c < 8, 8 * (k + 1) ≤ (x + BitVec.ofNat 64 c - tp).toNat ∧
      8 * k ≤ (x + BitVec.ofNat 64 c - rp).toNat) → s₁₀.vg.mem.readW x 64 = s₅.vg.mem.readW x 64 := by
    intro x hx
    simp only [Mem.readW]; congr 1; apply read_congr; intro c hc
    exact keep5 _ (hx c (by omega)).1 (hx c (by omega)).2
  -- The stack's words above `tp`'s `k + 1`.
  have stackW : ∀ x : Addr, tp.toNat + 8 * (k + 1) ≤ x.toNat → x.toNat + 8 ≤ sp0.toNat + 8 →
      s₁₀.vg.mem.readW x 64 = s₅.vg.mem.readW x 64 := by
    intro x h1 h2
    exact keepW x fun c hc => montFrame.stack_off x tp rp sp0 k c (8 * k + 1088) hc h1 h2 hsp oP.1 (by omega) oP.2
  have hS10 : s₁₀.vg.mem.readW (wa tp (k + 1)) 64 = sp0 :=
    (stackW _ (by rw [wa_toNat (k := k + 3) ar2.htp (by omega)]) (by rw [wa_toNat (k := k + 3) ar2.htp (by omega)]; omega)).trans pS
  have hsave : ∀ c, 8 ≤ c → c ≤ 48 → c % 8 = 0 →
      s₁₀.vg.mem.readW (sp0 - BitVec.ofNat 64 c) 64 = s₂.vg.mem.readW (sp0 - BitVec.ofNat 64 c) 64 := by
    intro c c1 c2 c3
    have e : (sp0 - BitVec.ofNat 64 c).toNat = sp0.toNat - c := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [stackW _ (by omega) (by omega)]
    exact readW_agree pAg fun b hb => montFrame.push_off sp0 tp (k + 2) c b hb c1 c2 (by omega) hsp
  obtain ⟨v15, v14, v13, v12, vbp, vbx⟩ := pushes_saved s.vg.mem sp0 s.vg.gpr hsp48
  rw [← hmem2] at v15 v14 v13 v12 vbp vbx
  have F610 : Frame s₆ s₁₀ [.rax, .rbx, .rcx, .rdx, .r14, .r15] :=
    (F9.mono (by decide)).trans (hC.frame.mono (by decide))
  have hwr10 : s₁₀.vg.wr = ⟨tp, sp0.toNat + lent - tp.toNat⟩ :: rest := by
    rw [F610.wr, F6.wr, pF.wr, h_wr]
  -- The epilogue.
  obtain ⟨s₁₁, hx11, e_sp, e_ax, e15, e14, e13, e12, ebp, ebx, ewr, erd, emx, elo, emem⟩ :=
    epilogue_ok s₁₀ k (sp0.toNat + lent - tp.toNat) tp sp0 _ _ _ _ _ _ rest k32 (by omega) hsp
      ((F610.gpr .rsp (by decide)).trans ((g6 .rsp (by decide)).trans h_sp))
      ((F610.gpr .r9 (by decide)).trans ((g6 .r9 (by decide)).trans h_9)) hwr10 rfl hS10
      ((hsave 48 (by omega) le_rfl rfl).trans v15) ((hsave 40 (by omega) (by omega) rfl).trans v14)
      ((hsave 32 (by omega) (by omega) rfl).trans v13) ((hsave 24 (by omega) (by omega) rfl).trans v12)
      ((hsave 16 (by omega) (by omega) rfl).trans vbp) ((hsave 8 le_rfl (by omega) rfl).trans vbx)
  -- The result.
  have hR : ∀ i < k, words s₁₁.vg.mem rp i = select t n k i := fun i hi => by
    unfold words
    rw [emem, lose_readW _ _ _ _ _ fun c hc => montFrame.out_byte rp tp sp0 (8 * k + 1088) k i c hc hi oP.1 oP.2 (by omega) (by omega) hsp]
    simpa only [hi, ↓reduceIte] using hC.result i hi
  have hRv : val (words s₁₁.vg.mem rp) k = val (select t n k) k := val_congr hR
  have hmemP : ∀ y, 8 * k ≤ (y - rp).toNat → 8 * k + 1088 ≤ (y - (sp0 - BitVec.ofNat 64 (8 * k + 1088))).toNat →
      s₁₁.vg.mem y = s.vg.mem y := by
    intro y h1 h2
    obtain ⟨f1, f2⟩ := montFrame.pushes_off y tp sp0 (8 * k + 1088) (by omega) (by omega) (by omega) h2
    rw [emem, lose_byte _ _ _ _ _ f1, keep5 y (by omega) h1, pAg y (by omega), hmem2,
      pushes_byte _ _ _ _ hsp48 f2]
  refine ⟨s₁₁, Exec.seq hx1 (Exec.seq (Exec.block hx2) (Exec.seq hx3 (Exec.seq hx4 (Exec.seq hx6
    (Exec.seq hx7 (Exec.seq hx8 (Exec.seq (Exec.block hx9) (Exec.seq hx10 (Exec.block hx11))))))))), ?_⟩
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, e_ax, by rw [ewr, hwr], ?_⟩
  · rw [hrdi, hrcx, hk, hRv]; exact hsel_lt
  · rw [hrdi, hrcx, hrsi, hrdx, hk, hRv]
    show val (select t n k) k * 2 ^ (64 * k) % val n k = val a k * val bw k % val n k
    rw [Nat.mul_mod, hsel_mod, ← Nat.mul_mod, Nat.mul_comm, hQ, Nat.add_mul_mod_self_right]
  · rw [hrdi, hsp0, hk]; unfold frameLen; exact hmemP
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
    simp only [Mem.readW]; congr 1; apply read_congr; intro c hc
    obtain ⟨r1, r2⟩ := montFrame.ret_off rp sp0 k (8 * k + 1088) c hc (by omega) hsp oP.1 oP.2
    exact hmemP _ r1 r2
  · rw [emx, others_mxcsr F610.others, others_mxcsr F26.others, h_mx]
  · rw [erd, F610.rd, F26.rd, rd2]

theorem constant_time : ConstantTime I Pre Pub prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨e0, e1, e2, e3, e4, e5, e6⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := correct s₁ h₁
  obtain ⟨_, y₂, -⟩ := correct s₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  simp only [trace, num, e0, e1, e2, e3, e4, e5, e6]

/-- The four-way multiplier's concrete witness also fits this smaller frame,
and here the caller lends nothing of its own stack. -/
def witness : S :=
  { mul4x.witness with vg := { mul4x.witness.vg with wr := [⟨0x100000#64, 0⟩, ⟨0x200000#64, 64⟩] } }

theorem pre_witness : Pre witness := by
  obtain ⟨_, -, k32, -, a, b, n, inv, -, sp, -, -, -, -, -, sep, n0, lt⟩ := mul4x.pre_witness
  refine ⟨by decide, k32, ⟨0, _, rfl, .head _⟩, a, b, n, inv, ?_, sp, ?_, ?_, ?_, ?_, ?_, by decide, sep, n0, lt⟩
  all_goals simp only [OffFrame, frameLen]; decide

/-- The routine computes the Montgomery product of its arguments, keeping what the System V ABI and its contract
require; its trace depends only on its arguments and the stack pointer; and some state meets its precondition. -/
theorem bn_mul_mont_nohw_correct :
    (∀ s, Pre s → ∃ t s', Exec I prog s t s' ∧ Post s s') ∧ ConstantTime I Pre Pub prog ∧ ∃ s, Pre s :=
  ⟨fun s h => let ⟨s', e, p⟩ := correct s h; ⟨_, s', e, p⟩, constant_time, _, pre_witness⟩

end rind.x86_64.montNohw

/-- info: 'rind.x86_64.montNohw.bn_mul_mont_nohw_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.montNohw.bn_mul_mont_nohw_correct
