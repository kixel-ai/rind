module
public import RindIsa.X86_64.RsazScatter5
public import Rind.X86_64.RsazAsm
@[expose] public section

/-!
# aws-lc's `rsaz_1024_scatter5_avx2`, proven

`rsaz_1024_scatter5_avx2_correct`: the routine `RindIsa/X86_64/RsazScatter5.lean` gives as `prog`, which
`admin/prove lean` checks is the machine code of rind's naked function
`low::x86_64::rsaz::rsaz_1024_scatter5_avx2` as rind's Linux release build emits it, run in rind's extension of
VG's x86_64 model from a state `Pre` holds of, terminates in one `Post` relates it to, on the trace `trace` of its
pointers and entry alone. It stores entry `i` of RSAZ's table: for each row `r` of the 9, the 16 bytes at
`tbl + 16 i + 512 r` become the low doublewords of `val`'s words `4r` to `4r + 3` (`lows`), RSAZ's 29-bit limbs,
two to a word; no other byte changes.

`constant_time`: its trace depends only on its pointers and `i`, which `mod_exp` passes in public.

The proof runs the setup and each row's block symbolically (`RsazAsm`), on the loop's invariant (`Inv`): the rows
below `r` hold their entry, and every other byte is as it was.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_scatter5

/-- Row `r`'s 16 bytes of entry `i`. -/
def slot (tbl : Addr) (i r : Nat) : Addr := tbl + BitVec.ofNat 64 (16 * i + 512 * r)

/-- Row `r`'s 32 bytes of `val`. -/
def row (val : Addr) (r : Nat) : Addr := val + BitVec.ofNat 64 (32 * r)

/-- The low doublewords of the four words in `x`, low first. -/
def lows (x : BitVec 256) : BitVec 128 :=
  x.extractLsb' 192 32 ++ x.extractLsb' 128 32 ++ x.extractLsb' 64 32 ++ x.extractLsb' 0 32

/-- The scatter's permutation, `scatterPermd`'s first 32 bytes. -/
def perm : BitVec 256 := 0x0000000700000007000000070000000700000006000000040000000200000000

theorem perm_lows (x : BitVec 256) : (permDwords perm x).extractLsb' 0 128 = lows x := by
  have e : ∀ i, i < 8 → (perm.extractLsb' (32 * i) 3).toNat = [0, 2, 4, 6, 7, 7, 7, 7].getD i 0 := by decide
  simp only [permDwords, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega), List.getD_cons_zero, List.getD_cons_succ, lows]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split_ifs <;> simp_all <;> omega

theorem setup_ok (s : S) (tbl val : Addr) (i : Nat)
    (hrdi : s.vg.gpr .rdi = tbl) (hrsi : s.vg.gpr .rsi = val)
    (hedx : (s.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 i) (hi : i < 32) :
    ∃ s', execBlock I Rind.X86_64.RsazScatter5.setup s = some (s', [.addr 0]) ∧
      s'.vg.ymm .xmm5 = perm ∧ s'.vg.gpr .rdi = slot tbl i 0 ∧ s'.vg.gpr .rsi = row val 0 ∧
      s'.vg.gpr .rax = BitVec.ofNat 64 (9 - 0) ∧ s'.vg.mem = s.vg.mem ∧ s'.vg.rd = s.vg.rd ∧
      s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo ∧ (∀ r, r ∉ [.rax, .rdx, .rsi, .rdi] → s'.vg.gpr r = s.vg.gpr r) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazScatter5.setup, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs,
      VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, VOp.exec]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [State.ymm, State.setV, State.setReg32, Rind.X86_64.static256,
      Rind.X86_64.RsazScatter5.scatterPermd, execShift32, hrdi, hrsi, State.setReg, State.setFlags, State.ea, row]
    · rfl
    · rw [hedx, slot]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    · intro r h1 h2 h3 h4; simp [h1, h2, h3, h4]

/-- A row's trace: its load of `val`'s 32 bytes, and its store. -/
def bodyTrace (tbl val : Addr) (i r : Nat) : List Leak := [.addr (row val r), .addr (slot tbl i r)]

theorem body_ok (s : S) (tbl val : Addr) (i r : Nat) (hr : r < 9)
    (h5 : s.vg.ymm .xmm5 = perm) (hrsi : s.vg.gpr .rsi = row val r)
    (hrdi : s.vg.gpr .rdi = slot tbl i r) (hrax : s.vg.gpr .rax = BitVec.ofNat 64 (9 - r))
    (rV : InRegions (s.vg.rd ++ s.vg.wr) (row val r) 32) (rT : InRegions s.vg.wr (slot tbl i r) 16) :
    ∃ s', execBlock I Rind.X86_64.RsazScatter5.body s = some (s', bodyTrace tbl val i r) ∧
      s'.vg.mem = s.vg.mem.writeW (slot tbl i r) (lows (s.vg.mem.readW (row val r) 256)) ∧
      s'.vg.ymm .xmm5 = perm ∧ s'.vg.gpr .rsi = row val (r + 1) ∧
      s'.vg.gpr .rdi = slot tbl i (r + 1) ∧ s'.vg.gpr .rax = BitVec.ofNat 64 (9 - (r + 1)) ∧
      s'.vg.zf = some (r + 1 == 9) ∧ s'.vg.rd = s.vg.rd ∧ s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo ∧
      (∀ g, g ∉ [.rax, .rsi, .rdi] → s'.vg.gpr g = s.vg.gpr g) := by
  have h5' : s.vg.ymmHi .xmm5 ++ s.vg.xmm .xmm5 = perm := h5
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := (simp only [wr_setV, wr_setReg, rd_setV, rd_setReg, wr_setMem, rd_setMem]; assumption)) only
      [Rind.X86_64.RsazScatter5.body, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs,
      VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, VOp.exec, State.ea, hrsi, hrdi,
      Rind.X86_64.RsazScatter5.vop, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceToNat, ofNat_zero,
      BitVec.add_zero, add_zero', load256_of _ rV, gpr_setV, gpr_setReg, reduceCtorEq, ↓reduceIte, State.ymm,
      xmm_setV, ymmHi_setV_256, ymmHi_setReg, xmm_setReg, extract_append_lanes, h5', wr_setV, wr_setReg,
      store128_of, mem_setV, mem_setReg, perm_lows]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [gpr_setReg, gpr_setMem, gpr_arithFlags, gpr_setV, mem_setReg, mem_setMem, mem_arithFlags,
      mem_setV, ymm_eq, ymmHi_setReg, ymmHi_setMem, ymmHi_arithFlags, ymmHi_setV_256, xmm_setReg, xmm_setMem,
      xmm_arithFlags, xmm_setV, rd_setReg, rd_setMem, rd_arithFlags, rd_setV, wr_setReg, wr_setMem, wr_arithFlags,
      wr_setV, zf_setReg, zf_arithFlags, setReg32_eq, reduceCtorEq, ↓reduceIte, hrsi, hrdi, hrax, h5']
    · simp only [row]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    · simp only [slot]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    · interval_cases r <;> decide
    · interval_cases r <;> decide
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg.1, hg.2.1, hg.2.2]

/-! ## The routine -/

/-- The routine's entry: the table at `rdi`, whose 9 rows of 512 bytes it may write; `val` at `rsi`, whose 36
words it may read; the entry `i` in `edx`, below 32; and neither wraps nor overlaps the other. -/
structure Pre (s : S) (tbl val : Addr) (i : Nat) : Prop where
  i32 : i < 32
  rdi : s.vg.gpr .rdi = tbl
  rsi : s.vg.gpr .rsi = val
  edx : (s.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 i
  htbl : tbl.toNat + 4608 ≤ 2 ^ 64
  hval : val.toNat + 288 ≤ 2 ^ 64
  sep : val.toNat + 288 ≤ tbl.toNat ∨ tbl.toNat + 4608 ≤ val.toNat
  rT : ⟨tbl, 4608⟩ ∈ s.vg.wr
  rV : ⟨val, 288⟩ ∈ s.vg.rd ++ s.vg.wr

/-- The routine's result: each row's 16 bytes of entry `i` hold the low doublewords of `val`'s four words for
it; the rest of memory is as it was; and the rest of the state but `rax`, `rdx`, `rsi`, `rdi`, the vector
registers, and the flags is as it was. -/
structure Post (s s' : S) (tbl val : Addr) (i : Nat) : Prop where
  out : ∀ r < 9, s'.vg.mem.readW (slot tbl i r) 128 = lows (s.vg.mem.readW (row val r) 256)
  keeps : ∀ y, (∀ r < 9, 16 ≤ (y - slot tbl i r).toNat) → s'.vg.mem y = s.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rdx, .rsi, .rdi] → s'.vg.gpr g = s.vg.gpr g
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  lo : s'.lo = s.lo

theorem slot_toNat {tbl : Addr} {i r : Nat} (h : tbl.toNat + 4608 ≤ 2 ^ 64) (hi : i < 32) (hr : r < 9) :
    (slot tbl i r).toNat = tbl.toNat + 16 * i + 512 * r := by
  simp only [slot, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem row_toNat {val : Addr} {r : Nat} (h : val.toNat + 288 ≤ 2 ^ 64) (hr : r < 9) :
    (row val r).toNat = val.toNat + 32 * r := by
  simp only [row, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The loop's invariant after `r` rows. -/
structure Inv (s₀ s : S) (tbl val : Addr) (i r : Nat) : Prop where
  x5 : s.vg.ymm .xmm5 = perm
  rsi : s.vg.gpr .rsi = row val r
  rdi : s.vg.gpr .rdi = slot tbl i r
  rax : s.vg.gpr .rax = BitVec.ofNat 64 (9 - r)
  done : ∀ q < r, s.vg.mem.readW (slot tbl i q) 128 = lows (s₀.vg.mem.readW (row val q) 256)
  keeps : ∀ y, (∀ q < r, 16 ≤ (y - slot tbl i q).toNat) → s.vg.mem y = s₀.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rdx, .rsi, .rdi] → s.vg.gpr g = s₀.vg.gpr g
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  lo : s.lo = s₀.lo

theorem step_ok (s₀ s : S) (tbl val : Addr) (i r : Nat) (h : Pre s₀ tbl val i) (hr : r < 9)
    (hI : Inv s₀ s tbl val i r) :
    ∃ s', Exec I (.block Rind.X86_64.RsazScatter5.body) s (bodyTrace tbl val i r) s' ∧
      I.eval (.vg .ne) s' = some (!decide (r + 1 = 9)) ∧ Inv s₀ s' tbl val i (r + 1) := by
  have hi := h.i32; have ht := h.htbl; have hv := h.hval; have hsep := h.sep
  have rV : InRegions (s.vg.rd ++ s.vg.wr) (row val r) 32 := by
    rw [hI.rd, hI.wr]; refine inR h.rV ?_; simp only [row, add_sub_left, BitVec.toNat_ofNat]; omega
  have rT : InRegions s.vg.wr (slot tbl i r) 16 := by
    rw [hI.wr]; refine inR h.rT ?_; simp only [slot, add_sub_left, BitVec.toNat_ofNat]; omega
  obtain ⟨s', hx, hM, h5, hsi, hdi, hax, hzf, hrd, hwr, hlo, hg⟩ :=
    body_ok s tbl val i r hr hI.x5 hI.rsi hI.rdi hI.rax rV rT
  -- `val`'s row is outside every slot, so it is as it was.
  have hrow : s.vg.mem.readW (row val r) 256 = s₀.vg.mem.readW (row val r) 256 := by
    apply readW_congr; intro k hk; apply hI.keeps; intro q hq
    have e1 := slot_toNat ht hi (show q < 9 by omega)
    have e2 := row_toNat hv hr
    have : (row val r + BitVec.ofNat 64 k).toNat = val.toNat + 32 * r + k := by
      rw [BitVec.toNat_add, e2]; simp; omega
    rw [BitVec.toNat_sub]; omega
  refine ⟨s', Exec.block hx, ?_, ⟨h5, hsi, hdi, hax, ?_, ?_, fun g hg' => (hg g ?_).trans (hI.gpr g hg'),
    hrd.trans hI.rd, hwr.trans hI.wr, hlo.trans hI.lo⟩⟩
  · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, hzf, Option.map_some]
    by_cases e : r + 1 = 9 <;> simp [e]
    omega
  · intro q hq
    rw [hM]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · rw [readW_writeW_disj _ _ _ _ _ ?_, hI.done q hq]
      have e1 := slot_toNat ht hi (show q < 9 by omega)
      have e2 := slot_toNat ht hi hr
      simp only [BitVec.toNat_sub, e1, e2]; omega
    · rw [readW_writeW_self' _ _ _ (by norm_num) (by norm_num), hrow]
  · intro y hy
    rw [hM, writeW_other _ _ _ _ (hy r (by omega)), hI.keeps y fun q hq => hy q (by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg' ⊢; tauto

/-- The routine's trace, of its pointers and `i` alone. -/
def trace (tbl val : Addr) (i : Nat) : List Leak :=
  [.addr 0] ++ (loopTrace (bodyTrace tbl val i) 1 0 8 ++ [])

/-- `rsaz_1024_scatter5_avx2` meets its contract, on `trace`. -/
theorem rsaz_1024_scatter5_avx2_correct (s : S) (tbl val : Addr) (i : Nat) (h : Pre s tbl val i) :
    ∃ s', Exec I Rind.X86_64.RsazScatter5.prog s (trace tbl val i) s' ∧ Post s s' tbl val i := by
  obtain ⟨s₁, hx₁, h5, hdi, hsi, hax, hM, hrd, hwr, hlo, hg⟩ := setup_ok s tbl val i h.rdi h.rsi h.edx h.i32
  have hI₁ : Inv s s₁ tbl val i 0 :=
    ⟨h5, hsi, hdi, hax, fun q hq => absurd hq (by omega), fun y _ => by rw [hM], hg, hrd, hwr, hlo⟩
  obtain ⟨s₂, hx₂, hI₂⟩ := loop_ok (fun r s' => Inv s s' tbl val i r) (fun r => r < 9)
    (fun r => !decide (r + 1 = 9)) (bodyTrace tbl val i) 1
    (fun r s' hI hr => step_ok s s' tbl val i r h hr hI) 8 0 s₁ hI₁ (fun j hj => by omega)
    (fun j hj => by simp; omega) (by simp)
  simp only [Nat.zero_add, Nat.one_mul, show 8 + 1 = 9 by rfl] at hI₂
  have hx₃ : execBlock I [Rind.X86_64.RsazScatter5.vop .vzeroupper] s₂ =
      some ({ s₂ with vg := { s₂.vg with ymmHi := fun _ => 0, zmmHi := fun _ => 0 } }, []) := rfl
  refine ⟨_, Exec.seq (Exec.block hx₁) (Exec.seq hx₂ (Exec.block hx₃)), ⟨hI₂.done, hI₂.keeps, hI₂.gpr, hI₂.rd,
    hI₂.wr, hI₂.lo⟩⟩

/-- Some table, value, and entry the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ tbl val i, Pre s tbl val i

/-- The routine's public inputs: its pointers and the entry's index, `edx`. -/
def Pub (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧
    (s₁.vg.gpr .rdx).setWidth 32 = (s₂.vg.gpr .rdx).setWidth 32

/-- The routine's trace depends only on its public inputs. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.RsazScatter5.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨tbl₁, val₁, i₁, h₁⟩ ⟨tbl₂, val₂, i₂, h₂⟩ ⟨edi, esi, edx⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := rsaz_1024_scatter5_avx2_correct s₁ tbl₁ val₁ i₁ h₁
  obtain ⟨_, y₂, -⟩ := rsaz_1024_scatter5_avx2_correct s₂ tbl₂ val₂ i₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  have hi : i₁ = i₂ := by
    have e := congrArg BitVec.toNat (h₁.edx.symm.trans (edx.trans h₂.edx))
    have := h₁.i32; have := h₂.i32
    simp only [BitVec.toNat_ofNat] at e; omega
  rw [← h₁.rdi, ← h₂.rdi, ← h₁.rsi, ← h₂.rsi, edi, esi, hi]

end rind.x86_64.rsaz_scatter5

/-- info: 'rind.x86_64.rsaz_scatter5.rsaz_1024_scatter5_avx2_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_scatter5.rsaz_1024_scatter5_avx2_correct

/-- info: 'rind.x86_64.rsaz_scatter5.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_scatter5.constant_time
