module
public import Rind.X86_64.RsazProducts
public import Rind.X86_64.RsazScatter5Proof
public import Rind.X86_64.RsazGather5Proof
@[expose] public section

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.asm rind.x86_64.sysv
open rind.x86_64.rsa.low.x86_64.rsaz
open rind.x86_64.rsaz_scatter5 (slot row lows)
open rind.x86_64.rsaz_gather5 (spread)

namespace rind.x86_64.rsaz
set_option maxHeartbeats 1200000

/-- One four-word row of a power, after the gather's zero extension. -/
def entryDigit (t : Table) (i k : Nat) : BitVec 64 :=
  if h : k < 36 ∧ i < 32 then
    (spread ((cells t).get ⟨k/4,by omega⟩ ⟨i,h.2⟩)).extractLsb' (64*(k%4)) 64
  else 0

def Contains (t : Table) (i : Nat) (a : Red) :=
  ∀ k < 36, entryDigit t i k = digit a k

theorem cell_eq {M : Mem} {p : Addr} {t : Table} (h : memCells M p = cells t)
    {i k : Nat} (hi : i < 32) (hk : k < 36) :
    entryDigit t i k =
      (spread (M.readW (slot p i (k/4)) 128)).extractLsb' (64*(k%4)) 64 := by
  rw [entryDigit, dite_eq_left ⟨hk,hi⟩, ← h, slot, Nat.add_comm (16*i)]
  rfl

theorem row_digit (M : Mem) (a : Addr) (k : Nat) :
    (M.readW (row a (k/4)) 256).extractLsb' (64*(k%4)) 64 =
      M.readW (a + BitVec.ofNat 64 (8*k)) 64 := by
  have e := readW_extract M (row a (k/4)) 256 (8*(k%4)) 8 (by decide) (by omega)
  rw [show 8*(8*(k%4)) = 64*(k%4) by omega, row, off_off,
    show 32*(k/4)+8*(k%4) = 8*k by omega] at e
  exact e

theorem spread_lows (v : BitVec 256) (j : Nat) (hj : j < 4)
    (h : (v.extractLsb' (64*j) 64).toNat ≤ 536870975) :
    (spread (lows v)).extractLsb' (64*j) 64 = v.extractLsb' (64*j) 64 := by
  have e : ((v.extractLsb' (64*j) 64).setWidth 32).setWidth 64 = v.extractLsb' (64*j) 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine Eq.trans ?_ e
  unfold spread lows dword
  rw [BitVec.setWidth_extractLsb'_of_le (by decide), BitVec.setWidth_eq_append (by decide)]
  interval_cases j <;> simp (disch := decide) only [BitVec.extractLsb'_append_eq_ite,
    dite_eq_left, dite_eq_right, Nat.reduceSub, Nat.reduceMul, BitVec.extractLsb'_eq_self, BitVec.extractLsb'_zero]

theorem scatter_spec (t : Token) (tbl : Table) (a : Red) (i : U32)
    (hi : i.val < 32) (ha : Valid a) :
    scatter t tbl a i ⦃ out => Contains out i.val a ∧
      ∀ j < 32, j ≠ i.val → ∀ b, Contains tbl j b → Contains out j b ⦄ := by
  refine sysv_x86_64_call.rsamont (.rsazScatter t tbl a i hi) _ fun s e => ?_
  obtain ⟨mem, -, rd⟩ := e.ref (.tail _ (.head _))
  have hin := words_held mem
  have old := cells_held (e.args _ (.head _)).1
  have idx : (s.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 i.val :=
    (e.args _ (.tail _ (.tail _ (.head _))) : _ = i.bv).trans (BitVec.ofNat_toNat 32 i.bv |>.trans (BitVec.setWidth_eq _)).symm
  rw [bytes_length] at rd
  obtain ⟨hv, ht, wr, sep⟩ := pair e rfl rd (w := ⟨s.vg.gpr .rdi, 4608⟩) (by simp [refMuts])
  change (s.vg.gpr .rsi).toNat + 320 ≤ _ at hv
  change (s.vg.gpr .rdi).toNat + 4608 ≤ (s.vg.gpr .rsi).toNat ∨ (s.vg.gpr .rsi).toNat + 320 ≤ (s.vg.gpr .rdi).toNat at sep
  obtain ⟨u,ex,p⟩ := rsaz_scatter5.rsaz_1024_scatter5_avx2_correct s _ _ i.val
    ⟨hi,rfl,rfl,idx,ht,by omega,by omega,wr,List.mem_append_left _ rd⟩
  refine ⟨_,u,ex,.of rfl ⟨rfl, rfl, rfl⟩ p.gpr (mxcsr.kept (by decide +kernel) ex) fun y hy => p.keeps y fun r hr => ?_,?_⟩
  · have := hy ⟨s.vg.gpr .rdi, 4608⟩ (by simp [Operands.owned, refMuts])
    have := rsaz_scatter5.slot_toNat ht hi hr
    change (s.vg.gpr .rdi).toNat + 4608 ≤ _ at ht
    simp only [Region.Contains] at *
    bv_omega
  intro out hout
  replace hout := cells_held (contents_one hout).symm
  constructor
  · intro k hk
    rw [cell_eq hout hi hk, p.out _ (by omega), spread_lows _ _ (by omega), row_digit, read_digit hin k (by omega)]
    rw [row_digit, read_digit hin k (by omega)]
    exact ha.1 k hk
  · intro j hj hne b hb k hk
    rw [← hb k hk, cell_eq hout hj hk, cell_eq old hj hk]
    congr 2
    apply readW_congr
    intro l hl
    apply p.keeps
    intro r hr
    have h1 := rsaz_scatter5.slot_toNat ht hj (show k/4 < 9 by omega)
    have h2 := rsaz_scatter5.slot_toNat ht hi hr
    have : (BitVec.ofNat 64 l).toNat = l := by rw [BitVec.toNat_ofNat]; omega
    by_cases he : r = k/4
    · subst r; bv_omega
    · bv_omega

theorem gather_spec (t : Token) (z : Red) (tbl : Table) (i : U32) (hi : i.val < 32)
    (a : Red) (ha : Contains tbl i.val a) (hv : Valid a) :
    gather t z tbl i ⦃ r => Valid r ∧ value r = value a ⦄ := by
  refine sysv_x86_64_call.rsamont (.rsazGather t z tbl i hi) _ fun s e => ?_
  have wr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: [⟨s.vg.gpr .rdi, 320⟩] := e.wr.trans (by simp [refMuts])
  obtain ⟨mem, aligned, rd⟩ := e.ref (.tail _ (.head _))
  have hin := cells_held mem
  rw [bytes_length] at rd
  obtain ⟨stat, alignedP, rp⟩ := e.const (p := s.vg.syms "scatter_permd")
    (b := Rind.X86_64.RsazScatter5.scatterPermd.flatMap BitVec.toLEBytes) (align := 64) (.head _)
  rw [show (Rind.X86_64.RsazScatter5.scatterPermd.flatMap BitVec.toLEBytes).length = 160 by decide +kernel] at stat rp
  have idx : (s.vg.gpr .rdx).setWidth 32 = BitVec.ofNat 32 i.val :=
    (e.args _ (.tail _ (.tail _ (.head _))) : _ = i.bv).trans (BitVec.ofNat_toNat 32 i.bv |>.trans (BitVec.setWidth_eq _)).symm
  have r := clear e rfl (Nat.succ_pos _) (r := ⟨s.vg.gpr .rdi, 320⟩) (by simp [refMuts]) (Nat.succ_pos _)
  have t := clear e rfl (Nat.succ_pos _) (List.mem_append_left _ rd) (Nat.succ_pos _)
  have q := clear e rfl (Nat.succ_pos _) (List.mem_append_left _ rp) (Nat.succ_pos _)
  have sep := e.sep rd (w := ⟨s.vg.gpr .rdi, 320⟩) (by simp [refMuts]) (Nat.succ_pos _) (Nat.succ_pos _)
  change _ % 64 = 0 at aligned alignedP
  obtain ⟨u,ex,p⟩ := rsaz_gather5.rsaz_1024_gather5_avx2_correct s _ _ i.val 0 _
    ⟨hi,rfl,rfl,idx,wr,e.stack,.head _,List.mem_append_left _ rd,rp,r.fin,t.fin,q.fin,by omega,
      by change (s.vg.syms "scatter_permd").toNat % 32 = 0; omega,permd_held stat,r.off,t.off,q.off,sep⟩
  refine ⟨_,u,ex,.of rfl ⟨rfl, rfl, rfl⟩ p.gpr (mxcsr.kept (by decide +kernel) ex) fun y hy => p.keeps y ?_ ?_,?_⟩
  · have := hy ⟨s.vg.gpr .rdi, 320⟩ (by simp [Operands.owned, refMuts])
    simp only [Region.Contains] at this
    omega
  · exact e.beyond (hy _ List.mem_cons_self)
  intro r hout
  replace hout := words_held (contents_one hout).symm
  have same (k : Nat) (hk : k < 36) : digit r k = digit a k := by
    rw [← ha k hk, cell_eq hin hi hk, ← read_digit hout k (by omega), ← row_digit, row,
      p.rows _ (by omega), slot, Nat.add_comm (16*i.val)]
    rfl
  refine ⟨⟨fun k hk => by rw [same k hk]; exact hv.1 k hk, ?_⟩, ?_⟩
  · intro k hk ht'
    rw [← read_digit hout k ht', ← row_digit, show k/4 = 9 by omega, row]
    change (u.vg.mem.readW (s.vg.gpr .rdi + 288#64) 256).extractLsb' _ _ = _
    rw [p.zero, BitVec.extractLsb'_zero]
    rfl
  · apply rsaz_mul.limbs_congr
    intro k hk
    rw [Nat.mul_div_cancel_left _ (by decide), same k hk]

end rind.x86_64.rsaz
