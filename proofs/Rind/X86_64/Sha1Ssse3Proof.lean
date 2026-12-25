module
public import Rind.X86_64.Sha1Ssse3Frame
public import Rind.X86_64.Taint
public import VerifiedGarbage.TCB.Sig
import Rind.X86_64.RsazAsm
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Frame
@[expose] public section

/-! # System V correctness and constant time for aws-lc's `sha1_block_data_order_ssse3` -/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word pushed
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm
open rind.spec (words blocks)
open rind.spec.holSha1 (block block_words)
open rind.x86_64.sha1 (word at4 slots stateAt digest digest_keep memoryBytes_keep pushed)
open rind.x86_64.sha2asm (swapMask)

variable {M : List (BitVec 32)} {s u w : S} {n : Nat}

def count (s : S) := (s.vg.gpr .rdx).toNat
def state (s : S) := stateAt (s.vg.gpr .rdi)
def input (s : S) : Region := ⟨s.vg.gpr .rsi, 64 * count s⟩

/-- The static's bytes. -/
def constants (s : S) : Region := ⟨s.vg.syms tableName, 160⟩

structure Pre (s : S) : Prop where
  some : count s ≠ 0
  small : 64 * count s < 2 ^ 64
  room : s.lo.toNat + sha1ssse3.room ≤ (s.vg.gpr .rsp).toNat
  wr : s.vg.wr = [⟨s.vg.gpr .rsp, 0⟩, state s]
  rd : ∃ r ∈ s.vg.rd, r.Contains (s.vg.gpr .rsi) (64 * count s)
  table : constants s ∈ s.vg.rd
  held : Abi.constsHeld s.vg.mem s.vg.syms [(tableName, Rind.X86_64.Sha1Ssse3.table)]
  aligned : (s.vg.syms tableName).toNat % 64 = 0
  state : (sha1ssse3.state s).Disjoint (below (s.vg.gpr .rsp))
  input : (sha1ssse3.input s).Disjoint (below (s.vg.gpr .rsp))
  data : (sha1ssse3.input s).Disjoint (sha1ssse3.state s)
  tableState : (constants s).Disjoint (sha1ssse3.state s)
  tableStack : (constants s).Disjoint (below (s.vg.gpr .rsp))

structure Post (s u : S) : Prop where
  state : digest u.vg.mem (s.vg.gpr .rdi) =
    (blocks 64 (memoryBytes s.vg.mem (s.vg.gpr .rsi) (64 * count s))).foldl rind.spec.sha1.compress
      (digest s.vg.mem (s.vg.gpr .rdi))
  mem : VG.Frame [sha1ssse3.state s, below (s.vg.gpr .rsp)] s.vg.mem u.vg.mem
  saved : ∀ r ∈ calleeSaved, u.vg.gpr r = s.vg.gpr r
  other : (u.vg.wr, u.vg.rd, upper u.vg, u.k) = (s.vg.wr, s.vg.rd, upper s.vg, s.k)

/-- Only the three arguments, the stack pointer and the table's address are public. -/
def Pub (s s' : S) : Prop :=
  (∀ r ∈ [Reg.rdi, .rsi, .rdx, .rsp], s.vg.gpr r = s'.vg.gpr r) ∧ s.vg.syms tableName = s'.vg.syms tableName

theorem Post.abi (h : Post s u) : ∀ r ∉ [Reg.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11],
    u.vg.gpr r = s.vg.gpr r := by
  intro r hr
  apply h.saved
  cases r <;> simp [calleeSaved] at hr ⊢

/-! ## The table -/

/-- The table's 16-byte loads, of the words the static holds. -/
theorem held_at {g : Mem} {syms : String → Addr}
    (h : Abi.constsHeld g syms [(tableName, Rind.X86_64.Sha1Ssse3.table)]) {i : Nat} (hi : i < 5) :
    g.readW (syms tableName + BitVec.ofNat 64 (32 * i)) 128 =
      Rind.X86_64.Sha1Ssse3.table.getD (4 * i + 1) 0 ++ Rind.X86_64.Sha1Ssse3.table.getD (4 * i) 0 := by
  have at' (j : Nat) (hj : j < 20) := h _ (List.mem_singleton_self _) j (show j < 20 from hj)
  rw [rsaz.readW128_words, show syms tableName + BitVec.ofNat 64 (32 * i) + 8#64 =
      syms tableName + BitVec.ofNat 64 (8 * (4 * i + 1)) by
    rw [BitVec.add_assoc, show 8 * (4 * i + 1) = 32 * i + 8 by omega, BitVec.ofNat_add], at' _ (by omega),
    show 32 * i = 8 * (4 * i) by omega, at' _ (by omega)]

theorem keyAt_mid (a : Addr) (i : Nat) : keyAt (a + BitVec.ofNat 64 64) i = a + BitVec.ofNat 64 (32 * i) := by
  rw [keyAt, BitVec.add_assoc]
  congr 1
  rw [show (32 * (i : Int) - 64) = ((32 * i : Nat) : Int) + -64 by push_cast; ring, BitVec.ofInt_add,
    BitVec.ofInt_natCast, show BitVec.ofInt 64 (-64) = -(BitVec.ofNat 64 64) by decide]
  bv_omega

theorem key_sub (a : Addr) {i : Nat} (hi : i < 5) :
    Region.Sub ⟨a + BitVec.ofNat 64 (32 * i), 16⟩ ⟨a, 160⟩ := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  bv_omega

/-! ## Entry -/

/-- After `setup`: the first block is at `r9`, and the state is in registers. -/
theorem Pre.buffers (h : Pre s) {y x : S} (f : Framed s y [stateAt (s.vg.gpr .rdi)]) (e : Set y x) :
    Buffers x (count s) := by
  have hs : sha1ssse3.room ≤ (s.vg.gpr .rsp).toNat := by have := h.room; omega
  have range := bottom_range hs
  have mem₀ : VG.Frame [below (s.vg.gpr .rsp)] s.vg.mem y.vg.mem := by
    rw [f.mem]; exact (pushed_frame hs).sub (by simpa using claim_sub hs)
  have eo := e.other
  have fo := f.other
  simp only [Prod.mk.injEq] at eo fo
  obtain ⟨mem, rd, wr, -, -, -, -⟩ := eo
  have syms : y.vg.syms = s.vg.syms := fo.2.2.2.2
  have r14 : x.vg.gpr .r14 = s.vg.syms tableName + BitVec.ofNat 64 64 := by rw [e.table, syms]
  have r8 : x.vg.gpr .r8 = s.vg.gpr .rdi := e.state.trans (f.regs _ (by decide))
  have r9 : x.vg.gpr .r9 = s.vg.gpr .rsi := e.next.trans (f.regs _ (by decide))
  have sp : x.vg.gpr .rsp = bottom (s.vg.gpr .rsp) := (e.regs _ (by decide)).trans f.sp
  have dx : y.vg.gpr .rdx = s.vg.gpr .rdx := f.regs _ (by decide)
  have inner := slots_sub hs
  have small := h.small
  have key (i : Nat) (hi : i < 5) := keyAt_mid (s.vg.syms tableName) i
  have read (i : Nat) (hi : i < 5) : x.vg.mem.readW (keyAt (x.vg.gpr .r14) i) 128 =
      Rind.X86_64.Sha1Ssse3.table.getD (4 * i + 1) 0 ++ Rind.X86_64.Sha1Ssse3.table.getD (4 * i) 0 := by
    rw [r14, key i hi, mem, ← held_at h.held hi]
    exact mem₀.readW (r := constants s)
      (by simp only [Region.Contains, constants, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
      (by simpa using h.tableStack) (by decide)
  have wr' : x.vg.wr = [claim (s.vg.gpr .rsp), stateAt (s.vg.gpr .rdi)] := wr.trans f.wr
  have rd' : x.vg.rd = s.vg.rd := rd.trans fo.1
  constructor
  · constructor
    · intro i hi
      have al := h.aligned
      rw [r14, key i hi, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro i hi
      rw [r14, key i hi, rd']
      refine ⟨_, List.mem_append_left _ h.table, ?_⟩
      simp only [Region.Contains, constants, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    · intro i hi
      rw [read i (by omega)]
      interval_cases i <;> decide +kernel
    · rw [read 4 (by decide)]
      decide +kernel
  · constructor
    · intro q
      have := range.2.2.2
      rw [sp, quadAt, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro q
      rw [sp, wr']
      refine ⟨_, .head _, ?_⟩
      have := range.1
      simp only [Region.Contains, claim, quadAt, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
      omega
    · intro i hi
      rw [r14, key i hi, sp]
      exact (h.tableStack.sub_left (key_sub _ hi)).sub_right inner
  · rw [wr', r8]
    exact ⟨_, .tail _ (.head _), by simp [stateAt, Region.Contains]⟩
  · rw [rd', r9]; exact h.rd
  · rw [e.limit, dx, f.regs .rsi (by decide), r9, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, count, Nat.mul_comm]
  · exact small
  · rw [r8, sp]; exact h.state.sub_right inner
  · intro i hi
    rw [r14, key i hi, r8]
    exact h.tableState.sub_left (key_sub _ hi)
  · rw [r9, sp]; exact h.input.sub_right inner
  · rw [r9, r8]; exact h.data

theorem prologue_split : prologue = ((pushes ++ [.leaRsp (m .rsp (-64)), .aluRsp .and (-64)]) ++ setup ++ prepare) ++
    [.jmpAlign 16] := rfl

theorem runs_align {i : Ins} (h : i = .align 16 ∨ i = .jmpAlign 16) (s : S) : Runs [i] s s := by
  rcases h with rfl | rfl <;> exact ⟨_, rfl⟩

structure Entered (s u : S) (N : List (BitVec 32)) : Prop where
  start : Start N (digest u.vg.mem (u.vg.gpr .r8)) u
  buffers : Buffers u (count s - 1)
  words : N = words (memoryBytes s.vg.mem (s.vg.gpr .rsi) 64)
  digest : sha1.digest u.vg.mem (s.vg.gpr .rdi) = sha1.digest s.vg.mem (s.vg.gpr .rdi)
  state : u.vg.gpr .r8 = s.vg.gpr .rdi
  next : u.vg.gpr .r9 = s.vg.gpr .rsi + BitVec.ofNat 64 64
  sp : u.vg.gpr .rsp = bottom (s.vg.gpr .rsp)
  top : u.vg.gpr .r11 = s.vg.gpr .rsp
  r15 : u.vg.gpr .r15 = s.vg.gpr .r15
  wr : u.vg.wr = [claim (s.vg.gpr .rsp), stateAt (s.vg.gpr .rdi)]
  other : (u.vg.rd, upper u.vg, u.k) = (s.vg.rd, upper s.vg, s.k)
  saved : Saved s u.vg.mem
  mem : VG.Frame [below (s.vg.gpr .rsp)] s.vg.mem u.vg.mem

theorem entry_run (h : Pre s) : ∃ u N, Runs prologue s u ∧ Entered s u N := by
  have hs : sha1ssse3.room ≤ (s.vg.gpr .rsp).toNat := by have := h.room; omega
  obtain ⟨p, r₀, hp⟩ := pushes_run h.wr h.room
  obtain ⟨y, r₁, f⟩ := reserve_run hp h.room
  have di : y.vg.gpr .rdi = s.vg.gpr .rdi := f.regs _ (by decide)
  obtain ⟨x, r₂, e⟩ := setup_run (s := y)
    ⟨_, by rw [f.wr]; exact .tail _ (.head _), by rw [di]; simp [state, stateAt, Region.Contains]⟩
  have b := h.buffers f e
  have mem₀ : VG.Frame [below (s.vg.gpr .rsp)] s.vg.mem y.vg.mem := by
    rw [f.mem]; exact (pushed_frame hs).sub (by simpa using claim_sub hs)
  have eo := e.other
  have fo := f.other
  simp only [Prod.mk.injEq] at eo fo
  obtain ⟨xm, xrd, xwr, xlo, xup, xk, xsy⟩ := eo
  obtain ⟨yrd, ylo, yup, yk, ysy⟩ := fo
  have r8 : x.vg.gpr .r8 = s.vg.gpr .rdi := e.state.trans di
  have r9 : x.vg.gpr .r9 = s.vg.gpr .rsi := e.next.trans (f.regs _ (by decide))
  have sp : x.vg.gpr .rsp = bottom (s.vg.gpr .rsp) := (e.regs _ (by decide)).trans f.sp
  have r11 : x.vg.gpr .r11 = s.vg.gpr .rsp := (e.regs _ (by decide)).trans f.top
  have r15 : x.vg.gpr .r15 = s.vg.gpr .r15 := (e.regs _ (by decide)).trans (f.regs _ (by decide))
  have pos : count s = (count s - 1) + 1 := by have := h.some; omega
  obtain ⟨u, r₃, fr, la, mem⟩ := prepare_run (s := x) ⟨b.table, b.stack, fun q hq => by
    obtain ⟨r, hr, hc⟩ := b.input
    refine ⟨r, List.mem_append_left _ hr, ?_⟩
    simp only [Region.Contains] at hc ⊢
    rw [show x.vg.gpr .r9 + BitVec.ofNat 64 (16 * q) - r.base = x.vg.gpr .r9 - r.base + BitVec.ofNat 64 (16 * q) by
      bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le ((x.vg.gpr .r9 - r.base).toNat + 16 * q % 2 ^ 64) (2 ^ 64)
    omega⟩
  have ou : outer u = outer x := by
    have o := la.other
    simp only [Prod.mk.injEq] at o
    simp only [outer, Prod.mk.injEq, o, la.gpr _ (show Reg.rsp ≠ .r9 by decide), la.gpr _ (show Reg.r8 ≠ .r9 by decide),
      la.gpr _ (show Reg.r10 ≠ .r9 by decide), la.gpr _ (show Reg.r11 ≠ .r9 by decide),
      la.gpr _ (show Reg.r12 ≠ .r9 by decide), la.gpr _ (show Reg.r13 ≠ .r9 by decide),
      la.gpr _ (show Reg.r14 ≠ .r9 by decide), la.gpr _ (show Reg.r15 ≠ .r9 by decide), and_self]
  have bu : Buffers u (count s - 1) := by
    rw [pos] at b
    let z : S := { u with vg := { u.vg with mem := x.vg.mem } }
    exact (b.next (u := z) ou la.next rfl).keep rfl rfl (mem.mono (by
      rw [show z.vg.gpr .rsp = x.vg.gpr .rsp from la.gpr _ (by decide)]; simp))
  have uo := la.other
  simp only [Prod.mk.injEq] at uo
  obtain ⟨urd, uwr, ulo, uk, usy, uup⟩ := uo
  have memu : VG.Frame [below (s.vg.gpr .rsp)] s.vg.mem u.vg.mem := by
    refine mem₀.trans ?_
    rw [← xm]
    refine mem.sub ?_
    rw [sp]
    simpa using slots_sub hs
  have dig : digest u.vg.mem (s.vg.gpr .rdi) = digest s.vg.mem (s.vg.gpr .rdi) :=
    digest_keep memu fun _ hr => List.mem_singleton.mp hr ▸ h.state
  have digy : digest y.vg.mem (s.vg.gpr .rdi) = digest s.vg.mem (s.vg.gpr .rdi) :=
    digest_keep mem₀ fun _ hr => List.mem_singleton.mp hr ▸ h.state
  have msg : memoryBytes x.vg.mem (s.vg.gpr .rsi) 64 = memoryBytes s.vg.mem (s.vg.gpr .rsi) 64 := by
    rw [xm]
    exact memoryBytes_keep mem₀ fun _ hr => List.mem_singleton.mp hr ▸ h.input.sub_left
      (Region.sub_prefix (by have := h.some; omega))
  have r8u : u.vg.gpr .r8 = s.vg.gpr .rdi := (la.gpr _ (by decide)).trans r8
  rw [r9, msg] at fr
  obtain ⟨ea, eb, ec, ed, ee, et, -⟩ := e
  rw [di, digy] at ea eb ec ed ee et
  have same : ∀ r, r ≠ .r9 → word u r = word x r := fun r hr => congrArg _ (la.gpr r hr)
  refine ⟨u, _, by
    rw [prologue_split]
    exact ((((r₀.append r₁).append r₂).append r₃).append (runs_align (.inr rfl) _)), ⟨?_, bu, rfl, dig, r8u,
    by rw [la.next, r9], (la.gpr _ (by decide)).trans sp, (la.gpr _ (by decide)).trans r11,
    (la.gpr _ (by decide)).trans r15, (uwr.trans xwr).trans f.wr, ?_, ?_, memu⟩⟩
  · rw [r8u, dig]
    exact ⟨(same _ (by decide)).trans ea, (same _ (by decide)).trans eb, (same _ (by decide)).trans ec,
      (same _ (by decide)).trans ed, (same _ (by decide)).trans ee, (same _ (by decide)).trans et, fr⟩
  · rw [urd, xrd, yrd, uup, xup, yup, uk, xk, yk]
  · refine Saved.keep (m := y.vg.mem) (by rw [f.mem]; exact pushed_saved s) hs h.state ?_
    rw [← xm, ← sp]
    exact mem.mono (by simp)

/-! ## The routine -/

/-- The first block and the loop over the rest. -/
def body : Prog I :=
  .seq (.block main) (.ite (.vg .ne) (.loop (.seq (.block again) (.block main)) (.vg .ne)) (.block []))

theorem body_run {N : List (BitVec 32)} (st : Start N (digest s.vg.mem (s.vg.gpr .r8)) s) (b : Buffers s n) :
    ∃ t u N', Exec I body s t u ∧ Paused N' u 0 ∧ Writes s u.vg.mem ∧ outer u = outer s ∧
      block N' (digest u.vg.mem (s.vg.gpr .r8)) =
        (blocks 64 (memoryBytes s.vg.mem (s.vg.gpr .r9) (64 * n))).foldl rind.spec.sha1.compress
          (block N (digest s.vg.mem (s.vg.gpr .r8))) := by
  obtain ⟨c, ⟨t₀, run⟩, pc, ec, mc, dc, test⟩ := main_run st b
  have wc : Writes s c.vg.mem := mc.mono (by simp)
  cases n with
  | zero =>
    refine ⟨_, c, N, .seq (.block run) (.iteF (by simpa using test) (.block rfl)), pc, wc, outer_of ec, ?_⟩
    rw [dc]
    simp [memoryBytes, blocks]
  | succ n =>
    obtain ⟨t, u, N', loop, pu, d⟩ := loop_run n N c pc
    have r8 : c.vg.gpr .r8 = s.vg.gpr .r8 := congrArg (·.2.2.2.2.2.2.2.1) ec
    have r9 : c.vg.gpr .r9 = s.vg.gpr .r9 := congrArg (·.2.2.2.2.2.2.2.2.1) ec
    have sp : c.vg.gpr .rsp = s.vg.gpr .rsp := congrArg (·.2.2.2.2.2.2.1) ec
    have msg : memoryBytes c.vg.mem (s.vg.gpr .r9) (64 * (n + 1)) = memoryBytes s.vg.mem (s.vg.gpr .r9) (64 * (n + 1)) :=
      memoryBytes_keep mc (by simpa using b.inputStack)
    have state := d.state
    have mem := d.mem
    unfold Writes at mem
    rw [r8, r9, msg, dc] at state
    rw [r8, sp] at mem
    exact ⟨_, u, N', .seq (.block run) (.iteT (by simpa using test) loop), pu, wc.trans mem,
      d.outer.trans (outer_of ec), state⟩

theorem finish_split : finish = close ++ restore := by
  simp only [finish, close, feedLast, restore, List.append_assoc, List.cons_append, List.nil_append]

theorem run (h : Pre s) : ∃ t w, Exec I prog s t w ∧ Post s w := by
  have hs : sha1ssse3.room ≤ (s.vg.gpr .rsp).toNat := by have := h.room; omega
  obtain ⟨a, N, ⟨t₀, ra⟩, e⟩ := entry_run h
  obtain ⟨t₁, b, N', rb, pb, mb, ob, db⟩ := body_run e.start e.buffers
  obtain ⟨c, rc, dc, mc, ec⟩ := close_run pb
  have oc := (outer_of ec).trans ob
  have ob' := ob
  simp only [outer, Prod.mk.injEq] at ob' oc
  have r8b : b.vg.gpr .r8 = s.vg.gpr .rdi := ob'.2.2.2.2.2.2.2.1.trans e.state
  have spb : b.vg.gpr .rsp = bottom (s.vg.gpr .rsp) := ob'.2.2.2.2.2.2.1.trans e.sp
  obtain ⟨crd, cwr, clo, ck, csy, cup, csp, c8, c10, c11, c12, c13, c14, c15⟩ := oc
  unfold Writes at mb mc
  rw [e.state, e.sp] at mb
  rw [r8b, spb] at mc
  have mem := mb.trans mc
  obtain ⟨w, rw', x⟩ := exit_run (s := s) (rest := [stateAt (s.vg.gpr .rdi)]) (csp.trans e.sp) (c11.trans e.top)
    (c15.trans e.r15) (cwr.trans e.wr) hs (e.saved.keep hs h.state mem)
  obtain ⟨t₂, rf⟩ := rc.append rw'
  have exitMem : VG.Frame [below (s.vg.gpr .rsp)] c.vg.mem w.vg.mem := x.mem.sub (by simpa using claim_sub hs)
  rw [← finish_split] at rf
  obtain ⟨t₃, al⟩ := runs_align (i := .align 16) (.inl rfl) b
  refine ⟨_, w, .seq (.seq (.seq (.block ra) rb) (.block al)) (.block rf), ?_, ?_, x.saved, ?_⟩
  · have len : (memoryBytes s.vg.mem (s.vg.gpr .rsi) 64).length = 64 := by simp [memoryBytes]
    have split := sha1.memoryBytes_add s.vg.mem (s.vg.gpr .rsi) 64 (64 * (count s - 1))
    have fold := sha1.blocks_step (memoryBytes s.vg.mem (s.vg.gpr .rsi) 64)
      (memoryBytes s.vg.mem (s.vg.gpr .rsi + BitVec.ofNat 64 64) (64 * (count s - 1))) len
    have pos : count s ≠ 0 := h.some
    rw [← split, show 64 + 64 * (count s - 1) = 64 * count s by omega] at fold
    have msg : memoryBytes a.vg.mem (s.vg.gpr .rsi + BitVec.ofNat 64 64) (64 * (count s - 1)) =
        memoryBytes s.vg.mem (s.vg.gpr .rsi + BitVec.ofNat 64 64) (64 * (count s - 1)) :=
      memoryBytes_keep e.mem fun _ hr => List.mem_singleton.mp hr ▸ h.input.sub_left (by
        have := rest_sub (s.vg.gpr .rsi) (count s - 1)
        rwa [show count s - 1 + 1 = count s by omega] at this)
    rw [r8b] at dc
    rw [e.state, e.next, e.digest, msg, e.words, block_words _ _ rfl len] at db
    rw [digest_keep exitMem fun _ hr => List.mem_singleton.mp hr ▸ h.state, dc, db, fold, List.foldl_cons]
  · refine ((e.mem.mono (by simp)).trans (mem.sub ?_)).trans (exitMem.mono (by simp))
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, .inl rfl, fun _ => id⟩, ⟨_, .inr rfl, slots_sub hs⟩⟩
  · have xo := x.other
    have eo := e.other
    simp only [Prod.mk.injEq] at xo eo ⊢
    exact ⟨xo.1.trans h.wr.symm, (xo.2.1.trans crd).trans eo.1, (xo.2.2.1.trans cup).trans eo.2.1,
      (xo.2.2.2.trans ck).trans eo.2.2⟩

/-! ## A state that meets the precondition -/

/-- The table's bytes at 1024, and zeros elsewhere. -/
def tableMem : Mem := fun a =>
  let i := (a - 1024).toNat
  if i < 160 then ((Rind.X86_64.Sha1Ssse3.table.getD (i / 8) 0) >>> (8 * (i % 8))).setWidth 8 else 0

def witness : S where
  vg := { gpr := fun r => if r = .rsi then 512 else if r = .rdx then 1 else if r = .rsp then 4096 else 0,
          cf := none, zf := none, sf := none, of := none, mem := tableMem, syms := fun _ => 1024,
          rd := [⟨512, 64⟩, ⟨1024, 160⟩], wr := [⟨4096, 0⟩, stateAt 0] }
  lo := 0

theorem pre_witness : Pre witness := by
  refine ⟨by decide, by decide, by decide, rfl, ⟨_, .head _, by decide⟩, .tail _ (.head _), ?_, by decide,
    ?_, ?_, ?_, ?_, ?_⟩
  · have all : ∀ i < 20, tableMem.readW (1024 + BitVec.ofNat 64 (8 * i)) 64 =
        Rind.X86_64.Sha1Ssse3.table.getD i 0 := by decide +kernel
    intro c hc i hi
    obtain rfl := List.mem_singleton.mp hc
    exact all i hi
  all_goals
    intro x hx hy
    simp [Region.Contains, state, input, constants, below, stateAt, count, sha1ssse3.room, witness] at hx hy
    bv_omega

set_option maxRecDepth 100000 in
/-- From any state the calling convention allows, the routine compresses each whole block into the
state, writes nothing else but its stack, and leaks only its three arguments, `rsp` and its table's
address. -/
theorem correct : (∀ s, Pre s → ∃ t u, Exec I prog s t u ∧ Post s u) ∧ ConstantTime I Pre Pub prog ∧
    ∃ s, Pre s := by
  refine ⟨fun s h => run h, fun s s' t t' u u' h h' pub e e' => ?_, _, pre_witness⟩
  have agree : taint.Agree [tableName] (taint.entry [.rdi, .rsi, .rdx, .rsp]) s s' := by
    refine .of_agreeV ⟨fun r hr => pub.1 r ?_, ?_, ?_, by simpa using pub.2⟩ rfl
    · cases r <;> first | decide | exact absurd hr (by decide)
    all_goals exact fun h => absurd h (by decide)
  have check : (taint.check [tableName] prog (taint.entry [.rdi, .rsi, .rdx, .rsp])).isSome = true := by
    decide +kernel
  obtain ⟨_, ok⟩ := Option.isSome_iff_exists.mp check
  exact (taint.check_sound ok agree e e').1

end rind.x86_64.sha1ssse3

/-- info: 'rind.x86_64.sha1ssse3.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.sha1ssse3.correct
