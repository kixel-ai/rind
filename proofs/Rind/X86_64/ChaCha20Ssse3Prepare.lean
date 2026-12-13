module
public import Rind.X86_64.ChaCha20Ssse3Output
public import Rind.X86_64.ChaCha20Ssse3Bytes

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

/-! Stack setup for the final partial block. The path below 64 bytes
already has its first row in place. The others copy it from a later slot. -/

structure Prepared (s u : S) (q : Quad) (step count : Addr) : Prop where
  regs : ∀ r ∉ [Reg.rdi,.rsi,.rdx,.r10], u.vg.gpr r = s.vg.gpr r
  dst : u.vg.gpr .rdi = s.vg.gpr .rdi + step
  src : u.vg.gpr .rsi = s.vg.gpr .rsi + step
  index : u.vg.gpr .r10 = 0
  len : u.vg.gpr .rdx = s.vg.gpr .rdx - count
  rest : others u.vg = others s.vg
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  frame : VG.Frame [⟨s.vg.gpr .rsp,64⟩] s.vg.mem u.vg.mem
  key : Quad.read u.vg.mem (s.vg.gpr .rsp) = q

theorem store_eq (g : State) (p : Addr) (v : V) :
    g.store128 p v = if InRegions g.wr p 16 then some (g.withMem (g.mem.writeW p v)) else none := rfl

syntax "prepare_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| prepare_run [$xs,*]) => `(tactic|
    frame_run [$xs,*, store_eq, advance, execAlu, readSrc, srcAddrs, Option.bind_some,
      gpr_setReg, mem_setReg, wr_setReg, xmm_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags,
      xmm_arithFlags, BitVec.xor_self])

set_option maxHeartbeats 700000 in
theorem prepare_run_eq (s : S) (off step : Int) (n : BitVec 32) (b c d : XReg)
    (hb : b ≠ .xmm6) (hc : c ≠ .xmm6) (hd : d ≠ .xmm6)
    (hs : Slots s.vg) (al : (s.vg.gpr .rsp + BitVec.ofInt 64 off).toNat % 16 = 0)
    (rd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsp + BitVec.ofInt 64 off) 16) :
    ∃ u, Steps (prepare off step n b c d) s u ∧
      Prepared s u (sources s.vg off b c d) (BitVec.ofInt 64 step) (n.signExtend 64) := by
  have a0 := hs.aligned 0 (by decide)
  have w0 := hs.write 0 (by decide)
  simp only [add_zero] at a0 w0
  unfold Steps
  simp only [execBlock_acc]
  simp only [ofInt_lit, Int.reducePow] at al rd
  prepare_run [prepare, al, rd, a0, w0, hs.aligned, hs.write, hb, hc, hd]
  refine ⟨_, ⟨_, rfl⟩, ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setReg,gpr_arithFlags,gpr_withMem,gpr_setXmm,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,↓reduceIte]
  · exact save4_frame _ _ _ _ _ _
  · have h := Quad.read_write (sources s.vg off b c d) s.vg.mem (s.vg.gpr .rsp)
    simp only [sources, ofInt_lit, Int.reducePow] at h ⊢
    exact h

theorem short_run (s : S) (f : Four) (hs : Slots s.vg) (ho : Output s.vg f) :
    ∃ u t, Exec I (piece .short).1 s t u ∧ Prepared s u (stream f 0) 0 0 := by
  have first := ho.first 0 (by decide)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, add_zero, BitVec.add_zero] at first
  change ∃ u t, Exec I (.block [.vg (.alu .xor .r10 (.reg .r10)), .movdqaStore (m .rsp 16) .xmm12,
    .movdqaStore (m .rsp 32) .xmm4, .movdqaStore (m .rsp 48) .xmm0]) s t u ∧ _
  suffices ∃ u, Steps [.vg (.alu .xor .r10 (.reg .r10)), .movdqaStore (m .rsp 16) .xmm12,
      .movdqaStore (m .rsp 32) .xmm4, .movdqaStore (m .rsp 48) .xmm0] s u ∧
      Prepared s u (stream f 0) 0 0 by
    obtain ⟨u,⟨t,h⟩,hu⟩ := this
    exact ⟨u,t,.block h,hu⟩
  unfold Steps
  simp only [execBlock_acc]
  prepare_run [hs.aligned, hs.write, ho.rows .xmm12 _ (show outputReg f .xmm12 = some (streamRow f 0 1) from rfl),
    ho.rows .xmm4 _ (show outputReg f .xmm4 = some (streamRow f 0 2) from rfl),
    ho.rows .xmm0 _ (show outputReg f .xmm0 = some (streamRow f 0 3) from rfl)]
  refine ⟨_,⟨_,rfl⟩,⟨?_,?_,?_,rfl,?_,rfl,rfl,rfl,?_,?_⟩⟩
  · intro r hr
    have ne : r ≠ .r10 := by intro he; simp [he] at hr
    simp only [gpr_withMem, gpr_setReg,gpr_arithFlags,ne,↓reduceIte]
  · symm; exact BitVec.add_zero _
  · symm; exact BitVec.add_zero _
  · symm; exact BitVec.sub_zero _
  · simp only [mem_withMem]
    repeat' apply VG.Frame.writeW (r := ⟨s.vg.gpr .rsp, 64⟩) _ (by simp) _ (by simp [Region.Contains])
    exact VG.Frame.refl _ _
  · have skip (k : Addr) (h : Sep 16 k 0) := skip_slot (s.vg.gpr .rsp) k 0 h
    simp only [add_zero] at skip
    simp (disch := unfold chacha20poly1305asm.Sep; decide) only [Quad.read, mem_withMem,
      skip, skip_slot, readW_writeW_128, first, stream, ← BitVec.ofNat_eq_ofNat]

theorem prepare_block (s : S) (f : Four) (i : Nat) (hi : i < 4)
    (hs : Slots s.vg) (ho : Output s.vg f) (step : Int) (n : BitVec 32)
    (b c d : XReg) (l : Layout f i b c d) :
    ∃ u, Steps (prepare (slot i) step n b c d) s u ∧
      Prepared s u (stream f i) (BitVec.ofInt 64 step) (n.signExtend 64) := by
  have off : BitVec.ofInt 64 (slot i) = BitVec.ofNat 64 (16*i) := by interval_cases i <;> rfl
  have eq : sources s.vg (slot i) b c d = stream f i := by
    rw [sources, off, ho.first i hi, ho.rows _ _ l.bRow, ho.rows _ _ l.cRow, ho.rows _ _ l.dRow]
    rfl
  rw [← eq]
  exact prepare_run_eq s _ _ _ _ _ _ l.keep.1 l.keep.2.1.1 l.keep.2.2.1 hs
    (hs.aligned _ (by rw [off,BitVec.toNat_ofNat]; omega))
    (hs.read _ (by rw [off,BitVec.toNat_ofNat]; omega))

/-- Execution up to the destination label, retaining the concrete state
before stack release so the frame can distinguish writes from deallocation. -/
inductive Path : Label → Label → S → S → Prop
  | edge {l dst s u t b} : Exec I (piece l).1 s t u →
      (piece l).2.next u = some (b, some dst) → Path l dst s u
  | trans {l j dst s u v} : Path l j s u → Path j dst u v → Path l dst s v

export Path (edge)

theorem Path.run {l dst : Label} {s u v : S} {t : List Leak}
    (h : Path l dst s u) (hr : Run (some dst) u t v) : ∃ w, Run (some l) s w v := by
  induction h generalizing t with
  | edge body next => exact ⟨_, .step body next hr⟩
  | trans _ _ first last =>
    obtain ⟨_,tail⟩ := last hr
    exact first tail

def Quad.row (q : Quad) : Nat → V
  | 0 => q.a | 1 => q.b | 2 => q.c | _ => q.d

def Quad.byte (q : Quad) (j : Nat) := (q.row (j/16)).extractLsb' (8*(j%16)) 8

theorem Quad.byte_xor (q r : Quad) (i : Nat) (hi : i < 64) :
    (q.xor r).byte i = q.byte i ^^^ r.byte i := by
  unfold byte
  have eq : (q.xor r).row (i/16) = q.row (i/16) ^^^ r.row (i/16) := by
    have h : i/16 < 4 := by omega
    generalize i/16 = j at *
    interval_cases j <;> rfl
  rw [eq, BitVec.extractLsb'_xor]

theorem Quad.read_byte (mm : Mem) (p : Addr) (i : Nat) (hi : i < 64) :
    (Quad.read mm p).byte i = mm (p + BitVec.ofNat 64 i) := by
  have e : (Quad.read mm p).row (i/16) = mm.readW (p + BitVec.ofNat 64 (16*(i/16))) 128 := by
    have h : i/16 < 4 := by omega
    generalize i/16 = j at *
    interval_cases j
    · simp [row,read]
    all_goals rfl
  rw [byte, e]
  change ((mm.read _ (16 : Nat))).extractLsb' (8*(i%16)) 8 = _
  rw [Mem.extractLsb'_read _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]

def Xored (mm mm' : Mem) (p : Addr) (f : Four) (n : Nat) : Prop :=
  ∀ i < n, mm' (p + BitVec.ofNat 64 i) =
    mm (p + BitVec.ofNat 64 i) ^^^ (stream f (i/64)).byte (i%64)

theorem Prefix.xored {m m' : Mem} {p : Addr} {f : Four} {k : Nat} (h : Prefix m m' p f k) :
    Xored m m' p f (64*k) := by
  intro i hi
  have eq := congrArg (fun q => q.byte (i%64)) (h.data (i/64) (by omega))
  rw [Quad.byte_xor _ _ _ (by omega), Quad.read_byte _ _ _ (by omega),
    Quad.read_byte _ _ _ (by omega), blockAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at eq
  exact eq

theorem subRegion {p : Addr} {i k n : Nat} (h : i+k ≤ n) :
    Region.Sub ⟨p + BitVec.ofNat 64 i,k⟩ ⟨p,n⟩ := by
  intro x hx
  simp only [Region.Contains] at *
  have e : x - p = x - (p + BitVec.ofNat 64 i) + BitVec.ofNat 64 i := by bv_omega
  rw [e, BitVec.toNat_add]
  have := Nat.mod_le ((x - (p + BitVec.ofNat 64 i)).toNat + (BitVec.ofNat 64 i).toNat) (2^64)
  rw [BitVec.toNat_ofNat] at this ⊢
  omega

/-- Through the final byte store, before releasing the stack. -/
structure EndGroup (s u : S) (f : Four) (n : Nat) : Prop where
  regs : ∀ r ∉ [Reg.rax,.rcx,.rdi,.rsi,.rdx,.r10], u.vg.gpr r = s.vg.gpr r
  rest : others u.vg = others s.vg
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  frame : VG.Frame [⟨s.vg.gpr .rsp,64⟩,⟨s.vg.gpr .rdi,n⟩] s.vg.mem u.vg.mem
  data : Xored s.vg.mem u.vg.mem (s.vg.gpr .rdi) f n

theorem partial_run {s u v : S} {f : Four} {n k : Nat} {di step : Addr}
    (a : Site s f n) (hc : (s.vg.gpr .rdx).toNat = n) (hw : InRegions s.vg.wr (s.vg.gpr .rsp) 64)
    (hp : Progress s u f k di di) (pr : Prepared u v (stream f k) step (BitVec.ofNat 64 (64*k)))
    (hd : di + step = BitVec.ofNat 64 (64*k)) (hl : 64*k < n) (hh : n < 64*(k+1)) :
    ∃ w, Path .bytes .done v w ∧ EndGroup s w f n := by
  have sp := hp.regs .rsp (by decide) (by decide)
  have sv := pr.regs .rsp (by decide)
  have dst : v.vg.gpr .rdi = blockAt (s.vg.gpr .rdi) k := by
    rw [pr.dst,hp.dst,BitVec.add_assoc,hd,blockAt]
  have len : (v.vg.gpr .rdx).toNat = n - 64*k := by
    rw [pr.len,hp.regs .rdx (by decide) (by decide),BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have sub : Region.Sub ⟨blockAt (s.vg.gpr .rdi) k,n-64*k⟩ ⟨s.vg.gpr .rdi,n⟩ := subRegion (by omega)
  obtain ⟨w,t,run,fr,mem,data⟩ := bytes_run v (n-64*k) (by omega) (by omega) len
    (by rw [pr.dst,pr.src,hp.dst,hp.src]) pr.index
    (by rw [pr.wr,hp.wr,dst]; exact in_sub a.write _ (by rw [BitVec.toNat_ofNat]; omega))
    (by rw [pr.wr,hp.wr,sv,sp]; exact hw)
    (by rw [sv,sp,dst]; exact a.sep.sub_right sub)
  rw [dst] at mem data
  rw [sv] at data
  have pre := pr.frame
  rw [sp] at pre
  have keep (i : Nat) (hi : i < n) : v.vg.mem (s.vg.gpr .rdi + BitVec.ofNat 64 i) =
      u.vg.mem (s.vg.gpr .rdi + BitVec.ofNat 64 i) := by
    apply pre
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    intro ha
    apply a.sep _ ha
    simp only [Region.Contains,add_sub_left,BitVec.toNat_ofNat]; omega
  refine ⟨w,edge run (b := []) rfl,⟨?_,fr.others.trans (pr.rest.trans hp.rest),
    fr.wr.trans (pr.wr.trans hp.wr),fr.lo.trans (pr.lo.trans hp.lo),?_,?_⟩⟩
  · intro r hr
    rw [fr.gpr,pr.regs,hp.regs] <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false,not_or] <;> tauto
  · intro x hx
    rw [mem x,pre x,hp.done.frame x] <;> intro r hr <;> obtain rfl := List.mem_singleton.mp hr
    · exact fun h => hx _ (by simp) (Region.sub_prefix (by omega : 64*k ≤ n) _ h)
    · exact hx _ (by simp)
    · exact fun h => hx _ (by simp) (sub _ h)
  · intro i hi
    by_cases e : i < 64*k
    · rw [mem _,keep i hi,hp.done.xored i e]
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      simp only [Region.Contains,blockAt,add_sub_add_left_eq_sub,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · let j := i-64*k
      have hj : j < 64 := by unfold j; omega
      have addr : blockAt (s.vg.gpr .rdi) k + BitVec.ofNat 64 j = s.vg.gpr .rdi + BitVec.ofNat 64 i := by
        rw [blockAt,BitVec.add_assoc,← BitVec.ofNat_add,show 64*k+j = i by unfold j; omega]
      have h := data j (by unfold j; omega)
      rw [addr,keep i hi,← Quad.read_byte v.vg.mem (u.vg.gpr .rsp) _ hj,pr.key] at h
      rw [h,show i/64 = k by omega,show i%64 = j by unfold j; omega]
      congr 1
      apply hp.done.frame
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      simp only [Region.Contains,add_sub_left,BitVec.toNat_ofNat]; omega


end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.partial_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.partial_run
