module
public import Rind.X86_64.VpaesSetup
@[expose] public section

/-!
# The two System V vpaes key setup entries

The wrappers write the number of middle rounds at byte 240, encode
the direction in RCX, and select the initial store and ShiftRows mask.
The two nested return slots are the only scratch memory.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

structure KeyCall where
  start : State
  stack : Stack
  alg : Algorithm
  key : List (BitVec 32)

def KeyCall.out (c : KeyCall) := c.start.vg.gpr .rdx
def KeyCall.array (c : KeyCall) : Region := ⟨c.out, 240⟩
def KeyCall.count (c : KeyCall) : Region := ⟨c.out + 240, 4⟩
def KeyCall.changes (c : KeyCall) := [c.count, c.stack.slot, c.stack.down.slot, c.array]
def KeyCall.rounds (c : KeyCall) := BitVec.ofNat 32 (nr c.alg - 1)
def KeyCall.writer (c : KeyCall) (dec : Bool) (s : State) : Writer :=
  ⟨c.stack.enter s, c.stack.down, c.out, c.key, dec⟩

structure KeyCall.Layout (c : KeyCall) : Prop where
  stack : c.stack.At c.start
  room : c.start.lo.toNat + 16 ≤ c.stack.sp.toNat
  size : (c.start.vg.gpr .rsi).setWidth 32 = bits c.alg
  array : c.array ∈ c.stack.wr
  count : c.count ∈ c.stack.wr
  sep : ∀ r ∈ [c.count, c.array], ∀ slot ∈ [c.stack.slot, c.stack.down.slot], r.Disjoint slot
  tables : Tables c.start
  apart : ∀ r ∈ c.changes, Apart (c.start.vg.syms constsName) r

structure KeyCall.Valid (c : KeyCall) : Prop extends c.Layout where
  input : Input c.start c.changes c.alg c.key

structure KeyCall.Result (c : KeyCall) (keys : Nat → Quad32) (s : State) : Prop where
  keep : saved s = saved c.start
  stack : c.stack.At s
  frame : Frame c.changes c.start.vg.mem s.vg.mem
  ret : s.vg.gpr .rax = 0
  count : s.vg.mem.readW (c.out + 240) 32 = c.rounds
  keysAt : ∀ i ≤ nr c.alg, s.vg.mem.readW (c.out + shiftIndex i) 128 = keys i

variable {c : KeyCall} {s t : State} {dec : Bool}

private structure Header (c : KeyCall) (s : State) : Prop where
  keep : saved s = saved c.start
  stack : c.stack.At s
  mem : s.vg.mem = c.start.vg.mem.writeW (c.out + 240) c.rounds
  size : (s.vg.gpr .rsi).setWidth 32 = bits c.alg
  src : s.vg.gpr .rdi = c.start.vg.gpr .rdi

private structure Args (c : KeyCall) (dec : Bool) (s : State) : Prop extends Header c s where
  ptr : s.vg.gpr .rdx = (c.writer dec s).addr c.alg 0
  dir : s.vg.gpr .rcx = if dec then 1 else 0
  idx : s.vg.gpr .r8 = firstMask c.alg dec

private theorem count_store (hw : InRegions s.vg.wr (c.out + 240) 4)
    (hd : s.vg.gpr .rdx = c.out) (hv : (s.vg.gpr .rax).setWidth 32 = c.rounds) :
    isa.exec (.vg (.store32 (m .rdx 240) .rax)) s =
      some { s with vg := { s.vg with mem := s.vg.mem.writeW (c.out + 240) c.rounds } } := by
  change (s.vg.store32 (s.vg.gpr .rdx + 240) _).map _ = _
  rw [hd, hv, VG.X86_64.State.store32, ite_eq_left hw]
  rfl

private theorem header (h : c.Valid) {is : List Instr} {Q : State → Prop}
    (post : ∀ s, Header c s → s.vg.gpr .rdx = c.out → s.vg.gpr .rax = c.rounds.setWidth 64 →
      WP isa (.block is) s Q) :
    WP isa (.block (.vg (.mov32 .rax (.reg .rsi)) :: .vg (.shift32 .shr .rax 5) ::
      .vg (.alu32 .add .rax (.imm 5)) :: .vg (.store32 (m .rdx 240) .rax) :: is)) c.start Q := by
  have hw : InRegions c.start.vg.wr (c.out + 240) 4 := by
    rw [h.stack.wr]
    exact ⟨_, List.mem_cons_of_mem _ h.count, Region.contains_self _ _⟩
  have e : (((((c.start.vg.gpr .rsi).setWidth 32).setWidth 64).setWidth 32 >>> 5).setWidth
      64).setWidth 32 + 5 = c.rounds := by
    rw [h.size, KeyCall.rounds]
    cases c.alg <;> decide
  iterate 3 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, count_store (c := c) ?_ rfl ?_, post _
    ⟨rfl, ⟨h.stack.sp, h.stack.wr⟩, rfl, h.size, rfl⟩ rfl ?_⟩
  · exact hw
  · exact (congrArg (fun n : BitVec 32 => (n.setWidth 64).setWidth 32) e).trans (by simp)
  · exact congrArg (BitVec.setWidth 64) e

private theorem enc_header (h : c.Valid) :
    WP isa (.block [.vg (.mov32 .rax (.reg .rsi)), .vg (.shift32 .shr .rax 5),
      .vg (.alu32 .add .rax (.imm 5)), .vg (.store32 (m .rdx 240) .rax),
      .vg (.mov32 .rcx (.imm 0)), .vg (.mov32 .r8 (.imm 0x30))]) c.start (Args c false) := by
  apply header h
  intro s u hp _
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil ⟨⟨u.keep, ⟨u.stack.sp, u.stack.wr⟩, u.mem, u.size, u.src⟩, ?_, rfl, rfl⟩
  exact hp.trans (BitVec.add_zero (x := c.out)).symm

private theorem dec_header (h : c.Valid) :
    WP isa (.block [.vg (.mov32 .rax (.reg .rsi)), .vg (.shift32 .shr .rax 5),
      .vg (.alu32 .add .rax (.imm 5)), .vg (.store32 (m .rdx 240) .rax),
      .vg (.shift32 .shl .rax 4), .lea .rdx (indexed .rdx .rax 16),
      .vg (.mov32 .rcx (.imm 1)), .vg (.mov32 .r8 (.reg .rsi)),
      .vg (.shift32 .shr .r8 1), .vg (.alu32 .and .r8 (.imm 32)),
      .vg (.alu32 .xor .r8 (.imm 32))]) c.start (Args c true) := by
  apply header h
  intro s u hp hr
  iterate 7 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil ⟨⟨u.keep, ⟨u.stack.sp, u.stack.wr⟩, u.mem, u.size, u.src⟩, ?_, rfl, ?_⟩
  · change s.vg.gpr .rdx + (((s.vg.gpr .rax).setWidth 32 <<< 4).setWidth 64) * 1 + 16 =
      c.out + shiftIndex (nr c.alg - 0)
    rw [hp, hr, KeyCall.rounds, BitVec.add_assoc]
    congr 1
    cases c.alg <;> decide
  · change ((((((((s.vg.gpr .rsi).setWidth 32).setWidth 64).setWidth 32 >>> 1).setWidth 64).setWidth 32
        &&& 32).setWidth 64 |>.setWidth 32) ^^^ 32).setWidth 64 = firstMask c.alg true
    rw [u.size]
    cases c.alg <;> decide

private theorem count_disjoint (c : KeyCall) : c.count.Disjoint c.array := by
  intro x h1 h2
  simp only [KeyCall.count, KeyCall.array, Region.Contains] at h1 h2
  bv_omega

private theorem slot_disjoint (p : Stack) : p.slot.Disjoint p.down.slot := by
  intro x h1 h2
  simp only [Stack.slot, Stack.down, Region.Contains] at h1 h2
  bv_omega

private theorem start_writer (h : c.Valid) (u : Args c dec s) : (c.writer dec s).Start c.alg := by
  let w := c.writer dec s
  have hf : Frame c.changes c.start.vg.mem w.start.vg.mem := by
    have hm : Frame c.changes c.start.vg.mem s.vg.mem := by
      rw [u.mem]
      exact (Frame.refl _ _).writeW List.mem_cons_self _ (Region.contains_self _ _)
    exact hm.trans ((c.stack.push_frame s).mono (by simp [KeyCall.changes]))
  have sub : ∀ r ∈ w.changes, r ∈ c.changes := by
    intro r hr
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have he : saved w.start = saved c.start := u.keep
  have src {b : Addr} {v : Quad32} (hs : Source c.start c.changes b v) : Source w.start w.changes b v :=
    ⟨hs.1.frame (rd_saved he) hf hs.2, fun r hr => hs.2 r (sub r hr)⟩
  have hi : w.start.vg.gpr .rdi = c.start.vg.gpr .rdi := u.src
  refine ⟨⟨⟨⟨rfl, rfl⟩, ?_⟩, h.array, h.sep c.array (by simp) c.stack.down.slot (by simp),
    h.tables.frame (rd_saved he) (syms_saved he) hf h.apart, ?_⟩, ?_, u.size, u.ptr, u.dir, u.idx⟩
  · change s.lo.toNat + 8 ≤ (c.stack.sp - 8).toNat
    rw [lo_saved u.keep]
    have := h.room
    bv_omega
  · intro r hr
    rw [show (c.writer dec s).start.vg.syms = c.start.vg.syms from syms_saved he]
    exact h.apart _ (sub r hr)
  · change Input w.start w.changes c.alg c.key
    constructor <;> rw [hi]
    · exact src h.input.first
    · exact fun e => src (h.input.extra192 e)
    · exact fun e => src (h.input.extra256 e)

private theorem setup (h : c.Valid) (u : Args c dec s) :
    WP isa (.seq (call "vpaes_schedule_core" scheduleCore)
      (.block [.vg (.alu32 .xor .rax (.reg .rax))])) s
      (c.Result (if dec then decKey c.alg c.key else encKey c.alg c.key)) := by
  have hs : c.stack.Ready s := by
    refine ⟨u.stack, ?_⟩
    rw [lo_saved u.keep]
    have := h.room
    omega
  let w := c.writer dec s
  have ha := h.sep c.array (by simp) c.stack.slot (by simp)
  have hc := h.sep c.count (by simp) c.stack.slot (by simp)
  have hj := h.sep c.count (by simp) c.stack.down.slot (by simp)
  have disjoint : ∀ r ∈ w.changes, c.stack.slot.Disjoint r := by
    rintro r hr
    rcases List.mem_pair.mp hr with rfl | rfl
    · exact slot_disjoint _
    · exact ha.symm
  apply WP.seq
  refine invoke hs (schedule_core_spec (start_writer h u)) ?_
  intro t ht
  refine ⟨ht.stack, ht.frame.readW (Region.contains_self _ 8) disjoint (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
  have endmem := c.stack.pop_frame t
  have from_s : Frame (c.stack.slot :: w.changes) s.vg.mem (c.stack.leave t).vg.mem := by
    refine ((c.stack.push_frame s).mono (by simp)).trans ?_
    exact (ht.frame.mono fun _ e => List.mem_cons_of_mem _ e).trans (endmem.mono (by simp))
  refine ⟨ht.keep.trans u.keep, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · have hm : Frame c.changes c.start.vg.mem s.vg.mem := by
      rw [u.mem]
      exact (Frame.refl _ _).writeW List.mem_cons_self _ (Region.contains_self _ 4)
    exact hm.trans (from_s.mono fun _ e => List.mem_cons_of_mem _ e)
  · change ((t.vg.gpr .rax).setWidth 32 ^^^ (t.vg.gpr .rax).setWidth 32).setWidth 64 = 0
    simp
  · have hd : ∀ r ∈ c.stack.slot :: w.changes, c.count.Disjoint r := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hc
      rcases List.mem_pair.mp hr with rfl | rfl
      · exact hj
      · exact count_disjoint _
    change (c.stack.leave t).vg.mem.readW (c.out + 240) 32 = _
    rw [from_s.readW (Region.contains_self _ 4) hd (by decide), u.mem, VG.Mem.readW_writeW_self32]
  · intro i hi
    have inside : c.array.Contains (c.out + shiftIndex i) 16 := by
      have hn : nr c.alg ≤ 14 := by cases c.alg <;> decide
      change (c.out + shiftIndex i - c.out).toNat + 16 ≤ 240
      rw [shiftIndex, VG.Mem.sub_ofNat_toNat _ (by omega)]
      omega
    exact (endmem.readW inside (by simpa using ha) (by decide)).trans (ht.keys i hi)

/-- The forward schedule, in the order read by encryptCore and encryptCore2x. -/
theorem set_encrypt_key_spec (h : c.Valid) :
    WP isa setEncryptKey c.start (c.Result (encKey c.alg c.key)) :=
  WP.seq (WP.mono (enc_header h) fun _ => setup h)

/-- The reversed schedule, in the order read by decryptCore. -/
theorem set_decrypt_key_spec (h : c.Valid) :
    WP isa setDecryptKey c.start (c.Result (decKey c.alg c.key)) :=
  WP.seq (WP.mono (dec_header h) fun _ => setup h)

end Rind.X86_64.Vpaes
