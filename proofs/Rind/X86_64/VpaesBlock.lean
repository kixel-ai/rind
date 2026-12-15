module
public import Rind.X86_64.VpaesSetKey
public import Rind.X86_64.VpaesDecrypt
public import Rind.X86_64.VpaesPair
@[expose] public section

/-!
# Calling the vpaes cipher cores

The schedule occupies 244 bytes and the static occupies 832. Bounds on
those objects exclude zero at both internal pointer additions that set
the first branch's flags.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

structure Cipher where
  start : State
  stack : Stack
  alg : Algorithm
  key : List (BitVec 32)
  ptr : Addr

def Cipher.changes (c : Cipher) := c.stack.slot :: c.stack.wr
def Cipher.atKey (c : Cipher) (i : Nat) := c.ptr + shiftIndex i
def Cipher.keys (c : Cipher) (dec : Bool) := if dec then decKey c.alg c.key else encKey c.alg c.key
def Cipher.apply (c : Cipher) (dec : Bool) := if dec then aesDecrypt c.alg c.key else aesEncrypt c.alg c.key

/-- The Rust caller lends a read-only schedule and the object containing VPAES_CONSTS. -/
structure Cipher.Valid (c : Cipher) (dec : Bool) : Prop where
  stack : c.stack.Ready c.start
  tables : Tables c.start
  apart : ∀ r ∈ c.changes, Apart (c.start.vg.syms constsName) r
  staticFits : (c.start.vg.syms constsName).toNat + 832 ≤ 2 ^ 64
  keyFits : c.ptr.toNat + 244 ≤ 2 ^ 64
  count : InRegions c.start.vg.rd (c.ptr + 240) 4
  rounds : c.start.vg.mem.readW (c.ptr + 240) 32 = BitVec.ofNat 32 (nr c.alg - 1)
  separate : ∀ r ∈ c.changes, Region.Disjoint ⟨c.ptr + 240, 4⟩ r
  keysAt : ∀ i ≤ nr c.alg, Source c.start c.changes (c.atKey i) (c.keys dec i)

structure Live (c : Cipher) (dec : Bool) (s : State) : Prop where
  valid : c.Valid dec
  keep : saved s = saved c.start
  stack : c.stack.At s
  frame : Frame c.changes c.start.vg.mem s.vg.mem
  ptr : s.vg.gpr .rdx = c.ptr

variable {c : Cipher} {dec pair : Bool} {s t : State}

theorem Live.ready (h : Live c dec s) : c.stack.Ready s := by
  refine ⟨h.stack, ?_⟩
  rw [lo_saved h.keep]
  exact h.valid.stack.room

theorem Live.tables (h : Live c dec s) : Tables s :=
  h.valid.tables.frame (rd_saved h.keep) (syms_saved h.keep) h.frame h.valid.apart

theorem Live.constants (h : Live c dec s) : Constants (c.stack.enter s) := by
  apply h.tables.push
  rw [syms_saved h.keep]
  exact h.valid.apart _ List.mem_cons_self

def Cipher.core (c : Cipher) (s : State) : Core := ⟨c.stack.enter s, c.alg, c.key⟩

theorem Live.schedule (h : Live c dec s) : (c.core s).Schedule (c.keys dec) := by
  have hf := h.frame.trans ((c.stack.push_frame s).mono (by simp [Cipher.changes]))
  have hr : (c.stack.enter s).vg.rd = c.start.vg.rd := rd_saved h.keep
  have hp : (c.stack.enter s).vg.gpr .rdx = c.ptr := h.ptr
  refine ⟨h.constants, ?_, ?_, ?_⟩
  · change (c.stack.enter s).vg.load32 ((c.stack.enter s).vg.gpr .rdx + 240) = _
    obtain ⟨r, hm, hc⟩ := h.valid.count
    rw [hp, VG.X86_64.State.load32, hr, ite_eq_left ⟨r, List.mem_append_left _ hm, hc⟩,
      hf.readW (Region.contains_self _ 4) h.valid.separate (by decide), h.valid.rounds]
    rfl
  · intro i hi
    have hsrc := h.valid.keysAt i hi
    change (c.stack.enter s).vg.load128 ((c.stack.enter s).vg.gpr .rdx + shiftIndex i) = _
    rw [hp]
    exact (hsrc.1.frame (t := c.stack.enter s) hr hf hsrc.2).load
  · change s.vg.gpr .rdx + 16 ≠ 0
    rw [h.ptr]
    have := h.valid.keyFits
    bv_omega

theorem Live.finalPtr (h : Live c dec s) : (c.core s).finalPtr ≠ 0 := by
  change shiftIndex (opposite (nr c.alg % 4)) + (s.vg.syms constsName + 656) ≠ 0
  rw [syms_saved h.keep]
  have hb := h.valid.staticFits
  have hi : (shiftIndex (opposite (nr c.alg % 4))).toNat ≤ 48 := by cases c.alg <;> decide
  bv_omega

structure Returned (c : Cipher) (dec : Bool) (s t : State) : Prop extends Live c dec t where
  scratch : Frame [c.stack.slot] s.vg.mem t.vg.mem
  src : t.vg.gpr .rdi = s.vg.gpr .rdi
  dst : t.vg.gpr .rsi = s.vg.gpr .rsi
  len : t.vg.gpr .rcx = s.vg.gpr .rcx
  iv : t.vg.gpr .r8 = s.vg.gpr .r8

theorem heat (h : Live c dec s) :
    WP isa (call "vpaes_preheat" preheat) s fun t =>
      Returned c dec s t ∧ Warm t ∧ t.vg.xmm .xmm0 = s.vg.xmm .xmm0 ∧ t.vg.xmm .xmm8 = s.vg.xmm .xmm8 ∧
      t.vg.xmm .xmm6 = s.vg.xmm .xmm6 ∧ t.vg.gpr .r9 = s.vg.gpr .r9 := by
  refine WP.mono (preheat_call h.ready h.constants) ?_
  rintro t ⟨k, a, f, g, hw, v, m8, m6⟩
  exact ⟨⟨⟨h.valid, k.trans h.keep, a, h.frame.trans (f.mono (by simp [Cipher.changes])),
    (g .rdx (by decide)).trans h.ptr⟩, f, g _ (by decide), g _ (by decide),
    g _ (by decide), g _ (by decide)⟩, hw, v, m8, m6, g _ (by decide)⟩

theorem return_core (h : Live c dec s)
    (e : coreFrame t pair = coreFrame (c.stack.enter s) pair) :
    c.stack.down.At t ∧ t.vg.mem.readW c.stack.down.sp 64 =
      (c.stack.enter s).vg.mem.readW c.stack.down.sp 64 ∧ Returned c dec s (c.stack.leave t) := by
  have g := congrArg (fun u => u.vg.gpr) e
  have hm : t.vg.mem = (c.stack.enter s).vg.mem := congrArg (fun u => u.vg.mem) e
  have hf : Frame [c.stack.slot] s.vg.mem (c.stack.leave t).vg.mem := by
    refine Frame.trans ?_ (c.stack.pop_frame t)
    rw [hm]
    exact c.stack.push_frame s
  have k := congrArg saved e
  refine ⟨⟨congrFun g .rsp, congrArg (fun u => u.vg.wr) e⟩, by rw [hm],
    ⟨h.valid, k.trans h.keep, ⟨rfl, rfl⟩, h.frame.trans (hf.mono (by simp [Cipher.changes])), ?_⟩,
    hf, congrFun g .rdi, congrFun g .rsi, congrFun g .rcx, congrFun g .r8⟩
  exact (congrFun g .rdx).trans h.ptr

def single (dec : Bool) :=
  if dec then call "vpaes_decrypt_core" decryptCore else call "vpaes_encrypt_core" encryptCore

theorem single_call (h : Live c dec s) (hw : Warm s) :
    WP isa (single dec) s fun t =>
      Returned c dec s t ∧ Warm t ∧ t.vg.xmm .xmm0 = c.apply dec (s.vg.xmm .xmm0) ∧
      t.vg.xmm .xmm6 = s.vg.xmm .xmm6 ∧ t.vg.xmm .xmm7 = s.vg.xmm .xmm7 ∧
      t.vg.xmm .xmm8 = s.vg.xmm .xmm8 := by
  have hc : (c.core s).Ready (c.keys dec) :=
    ⟨h.schedule, ⟨hw.mask, hw.inv, hw.inva, hw.sbhi, hw.sblo⟩, hw.hi, hw.lo⟩
  have run : WP isa (if dec then decryptCore else encryptCore) (c.stack.enter s) fun t =>
      coreFrame t = coreFrame (c.stack.enter s) ∧ t.vg.xmm .xmm0 = c.apply dec (s.vg.xmm .xmm0) := by
    cases dec
    · exact encrypt_core_spec _ hc
    · exact decrypt_core_spec _ hc h.finalPtr
  have eq : single dec = call (if dec then "vpaes_decrypt_core" else "vpaes_encrypt_core")
      (if dec then decryptCore else encryptCore) := by cases dec <;> rfl
  rw [eq]
  refine invoke h.ready run ?_
  rintro t ⟨e, v⟩
  obtain ⟨a, hr, ret⟩ := return_core h e
  obtain ⟨x9, x10, x11, x12, x13, x14, x15⟩ := core_xmm e
  have x := congrArg (fun u => u.vg.xmm) e
  exact ⟨a, hr, ret, ⟨⟨x9.trans hw.mask, x10.trans hw.inv, x11.trans hw.inva,
    x12.trans hw.sbhi, x13.trans hw.sblo⟩, x14.trans hw.hi, x15.trans hw.lo⟩,
    v, congrFun x .xmm6, congrFun x .xmm7, congrFun x .xmm8⟩

structure Cipher.Block (c : Cipher) (dec : Bool) (v : Quad32) : Prop extends c.Valid dec where
  ptr : c.start.vg.gpr .rdx = c.ptr
  src : c.start.vg.load128 (c.start.vg.gpr .rdi) = some v
  dst : InRegions c.stack.wr (c.start.vg.gpr .rsi) 16

structure Cipher.Output (c : Cipher) (v : Quad32) (t : State) : Prop where
  keep : saved t = saved c.start
  stack : c.stack.At t
  frame : Frame [c.stack.slot, ⟨c.start.vg.gpr .rsi, 16⟩] c.start.vg.mem t.vg.mem
  value : t.vg.mem.readW (c.start.vg.gpr .rsi) 128 = v

private theorem block_spec {v : Quad32} (h : c.Block dec v) :
    WP isa (if dec then decrypt else encrypt) c.start (c.Output (c.apply dec v)) := by
  have eq : (if dec then decrypt else encrypt) =
      .seq (.block [.vg (.movdquLoad .xmm0 (m .rdi 0))])
      (.seq (call "vpaes_preheat" preheat) (.seq (single dec)
        (.block [.vg (.movdquStore (m .rsi 0) .xmm0)]))) := by cases dec <;> rfl
  rw [eq]
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, load_u (v := v) ?_, WP.block_nil (WP.seq ?_)⟩
  · change c.start.vg.load128 (c.start.vg.gpr .rdi + 0#64) = _
    rw [BitVec.add_zero]; exact h.src
  refine WP.mono (heat (c := c) (dec := dec)
    ⟨h.toValid, rfl, ⟨h.stack.sp, h.stack.wr⟩, Frame.refl _ _, h.ptr⟩) ?_
  rintro s ⟨hs, hot, vx, _⟩
  apply WP.seq
  refine WP.mono (single_call hs.toLive hot) ?_
  rintro t ⟨ht, _, out, _⟩
  have hv : t.vg.xmm .xmm0 = c.apply dec v := out.trans (congrArg (c.apply dec) vx)
  have dst : t.vg.gpr .rsi = c.start.vg.gpr .rsi := ht.dst.trans hs.dst
  refine WP.block_cons_iff.mpr ⟨_, store_u (b := c.start.vg.gpr .rsi) ?_ ?_ hv, WP.block_nil ?_⟩
  · rw [ht.stack.wr]
    obtain ⟨r, hr, hc⟩ := h.dst
    exact ⟨r, List.mem_cons_of_mem _ hr, hc⟩
  · change t.vg.gpr .rsi + 0#64 = _
    rw [dst, BitVec.add_zero]
  exact ⟨ht.keep, ⟨ht.stack.sp, ht.stack.wr⟩,
    ((hs.scratch.trans ht.scratch).mono (by simp)).writeW (r := ⟨c.start.vg.gpr .rsi, 16⟩)
      (by simp) _ (Region.contains_self _ 16),
    VG.Mem.readW_writeW_self _ _ 16 _ (by decide)⟩

/-- System V encryption, including the input load and output store. -/
theorem encrypt_spec {v : Quad32} (h : c.Block false v) :
    WP isa encrypt c.start (c.Output (aesEncrypt c.alg c.key v)) := block_spec h

/-- In-place and out-of-place System V decryption. -/
theorem decrypt_spec {v : Quad32} (h : c.Block true v) :
    WP isa decrypt c.start (c.Output (aesDecrypt c.alg c.key v)) := block_spec h

end Rind.X86_64.Vpaes
