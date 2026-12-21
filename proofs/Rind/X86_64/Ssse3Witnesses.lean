module
import Rind.Asm
import VerifiedGarbage.Proof.Framework.Mem
public import Rind.ExecWitness
public import Rind.HypothesisWitness
public import Rind.X86_64.VpaesModesFfi
public import Rind.X86_64.VpaesCt
public import Rind.X86_64.GhashSsse3Ffi
@[expose] public section

namespace rind.x86_64.witness.ssse3
open VG Rind.X86_64 Rind.X86_64.Vpaes rind.vale rind.simd
open VG.X86_64 (Reg XReg)

-- Each aligned slot stores one row in little-endian order.
private def memory (f : Nat → Quad32) : VG.Mem := fun x =>
  (f (x.toNat / 16)).extractLsb' (8 * (x.toNat % 16)) 8

private theorem read (f : Nat → Quad32) (i : Nat) (hi : i < 4096) :
    (memory f).readW (shiftIndex i) 128 = f i := by
  refine Eq.trans ?_ (Mem.readW_writeW_self (memory f) (shiftIndex i) 16 (f i) (by decide))
  unfold Mem.readW
  refine congrArg (BitVec.setWidth 128) ?_
  apply rind.asm.read_congr
  intro k hk
  change k < 16 at hk
  simp only [memory, Mem.writeW, Mem.write, add_sub_cancel_left, BitVec.toNat_ofNat,
    BitVec.setWidth_eq]
  have e : (shiftIndex i + BitVec.ofNat 64 k).toNat = 16 * i + k := by
    simp only [shiftIndex, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, show (16*i+k)/16 = i by omega, show (16*i+k)%16 = k by omega]
  simp only [Nat.mod_eq_of_lt (show k < 2^64 by omega), ite_eq_left hk]

private def rows (keys : Nat → Quad32) (i : Nat) : Quad32 :=
  if i < 52 then row i else if i = 143 then 9 else if 128 ≤ i then keys (i-128) else 0

private def stack : Stack := ⟨131072, 0, [⟨4096, 512⟩]⟩

private def start (keys : Nat → Quad32) (regs : Reg → Addr)
    (x0 x7 : Quad32 := 0) : State where
  lo := 65536
  vg := { gpr := fun r => if r == .rsp then stack.sp else regs r
          xmm := fun r => match r with
            | .xmm0 => x0 | .xmm7 => x7 | .xmm8 => rcon 0 | .xmm9 => row 2
            | .xmm10 => row 0 | .xmm11 => row 1 | .xmm12 => row 6 | .xmm13 => row 5
            | .xmm14 => row 8 | .xmm15 => row 7 | _ => 0
          syms := fun _ => 0
          cf := none, zf := none, sf := none, of := none
          mem := memory (rows keys), rd := [⟨0, 4096⟩], wr := stack.writes }

private theorem tables (keys regs x y) : Tables (start keys regs x y) := by
  intro i hi
  change (0#64 + shiftIndex i).toNat % 16 = 0 ∧ Read _ (0#64 + shiftIndex i) _
  rw [BitVec.zero_add]
  refine ⟨?_, ⟨_, List.mem_cons_self .., ?_⟩, (read _ i (by omega)).trans (ite_eq_left hi)⟩
  · simp only [shiftIndex, BitVec.toNat_ofNat]; omega
  · change (shiftIndex i - 0).toNat + 16 ≤ 4096
    simp only [sub_zero, shiftIndex, BitVec.toNat_ofNat]; omega

private def zero := start (fun _ => 0) (fun _ => 0)
private theorem hot (keys regs x y) : Hot (start keys regs x y) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem preheat_spec : hypotheses_of% Vpaes.preheat_spec :=
  ⟨zero, (tables _ _ _ _).constants, trivial⟩

theorem smear_spec : hypotheses_of% Vpaes.smear_spec := ⟨zero, rfl, trivial⟩

theorem transform_spec : hypotheses_of% Vpaes.transform_spec :=
  ⟨zero, row 0, row 1, rfl, (tables _ _ _ _).constants 0 (by decide),
    (tables _ _ _ _).constants 1 (by decide), trivial⟩

private abbrev key : List (BitVec 32) := [0, 0, 0, 0]
private def window (a b : Quad32) := start (fun _ => 0) (fun _ => 0) a b

theorem low_round_spec : hypotheses_of% Vpaes.low_round_spec :=
  ⟨window (encode (replicateWord 0)) (encode 0), 0, 0, (tables _ _ _ _).constants, hot .., rfl, rfl, trivial⟩

theorem round_spec : hypotheses_of% Vpaes.round_spec :=
  ⟨window (encode 0) (encode 0), 0, 0, 0, by decide, (tables _ _ _ _).constants, hot .., rfl, rfl, rfl, trivial⟩

theorem mangle_spec : hypotheses_of% Vpaes.mangle_spec :=
  ⟨start (fun _ => 0) (fun | .rdx => 4096 | .r10 => 304 | _ => 0),
    false, 0, by decide, (tables _ _ _ _).constants, rfl, rfl, rfl, rfl, by decide +kernel, trivial⟩

theorem expand128 : hypotheses_of% Vpaes.expand128 :=
  let v := encode (roundKey .AES_128 key 0)
  ⟨window v v, key, 0, by decide, (tables _ _ _ _).constants, hot .., rfl, rfl, rfl, trivial⟩

theorem expand192 : hypotheses_of% Vpaes.expand192 :=
  let k := List.replicate 6 (0#32)
  ⟨window (encode 0) (encode (rind.vale.key192 k 0)), k, 0, by decide, 0,
    (tables _ _ _ _).constants, hot .., rfl, by decide +kernel, rfl, rfl, trivial⟩

theorem expand192_tail : hypotheses_of% Vpaes.expand192_tail :=
  let k := List.replicate 6 (0#32)
  let s := window 0 (encode (rind.vale.key192 k 1))
  ⟨{s with vg := s.vg.setXmm .xmm6 (encode (tail192 k 0))}, k, 0, rfl, rfl, trivial⟩

theorem expand256_even : hypotheses_of% Vpaes.expand256_even :=
  let k := List.replicate 8 (0#32)
  ⟨window (encode (roundKey .AES_256 k 1)) (encode (roundKey .AES_256 k 0)), k, 0,
    by decide, (tables _ _ _ _).constants, hot .., rfl, rfl, rfl, trivial⟩

theorem expand256_odd : hypotheses_of% Vpaes.expand256_odd :=
  let k := List.replicate 8 (0#32)
  ⟨window (VG.X86_64.shufDwords (encode (roundKey .AES_256 k 2)) 0xff)
    (encode (roundKey .AES_256 k 1)), k, 0, (tables _ _ _ _).constants, hot .., rfl, rfl, trivial⟩

theorem transform_encode : hypotheses_of% Vpaes.transform_encode := ⟨0, trivial⟩
theorem transform_decode : hypotheses_of% Vpaes.transform_decode := transform_encode
theorem transform_inverse : hypotheses_of% Vpaes.transform_inverse := transform_encode
theorem substitute_encode : hypotheses_of% Vpaes.substitute_encode := transform_encode
theorem backwardKey_encode : hypotheses_of% Vpaes.backwardKey_encode := transform_encode
theorem substitute_double : hypotheses_of% Vpaes.substitute_double := ⟨0, 0, by decide, trivial⟩
theorem substitute_last : hypotheses_of% Vpaes.substitute_last := substitute_double
theorem inverse_substitute : hypotheses_of% Vpaes.inverse_substitute := substitute_double
theorem byte_forwardKey : hypotheses_of% Vpaes.byte_forwardKey := substitute_double
theorem byte_permute : hypotheses_of% Vpaes.byte_permute := ⟨0, 0, 0, by decide, by decide, trivial⟩
theorem inverse_mask : hypotheses_of% Vpaes.inverse_mask := ⟨0, by decide, trivial⟩
theorem encrypt_result : hypotheses_of% Vpaes.encrypt_result := ⟨.AES_128, key, 0, trivial⟩
theorem decrypt_result : hypotheses_of% Vpaes.decrypt_result := encrypt_result

-- Static rows occupy bytes 0..831. Both the schedule and the writable
-- buffers are below the return slots, and distinct from each other.
private theorem apart {r : Region} (hr : 4096 ≤ r.base.toNat)
    (he : r.base.toNat + r.len ≤ 131072) : Apart 0 r := by
  intro i hi a ha hb
  simp only [Region.Contains, zero_add, shiftIndex, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha hb
  omega

private theorem separate {r : Region} (hr : 4096 ≤ r.base.toNat)
    (he : r.base.toNat + r.len ≤ 131072) {p : Addr} {n : Nat}
    (hp : p.toNat + n ≤ 4096) : Region.Disjoint ⟨p, n⟩ r := by
  intro a ha hb
  simp only [Region.Contains, BitVec.toNat_sub] at ha hb
  omega

private def cipher (dec : Bool) (d : Addr := 2048) : Cipher :=
  ⟨start (if dec then decKey .AES_128 key else encKey .AES_128 key)
    (fun | .rdx => d | .rcx => 2048 | .r8 => 4128 | .r9 => 1 | _ => 4096),
    stack, .AES_128, key, 2048⟩

private theorem bounds (dec d) (r) (hr : r ∈ (cipher dec d).changes) :
    4096 ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ 131072 := by
  change r ∈ [stack.slot, ⟨4096, 512⟩] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

private theorem valid (dec d) : (cipher dec d).Valid dec := by
  refine ⟨⟨⟨rfl, rfl⟩, by exact (show 65536 + 8 ≤ 131072 by decide)⟩, tables _ _ _ _, fun r hr =>
    apart (bounds dec d r hr).1 (bounds dec d r hr).2, by exact (show 0 + 832 ≤ 2^64 by decide),
    by exact (show 2048 + 244 ≤ 2^64 by decide), by exact (show InRegions [⟨0,4096⟩] 2288 4 by decide),
    ?_, fun r hr => separate (bounds dec d r hr).1 (bounds dec d r hr).2 (by exact (show 2288 + 4 ≤ 4096 by decide)), ?_⟩
  · change (memory (rows (if dec then decKey .AES_128 key else encKey .AES_128 key))).readW 2288 32 = 9
    cases dec <;> decide +kernel
  intro i hi
  change i ≤ 10 at hi
  have lim : (2048#64 + shiftIndex i).toNat + 16 ≤ 4096 := by
    simp only [shiftIndex, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨⟨⟨⟨0, 4096⟩, List.mem_cons_self .., ?_⟩, ?_⟩,
    fun r hr => separate (bounds dec d r hr).1 (bounds dec d r hr).2 lim⟩
  · change (2048#64 + shiftIndex i - 0).toNat + 16 ≤ 4096
    rwa [sub_zero]
  · have e : 2048#64 + shiftIndex i = shiftIndex (128+i) := by
      simp only [shiftIndex, Nat.mul_add, BitVec.ofNat_add]
    change (memory (rows (if dec then decKey .AES_128 key else encKey .AES_128 key))).readW
      (2048#64 + shiftIndex i) 128 = _
    rw [e, read _ _ (by omega), rows, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    cases dec <;> rfl

private theorem live (dec) : Live (cipher dec) dec (cipher dec).start :=
  ⟨valid .., rfl, ⟨rfl, rfl⟩, fun _ _ => rfl, rfl⟩

private def core (dec) := (cipher dec).core (cipher dec).start

private theorem ready (dec) : (core dec).Ready ((cipher dec).keys dec) :=
  ⟨(live dec).schedule, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem encrypt_core_spec : hypotheses_of% Vpaes.encrypt_core_spec :=
  ⟨core false, ready false, trivial⟩

theorem decrypt_core_spec : hypotheses_of% Vpaes.decrypt_core_spec :=
  ⟨core true, ready true, (live true).finalPtr, trivial⟩

theorem encrypt_core_2x_spec : hypotheses_of% Vpaes.encrypt_core_2x_spec :=
  ⟨core false, ⟨(live false).schedule, rfl, rfl⟩, trivial⟩

private theorem block (dec) : (cipher dec).Block dec ((cipher dec).start.vg.mem.readW 4096 128) :=
  ⟨valid .., rfl, by rw [VG.X86_64.State.load128, ite_eq_left (by exact (show InRegions ([⟨0,4096⟩] ++ stack.writes) 4096 16 by decide))]; rfl, by exact (show InRegions stack.wr 4096 16 by decide)⟩

theorem encrypt_spec : hypotheses_of% Vpaes.encrypt_spec := ⟨_, _, block false, trivial⟩
theorem decrypt_spec : hypotheses_of% Vpaes.decrypt_spec := ⟨_, _, block true, trivial⟩

private def mode (d : Addr) : Mode :=
  let c := cipher false d
  ⟨c, 1, fun _ => c.start.vg.mem.readW 4096 128, c.start.vg.mem.readW 4128 128⟩

private theorem modeValid (d) : (mode d).Valid false := by
  refine ⟨valid .., rfl, rfl, by exact (show 16 * 1 < 2^63 by decide), ?_, ?_, ?_, ?_⟩
  · intro i hi
    change i < 1 at hi
    have eq : i = 0 := by omega
    subst i; rfl
  · intro i hi
    change i < 1 at hi
    have eq : i = 0 := by omega
    subst i; exact (show InRegions stack.wr 4096 16 by decide)
  · intro i hi a ha hb
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    change (a - 4096#64).toNat + 1 ≤ 16 at ha
    change (a - (131072#64 - 8#64)).toNat + 1 ≤ 8 at hb
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ha hb
    omega
  · rw [VG.X86_64.State.load128, ite_eq_left (by exact (show InRegions ([⟨0,4096⟩] ++ stack.writes) 4128 16 by decide))]; rfl

theorem ctr_spec : hypotheses_of% Vpaes.ctr_spec := ⟨_, modeValid 1, rfl, trivial⟩

theorem cbc_spec : hypotheses_of% Vpaes.cbc_spec := by
  refine ⟨mode 16, false, ⟨modeValid 16, rfl, rfl, by decide, ?_⟩, trivial⟩
  intro i hi a ha hb
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  change (a - 4096#64).toNat + 1 ≤ 16 at ha
  change (a - 4128#64).toNat + 1 ≤ 16 at hb
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ha hb
  omega

private def output : Stack := ⟨131072, 0, [⟨4096, 240⟩, ⟨4336, 4⟩]⟩

private def setup : KeyCall :=
  let s := start (fun _ => 0)
    (fun | .rdi => 1024 | .rsi => 128 | .rdx => 4096 | .r8 => 48 | _ => 0)
  ⟨{s with vg := {s.vg with wr := output.writes}}, output, .AES_128, key⟩

private def writer : Writer := ⟨setup.start, output, 4096, key, false⟩

private theorem layout : setup.Valid := by
  have tab : Tables setup.start := by
    intro i hi
    exact tables (fun _ => 0)
      (fun | .rdi => 1024 | .rsi => 128 | .rdx => 4096 | .r8 => 48 | _ => 0) 0 0 i hi
  have limits : ∀ r ∈ setup.changes, 4096 ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ 131072 := by
    decide +kernel
  refine ⟨⟨⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, ?_, tab,
    fun r hr => apart (limits r hr).1 (limits r hr).2⟩,
    ⟨⟨⟨by decide, by decide +kernel⟩,
      fun r hr => separate (limits r hr).1 (limits r hr).2 (by decide)⟩,
      (by intro h; cases h), (by intro h; cases h)⟩⟩
  intro r hr slot hs
  have h : r.base.toNat + r.len ≤ 4340 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  have k : 131056 ≤ slot.base.toNat ∧ slot.base.toNat + slot.len ≤ 131072 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  intro a ha hb
  simp only [Region.Contains, BitVec.toNat_sub] at ha hb
  omega

private theorem beginSchedule : writer.Start .AES_128 := by
  have sub : ∀ r ∈ writer.changes, r ∈ setup.changes := by decide +kernel
  exact ⟨⟨⟨layout.stack, by decide⟩, layout.array, layout.sep _ (by decide) _ (by decide),
    layout.tables, fun r hr => layout.apart r (sub r hr)⟩,
    ⟨⟨layout.input.first.1, fun r hr => layout.input.first.2 r (sub r hr)⟩,
      (by intro h; cases h), (by intro h; cases h)⟩, rfl, rfl, rfl, rfl⟩

theorem schedule_core_spec : hypotheses_of% Vpaes.schedule_core_spec := ⟨_, _, beginSchedule, trivial⟩
theorem set_encrypt_key_spec : hypotheses_of% Vpaes.set_encrypt_key_spec := ⟨_, layout, trivial⟩
theorem set_decrypt_key_spec : hypotheses_of% Vpaes.set_decrypt_key_spec := set_encrypt_key_spec

private theorem zeroRows : rind.x86_64.ssse3.TableRows 0 (fun _ => 0) := by
  intro i hi j hj
  have h : rind.x86_64.ssse3.multiple 0 j = 0 := by
    simp only [rind.x86_64.ssse3.multiple, show rind.x86_64.ssse3.next 0 = 0 by decide +kernel, ite_self]; rfl
  rw [h]
  simp [byte]

theorem product_spec : hypotheses_of% rind.x86_64.ssse3.product_spec := ⟨0, _, _, zeroRows, trivial⟩

private def hashState : State :=
  {zero with vg := {zero.vg with
    gpr := fun | .rdi => 4096 | .rcx => 16 | .rdx => 1024 | _ => 0
    syms := fun n => if n = GhashSsse3.reverseName then 512 else 528
    mem := memory fun i => if i = 32 then rind.x86_64.ssse3.rev
      else if i = 33 then rind.x86_64.ssse3.mask else 0}}

private theorem hashCall : rind.x86_64.ssse3.Call hashState (fun _ => 0) 0 [0] := by
  refine ⟨by decide +kernel, by decide, ?_, ⟨by decide +kernel, trivial⟩, rfl,
    by decide, ⟨by decide, by decide +kernel⟩, ⟨by decide, by decide +kernel⟩⟩
  intro i hi
  change Ssse3.ReadRow hashState (0#64 + shiftIndex i) 0
  rw [BitVec.zero_add]
  refine ⟨?_, Read.load ⟨⟨⟨0,4096⟩, List.mem_cons_self .., ?_⟩, ?_⟩⟩
  · simp only [shiftIndex, BitVec.toNat_ofNat]; omega
  · change (shiftIndex i - 0).toNat + 16 ≤ 4096
    simp only [sub_zero, shiftIndex, BitVec.toNat_ofNat]; omega
  · exact (read (fun j => if j = 32 then rind.x86_64.ssse3.rev
      else if j = 33 then rind.x86_64.ssse3.mask else 0) i (by omega)).trans
      (by simp [show i ≠ 32 by omega, show i ≠ 33 by omega])

theorem ghash_spec : hypotheses_of% rind.x86_64.ssse3.ghash_spec :=
  ⟨_, _, _, _, _, hashCall, zeroRows, trivial⟩

section
open Aeneas Aeneas.Std Result rind.x86_64.aes
open low.x86_64.ghash_ssse3_x86_64

private abbrev bytes := Array.repeat 16#usize 0#u8
private abbrev blocks := (Array.repeat 1#usize bytes).to_slice
abbrev cpu := ∃ ss, low.x86_64.cpu.HaveSsse3.check = ok (some ss)

theorem table_new_spec (h : cpu) : hypotheses_of% rind.x86_64.ssse3.table_new_spec := by
  obtain ⟨ss, _⟩ := h
  exact ⟨bytes, ss, trivial⟩

theorem new_hashes (h : cpu) : hypotheses_of% rind.x86_64.ssse3.new_hashes := table_new_spec h

private theorem table (h : cpu) : ∃ t, rind.x86_64.ssse3.TableFor (blockBE bytes.val) t := by
  obtain ⟨ss, _⟩ := h
  exact Aeneas.Std.WP.spec_exists (rind.x86_64.ssse3.table_new_spec bytes ss)

theorem rows_spec (h : cpu) : hypotheses_of% rind.x86_64.ssse3.TableFor.rows := by
  obtain ⟨t, ht⟩ := table h
  exact ⟨_, t, ht, 0, by decide, 0, by decide, trivial⟩

theorem hashes (h : cpu) : hypotheses_of% ssse3_hashes := by
  obtain ⟨t, ht⟩ := table h
  exact ⟨_, t, rind.x86_64.ssse3.callback ht, trivial⟩

theorem new_spec (h : cpu) : hypotheses_of% vpaes.new_spec := by
  obtain ⟨ss, _⟩ := h
  exact ⟨.AES_128, bytes.to_slice, by decide, ss, trivial⟩

theorem dec_new_spec (h : cpu) : hypotheses_of% vpaes.dec_new_spec := new_spec h

private theorem forward (h : cpu) :
    ∃ k, vpaes.KeyIs .AES_128 (seqNat8ToSeqNat32LE (bvs bytes.val)) k := by
  obtain ⟨ss, _⟩ := h
  exact Aeneas.Std.WP.spec_exists (vpaes.new_spec .AES_128 bytes.to_slice (by decide) ss)

private theorem inverse (h : cpu) :
    ∃ k, vpaes.DecKeyIs .AES_128 (seqNat8ToSeqNat32LE (bvs bytes.val)) k := by
  obtain ⟨ss, _⟩ := h
  exact Aeneas.Std.WP.spec_exists (vpaes.dec_new_spec .AES_128 bytes.to_slice (by decide) ss)

theorem encrypt (h : cpu) : hypotheses_of% vpaes.KeyIs.encrypt := by
  obtain ⟨k, hk⟩ := forward h
  exact ⟨_, _, k, hk, bytes, trivial⟩

theorem decrypt (h : cpu) : hypotheses_of% vpaes.DecKeyIs.decrypt := by
  obtain ⟨k, hk⟩ := inverse h
  exact ⟨_, _, k, hk, bytes, trivial⟩

theorem cbc_encrypt (h : cpu) : hypotheses_of% vpaes.KeyIs.cbc_encrypt := by
  obtain ⟨k, hk⟩ := forward h
  exact ⟨_, _, k, hk, bytes, blocks, (show 16 ≤ Usize.max / 2 by scalar_tac), trivial⟩

theorem cbc_decrypt (h : cpu) : hypotheses_of% vpaes.DecKeyIs.cbc_decrypt := by
  obtain ⟨k, hk⟩ := inverse h
  exact ⟨_, _, k, hk, bytes, blocks, (show 16 ≤ Usize.max / 2 by scalar_tac), trivial⟩

theorem ctr32 (h : cpu) : hypotheses_of% vpaes.KeyIs.ctr32 := by
  obtain ⟨k, hk⟩ := forward h
  exact ⟨_, _, k, hk, bytes, blocks, by decide, trivial⟩

end

-- The trace theorems quantify over executions. Run each program on
-- writable buffers separated from the stack and the public round count.
open rind.witness rind.x86_64.ssse3

private theorem agree {names a} {s : State} : taint.Agree names a s s := by
  simp [taint.Agree, taint.AgreeV]

private def runState (d c : Addr) : State where
  lo := 65536
  vg := { gpr := fun
            | .rsp => 131072 | .rdx => d | .rcx => c | .r8 => 4128
            | .r10 | .r11 => 0 | .r9 => 1 | _ => 4096
          cf := none, zf := none, sf := none, of := none
          mem := fun x => if x = 2288 then 9 else 0
          rd := [⟨0,4096⟩], wr := stack.writes }

private theorem readOnly {d c r} (h : (runState d c).vg.gpr r = 2048) :
    ReadOnly r (runState d c) := by
  refine ⟨by exact (show 8 ≤ 131072 by decide), rfl, ?_⟩
  rw [h]
  intro a ha
  exact separate (bounds false 2048 a ha).1 (bounds false 2048 a ha).2 (by decide)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ghash_ct : hypotheses_of% rind.x86_64.ssse3.ghash_ct :=
  pairedRun (M := Rind.X86_64.isa) hashState 40 trivial agree (by decide +kernel)

theorem preheat_ct : hypotheses_of% rind.x86_64.ssse3.preheat_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem transform_ct : hypotheses_of% rind.x86_64.ssse3.transform_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem smear_ct : hypotheses_of% rind.x86_64.ssse3.smear_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem low_round_ct : hypotheses_of% rind.x86_64.ssse3.low_round_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem round_ct : hypotheses_of% rind.x86_64.ssse3.round_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem mangle_ct : hypotheses_of% rind.x86_64.ssse3.mangle_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem schedule_ct : hypotheses_of% rind.x86_64.ssse3.schedule_ct :=
  pairedRun (M := Rind.X86_64.isa) setup.start 40 trivial agree (by decide +kernel)

theorem set_encrypt_key_ct : hypotheses_of% rind.x86_64.ssse3.set_encrypt_key_ct :=
  pairedRun (M := Rind.X86_64.isa) setup.start 40 trivial agree (by decide +kernel)

theorem set_decrypt_key_ct : hypotheses_of% rind.x86_64.ssse3.set_decrypt_key_ct :=
  pairedRun (M := Rind.X86_64.isa) setup.start 40 trivial agree (by decide +kernel)

theorem encrypt_core_ct : hypotheses_of% rind.x86_64.ssse3.encrypt_core_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 trivial ⟨agree, rfl⟩ (by decide +kernel)

theorem encrypt_core_2x_ct : hypotheses_of% rind.x86_64.ssse3.encrypt_core_2x_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 trivial ⟨agree, rfl⟩ (by decide +kernel)

theorem decrypt_core_ct : hypotheses_of% rind.x86_64.ssse3.decrypt_core_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 trivial ⟨agree, rfl⟩ (by decide +kernel)

theorem encrypt_ct : hypotheses_of% rind.x86_64.ssse3.encrypt_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

theorem decrypt_ct : hypotheses_of% rind.x86_64.ssse3.decrypt_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

theorem ctr_ct : hypotheses_of% rind.x86_64.ssse3.ctr_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 1 2048) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

theorem cbc_ct : hypotheses_of% rind.x86_64.ssse3.cbc_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 16 2048) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

end rind.x86_64.witness.ssse3
