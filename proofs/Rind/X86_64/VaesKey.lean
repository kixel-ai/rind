module
public import Rind.X86_64.GhashAvx512
public import Rind.X86_64.GcmInitAvx512
public import Rind.X86_64.Abi.VaesInit
import Rind.X86_64.SysVProof
@[expose] public section

open Aeneas Aeneas.Std Result VG rind.simd rind.vale
open VG.X86_64 hiding abi

/-!
# Binding the Rust VAES key table to both assembly initializers

The key argument consists of two native words, high first. `key` in the
assembly proofs decodes that order. The AVX2 initializer writes twelve
blocks and leaves the other four at their initial zero. The AVX-512
initializer writes all sixteen. The translated Rust view of these blocks
supplies the descending powers, and the PCLMULQDQ path borrows H^8..H^1
from the same table in the same descending order: the first eight blocks on
AVX2, the last eight on AVX-512.
-/

namespace rind.x86_64.aes
set_option linter.dupNamespace false in
/-- The key-table blocks written by the verified VAES initializers. -/
def low.x86_64.aes_gcm_vaes.avx2Block (h : BitVec 128) (i : Fin 16) : BitVec 128 :=
  let power := fun j => gcm_init_avx2.pw h (8 - j)
  if i.val < 8 then power i.val
  else if i.val < 12 then
    let j := 2 * (i.val - 8)
    gcm_init_avx2.kv (power (gcm_init_avx2.karaBlock j)) (power (gcm_init_avx2.karaBlock (j + 1)))
  else 0

set_option linter.dupNamespace false in
def low.x86_64.aes_gcm_vaes.avx512Block (h : BitVec 128) (i : Fin 16) : BitVec 128 :=
  gcm_init_avx512.pz h (16 - i.val)

set_option linter.dupNamespace false in
def low.x86_64.aes_gcm_vaes.htableOf (blocks : Fin 16 → BitVec 128) : low.x86_64.aes_gcm_vaes.Htable :=
  Array.make 16#usize (List.ofFn fun i => storeBytes (blocks i)) (by simp)

end rind.x86_64.aes

namespace rind.x86_64
open rind.x86_64.aes

open low.x86_64.aes_gcm_vaes
open gcm_init_avx2 (key pw_spec getLsbD_read)

/-- Expected output of either assembly call, indexed by the generated width. -/
def initialized (h : U128) (w : Width) : VaesKernel :=
  ⟨match w with
    | .Avx2 _ => htableOf (avx2Block h.bv)
    | .Avx512 _ => htableOf (avx512Block h.bv), w⟩

theorem table_block (blocks : Fin 16 → BitVec 128) (i : Fin 16) :
    decodeKeyBlock (htableOf blocks).val[i] = blocks i := by
  change decodeKeyBlock (htableOf blocks).val[i.val] = blocks i
  simp only [htableOf, Std.Array.make_val, List.getElem_ofFn, decode_store]

private theorem read_halves (m : Mem) (a : Addr) :
    m.readW a 128 = m.readW (a + 8) 64 ++ m.readW a 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Mem.readW, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  rw [getLsbD_read _ _ _ _ (by omega)]
  by_cases h : i < 64
  · simp only [h, ite_true, decide_true, Bool.true_and]
    rw [getLsbD_read _ _ _ _ (by omega)]
  · simp only [h, ite_false, show i - 64 < 64 by omega, decide_true, Bool.true_and]
    rw [getLsbD_read _ _ _ _ (by omega), BitVec.add_assoc]
    have ha : (8 : BitVec 64) + BitVec.ofNat 64 ((i - 64) / 8) = BitVec.ofNat 64 (i / 8) := by
      bv_omega
    rw [ha, show (i - 64) % 8 = i % 8 by omega]

/-- Both initializers read the Rust key words in their high-first order. -/
theorem key_of_words (s : Rind.X86_64.State) (h : BitVec 128)
    (hh : s.vg.mem.readW (s.vg.gpr .rsi) 64 = hi h)
    (hl : s.vg.mem.readW (s.vg.gpr .rsi + 8) 64 = lo h) : key s = h := by
  rw [key, read_halves, hh, hl, swap, lo_append, hi_append]
  exact (BitVec.eq_extractLsb'_append_extractLsb' h 64 (by decide)).symm

private theorem readW_block_eq {m : Mem} {p : Addr} {b : Std.Array U8 16#usize}
    (h : memoryBytes m p 16 = abi.bytes b) : m.readW p 128 = decodeKeyBlock b := by
  have hb := h.trans (abi.flatMap_u8 b.val)
  apply eq_of_byte_eq
  intro i hi
  rw [decodeKeyBlock, byte_leBytesToQuad32 _ hi, ← hb, getElem!_pos _ i (by simpa [memoryBytes] using hi)]
  simp only [memoryBytes, List.getElem_map, List.getElem_range]
  exact (congrArg (BitVec.extractLsb' (8 * i) 8) (BitVec.setWidth_eq (m.read p 16))).trans
    (Mem.extractLsb'_read m p hi)

private theorem htable_of_memory {m : Mem} {p : Addr} {blocks : Fin 16 → BitVec 128} {r : Htable}
    (hr : abi.bytes r = memoryBytes m p 256)
    (hbl : ∀ i : Fin 16, m.readW (p + BitVec.ofNat 64 (16 * i.val)) 128 = blocks i) :
    r = htableOf blocks := by
  apply Std.Array.ext
  simp only [htableOf, Std.Array.make_val]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  have hi : i < 16 := by simpa using h2
  have part : memoryBytes m (p + BitVec.ofNat 64 (16 * i)) 16 = abi.bytes r.val[i]! :=
    abi.part_held (k := 16) (fun x => by simp) hr.symm (by simpa using hi)
  rw [getElem!_pos r.val i h1] at part
  have eq := (readW_block_eq part).symm.trans (hbl ⟨i, hi⟩)
  rw [← eq, store_decode]

private theorem init_pre {table : Htable} {h : U128} {s : Rind.X86_64.State}
    {d : sysv.CallDesc Htable}
    (e : sysv.Entry d s)
    (hargs : d.args = [(.rdi, .refMut (abi.bytes table) 64),
      (.rsi, .ref (abi.bytes (Std.Array.make 2#usize
        [UScalar.cast .U64 (UScalar.mk (h.bv.ushiftRight 64) : U128), UScalar.cast .U64 h])))])
    (hret : d.ret = true) (hstack : d.stack = 0) :
    ⟨s.vg.gpr .rsi, 16⟩ ∈ s.vg.rd ∧ ⟨s.vg.gpr .rdi, 256⟩ ∈ s.vg.wr ∧
      (∀ c < 8, 256 ≤ (s.vg.gpr .rsp + BitVec.ofNat 64 c - s.vg.gpr .rdi).toNat) ∧
      key s = h.bv ∧ memoryBytes s.vg.mem (s.vg.gpr .rdi) 256 = abi.bytes table := by
  let words : Std.Array U64 2#usize := Std.Array.make 2#usize
    [UScalar.cast .U64 (UScalar.mk (h.bv.ushiftRight 64) : U128), UScalar.cast .U64 h]
  have hrsi := e.ref (r := .rsi) (b := abi.bytes words) (align := 1) (by rw [hargs]; simp [words])
  have hrdi := e.args (.rdi, .refMut (abi.bytes table) 64) (by rw [hargs]; simp)
  dsimp only [abi.Arg.At] at hrdi
  have hsz_t : (abi.bytes table).length = 256 := by simp
  have hsz_w : (abi.bytes words).length = 16 := by simp
  rw [hsz_w] at hrsi
  rw [hsz_t] at hrdi
  have hwr : ⟨s.vg.gpr .rdi, 256⟩ ∈ s.vg.wr := by
    rw [e.wr, hret, hargs]
    simp [abi.refMuts, hsz_t]
  have hdisj : (⟨s.vg.gpr .rdi, 256⟩ : Region).Disjoint ⟨s.vg.gpr .rsp, 8⟩ :=
    e.ret hret ⟨s.vg.gpr .rdi, 256⟩ (List.mem_append_right _ (by rw [hargs]; simp [abi.refMuts, hsz_t]))
  have hret' : ∀ c < 8, 256 ≤ (s.vg.gpr .rsp + BitVec.ofNat 64 c - s.vg.gpr .rdi).toNat := fun c hc => by
    have hnot := hdisj (s.vg.gpr .rsp + BitVec.ofNat 64 c)
    have hin : (⟨s.vg.gpr .rsp, 8⟩ : Region).Contains (s.vg.gpr .rsp + BitVec.ofNat 64 c) 1 := by
      simp only [Region.Contains, add_sub_cancel_left, BitVec.toNat_ofNat]
      omega
    have := mt (fun h => hnot h hin) (not_false)
    simp only [Region.Contains] at this
    omega
  have hw0 := abi.read_words hrsi.1 0 (by simp [words])
  have hw1 := abi.read_words hrsi.1 1 (by simp [words])
  have hh : s.vg.mem.readW (s.vg.gpr .rsi) 64 = hi h.bv := by
    change (s.vg.mem.read (s.vg.gpr .rsi) 8).setWidth 64 = hi h.bv
    rw [BitVec.setWidth_eq, show s.vg.gpr .rsi = s.vg.gpr .rsi + BitVec.ofNat 64 (8 * 0) by simp, hw0]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp [words, hi, BitVec.getLsbD_ushiftRight, hi']
  have hl : s.vg.mem.readW (s.vg.gpr .rsi + 8) 64 = lo h.bv := by
    change (s.vg.mem.read (s.vg.gpr .rsi + 8) 8).setWidth 64 = lo h.bv
    rw [BitVec.setWidth_eq, show (8 : Addr) = BitVec.ofNat 64 (8 * 1) by decide, hw1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp [words, lo, hi']
  exact ⟨hrsi.2.2, hwr, hret', key_of_words s h.bv hh hl, hrdi.1⟩

private theorem init_avx2_spec (h : U128) :
    init_avx2 (Std.Array.repeat 16#usize (Std.Array.repeat 16#usize 0#u8))
      (Std.Array.make 2#usize
        [UScalar.cast .U64 (UScalar.mk (h.bv.ushiftRight 64) : U128), UScalar.cast .U64 h]) ⦃ r =>
      r = htableOf (avx2Block h.bv) ⦄ := by
  let zeroTable : Htable := Std.Array.repeat 16#usize (Std.Array.repeat 16#usize 0#u8)
  let words : Std.Array U64 2#usize := Std.Array.make 2#usize
    [UScalar.cast .U64 (UScalar.mk (h.bv.ushiftRight 64) : U128), UScalar.cast .U64 h]
  refine sysv_x86_64_call.vaesinit (.vaesInitAvx2 zeroTable words) _ fun s e => ?_
  obtain ⟨hrd, hwr, hret, hk, htbl⟩ := init_pre e rfl rfl rfl
  obtain ⟨u, exec, post⟩ := gcm_init_avx2.correct s ⟨hrd, hwr, hret⟩
  refine ⟨_, u, exec, ?_, fun r hr => ?_⟩
  · refine sysv.Frame.of (changed := []) rfl ⟨rfl, rfl, rfl⟩ (fun g _ => congrFun post.gpr g) post.mxcsr fun y hy => ?_
    have hnot := hy ⟨s.vg.gpr .rdi, 256⟩ (List.mem_cons_of_mem _ (by simp [abi.refMuts]))
    simp only [Region.Contains] at hnot
    exact post.mem y (by omega)
  · have hr' : abi.bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) 256 := by
      simpa [abi.refMuts] using abi.contents_one hr
    refine htable_of_memory hr' fun i => ?_
    have hp (k : Nat) (hk' : k < 8) :
        u.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * k)) 128 = gcm_init_avx2.pw h.bv (8 - k) := by
      apply toPoly_inj
      rw [post.pow k hk', hk, pw_spec _ _ (by omega)]
    by_cases hi : i.val < 8
    · rw [avx2Block, ite_eq_left hi, hp _ hi]
    by_cases hj : i.val < 12
    · let j := 2 * (i.val - 8)
      have hj₀ : j < 8 := by omega
      have hj₁ : j + 1 < 8 := by omega
      have hk' (k : Nat) (hki : k < 8) : gcm_init_avx2.karaBlock k < 8 := by
        interval_cases k <;> decide
      have a0 : BitVec.ofNat 64 (16 * i.val) = BitVec.ofNat 64 (128 + 8 * j) := by congr 1; omega
      have a1 : BitVec.ofNat 64 (16 * i.val) + 8 = BitVec.ofNat 64 (128 + 8 * (j + 1)) := by bv_omega
      rw [avx2Block, ite_eq_right hi, ite_eq_left hj, read_halves, BitVec.add_assoc, a1, a0,
        post.kara _ hj₁, post.kara _ hj₀, hp _ (hk' _ hj₁), hp _ (hk' _ hj₀)]
      exact (BitVec.xor_append).symm
    · rw [avx2Block, ite_eq_right hi, ite_eq_right hj]
      have hm : u.vg.mem.read (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 16 =
          s.vg.mem.read (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 16 := by
        apply rind.x86_64.asm.read_congr
        intro offset hoffset
        apply post.mem
        have hi₁₆ := i.isLt
        bv_omega
      have hz : s.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 128 = 0 := by
        have part : memoryBytes s.vg.mem (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 16 =
            abi.bytes zeroTable.val[i.val]! :=
          abi.part_held (k := 16) (fun x => by simp) htbl (by simp [zeroTable])
        rw [readW_block_eq part]
        have heq : zeroTable.val[i.val]! = Std.Array.repeat 16#usize 0#u8 := by
          rw [getElem!_pos _ _ (by simp [zeroTable])]
          rcases i with ⟨i, hi_lt⟩
          interval_cases i <;> rfl
        rw [heq]
        decide
      unfold Mem.readW at hz ⊢
      rw [hm, hz]

private theorem init_avx512_spec (h : U128) :
    init_avx512 (Std.Array.repeat 16#usize (Std.Array.repeat 16#usize 0#u8))
      (Std.Array.make 2#usize
        [UScalar.cast .U64 (UScalar.mk (h.bv.ushiftRight 64) : U128), UScalar.cast .U64 h]) ⦃ r =>
      r = htableOf (avx512Block h.bv) ⦄ := by
  let zeroTable : Htable := Std.Array.repeat 16#usize (Std.Array.repeat 16#usize 0#u8)
  let words : Std.Array U64 2#usize := Std.Array.make 2#usize
    [UScalar.cast .U64 (UScalar.mk (h.bv.ushiftRight 64) : U128), UScalar.cast .U64 h]
  refine sysv_x86_64_call.vaesinit (.vaesInitAvx512 zeroTable words) _ fun s e => ?_
  obtain ⟨hrd, hwr, hret, hk, -⟩ := init_pre e rfl rfl rfl
  obtain ⟨u, exec, post⟩ := gcm_init_avx512.correct s ⟨hrd, hwr, hret⟩
  refine ⟨_, u, exec, ?_, fun r hr => ?_⟩
  · refine sysv.Frame.of (changed := [.rax, .r8]) rfl ⟨rfl, rfl, rfl⟩
      (fun g hg => post.gpr g (fun e => hg (by simp [e])) (fun e => hg (by simp [e]))) post.mxcsr fun y hy => ?_
    have hnot := hy ⟨s.vg.gpr .rdi, 256⟩ (List.mem_cons_of_mem _ (by simp [abi.refMuts]))
    simp only [Region.Contains] at hnot
    exact post.mem y (by omega)
  · have hr' : abi.bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) 256 := by
      simpa [abi.refMuts] using abi.contents_one hr
    refine htable_of_memory hr' fun i => ?_
    apply toPoly_inj
    change _ = toPoly (gcm_init_avx512.pz h.bv (16 - i.val))
    rw [post.pow _ i.isLt, hk, gcm_init_avx512.pz_spec _ _ (by have := i.isLt; omega)]

private theorem ok_of_spec_eq {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases m with
  | ret v => rw [(WP.spec_ok v).mp h]
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem vaes_new_eq (h : U128) (w : Width) :
    VaesKernel.new h w = ok (initialized h w) := by
  have h64 : (64#i32).val ≥ 0 := by decide
  have t64 : (64#i32).toNat = 64 := by decide
  cases w with
  | Avx2 t =>
    simp only [VaesKernel.new, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, h64,
      ite_true, t64, UScalar.shiftRight, lift, UScalarTy.numBits, show 64 < 128 by decide, bind_ok,
      ok_of_spec_eq (init_avx2_spec h), initialized]
  | Avx512 t =>
    simp only [VaesKernel.new, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, h64,
      ite_true, t64, UScalar.shiftRight, lift, UScalarTy.numBits, show 64 < 128 by decide, bind_ok,
      ok_of_spec_eq (init_avx512_spec h), initialized]

/-- The AVX2 initializer produces every block of the translated table. -/
theorem avx2_init_refines (s : Rind.X86_64.State) (h : U128)
    (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (pre : gcm_init_avx2.Pre s) (hk : key s = h.bv)
    (hz : ∀ i : Fin 16, 12 ≤ i.val →
      s.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 128 = 0) :
    ∃ trace out, Exec Rind.X86_64.isa Rind.X86_64.GcmInitAvx2.prog s trace out ∧
      ∀ i : Fin 16, out.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 128 =
        decodeKeyBlock (initialized h (.Avx2 t)).htable.val[i] := by
  obtain ⟨trace, out, e, post⟩ := gcm_init_avx2.gcm_init_vpclmulqdq_avx2_correct.1 s pre
  refine ⟨trace, out, e, ?_⟩
  have hp (i : Nat) (hi : i < 8) :
      out.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i)) 128 =
        gcm_init_avx2.pw h.bv (8 - i) := by
    apply toPoly_inj
    rw [post.pow _ hi, hk, pw_spec _ _ (by omega)]
  intro i
  simp only [initialized, table_block]
  by_cases hi : i.val < 8
  · rw [avx2Block, ite_eq_left hi, hp _ hi]
  by_cases hj : i.val < 12
  · let j := 2 * (i.val - 8)
    have hj₀ : j < 8 := by omega
    have hj₁ : j + 1 < 8 := by omega
    have hk' (k : Nat) (hki : k < 8) : gcm_init_avx2.karaBlock k < 8 := by
      interval_cases k <;> decide
    have a0 : BitVec.ofNat 64 (16 * i.val) = BitVec.ofNat 64 (128 + 8 * j) := by
      congr 1
      omega
    have a1 : BitVec.ofNat 64 (16 * i.val) + 8 = BitVec.ofNat 64 (128 + 8 * (j + 1)) := by
      bv_omega
    rw [avx2Block, ite_eq_right hi, ite_eq_left hj, read_halves, BitVec.add_assoc, a1, a0,
      post.kara _ hj₁, post.kara _ hj₀, hp _ (hk' _ hj₁), hp _ (hk' _ hj₀)]
    exact (BitVec.xor_append).symm
  · rw [avx2Block, ite_eq_right hi, ite_eq_right hj, ← hz i (by omega)]
    have hm : out.vg.mem.read (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 16 =
        s.vg.mem.read (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 16 := by
      apply rind.x86_64.asm.read_congr
      intro offset hoffset
      apply post.mem
      have hi₁₆ := i.isLt
      bv_omega
    unfold Mem.readW
    rw [hm]

/-- The AVX-512 initializer produces every block of the translated table. -/
theorem avx512_init_refines (s : Rind.X86_64.State) (h : U128)
    (t : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (pre : gcm_init_avx512.Pre s) (hk : key s = h.bv) :
    ∃ trace out, Exec Rind.X86_64.isa Rind.X86_64.GcmInitAvx512.prog s trace out ∧
      ∀ i : Fin 16, out.vg.mem.readW (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * i.val)) 128 =
        decodeKeyBlock (initialized h (.Avx512 t)).htable.val[i] := by
  obtain ⟨trace, out, e, post⟩ := gcm_init_avx512.gcm_init_vpclmulqdq_avx512_correct.1 s pre
  refine ⟨trace, out, e, ?_⟩
  intro i
  simp only [initialized, table_block]
  apply toPoly_inj
  change _ = toPoly (gcm_init_avx512.pz h.bv (16 - i.val))
  rw [post.pow _ i.isLt, hk, gcm_init_avx512.pz_spec _ _ (by have := i.isLt; omega)]

local notation "P" => Polynomial (ZMod 2)

/-- The modeled AVX-512 lanes decode exactly the translated byte-array view. -/
theorem decoded_powers_eq (v : VaesKernel) :
    v.decodedPowers = (do
      let a ← v.powers
      ok (Std.Array.make 16#usize (a.val.map decodeKeyBlock) (by simp))) := by
  rw [VaesKernel.powers, bind_ok]
  simp [VaesKernel.decodedPowers, decodeKeyBlock, loadBytes, Std.Array.make_val, List.flatMap]
  apply Std.Array.ext
  simp only [Std.Array.make_val]
  have h (l : List (Std.Array U8 16#usize)) :
      (List.map (fun a : Std.Array U8 16#usize =>
        List.map (fun b : List U8 => leBytesToQuad32 (List.map (fun x => x.bv) b)) [↑a]) l).flatten =
        List.map decodeKeyBlock l := by
    induction l with
    | nil => simp [List.flatten]
    | cons a l ih =>
      simp only [List.map, List.flatten, List.cons_append]
      have ih' :
          (List.map (fun a : Std.Array U8 16#usize =>
            [leBytesToQuad32 (List.map (fun x : U8 => x.bv) (↑a : List U8))]) l).flatten =
            List.map decodeKeyBlock l := by
        simpa [decodeKeyBlock] using ih
      rw [ih']
      simp [decodeKeyBlock]
  exact h v.htable.val

/-- The AVX-512 table, as `VaesKernel::powers` views it, holds H^16 down
to H. -/
theorem avx512_powers (h : U128) (t : low.x86_64.cpu.HaveAvx512ForAesGcm) :
    ∃ s, VaesKernel.decodedPowers (initialized h (.Avx512 t)) = ok s ∧ s.val.length = 16 ∧ ∀ i < 16,
      toPoly s.val[i]! = shiftKey1 128 gf128ModulusLowTerms (gPower (toPoly h.bv) (16 - i)) := by
  rw [decoded_powers_eq, VaesKernel.powers, bind_ok]
  refine ⟨_, rfl, by simp [Std.Array.make_val], ?_⟩
  intro i hi
  simp only [initialized, htableOf, Std.Array.make_val]
  rw [getElem!_pos _ i (by simp; omega), List.getElem_map, List.getElem_ofFn, decode_store]
  exact gcm_init_avx512.pz_spec _ _ (by omega)

/-- Either initializer's table holds H^8 down to H where the PCLMULQDQ path
reads them. -/
theorem low_powers_tableFor (h : U128) (w : Width) :
    TableFor (toPoly h.bv) (initialized h w).lowPowers := by
  intro i hi
  rw [VaesKernel.lowPowers, Std.Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]
  cases w with
  | Avx2 t =>
    simp only [initialized, table_block]
    rw [avx2Block, ite_eq_left (show 7 - i < 8 by omega)]
    show toPoly (gcm_init_avx2.pw h.bv (8 - (7 - i))) = _
    rw [show 8 - (7 - i) = i + 1 by omega]
    exact pw_spec h.bv (i + 1) (by omega)
  | Avx512 t =>
    simp only [initialized, table_block, avx512Block]
    rw [show 16 - (8 + (7 - i)) = i + 1 by omega]
    exact gcm_init_avx512.pz_spec _ _ (by omega)

/-- The AVX-512 constructor's one table supplies all sixteen powers, and its
last eight are the PCLMULQDQ powers rind's fallback paths read. -/
theorem avx512_new_tables (h : U128) (token : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (zen5 : Bool) (vg : Option low.x86_64.aes_gcm_vg.LazyVgKey)
    (hzen : low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5 token = ok zen5)
    (hvg : (if zen5 then do
      let vg ← low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere token
      let cell ← low.x86_64.aes_gcm_vg.LazyVgKey.with vg
      ok (some cell) else ok none) = ok vg) :
    ∃ t, low.x86_64.ghash.GhashTableAvx512.new h token = ok t ∧
      Avx512Powers (toPoly h.bv) t ∧ TableFor (toPoly h.bv) t.vaes.lowPowers ∧
      t.zen5 = zen5 ∧ t.vg = vg ∧ t.vaes = initialized h (.Avx512 token) := by
  obtain ⟨s, hp, hs⟩ := avx512_powers h token
  refine ⟨{ vaes := initialized h (.Avx512 token), vg, zen5, token }, ?_, ⟨s, hp, hs⟩,
    low_powers_tableFor h (.Avx512 token), rfl, rfl, rfl⟩
  simp only [low.x86_64.ghash.GhashTableAvx512.new, VaesKernel.avx512, vaes_new_eq, bind_ok, hzen]
  cases zen5
  · simp only [Bool.false_eq_true, ↓reduceIte, Std.Result.ok.injEq] at hvg ⊢
    rw [← hvg]
  · simp only [↓reduceIte] at hvg ⊢
    cases hv : low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere token with
    | ret v =>
      simp only [hv, bind_ok] at hvg ⊢
      cases hc : low.x86_64.aes_gcm_vg.LazyVgKey.with v with
      | ret cell =>
        simp only [hc, bind_ok, Std.Result.ok.injEq] at hvg ⊢
        rw [← hvg]
      | vis e k => simp [hc] at hvg
      | div => simp [hc] at hvg
    | vis e k => simp [hv] at hvg
    | div => simp [hv] at hvg

/-- The AVX2 constructor supplies the PCLMULQDQ powers and the key layout
Vale requires for short opens. -/
theorem avx2_new_tables (h : U128) (hw : low.x86_64.cpu.HaveAesHardware)
    (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm) (movbe : low.x86_64.cpu.HaveAvxMovbeForAesGcm)
    (hhw : low.x86_64.cpu.HaveAesHardware.check = ok (some hw))
    (h512 : low.x86_64.cpu.HaveAvx512ForAesGcm.check = ok none)
    (h2 : low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = ok (some token))
    (hm : low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe token = ok movbe) :
    ∃ v, low.x86_64.ghash.GhashTable.new h = ok (.VaesAvx2 (initialized h (.Avx2 token)) v) ∧
      TableFor (toPoly h.bv) (initialized h (.Avx2 token)).lowPowers ∧ hkeysReqsPub (v.hkeys.val.map decodeKeyBlock) h.bv := by
  have htable := low_powers_tableFor h (.Avx2 token)
  have he := tableFor_eq h.bv _ htable
  let v : low.x86_64.aes_gcm_avx.AvxKernel :=
    { hkeys := Std.Array.make 8#usize ((valeHkeys h.bv (ghashPowers h.bv)).map storeBytes) (by simp [valeHkeys]), token := movbe }
  have hv : low.x86_64.aes_gcm_avx.AvxKernel.new (initialized h (.Avx2 token)).lowPowers h movbe = ok v := by
    rw [he, kernel_new_clmulPowers]
  refine ⟨v, ?_, htable, by simpa only [v, Std.Array.make_val, decode_stored] using valeHkeys_spec h.bv⟩
  simp only [low.x86_64.ghash.GhashTable.new, hhw, h512, h2, VaesKernel.avx2, vaes_new_eq, low_powers_eq, hm,
    bind_ok, hv]

end rind.x86_64
