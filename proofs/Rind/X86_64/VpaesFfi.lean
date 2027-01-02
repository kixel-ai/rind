module
public import Rind.X86_64.VpaesCbc
public import Rind.X86_64.ValeAesGcm
public import Rind.X86_64.Abi.Vpaes
public import Rind.X86_64.VpaesLayout
public import Rind.X86_64.SysVProof
import Rind.ValeBytes
import Rind.GcmSpec
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.aes
open rind.x86_64.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes Rind.X86_64.Ssse3

structure Schedule where
  rounds : BitVec 32
  row : Nat → Quad32
  deriving Inhabited

def raw (kw : List (BitVec 32)) (i : Nat) :=
  mkfour kw[i]! kw[i+1]! kw[i+2]! kw[i+3]!

/-- VpaesKey.rounds and consecutive four-word loads from rd_key. -/
def forward (k : VpaesKey) : Schedule :=
  ⟨k.rounds.bv, fun i => raw (k.rd_key.val.map (·.bv)) (4 * i)⟩

/-- VpaesDecKey.rounds and consecutive four-word loads from rd_key. -/
def inverse (k : VpaesDecKey) : Schedule :=
  ⟨k.rounds.bv, fun i => raw (k.rd_key.val.map (·.bv)) (4 * i)⟩

def Holds (s : Schedule) (a : Algorithm) (keys : Nat → Quad32) :=
  s.rounds = BitVec.ofNat 32 (nr a - 1) ∧ ∀ i ≤ nr a, s.row i = keys i

def KeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesKey) :=
  Holds (forward k) a (encKey a kw)

def DecKeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesDecKey) :=
  Holds (inverse k) a (decKey a kw)

abbrev Block := Std.Array U8 16#usize

def batch (a : Algorithm) (kw : List (BitVec 32)) (iv : Block) (blocks : Slice Block)
    (s : State) (p : Stack) (ptr : VG.Addr) : Mode :=
  ⟨⟨s, p, a, kw, ptr⟩, blocks.length, fun i => loadBytes blocks.val[i]!.val, loadBytes iv.val⟩

/-! ## Shared memory and frame helpers for `SysV` `CallDesc` bridges -/

theorem readW_128_of_bytes {m : VG.Mem} {p : VG.Addr} {bs : List (BitVec 8)}
    (h : memoryBytes m p 16 = bs) : m.readW p 128 = leBytesToQuad32 bs := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_leBytesToQuad32 _ hi, ← h, getElem!_pos _ i (by simpa [memoryBytes] using hi)]
  simp only [memoryBytes, List.getElem_map, List.getElem_range]
  exact (congrArg (BitVec.extractLsb' (8 * i) 8) (BitVec.setWidth_eq (m.read p 16))).trans
    (VG.Mem.extractLsb'_read m p hi)

theorem readW_128_of_block {m : VG.Mem} {p : VG.Addr} {b : Block}
    (h : memoryBytes m p 16 = abi.bytes b) : m.readW p 128 = loadBytes b.val :=
  readW_128_of_bytes (h.trans (abi.flatMap_u8 b.val))

theorem readW_32_of_u32 {m : VG.Mem} {p : VG.Addr} {w : U32}
    (h : memoryBytes m p 4 = abi.bytes w) : m.readW p 32 = w.bv := by
  have h1 := abi.read_le (k := 4) (by decide) (ws := [w.bv]) (by simpa [abi.le, abi.bytes] using h) 0 (by simp)
  simpa [VG.Mem.readW] using h1

private theorem readW_128_halves (m : VG.Mem) (p : VG.Addr) :
    m.readW p 128 = m.read (p + 8) 8 ++ m.read p 8 := by
  apply eq_of_byte_eq
  intro i hi
  have hl : byte (m.readW p 128) i = m (p + BitVec.ofNat 64 i) :=
    (congrArg (BitVec.extractLsb' (8 * i) 8) (BitVec.setWidth_eq (m.read p 16))).trans
      (VG.Mem.extractLsb'_read m p hi)
  rw [hl]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  by_cases hlt : i < 8
  · rw [ite_eq_left (by omega)]
    have hb := congrArg (·.getLsbD j) (VG.Mem.extractLsb'_read m p hlt)
    simpa [BitVec.getLsbD_extractLsb', hj] using hb.symm
  · rw [ite_eq_right (by omega)]
    have hhi : i - 8 < 8 := by omega
    have hb := congrArg (·.getLsbD j) (VG.Mem.extractLsb'_read m (p + 8) hhi)
    have haddr : p + 8 + BitVec.ofNat 64 (i - 8) = p + BitVec.ofNat 64 i := by bv_omega
    rw [haddr] at hb
    simpa [BitVec.getLsbD_extractLsb', hj, show 8 * i + j - 64 = 8 * (i - 8) + j by omega] using hb.symm

private theorem readW_128_mkfour (m : VG.Mem) (p : VG.Addr) :
    m.readW p 128 = mkfour (m.read p 4) (m.read (p + 4) 4) (m.read (p + 8) 4) (m.read (p + 12) 4) := by
  apply eq_of_byte_eq
  intro i hi
  have hl : byte (m.readW p 128) i = m (p + BitVec.ofNat 64 i) :=
    (congrArg (BitVec.extractLsb' (8 * i) 8) (BitVec.setWidth_eq (m.read p 16))).trans
      (VG.Mem.extractLsb'_read m p hi)
  rw [hl, byte_mkfour _ _ _ _ hi]
  have getB (o : Nat) (b : VG.Addr) (hb : b = BitVec.ofNat 64 o) (k : Nat) (hk : k < 4) :
      wbyte (m.read (p + b) 4) k = m (p + BitVec.ofNat 64 (o + k)) := by
    rw [hb, wbyte, VG.Mem.extractLsb'_read m _ hk, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 (k : Nat) (hk : k < 4) : wbyte (m.read p 4) k = m (p + BitVec.ofNat 64 k) := by
    rw [wbyte, VG.Mem.extractLsb'_read m _ hk]
  by_cases a1 : i < 4
  · rw [ite_eq_left a1, h0 (i % 4) (by omega), show i % 4 = i by omega]
  by_cases a2 : i < 8
  · rw [ite_eq_right a1, ite_eq_left a2, getB 4 4 rfl (i % 4) (by omega), show 4 + i % 4 = i by omega]
  by_cases a3 : i < 12
  · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left a3, getB 8 8 rfl (i % 4) (by omega), show 8 + i % 4 = i by omega]
  · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, getB 12 12 rfl (i % 4) (by omega), show 12 + i % 4 = i by omega]

theorem tables_of_const {s : State}
    (held : memoryBytes s.vg.mem (s.vg.syms constsName) 832 = abi.le Vpaes.consts)
    (aligned : (s.vg.syms constsName).toNat % 64 = 0)
    (rd : ⟨s.vg.syms constsName, 832⟩ ∈ s.vg.rd) : Tables s := by
  have hclen : Vpaes.consts.length = 104 := rfl
  intro i hi
  refine ⟨?_, ⟨_, rd, ?_⟩, ?_⟩
  · simp only [shiftIndex, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 16 * i < 2 ^ 64), Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
    omega
  · simp only [VG.Region.Contains, shiftIndex, add_sub_cancel_left, BitVec.toNat_ofNat]
    omega
  · have h0 := abi.read_le (k := 8) (by decide) held (2 * i) (by rw [hclen]; omega)
    have h1 := abi.read_le (k := 8) (by decide) held (2 * i + 1) (by rw [hclen]; omega)
    rw [readW_128_halves, Vpaes.row, List.getD_eq_getElem _ _ (by rw [hclen]; omega),
      List.getD_eq_getElem _ _ (by rw [hclen]; omega)]
    have a0 : s.vg.syms constsName + shiftIndex i = s.vg.syms constsName + BitVec.ofNat 64 (8 * (2 * i)) := by
      rw [shiftIndex, show 16 * i = 8 * (2 * i) by omega]
    have a1 : s.vg.syms constsName + shiftIndex i + 8 = s.vg.syms constsName + BitVec.ofNat 64 (8 * (2 * i + 1)) := by
      simp [shiftIndex]; bv_omega
    rw [a1, a0, h1, h0]

theorem apart_of_disjoint {base : VG.Addr} {r : VG.Region}
    (h : (⟨base, 832⟩ : VG.Region).Disjoint r) : Apart base r := by
  intro i hi x hx hr
  apply h x _ hr
  simp only [VG.Region.Contains, shiftIndex] at hx ⊢
  have hsplit : x - base = (x - (base + BitVec.ofNat 64 (16 * i))) + BitVec.ofNat 64 (16 * i) := by bv_omega
  rw [hsplit, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem rd_key_row {m : VG.Mem} {p : VG.Addr} {a : Std.Array U32 60#usize}
    (h : memoryBytes m p 240 = abi.bytes a) {i : Nat} (hi : i < 15) :
    m.readW (p + shiftIndex i) 128 = raw (a.val.map (·.bv)) (4 * i) := by
  have hle := abi.read_le (k := 4) (by decide) (h.trans (abi.flatMap_le UScalar.bv a.val))
  have word (j : Nat) (hj : j < 60) : m.read (p + BitVec.ofNat 64 (4 * j)) 4 = (a.val.map (·.bv))[j]! := by
    have := hle j (by simp; omega)
    rw [getElem!_pos _ j (by simp; omega)]
    exact this
  rw [readW_128_mkfour, raw]
  have e0 : p + shiftIndex i = p + BitVec.ofNat 64 (4 * (4 * i)) := by
    rw [shiftIndex, show 16 * i = 4 * (4 * i) by omega]
  have e1 : p + shiftIndex i + 4 = p + BitVec.ofNat 64 (4 * (4 * i + 1)) := by simp [shiftIndex]; bv_omega
  have e2 : p + shiftIndex i + 8 = p + BitVec.ofNat 64 (4 * (4 * i + 2)) := by simp [shiftIndex]; bv_omega
  have e3 : p + shiftIndex i + 12 = p + BitVec.ofNat 64 (4 * (4 * i + 3)) := by simp [shiftIndex]; bv_omega
  rw [e3, e2, e1, e0, word _ (by omega), word _ (by omega), word _ (by omega), word _ (by omega)]

theorem key_mem_fields {m : VG.Mem} {p : VG.Addr} {rd_key : Std.Array U32 60#usize} {rounds : U32}
    (h : memoryBytes m p 244 = abi.bytes rd_key ++ abi.bytes rounds) :
    m.readW (p + 240) 32 = rounds.bv ∧
      ∀ i < 15, m.readW (p + shiftIndex i) 128 = raw (rd_key.val.map (·.bv)) (4 * i) := by
  have h0 : memoryBytes m p 240 = abi.bytes rd_key := by
    have hr := abi.range_held (o := 0) (k := 240) h (by decide)
    simpa [List.take_left' (show (abi.bytes rd_key).length = 240 by simp)] using hr
  have h1 : memoryBytes m (p + 240) 4 = abi.bytes rounds :=
    abi.rest_held (a := 240) (b := 4) h (by simp)
  exact ⟨readW_32_of_u32 h1, fun i hi => rd_key_row h0 hi⟩

theorem frame_of_saved {α : Type} [abi.Layout α] {d : sysv.CallDesc α} {s u : State} {p : Stack}
    {regs : List VG.Region}
    (hclob : d.clobbers = sysv.volatile) (hlow : d.low = true) (hhigh : d.high = true) (hmasks : d.masks = true)
    (hkeep : saved u = saved s) (hps : p.At s) (hpu : p.At u)
    (hframe : VG.Frame regs s.vg.mem u.vg.mem)
    (hsub : ∀ r ∈ regs, ∀ x, r.Contains x 1 → ∃ w ∈ d.owned s.vg.gpr (s.vg.gpr .rsp), w.Contains x 1) :
    sysv.Frame d s u := by
  refine sysv.Frame.of (changed := sysv.volatile) hclob ⟨hlow, hhigh, hmasks⟩ ?_
    (congrArg (fun z => z.vg.mxcsr) hkeep) ?_
  · intro r hr
    cases r
    all_goals first
      | exact absurd (by decide) hr
      | exact hpu.sp.trans hps.sp.symm
      | exact congrArg (fun z => z.vg.gpr .rbx) hkeep
      | exact congrArg (fun z => z.vg.gpr .rbp) hkeep
      | exact congrArg (fun z => z.vg.gpr .r12) hkeep
      | exact congrArg (fun z => z.vg.gpr .r13) hkeep
      | exact congrArg (fun z => z.vg.gpr .r14) hkeep
      | exact congrArg (fun z => z.vg.gpr .r15) hkeep
  · intro x hx
    apply hframe x
    intro r hr hc
    obtain ⟨w, hw, hcw⟩ := hsub r hr x hc
    exact hx w hw hcw

theorem rounds_mem {s : Schedule} {a : Algorithm} {keys : Nat → Quad32} (h : Holds s a keys) :
    s.rounds.toNat ∈ [9, 11, 13] := by
  have hr := congrArg BitVec.toNat h.1
  cases a <;> simp [nr] at hr ⊢ <;> omega

theorem cipher_valid {α : Type} [abi.Layout α] {d : sysv.CallDesc α} {s : State}
    {a : Algorithm} {kw : List (BitVec 32)} {rd_key : Std.Array U32 60#usize} {rounds : U32}
    {keyReg : VG.X86_64.Reg} {dec : Bool} {p : Stack}
    (e : sysv.Entry d s)
    (hkey : Holds ⟨rounds.bv, fun i => raw (rd_key.val.map (·.bv)) (4 * i)⟩ a
      (if dec then decKey a kw else encKey a kw))
    (harg : (keyReg, .ref (abi.bytes rd_key ++ abi.bytes rounds) 16) ∈ d.args)
    (hconst : (s.vg.syms constsName, .ref (abi.le Vpaes.consts) 64) ∈ d.constants s)
    (hstack : d.stack = 8) (hret : d.ret = false) (hlim : d.limit = some (2 ^ 64))
    (hp : p = ⟨s.vg.gpr .rsp, 0, abi.refMuts d.args s.vg.gpr⟩) :
    (Cipher.mk s p a kw (s.vg.gpr keyReg)).Valid dec := by
  subst hp
  have hlen_k : (abi.bytes rd_key ++ abi.bytes rounds).length = 244 := by simp
  have hlen_c : (abi.le Vpaes.consts).length = 832 := by rw [abi.le_length (k := 8)]; rfl
  have hk := e.ref harg
  rw [hlen_k] at hk
  have hc := e.const hconst
  rw [hlen_c] at hc
  obtain ⟨hrounds, hrows⟩ := key_mem_fields hk.1
  have hwr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: abi.refMuts d.args s.vg.gpr := by
    rw [e.wr, hret, hstack]; rfl
  have hown_eq : (Cipher.mk s ⟨s.vg.gpr .rsp, 0, abi.refMuts d.args s.vg.gpr⟩ a kw (s.vg.gpr keyReg)).changes =
      d.owned s.vg.gpr (s.vg.gpr .rsp) := by
    simp [Cipher.changes, Stack.slot, abi.Operands.owned, hstack]
  have hsf : (s.vg.syms constsName).toNat + 832 ≤ 2 ^ 64 :=
    Nat.le_of_lt (e.limit (2 ^ 64) hlim ⟨s.vg.syms constsName, 832⟩ (List.mem_append_left _ hc.2.2))
  have hkf : (s.vg.gpr keyReg).toNat + 244 ≤ 2 ^ 64 :=
    Nat.le_of_lt (e.limit (2 ^ 64) hlim ⟨s.vg.gpr keyReg, 244⟩ (List.mem_append_left _ hk.2.2))
  have hdisj_k : ∀ r ∈ d.owned s.vg.gpr (s.vg.gpr .rsp), (⟨s.vg.gpr keyReg, 244⟩ : VG.Region).Disjoint r :=
    e.shared _ (List.mem_filterMap.mpr ⟨_, harg, by simp [hlen_k]⟩)
  have hdisj_c : ∀ r ∈ d.owned s.vg.gpr (s.vg.gpr .rsp), (⟨s.vg.syms constsName, 832⟩ : VG.Region).Disjoint r :=
    e.constant _ (List.mem_filterMap.mpr ⟨_, hconst, by simp [hlen_c]⟩)
  refine {
    stack := ⟨⟨rfl, hwr⟩, hstack ▸ e.stack⟩
    tables := tables_of_const hc.1 hc.2.1 hc.2.2
    apart := fun r hr => apart_of_disjoint (hdisj_c r (hown_eq ▸ hr))
    staticFits := hsf
    keyFits := hkf
    count := ⟨_, hk.2.2, by simp [VG.Region.Contains]⟩
    rounds := hrounds.trans hkey.1
    separate := fun r hr x hx hxr => by
      apply hdisj_k r (hown_eq ▸ hr) x _ hxr
      simp only [VG.Region.Contains] at hx ⊢
      bv_omega
    keysAt := fun i hi => by
      have hi15 : i < 15 := by cases a <;> simp [nr] at hi ⊢ <;> omega
      refine ⟨⟨⟨_, hk.2.2, ?_⟩, (hrows i hi15).trans (hkey.2 i hi)⟩, fun r hr x hx hxr => ?_⟩
      · simp only [VG.Region.Contains, Cipher.atKey, shiftIndex, add_sub_cancel_left, BitVec.toNat_ofNat]
        omega
      · apply hdisj_k r (hown_eq ▸ hr) x _ hxr
        simp only [VG.Region.Contains, Cipher.atKey, shiftIndex] at hx ⊢
        have hsplit : x - s.vg.gpr keyReg = (x - (s.vg.gpr keyReg + BitVec.ofNat 64 (16 * i))) +
            BitVec.ofNat 64 (16 * i) := by bv_omega
        rw [hsplit, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega }

/-! ## Key setup -/

private theorem raw_of_key_bytes {m : VG.Mem} {p : VG.Addr} {key : Slice U8} {n : Nat}
    (h : memoryBytes m p n = abi.bytes key) (hn : n = key.length) {j : Nat} (hj : 4 * j + 16 ≤ key.length) :
    m.readW (p + BitVec.ofNat 64 (4 * j)) 128 = raw (seqNat8ToSeqNat32LE (bvs key.val)) j := by
  have hpart : memoryBytes m (p + BitVec.ofNat 64 (4 * j)) 16 = (abi.bytes key |>.drop (4 * j)).take 16 :=
    abi.range_held h (by omega)
  rw [readW_128_of_bytes hpart, raw]
  have hb : abi.bytes key = bvs key.val := abi.flatMap_u8 key.val
  have hlen : (bvs key.val).length = key.val.length := by simp [bvs]
  rw [Slice.length] at hj
  have hword (k : Nat) (hk : 4 * k + 4 ≤ (bvs key.val).length) (t : Nat) (ht : t < 4) :
      wbyte (seqNat8ToSeqNat32LE (bvs key.val))[k]! t = (bvs key.val)[4 * k + t]! := by
    rw [seqNat8ToSeqNat32LE, exec.packLE_eq, getElem!_range_map _ (by omega), wbyte, byte_word _ ht,
      getElem!_pos _ _ (by simp [List.length_take, List.length_drop]; omega), List.getElem_take, List.getElem_drop,
      getElem!_pos _ _ (by omega)]
  apply eq_of_byte_eq
  intro i hi
  rw [byte_leBytesToQuad32 _ hi, byte_mkfour _ _ _ _ hi, hb]
  have htake : (((bvs key.val).drop (4 * j)).take 16)[i]! = (bvs key.val)[4 * j + i]! := by
    rw [getElem!_pos _ _ (by simp [List.length_take, List.length_drop, hlen]; omega), List.getElem_take, List.getElem_drop,
      getElem!_pos _ _ (by omega)]
  rw [htake]
  by_cases a1 : i < 4
  · rw [ite_eq_left a1, hword j (by omega) (i % 4) (by omega)]; congr 1; omega
  by_cases a2 : i < 8
  · rw [ite_eq_right a1, ite_eq_left a2, hword (j + 1) (by omega) (i % 4) (by omega)]; congr 1; omega
  by_cases a3 : i < 12
  · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left a3, hword (j + 2) (by omega) (i % 4) (by omega)]; congr 1; omega
  · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, hword (j + 3) (by omega) (i % 4) (by omega)]; congr 1; omega

private theorem setup {K : Type} [abi.Layout K] {rust : Result (I32 × K)} {view : K → Schedule}
    {prog : VG.Prog isa} {a : Algorithm} {key : Slice U8} {initOut : K} {d : sysv.CallDesc K}
    (link : VpaesLinked (d.callWith rust prog fun out (r : I32) => (r, out)))
    (hargs : d.args = [(.rdi, .ref (abi.bytes key)), (.rsi, .imm32 (bits a)), (.rdx, .refMut (abi.bytes initOut) 16)])
    (hconst : ∀ s : State, (s.vg.syms constsName, .ref (abi.le Vpaes.consts) 64) ∈ d.constants s)
    (hsizeOut : (abi.bytes initOut).length = 244)
    (hclob : d.clobbers = sysv.volatile) (hlow : d.low = true) (hhigh : d.high = true) (hmasks : d.masks = true)
    (hstack : d.stack = 16) (hret : d.ret = false)
    (hk : key.length = 4 * nk a)
    (readOut : ∀ (m : VG.Mem) (p : VG.Addr) (out : K), memoryBytes m p 244 = abi.bytes out →
      (view out).rounds = m.readW (p + 240) 32 ∧
      ∀ i < 15, (view out).row i = m.readW (p + shiftIndex i) 128)
    (keys : Algorithm → List (BitVec 32) → Nat → Quad32)
    (spec : ∀ {c : KeyCall}, c.Valid → VG.WP isa prog c.start (c.Result (keys c.alg c.key))) :
    rust ⦃ r => r.1 = 0#i32 ∧ Holds (view r.2) a (keys a (seqNat8ToSeqNat32LE (bvs key.val))) ⦄ := by
  refine sysv_x86_64_call.vpaes link _ fun s e => ?_
  have hrdi := e.ref (r := .rdi) (b := abi.bytes key) (align := 1) (by rw [hargs]; simp)
  have hrsi : (s.vg.gpr .rsi).setWidth 32 = bits a := e.args (.rsi, .imm32 (bits a)) (by rw [hargs]; simp)
  have hc := e.const (hconst s)
  have hlen_c : (abi.le Vpaes.consts).length = 832 := by rw [abi.le_length (k := 8)]; rfl
  rw [hlen_c] at hc
  have hlen_k : (abi.bytes key).length = key.length := by simp [Slice.length]
  rw [hlen_k] at hrdi
  have hmuts : abi.refMuts d.args s.vg.gpr = [⟨s.vg.gpr .rdx, 244⟩] := by
    rw [hargs]; simp [abi.refMuts, hsizeOut]
  have hwr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: [⟨s.vg.gpr .rdx, 244⟩] := by
    rw [e.wr, hret, hstack, hmuts]; rfl
  let p : Stack := ⟨s.vg.gpr .rsp, 0, [⟨s.vg.gpr .rdx, 244⟩]⟩
  let c : KeyCall := ⟨s, p, a, seqNat8ToSeqNat32LE (bvs key.val)⟩
  have hroom : s.lo.toNat + 16 ≤ (s.vg.gpr .rsp).toNat := hstack ▸ e.stack
  have hown_sub : ∀ r ∈ c.changes, ∀ x, r.Contains x 1 →
      ∃ w ∈ d.owned s.vg.gpr (s.vg.gpr .rsp), w.Contains x 1 := by
    intro r hr x hx
    rw [abi.Operands.owned, hstack, hmuts]
    simp only [KeyCall.changes, KeyCall.count, KeyCall.array, KeyCall.out, Stack.slot, Stack.down, p, c,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine ⟨⟨s.vg.gpr .rdx, 244⟩, by simp, ?_⟩
      simp only [VG.Region.Contains] at hx ⊢
      bv_omega
    · refine ⟨⟨s.vg.gpr .rsp - 16, 16⟩, by simp, ?_⟩
      simp only [VG.Region.Contains] at hx ⊢
      bv_omega
    · refine ⟨⟨s.vg.gpr .rsp - 16, 16⟩, by simp, ?_⟩
      simp only [VG.Region.Contains] at hx ⊢
      bv_omega
    · refine ⟨⟨s.vg.gpr .rdx, 244⟩, by simp, ?_⟩
      simp only [VG.Region.Contains] at hx ⊢
      omega
  have hdisj_own : (⟨s.vg.gpr .rsp - 16, 16⟩ : VG.Region).Disjoint ⟨s.vg.gpr .rdx, 244⟩ := by
    have ho := e.owned
    rw [abi.Operands.owned, hstack, hmuts] at ho
    exact (List.pairwise_cons.mp ho).1 _ List.mem_cons_self
  have hdisj_c : ∀ r ∈ c.changes, (⟨s.vg.syms constsName, 832⟩ : VG.Region).Disjoint r := fun r hr x hcx hrx => by
    obtain ⟨w, hw, hwx⟩ := hown_sub r hr x hrx
    exact e.constant _ (List.mem_filterMap.mpr ⟨_, hconst s, by simp [hlen_c]⟩) w hw x hcx hwx
  have hdisj_k : ∀ r ∈ c.changes, (⟨s.vg.gpr .rdi, key.length⟩ : VG.Region).Disjoint r := fun r hr x hkx hrx => by
    obtain ⟨w, hw, hwx⟩ := hown_sub r hr x hrx
    exact e.shared _ (List.mem_filterMap.mpr ⟨(.rdi, .ref (abi.bytes key)), by rw [hargs]; simp, by simp [hlen_k]⟩)
      w hw x hkx hwx
  have hnk : nk a ≤ 8 := by cases a <;> decide
  have mkSrc (j : Nat) (hj : 4 * j + 16 ≤ key.length) :
      Source c.start c.changes (s.vg.gpr .rdi + BitVec.ofNat 64 (4 * j)) (raw c.key j) := by
    refine ⟨⟨⟨_, hrdi.2.2, ?_⟩, raw_of_key_bytes hrdi.1 rfl hj⟩, fun r hr x hx hrx => ?_⟩
    · simp only [VG.Region.Contains, add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    · apply hdisj_k r hr x _ hrx
      simp only [VG.Region.Contains] at hx ⊢
      have hsplit : x - s.vg.gpr .rdi = (x - (s.vg.gpr .rdi + BitVec.ofNat 64 (4 * j))) + BitVec.ofNat 64 (4 * j) := by
        bv_omega
      rw [hsplit, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hlayout : c.Layout := {
    stack := ⟨rfl, hwr⟩
    room := hroom
    size := hrsi
    array := ⟨244, by decide, List.mem_cons_self⟩
    count := ⟨⟨s.vg.gpr .rdx, 244⟩, List.mem_cons_self, by simp [VG.Region.Contains, KeyCall.out, c]⟩
    sep := fun r hr slot hs x hrx hsx => by
      have hrx' : (⟨s.vg.gpr .rdx, 244⟩ : VG.Region).Contains x 1 := by
        simp only [KeyCall.count, KeyCall.array, KeyCall.out, c, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · simp only [VG.Region.Contains] at hrx ⊢
          bv_omega
        · simp only [VG.Region.Contains] at hrx ⊢
          omega
      have hsx' : (⟨s.vg.gpr .rsp - 16, 16⟩ : VG.Region).Contains x 1 := by
        simp only [Stack.slot, Stack.down, p, c, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · simp only [VG.Region.Contains] at hsx ⊢
          bv_omega
        · simp only [VG.Region.Contains] at hsx ⊢
          bv_omega
      exact hdisj_own x hsx' hrx'
    tables := tables_of_const hc.1 hc.2.1 hc.2.2
    apart := fun r hr => apart_of_disjoint (hdisj_c r hr) }
  have hvalid : c.Valid := by
    have first : roundKey a c.key 0 = raw c.key 0 := by
      cases a <;> simp (disch := decide) only [roundKey, raw, keyWord_key]
    refine ⟨hlayout, ⟨?_, ?_, ?_⟩⟩
    · rw [first]
      simpa using mkSrc 0 (by rw [hk]; cases a <;> decide)
    · intro ea
      subst ea
      have eq : window192 c.key 0 = raw c.key 2 := by
        simp (disch := decide) only [window192, rind.vale.key192, raw, (lane32_mkfour _ _ _ _).2.2.1,
          (lane32_mkfour _ _ _ _).2.2.2, keyWord_key]
      rw [eq]
      exact mkSrc 2 (by rw [hk]; decide)
    · intro ea
      subst ea
      have eq : roundKey .AES_256 c.key 1 = raw c.key 4 := by
        simp (disch := decide) only [roundKey, raw, keyWord_key]
      rw [eq]
      exact mkSrc 4 (by rw [hk]; decide)
  obtain ⟨t, u, run, hu⟩ := spec hvalid
  refine ⟨t, u, run, frame_of_saved hclob hlow hhigh hmasks hu.keep hlayout.stack hu.stack hu.frame hown_sub, ?_⟩
  rintro r ⟨out, ret, rfl⟩
  have ret' : memoryBytes u.vg.mem (s.vg.gpr .rdx) 244 = abi.bytes out := by
    unfold abi.Operands.Returned at ret
    rw [hmuts] at ret
    exact (abi.contents_one ret).symm
  obtain ⟨hcnt, hrows⟩ := readOut u.vg.mem (s.vg.gpr .rdx) out ret'
  refine ⟨sysv.returned_i32.mpr (by simp [hu.ret]), hcnt.trans hu.count, fun i hi => ?_⟩
  have hi15 : i < 15 := by cases a <;> simp [nr] at hi ⊢ <;> omega
  exact (hrows i hi15).trans (hu.keysAt i hi)

private theorem key_bits_eq (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    key_bits key = ok ⟨bits a⟩ := by
  simp only [key_bits, Slice.len_val, hk]
  cases a <;> rfl

theorem new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (cpu : low.x86_64.cpu.HaveSsse3) :
    VpaesKey.new key cpu ⦃ k => KeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  have hlt : key.length < 2 ^ 63 := by rw [hk]; cases a <;> decide
  have hsize : key.length ∈ [16, 24, 32] := by rw [hk]; cases a <;> decide
  have hbits : (⟨bits a⟩ : U32).val = 8 * key.length := by rw [hk]; cases a <;> decide
  simp only [VpaesKey.new, key_bits_eq a key hk, bind_ok]
  let init : VpaesKey := ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩
  have hsetup : set_encrypt_key_asm key ⟨bits a⟩ init ⦃ r =>
      r.1 = 0#i32 ∧ KeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) r.2 ⦄ :=
    setup (.vpaesSetEncryptKey key ⟨bits a⟩ init hlt hsize hbits) rfl
      (fun _ => .head _)
      (by simp) rfl rfl rfl rfl rfl rfl hk
      (fun m p out h => (key_mem_fields h).imp Eq.symm (fun hr i hi => (hr i hi).symm))
      encKey @set_encrypt_key_spec
  apply WP.spec_bind hsetup
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  exact (WP.spec_ok k).mpr hs

theorem dec_new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (cpu : low.x86_64.cpu.HaveSsse3) :
    VpaesDecKey.new key cpu ⦃ k => DecKeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  have hlt : key.length < 2 ^ 63 := by rw [hk]; cases a <;> decide
  have hsize : key.length ∈ [16, 24, 32] := by rw [hk]; cases a <;> decide
  have hbits : (⟨bits a⟩ : U32).val = 8 * key.length := by rw [hk]; cases a <;> decide
  simp only [VpaesDecKey.new, key_bits_eq a key hk, bind_ok]
  let init : VpaesDecKey := ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩
  have hsetup : set_decrypt_key_asm key ⟨bits a⟩ init ⦃ r =>
      r.1 = 0#i32 ∧ DecKeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) r.2 ⦄ :=
    setup (.vpaesSetDecryptKey key ⟨bits a⟩ init hlt hsize hbits) rfl
      (fun _ => .head _)
      (by simp) rfl rfl rfl rfl rfl rfl hk
      (fun m p out h => (key_mem_fields h).imp Eq.symm (fun hr i hi => (hr i hi).symm))
      decKey @set_decrypt_key_spec
  apply WP.spec_bind hsetup
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0#i32 at hr
  apply WP.spec_bind (massert_spec _ hr)
  intro _ _
  exact (WP.spec_ok k).mpr hs

/-! ## Single-block encryption and decryption -/

private theorem store_load_block (b : Block) : storeBytes (loadBytes b.val) = b := by
  apply Std.Array.ext
  simp only [storeBytes, loadBytes, Std.Array.from_val]
  rw [leQuad32ToBytes_leBytesToQuad32' _ (by simp), List.map_map]
  conv_rhs => rw [← List.map_id b.val]
  rfl

theorem KeyIs.encrypt {a kw k} (h : KeyIs a kw k) (b : Block) :
    VpaesKey.encrypt_block k b ⦃ r => r = storeBytes (aesEncrypt a kw (loadBytes b.val)) ⦄ := by
  unfold VpaesKey.encrypt_block
  refine sysv_x86_64_call.vpaes (.vpaesEncrypt k b (Std.Array.repeat 16#usize 0#u8) (rounds_mem h)) _ fun s e => ?_
  have hvalid := cipher_valid (dec := false) (keyReg := .rdx) e h
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (.head _) rfl rfl rfl rfl
  have hblk := e.ref (r := .rdi) (b := abi.bytes b) (align := 1) (by simp)
  have hmuts : abi.refMuts [(.rdi, .ref (abi.bytes b)),
      (.rsi, .refMut (abi.bytes (Std.Array.repeat 16#usize 0#u8))),
      (.rdx, .ref (abi.bytes k) 16)] s.vg.gpr = [⟨s.vg.gpr .rsi, 16⟩] := by simp [abi.refMuts]
  have hc : (Cipher.mk s ⟨s.vg.gpr .rsp, 0, [⟨s.vg.gpr .rsi, 16⟩]⟩ a kw (s.vg.gpr .rdx)).Block false (loadBytes b.val) := {
    toValid := hmuts ▸ hvalid
    ptr := rfl
    src := by
      have hin : VG.InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16 :=
        ⟨_, List.mem_append_left _ (by simpa using hblk.2.2), VG.Region.contains_self _ _⟩
      rw [VG.X86_64.State.load128, ite_eq_left hin, readW_128_of_block (by simpa using hblk.1)]
    dst := ⟨_, List.mem_cons_self, VG.Region.contains_self _ _⟩ }
  obtain ⟨t, u, run, hu⟩ := encrypt_spec hc
  refine ⟨t, u, run, frame_of_saved rfl rfl rfl rfl hu.keep hc.stack.toAt hu.stack hu.frame ?_, fun r hr => ?_⟩
  · intro r' hr' x hx
    exact ⟨r', by simp [abi.Operands.owned, hmuts, Stack.slot] at hr' ⊢; exact hr', hx⟩
  · have hr' : memoryBytes u.vg.mem (s.vg.gpr .rsi) 16 = abi.bytes r :=
      (by simpa [abi.refMuts] using abi.contents_one hr : abi.bytes r = _).symm
    rw [← store_load_block r, ← readW_128_of_block hr', hu.value]

theorem DecKeyIs.decrypt {a kw k} (h : DecKeyIs a kw k) (b : Block) :
    VpaesDecKey.decrypt_block k b ⦃ r => r = storeBytes (aesDecrypt a kw (loadBytes b.val)) ⦄ := by
  unfold VpaesDecKey.decrypt_block
  refine sysv_x86_64_call.vpaes (.vpaesDecrypt k b (rounds_mem h)) _ fun s e => ?_
  have hvalid := cipher_valid (dec := true) (keyReg := .rdx) e h
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (.head _) rfl rfl rfl rfl
  have hsame : s.vg.gpr .rsi = s.vg.gpr .rdi := e.same (.rsi, .rdi) (by simp)
  have hblk := e.args (.rdi, .refMut (abi.bytes b)) (by simp)
  dsimp only [abi.Arg.At] at hblk
  have hmuts : abi.refMuts [(.rdi, .refMut (abi.bytes b)), (.rdx, .ref (abi.bytes k) 16)] s.vg.gpr =
      [⟨s.vg.gpr .rdi, 16⟩] := by simp [abi.refMuts]
  have hwr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: [⟨s.vg.gpr .rdi, 16⟩] := by
    rw [e.wr, hmuts]; rfl
  have hc : (Cipher.mk s ⟨s.vg.gpr .rsp, 0, [⟨s.vg.gpr .rdi, 16⟩]⟩ a kw (s.vg.gpr .rdx)).Block true (loadBytes b.val) := {
    toValid := hmuts ▸ hvalid
    ptr := rfl
    src := by
      have hin : VG.InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16 :=
        ⟨_, List.mem_append_right _ (by rw [hwr]; simp), VG.Region.contains_self _ _⟩
      rw [VG.X86_64.State.load128, ite_eq_left hin, readW_128_of_block (by simpa using hblk.1)]
    dst := ⟨_, List.mem_cons_self, by rw [hsame]; exact VG.Region.contains_self _ _⟩ }
  obtain ⟨t, u, run, hu⟩ := decrypt_spec hc
  refine ⟨t, u, run, frame_of_saved rfl rfl rfl rfl hu.keep hc.stack.toAt hu.stack hu.frame ?_, fun r hr => ?_⟩
  · intro r' hr' x hx
    exact ⟨r', by simp [abi.Operands.owned, hmuts, Stack.slot, hsame] at hr' ⊢; exact hr', hx⟩
  · have hr' : memoryBytes u.vg.mem (s.vg.gpr .rdi) 16 = abi.bytes r :=
      (by simpa [abi.refMuts] using abi.contents_one hr : abi.bytes r = _).symm
    rw [← store_load_block r, ← readW_128_of_block hr', ← hsame, hu.value]

end rind.x86_64.vpaes
