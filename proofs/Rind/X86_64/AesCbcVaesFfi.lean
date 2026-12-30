module
public import Rind.VgCurve25519
public import Rind.X86_64.AesCbcVaesCorrect
public import Rind.X86_64.Abi.VaesCbc
public import Rind.X86_64.Aes.Funs
import Rind.X86_64.SysVProof
import VerifiedGarbage.Proof.AesCbc.X86_64.Loop
@[expose] public section

namespace rind.x86_64
open rind.x86_64.aes

open Aeneas Aeneas.Std Result rind.spec VG
open VG.Proof.AesCbc.X86_64 (W R Iv Dp N ivR dataR scrR blks iv0)
open Rind.X86_64.AesCbcVaes (prog)

abbrev CbcBlocks := Slice (Std.Array U8 16#usize)

/-- The bytes of each block in the wrapper's uniquely borrowed slice. -/
def cbcBlockBytes (s : CbcBlocks) : List (List VG.Byte) := s.val.map fun b => bvs b.val

/-- The round count passed to assembly for each AES key size. -/
def vaesCbcRounds : low.x86_64.aes.HwDecKey → Nat
  | .Aes128 _ => 10
  | .Aes192 _ => 12
  | .Aes256 _ => 14

/-- The schedule prefix at the address passed to assembly. -/
def vaesCbcSchedule : low.x86_64.aes.HwDecKey → List VG.Byte
  | .Aes128 k => k.round_keys.val.flatMap fun b => bvs b.val
  | .Aes192 k => k.round_keys.val.flatMap fun b => bvs b.val
  | .Aes256 k => k.round_keys.val.flatMap fun b => bvs b.val

private theorem blocksAt_of_bytes {m : VG.Mem} {p : VG.Addr} {s : CbcBlocks}
    (h : memoryBytes m p (16 * s.length) = abi.bytes s) :
    VG.Spec.Cbc.blocksAt m p s.length = cbcBlockBytes s := by
  apply List.ext_getElem (by simp [VG.Spec.Cbc.blocksAt, cbcBlockBytes, Slice.length])
  intro i h1 h2
  simp only [VG.Spec.Cbc.blocksAt, cbcBlockBytes, List.getElem_map, List.getElem_range]
  have hi : i < s.val.length := by simpa [cbcBlockBytes] using h2
  have part := abi.part_held (k := 16) (fun x : Std.Array U8 16#usize => by simp) h hi
  rw [getElem!_pos s.val i hi] at part
  exact part.trans (abi.flatMap_u8 _)

private theorem vaes_decrypt_leaf {rust : Result (Std.Array U8 16#usize × CbcBlocks)}
    {schBytes : List (BitVec 8)} {rNat : Nat} {iv : Std.Array U8 16#usize} {blocks : CbcBlocks}
    {d : sysv.CallDesc (Std.Array U8 16#usize × CbcBlocks × Vector (BitVec 8) 2176)}
    (link : VaesCbcLinked (d.callWith rust prog fun out (_ : Unit) => (out.1, out.2.1)))
    (hargs : d.args = [(.rdi, .ref schBytes 16), (.rsi, .imm (BitVec.ofNat 64 rNat)),
      (.rdx, .refMut (abi.bytes iv)), (.rcx, .refMut (abi.bytes blocks)),
      (.r8, .imm (BitVec.ofNat 64 blocks.length)), (.r9, .out 2176 64)])
    (hclob : d.clobbers = sysv.volatile) (hlow : d.low = true) (hhigh : d.high = true) (hmasks : d.masks = true)
    (hret : d.ret = false) (hstack : d.stack = 0) (hlim : d.limit = some (2 ^ 64))
    (hschLen : schBytes.length = 244)
    (hn : 16 * blocks.length < 2 ^ 63)
    (key : List VG.Byte) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (hrNat : rNat = 10 ∨ rNat = 12 ∨ rNat = 14)
    (hr : rNat = VG.Spec.Aes.rounds (key.length / 4))
    (hpref : schBytes.take (16 * (rNat + 1)) = Rind.Spec.Cbc.invExpandKey rNat (VG.Spec.Aes.expandKey key)) :
    rust ⦃ r => cbcBlockBytes r.2 =
      VG.Spec.Cbc.decrypt (VG.Spec.Cbc.aesInv key) (spec.bvs iv.val) (cbcBlockBytes blocks) ⦄ := by
  refine sysv_x86_64_call.vaescbc link _ fun s e => ?_
  have hrdi := e.ref (r := .rdi) (b := schBytes) (align := 16) (by rw [hargs]; simp)
  have hrsi : s.vg.gpr .rsi = BitVec.ofNat 64 rNat := e.args (.rsi, .imm (BitVec.ofNat 64 rNat)) (by rw [hargs]; simp)
  have hrdx := e.args (.rdx, .refMut (abi.bytes iv)) (by rw [hargs]; simp)
  have hrcx := e.args (.rcx, .refMut (abi.bytes blocks)) (by rw [hargs]; simp)
  have hr8 : s.vg.gpr .r8 = BitVec.ofNat 64 blocks.length :=
    e.args (.r8, .imm (BitVec.ofNat 64 blocks.length)) (by rw [hargs]; simp)
  have hR : R s.vg = rNat := by
    change (s.vg.gpr .rsi).toNat = rNat
    rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN : N s.vg = blocks.length := by
    change (s.vg.gpr .r8).toNat = blocks.length
    rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmuts : abi.refMuts d.args s.vg.gpr = [ivR s.vg, dataR s.vg, scrR s.vg] := by
    rw [hargs]
    simp [abi.refMuts, ivR, dataR, scrR, Iv, Dp, VG.Proof.AesCbc.X86_64.S, hN, Slice.length]
  have hwr : s.vg.wr = [ivR s.vg, dataR s.vg, scrR s.vg] := by
    rw [e.wr, hret, hstack, hmuts]
    simp
  have hown := e.owned
  rw [abi.Operands.owned, hmuts] at hown
  simp only [List.pairwise_cons, List.forall_mem_cons] at hown
  have hdisj_sch_data : (⟨W s.vg, 244⟩ : Region).Disjoint (dataR s.vg) := by
    have hmem_rd : (⟨W s.vg, 244⟩ : Region) ∈ abi.refs d.args s.vg.gpr := by
      rw [hargs]; simp [abi.refs, W, hschLen]
    exact e.shared _ hmem_rd (dataR s.vg) (by rw [abi.Operands.owned, hmuts]; simp)
  have hwrap : (Dp s.vg).toNat + 16 * N s.vg ≤ 2 ^ 64 := by
    have hlt := e.limit (2 ^ 64) hlim (dataR s.vg) (by rw [hwr]; simp)
    exact Nat.le_of_lt hlt
  have hrd : ∃ n, 240 ≤ n ∧ ⟨W s.vg, n⟩ ∈ s.vg.rd ∧ (⟨W s.vg, n⟩ : Region).Disjoint (dataR s.vg) :=
    ⟨244, by decide, hschLen ▸ hrdi.2.2, hdisj_sch_data⟩
  obtain ⟨tr, t, exec, hsaved, hmxcsr, hframe, hpost⟩ :=
    Rind.X86_64.AesCbcVaes.run s hrd hwr hown.2.1.1 hown.2.1.2.1 hown.2.2.1.1 hwrap
      (by rw [show (s.vg.gpr .rsi).toNat = rNat from hR]; exact hrNat)
  refine ⟨tr, t, exec, sysv.Frame.saved hclob ⟨hlow, hhigh, hmasks⟩ hsaved hmxcsr ?_, ?_⟩
  · intro a ha
    apply hframe a
    intro r hr
    apply ha r
    rw [abi.Operands.owned, hmuts]
    rw [hwr] at hr
    exact List.mem_cons_of_mem _ hr
  · rintro r ⟨out, ret, rfl⟩
    unfold abi.Operands.Returned at ret
    rw [hmuts] at ret
    obtain ⟨_, hrest⟩ := abi.contents_pair ret (.inl (by simp))
    obtain ⟨hblks, _⟩ := abi.contents_pair hrest (.inr (by simp [scrR]))
    have hlen_eq : out.2.1.length = blocks.length := by
      have hlen := congrArg List.length hblks
      simp [abi.memoryBytes_length, hN, Slice.length] at hlen
      change out.2.1.val.length = blocks.val.length
      omega
    have hblks' : memoryBytes t.vg.mem (Dp s.vg) (16 * out.2.1.length) = abi.bytes out.2.1 := by
      rw [hlen_eq, ← hN]
      exact hblks.symm
    have hsch : VG.Spec.Aes.bytesAt s.vg.mem (W s.vg) (16 * (R s.vg + 1)) =
        Rind.Spec.Cbc.invExpandKey (R s.vg) (VG.Spec.Aes.expandKey key) := by
      rw [hR]
      have hrange := abi.range_held (o := 0) (k := 16 * (rNat + 1)) (hschLen ▸ hrdi.1) (by omega)
      rw [show s.vg.gpr .rdi + BitVec.ofNat 64 0 = W s.vg by simp [W], List.drop_zero] at hrange
      exact hrange.trans hpref
    have hkey : Rind.Spec.Cbc.InvKeySchedule s.vg.mem (W s.vg) (R s.vg) key :=
      ⟨hk, hR.trans hr, hsch⟩
    have hiv : iv0 s.vg = spec.bvs iv.val := by
      change memoryBytes s.vg.mem (Iv s.vg) 16 = spec.bvs iv.val
      have := hrdx.1
      simp only [abi.bytes_length, abi.size_array, abi.size_u8] at this
      exact this.trans (abi.flatMap_u8 _)
    have hbl : blks s.vg = cbcBlockBytes blocks := by
      change VG.Spec.Cbc.blocksAt s.vg.mem (Dp s.vg) (N s.vg) = cbcBlockBytes blocks
      rw [hN]
      exact blocksAt_of_bytes (by simpa [Slice.length] using hrcx.1)
    have hdec : VG.Spec.Cbc.blocksAt t.vg.mem (Dp s.vg) (N s.vg) =
        VG.Spec.Cbc.decrypt (VG.Spec.Cbc.aesInv key) (iv0 s.vg) (blks s.vg) := (hpost.1 key hkey).1
    change cbcBlockBytes out.2.1 = _
    rw [← blocksAt_of_bytes hblks', hlen_eq, ← hN, hdec, hiv, hbl]

/-- The wrapper computes the CBC contract for the key whose transformed
schedule it reads. -/
theorem vaes_cbc_decrypt_spec (k : low.x86_64.aes.HwDecKey) (token : low.x86_64.cpu.HaveVaesForAesCbc)
    (iv : Std.Array U8 16#usize) (blocks : CbcBlocks) (hn : 16 * blocks.length ≤ Usize.max / 2)
    (key : List VG.Byte) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (hr : vaesCbcRounds k = VG.Spec.Aes.rounds (key.length / 4))
    (hs : vaesCbcSchedule k = Rind.Spec.Cbc.invExpandKey (vaesCbcRounds k) (VG.Spec.Aes.expandKey key)) :
    low.x86_64.aes_cbc.vaes_decrypt k token iv blocks ⦃ r => cbcBlockBytes r =
      VG.Spec.Cbc.decrypt (VG.Spec.Cbc.aesInv key) (spec.bvs iv.val) (cbcBlockBytes blocks) ⦄ := by
  have hlt : 16 * blocks.length < 2 ^ 63 := by
    have hu : Usize.max < 2 ^ 64 := by
      rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
    omega
  have flat_blocks {n : Usize} (a : Std.Array (Std.Array U8 16#usize) n) :
      abi.bytes a = a.val.flatMap fun b => bvs b.val := by
    change a.val.flatMap abi.bytes = _
    exact List.flatMap_congr fun b _ => abi.flatMap_u8 b.val
  cases k with
  | Aes128 a =>
    simp only [low.x86_64.aes_cbc.vaes_decrypt]
    apply WP.spec_bind (vaes_decrypt_leaf (.vaesDecrypt128 a token iv blocks hlt) rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp) hlt key hk (.inl rfl) hr ?_)
    · rintro ⟨_, res⟩ hres
      exact (WP.spec_ok res).mpr hres
    · change (abi.bytes a.round_keys ++ (abi.bytes a.unused ++ abi.bytes a.rounds)).take 176 = _
      rw [List.take_left' (by simp), flat_blocks]
      exact hs
  | Aes192 a =>
    simp only [low.x86_64.aes_cbc.vaes_decrypt]
    apply WP.spec_bind (vaes_decrypt_leaf (.vaesDecrypt192 a token iv blocks hlt) rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp) hlt key hk (.inr (.inl rfl)) hr ?_)
    · rintro ⟨_, res⟩ hres
      exact (WP.spec_ok res).mpr hres
    · change (abi.bytes a.round_keys ++ (abi.bytes a.unused ++ abi.bytes a.rounds)).take 208 = _
      rw [List.take_left' (by simp), flat_blocks]
      exact hs
  | Aes256 a =>
    simp only [low.x86_64.aes_cbc.vaes_decrypt]
    apply WP.spec_bind (vaes_decrypt_leaf (.vaesDecrypt256 a token iv blocks hlt) rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp) hlt key hk (.inr (.inr rfl)) hr ?_)
    · rintro ⟨_, res⟩ hres
      exact (WP.spec_ok res).mpr hres
    · change (abi.bytes a.round_keys ++ abi.bytes a.rounds).take 240 = _
      rw [List.take_left' (by simp), flat_blocks]
      exact hs

end rind.x86_64
