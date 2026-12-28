module
public import Rind.Aarch64.ChaCha20Poly1305Sail
public import Rind.Aarch64.Abi.ChaCha20Poly1305
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.VgChaCha20Poly1305
public import Rind.Aarch64.ChaCha20Poly1305Core
public import Rind.Aarch64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305's one pass on aarch64

`Rind.Aarch64.ChaCha20Poly1305Api` proves the AEAD API's ChaCha20-Poly1305 and
XChaCha20-Poly1305 from `Seals` and `Opens`, that the one pass computes RFC
8439's AEAD for a message of a given length. `seals_of_runs` and `opens_of_runs` prove them
for Rust AAD slices and messages within the counter limit on every CPU.
With SVE2 the one pass runs
pyca/verified-garbage's SVE2 routines; without it, VG's NEON routines at the
lengths `SealsNeon` and `OpensNeon` name, and rind's structured copy of
aws-lc's NEON routines at the rest.

The shared AAPCS64 rule binds each leaf call (`seal_asm` and `open_asm`) to the
release build's words, which the kernel compares with `sealProg` and `openProg`.
Aeneas translates `Data::new`, `Data::tag`, `seal_aws_lc` and `open_aws_lc`.
Lean uses `seal_sail_dit` and `open_sail_dit` to prove the frame and read the
result at the original X0 and X5. The Rust AAD bound and the message counter
limit imply the machine length requirements.
-/

namespace rind.aarch64
open rind.aarch64.chacha20

section
open VG VG.AArch64 rind.abi rind.aarch64.asm rind.aarch64.chacha20poly1305asm
open Rind.AArch64.ChaCha20Poly1305 (constsName)

private theorem consts_bytes :
    release.chacha20poly1305.CHACHA20_CONSTS.bytes =
      Rind.AArch64.ChaCha20Poly1305.consts.flatMap BitVec.toLEBytes := by
  decide +kernel

private theorem consts_length : release.chacha20poly1305.CHACHA20_CONSTS.bytes.length = 64 := by
  decide +kernel

private theorem flatMap_u8 (l : List U8) : l.flatMap abi.bytes = bvs l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, bvs, List.map_cons, ih]
    change a.bv.toLEBytes ++ _ = a.bv :: _
    simp [BitVec.toLEBytes]

private theorem bytes_array_u8 {n : Usize} (a : Std.Array U8 n) : abi.bytes a = bvs a.val :=
  flatMap_u8 a.val

private theorem bytes_slice_u8 (s : Slice U8) : abi.bytes s = bvs s.val :=
  flatMap_u8 s.val

private theorem memoryBytes_slice (m : Mem) (p : Addr) (n k len : Nat) (h : k + len ≤ n) :
    ((memoryBytes m p n).drop k).take len = memoryBytes m (p + BitVec.ofNat 64 k) len := by
  apply List.ext_getElem
  · simp [memoryBytes]; omega
  · intro i h1 h2
    simp only [memoryBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private def reorderWr (s : S) : S :=
  ⟨{ s.vg with wr := [bufR s, dataR s, frameR s] }, s.x29⟩

private theorem enter_chacha {d : model.CallDesc (Slice U8 × low.aarch64.chacha20poly1305.Data)}
    {inout aad : Slice U8} {data : low.aarch64.chacha20poly1305.Data}
    (hl : inout.length < 2 ^ 62) (ha : aad.length < 2 ^ 63) (hctr : data.counter = 0#u32)
    (args : d.args = [(.x0, .refMut (abi.bytes inout)), (.x2, .imm (BitVec.ofNat 64 inout.length)),
      (.x3, .ref (abi.bytes aad)), (.x4, .imm (BitVec.ofNat 64 aad.length)), (.x5, .refMut (abi.bytes data) 16)])
    (stack : d.stack = 64)
    (statics : d.statics = [(constsName, release.chacha20poly1305.CHACHA20_CONSTS.bytes)])
    {s : S} (h : model.Entry d s) (same : ∀ c ∈ [(.x1, .x0)], s.vg.gpr c.1 = s.vg.gpr c.2) :
    Pre (reorderWr s) ∧ (s.vg.gpr .x2).toNat = inout.length ∧ (s.vg.gpr .x4).toNat = aad.length ∧
      keyIn (reorderWr s) = bvs data.key.val ∧ nonceIn (reorderWr s) = bvs data.nonce.val ∧
      aadIn (reorderWr s) = bvs aad.val ∧ msgIn (reorderWr s) = bvs inout.val := by
  have hx0 : memoryBytes s.vg.mem (s.vg.gpr .x0) (abi.bytes inout).length = abi.bytes inout :=
    (h.args (.x0, .refMut (abi.bytes inout)) (by rw [args]; exact .head _)).1
  have hx2v : s.vg.gpr .x2 = BitVec.ofNat 64 inout.length :=
    h.args (.x2, .imm (BitVec.ofNat 64 inout.length)) (by rw [args]; exact .tail _ (.head _))
  have hx3 : memoryBytes s.vg.mem (s.vg.gpr .x3) (abi.bytes aad).length = abi.bytes aad :=
    (h.args (.x3, .ref (abi.bytes aad)) (by rw [args]; exact .tail _ (.tail _ (.head _)))).1
  have hx4v : s.vg.gpr .x4 = BitVec.ofNat 64 aad.length :=
    h.args (.x4, .imm (BitVec.ofNat 64 aad.length)) (by rw [args]; exact .tail _ (.tail _ (.tail _ (.head _))))
  have hx5 : memoryBytes s.vg.mem (s.vg.gpr .x5) (abi.bytes data).length = abi.bytes data :=
    (h.args (.x5, .refMut (abi.bytes data) 16) (by rw [args]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).1
  have hx2 : (s.vg.gpr .x2).toNat = inout.length := by
    rw [hx2v, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx4 : (s.vg.gpr .x4).toNat = aad.length := by
    rw [hx4v, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hdataLen : (abi.bytes data).length = 48 := by simp
  rw [hdataLen] at hx5
  have hdata : memoryBytes s.vg.mem (s.vg.gpr .x5) 48 =
      abi.bytes data.key ++ (abi.bytes data.counter ++ abi.bytes data.nonce) := hx5
  have hkey : keyIn (reorderWr s) = bvs data.key.val := by
    change memoryBytes s.vg.mem (s.vg.gpr .x5) 32 = _
    have h1 := memoryBytes_slice s.vg.mem (s.vg.gpr .x5) 48 0 32 (by omega)
    rw [add_ofNat_zero, List.drop_zero, hdata] at h1
    rw [← h1, List.take_left' (by simp), bytes_array_u8]
  have hctrMem : s.vg.mem.read (s.vg.gpr .x5 + 32#64) 4 = 0 := by
    have h1 := memoryBytes_slice s.vg.mem (s.vg.gpr .x5) 48 32 4 (by omega)
    rw [hdata] at h1
    have h2 : memoryBytes s.vg.mem (s.vg.gpr .x5 + 32#64) 4 = le [0#32] := by
      rw [← h1, List.drop_left' (by simp), List.take_left' (by simp), hctr]
      simp [le, abi.bytes]
    simpa using read_le (k := 4) (by decide) h2 0 (by decide)
  have hnonce : nonceIn (reorderWr s) = bvs data.nonce.val := by
    change memoryBytes s.vg.mem (s.vg.gpr .x5 + 36#64) 12 = _
    have h1 := memoryBytes_slice s.vg.mem (s.vg.gpr .x5) 48 36 12 (by omega)
    rw [hdata, ← List.append_assoc] at h1
    rw [← h1, List.drop_left' (by simp), List.take_of_length_le (by simp), bytes_array_u8]
  have haad : aadIn (reorderWr s) = bvs aad.val := by
    change memoryBytes s.vg.mem (s.vg.gpr .x3) (s.vg.gpr .x4).toNat = _
    rw [hx4, ← bytes_slice_u8]
    simpa using hx3
  have hmsg : msgIn (reorderWr s) = bvs inout.val := by
    change memoryBytes s.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat = _
    rw [hx2, ← bytes_slice_u8]
    simpa using hx0
  have hown : d.owned s.vg.gpr s.vg.sp = [frameR s, bufR s, dataR s] := by
    simp only [Operands.owned, stack, args, refMuts, List.filterMap, slice_length, size_u8, Nat.one_mul,
      bytes_length, size_Data]
    simp [frameR, bufR, dataR, hx2]
  have hrefs : refs d.args s.vg.gpr = [adR s] := by
    simp only [args, refs, List.filterMap, slice_length, size_u8, Nat.one_mul]
    simp [adR, hx4]
  have htabs : refs d.tables s.vg.syms = [constsR s] := by
    simp [model.CallDesc.tables, statics, refs, consts_length, constsR]
  have howned := h.owned
  rw [hown] at howned
  obtain ⟨hfb, hfd, hbd⟩ :
      (frameR s).Disjoint (bufR s) ∧ (frameR s).Disjoint (dataR s) ∧ (bufR s).Disjoint (dataR s) := by
    simpa using howned
  have hconsts : ConstsAt s.vg.mem (s.vg.syms constsName) := by
    have hs := (h.statics (constsName, .ref release.chacha20poly1305.CHACHA20_CONSTS.bytes)
      (by rw [model.CallDesc.tables, statics]; exact .head _)).1
    rw [consts_length, consts_bytes] at hs
    exact hs
  refine ⟨⟨⟨same (.x1, .x0) (.head _), hctrMem, h.align, ?_, rfl, ?_, ?_, hconsts⟩,
    hx2.symm ▸ hl, hx4.symm ▸ ha⟩, hx2, hx4, hkey, hnonce, haad, hmsg⟩
  · change s.vg.rd = [adR s, constsR s]
    rw [h.rd, hrefs, htabs]; rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact disjoint_symm hfb
    · exact h.shared (adR s) (by rw [hrefs]; exact .head _) (frameR s) (by rw [hown]; exact .head _)
    · exact disjoint_symm hfd
    · exact h.constant (constsR s) (by rw [htabs]; exact .head _) (frameR s) (by rw [hown]; exact .head _)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hbd
    · exact disjoint_symm (h.constant (constsR s) (by rw [htabs]; exact .head _) (bufR s)
        (by rw [hown]; exact .tail _ (.head _)))

private theorem frame_chacha {d : model.CallDesc (Slice U8 × low.aarch64.chacha20poly1305.Data)}
    {inout aad : Slice U8} {data : low.aarch64.chacha20poly1305.Data}
    (args : d.args = [(.x0, .refMut (abi.bytes inout)), (.x2, .imm (BitVec.ofNat 64 inout.length)),
      (.x3, .ref (abi.bytes aad)), (.x4, .imm (BitVec.ofNat 64 aad.length)), (.x5, .refMut (abi.bytes data) 16)])
    (stack : d.stack = 64) (clobbers : d.clobbers = model.volatile) (vectors : d.vectors = model.volatileV)
    {s u : S} (hx2 : (s.vg.gpr .x2).toNat = inout.length)
    (habi : abiPreserved s.vg u.vg) (hx29 : u.x29 = s.x29) (hdit : u.vg.dit = s.vg.dit)
    (hmem : ∀ a, ¬ (bufR s).Contains a 1 → ¬ (tagR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
      u.vg.mem a = s.vg.mem a) :
    model.Frame d s u := by
  refine model.Frame.of_abi clobbers vectors habi hx29 hdit fun p hp => ?_
  have hown : d.owned s.vg.gpr s.vg.sp = [frameR s, bufR s, dataR s] := by
    simp only [Operands.owned, stack, args, refMuts, List.filterMap, slice_length, size_u8, Nat.one_mul,
      bytes_length, size_Data]
    simp [frameR, bufR, dataR, hx2]
  rw [hown] at hp
  have hf : ¬ (frameR s).Contains p 1 := hp _ (.head _)
  have hb : ¬ (bufR s).Contains p 1 := hp _ (.tail _ (.head _))
  have hd : ¬ (dataR s).Contains p 1 := hp _ (.tail _ (.tail _ (.head _)))
  have ht : ¬ (tagR s).Contains p 1 := fun h => hd (by simp only [tagR, dataR, Region.Contains] at h ⊢; omega)
  exact hmem p hb ht hf

private theorem readback_chacha {d : model.CallDesc (Slice U8 × low.aarch64.chacha20poly1305.Data)}
    {inout aad : Slice U8} {data : low.aarch64.chacha20poly1305.Data}
    (args : d.args = [(.x0, .refMut (abi.bytes inout)), (.x2, .imm (BitVec.ofNat 64 inout.length)),
      (.x3, .ref (abi.bytes aad)), (.x4, .imm (BitVec.ofNat 64 aad.length)), (.x5, .refMut (abi.bytes data) 16)])
    {s u : S} (hx2 : (s.vg.gpr .x2).toNat = inout.length)
    {r : Slice U8 × low.aarch64.chacha20poly1305.Data} (back : d.Returned s.vg.gpr u.vg.mem r) :
    r.1.length = inout.length ∧
      bvs r.1.val = memoryBytes u.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat ∧
      (bvs r.2.key.val).take 16 = memoryBytes u.vg.mem (s.vg.gpr .x5) 16 := by
  have hmuts : refMuts d.args s.vg.gpr = [⟨s.vg.gpr .x0, inout.length⟩, ⟨s.vg.gpr .x5, 48⟩] := by
    simp [args, refMuts]
  change abi.bytes r = contents u.vg.mem (refMuts d.args s.vg.gpr) at back
  rw [hmuts] at back
  obtain ⟨hout, hdata⟩ := contents_pair back (.inr (by simp))
  have hdata1 := contents_one hdata
  have hlen : r.1.length = inout.length := by
    have := congrArg List.length hout
    simpa [memoryBytes_length] using this
  refine ⟨hlen, ?_, ?_⟩
  · rw [hx2, ← bytes_slice_u8]; exact hout
  · change abi.bytes r.2.key ++ (abi.bytes r.2.counter ++ abi.bytes r.2.nonce) = memoryBytes u.vg.mem (s.vg.gpr .x5) 48 at hdata1
    have htake := congrArg (List.take 16) hdata1
    rw [List.take_append_of_le_length (by simp), bytes_array_u8] at htake
    have hmem16 := memoryBytes_slice u.vg.mem (s.vg.gpr .x5) 48 0 16 (by omega)
    rw [add_ofNat_zero, List.drop_zero] at hmem16
    exact htake.trans hmem16

private theorem data_tag_spec (data : low.aarch64.chacha20poly1305.Data) :
    low.aarch64.chacha20poly1305.Data.tag data ⦃ tag => bvs tag.val = (bvs data.key.val).take 16 ⦄ := by
  unfold low.aarch64.chacha20poly1305.Data.tag
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, hs1⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by simp [hs, hs1]) as ⟨s2, hs2⟩
  simp [hback, hs2, hs1, bvs]

private theorem sailRun_reorder {c : Prog I} {s u : S} (t : List Leak)
    (run : ArmPilot.Routine.SailRun c (reorderWr s) t u) : ArmPilot.Routine.SailRun c s t u :=
  fun loaded rel syms => run loaded ⟨⟨rel.gpr, rel.sp, rel.nzcv, rel.dit, rel.low, rel.mem⟩, rel.fp⟩ syms

private theorem seal_asm_spec (inout aad : Slice U8) (data : low.aarch64.chacha20poly1305.Data)
    (hl : inout.length < 2 ^ 62) (ha : aad.length < 2 ^ 63) (hctr : data.counter = 0#u32) :
    low.aarch64.chacha20poly1305.seal_asm inout aad data ⦃ r =>
      r.1.length = inout.length ∧
      (bvs r.1.val, (bvs r.2.key.val).take 16) =
        chacha20poly1305.seal (bvs data.key.val) (bvs data.nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  refine ((aapcs64_call.chacha20poly1305 (.chachaSeal inout aad data hl ha)).sailWith seal_released) _ ?_
  rintro s ⟨h, same⟩
  obtain ⟨pre, hx2, hx4, hk, hn, had, hm⟩ := enter_chacha hl ha hctr rfl rfl rfl h same
  obtain ⟨t, u, run, post, hdit⟩ := seal_sail_dit.1 (reorderWr s) pre
  refine ⟨t, u, sailRun_reorder t run, frame_chacha rfl rfl rfl rfl hx2 post.abi post.x29 hdit post.mem, ?_⟩
  rintro r ⟨b, back, rfl⟩
  obtain ⟨hlen, hout, htag⟩ := readback_chacha rfl hx2 back
  refine ⟨hlen, ?_⟩
  have hct := post.ct
  rw [show keyIn (reorderWr s) = bvs data.key.val from hk,
      show nonceIn (reorderWr s) = bvs data.nonce.val from hn,
      show aadIn (reorderWr s) = bvs aad.val from had,
      show msgIn (reorderWr s) = bvs inout.val from hm] at hct
  rw [hout, htag]
  exact hct

private theorem open_asm_spec (inout aad : Slice U8) (data : low.aarch64.chacha20poly1305.Data)
    (hl : inout.length < 2 ^ 62) (ha : aad.length < 2 ^ 63) (hctr : data.counter = 0#u32) :
    low.aarch64.chacha20poly1305.open_asm inout aad data ⦃ r =>
      r.1.length = inout.length ∧
      bvs r.1.val = chacha20.encrypt (bvs data.key.val) 1 (bvs data.nonce.val) (bvs inout.val) ∧
      (bvs r.2.key.val).take 16 = poly1305.mac (chacha20poly1305.otk (bvs data.key.val) (bvs data.nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄ := by
  refine ((aapcs64_call.chacha20poly1305 (.chachaOpen inout aad data hl ha)).sailWith open_released) _ ?_
  rintro s ⟨h, same⟩
  obtain ⟨pre, hx2, hx4, hk, hn, had, hm⟩ := enter_chacha hl ha hctr rfl rfl rfl h same
  obtain ⟨t, u, run, post, hdit⟩ := open_sail_dit.1 (reorderWr s) pre
  refine ⟨t, u, sailRun_reorder t run, frame_chacha rfl rfl rfl rfl hx2 post.abi post.x29 hdit post.mem, ?_⟩
  rintro r ⟨b, back, rfl⟩
  obtain ⟨hlen, hout, htag⟩ := readback_chacha rfl hx2 back
  have h1 := post.out
  have h2 := post.tag
  rw [show keyIn (reorderWr s) = bvs data.key.val from hk,
      show nonceIn (reorderWr s) = bvs data.nonce.val from hn,
      show msgIn (reorderWr s) = bvs inout.val from hm] at h1
  rw [show keyIn (reorderWr s) = bvs data.key.val from hk,
      show nonceIn (reorderWr s) = bvs data.nonce.val from hn,
      show aadIn (reorderWr s) = bvs aad.val from had,
      show msgIn (reorderWr s) = bvs inout.val from hm] at h2
  exact ⟨hlen, by rw [hout]; exact h1, by rw [htag]; exact h2⟩

end

/-- From `seal_sail_dit`, through the generic AAPCS64 calling rule and translated `Data` wrapper. -/
theorem seal_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (ha : aad.length < 2 ^ 63) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.seal_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.aarch64.chacha20poly1305.seal_aws_lc low.aarch64.chacha20poly1305.Data.new
  simp only [bind_ok]
  apply WP.spec_bind (seal_asm_spec inout aad _ hl ha rfl)
  rintro ⟨out, data'⟩ ⟨hlen, hct⟩
  apply WP.spec_bind (data_tag_spec data')
  intro tag htag
  exact (WP.spec_ok _).2 ⟨hlen, htag.symm ▸ hct⟩

/-- From `open_sail_dit`, through the generic AAPCS64 calling rule and translated `Data` wrapper. -/
theorem open_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (ha : aad.length < 2 ^ 63) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.open_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
      bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄ := by
  unfold low.aarch64.chacha20poly1305.open_aws_lc low.aarch64.chacha20poly1305.Data.new
  simp only [bind_ok]
  apply WP.spec_bind (open_asm_spec inout aad _ hl ha rfl)
  rintro ⟨out, data'⟩ ⟨hlen, hout, htag⟩
  apply WP.spec_bind (data_tag_spec data')
  intro tag htag'
  exact (WP.spec_ok _).2 ⟨hlen, hout, htag'.trans htag⟩

/-- rind runs its one pass on this CPU: its entry guard passes and holds, and
its SVE2 check returns `s`. None reads an input. -/
def RunsChaCha20Poly1305 (s : Option low.aarch64.cpu.HaveSve2) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
  low.aarch64.cpu.HaveSve2.check = ok s

/-! ## aws-lc's routines, at the lengths VG's do not run -/

theorem chacha20_poly1305_seal_aws_lc_spec (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hv : ¬ SealsNeon inout.length) (ha : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.aarch64.chacha20poly1305.seal
  simp only [h, bind_ok, seal_runs_vg_eq, Slice.len_val, decide_eq_false hv, Bool.false_eq_true,
    ↓reduceIte]
  exact seal_aws_lc_spec key nonce aad inout ha (lt_of_le_of_lt hl (by norm_num))

/-- aws-lc's open returns the tag, which rind compares with `tag` in
constant time. -/
theorem chacha20_poly1305_open_aws_lc_spec (hh : low.entry.Entry.assert_held = ok ())
    (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hv : ¬ OpensNeon inout.length) (ha : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) ⦄ := by
  unfold low.aarch64.chacha20poly1305.open
  simp only [h, bind_ok, open_runs_vg_eq, Slice.len_val, decide_eq_false hv, Bool.false_eq_true,
    ↓reduceIte]
  apply WP.spec_bind (open_aws_lc_spec key nonce aad inout ha (lt_of_le_of_lt hl (by norm_num)))
  rintro ⟨actual, pt⟩ ⟨hlen, hpt, hmac⟩
  simp only [lift, bind_ok]
  apply WP.spec_bind (ct_equal_spec hh _ _)
  rintro _ rfl
  refine (WP.spec_ok _).2 ⟨hlen, ?_, fun _ => hpt⟩
  simp only [chacha20poly1305.open]
  rw [← hmac]
  simp only [Std.Array.to_slice, Slice.from_val]
  by_cases heq : actual.val = tag.val
  · simp [heq]
  · have hb : (bvs actual.val == bvs tag.val) = false := by
      rw [Bool.eq_false_iff]; intro hb; exact heq ((bvs_inj _ _).1 (beq_iff_eq.1 hb))
    simp [heq, hb]

/-! ## Every path -/

/-- VG's open, which leaves zeros where the tag is not RFC 8439's, leaves
what `Opens` states. -/
theorem opens_of_vg (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (o : List (BitVec 8) × Bool)
    (ho : o = chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
      (bvs tag.val))
    (r : Bool × Slice U8) (hr : r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0) :
    r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) := by
  obtain ⟨hv, hpt⟩ := hr
  have hk : (bvs key.val).length = 32 := by simp
  have hn : (bvs nonce.val).length = 12 := by simp
  refine ⟨?_, hv, fun h => by rw [hpt, ite_eq_left h]⟩
  have hlen := congrArg List.length hpt
  rw [bvs_length] at hlen
  change r.2.val.length = inout.val.length
  rw [hlen, ho]
  split <;> simp [chacha20poly1305.open, spec.vg.length_encrypt _ _ _ _ hk hn, Slice.length]

/-- The one pass seals `len` bytes as RFC 8439 does, on every CPU. -/
theorem seals_of_runs (runs : AeadRuns) {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (aad : Slice U8) :
    Seals aad len := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨he, fun ha key nonce inout hlen hl => ?_⟩
  subst hlen
  rcases s with _ | t
  · by_cases hv : SealsNeon inout.length
    · exact chacha20_poly1305_seal_neon_spec_of_runs runs hs key nonce aad inout hv ha hl
    · exact chacha20_poly1305_seal_aws_lc_spec hs key nonce aad inout hv ha hl
  · exact chacha20_poly1305_seal_sve2_spec_of_runs runs t hs key nonce aad inout ha hl

/-- The one pass opens `len` bytes as RFC 8439 does, on every CPU. -/
theorem opens_of_runs (runs : AeadRuns) {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (aad : Slice U8) :
    Opens aad len := by
  obtain ⟨he, hh, hs⟩ := h
  refine ⟨he, fun ha key nonce inout tag hlen hl => ?_⟩
  subst hlen
  rcases s with _ | t
  · by_cases hv : OpensNeon inout.length
    · exact WP.spec_mono (chacha20_poly1305_open_neon_spec_of_runs runs hs key nonce aad inout tag hv ha hl)
        (opens_of_vg key nonce aad inout tag _ rfl)
    · exact chacha20_poly1305_open_aws_lc_spec hh hs key nonce aad inout tag hv ha hl
  · exact WP.spec_mono (chacha20_poly1305_open_sve2_spec_of_runs runs t hs key nonce aad inout tag ha hl)
      (opens_of_vg key nonce aad inout tag _ rfl)

end rind.aarch64
