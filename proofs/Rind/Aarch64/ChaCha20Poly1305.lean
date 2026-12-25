module
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.ChaCha20Poly1305Sail
public import Rind.Aarch64.Abi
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

The AAPCS64 rule binds `seal_asm` and `open_asm` to the release build's
words, which `seal_released` and `open_released` show are the proven
programs'. Lean uses `seal_sail` and `open_sail` to prove the frame and read
the result at the original X0 and X5. The Rust AAD bound and the message
counter limit imply the machine length requirements.
-/

namespace rind.aarch64
open rind.aarch64.chacha20

/-! ## aws-lc's calls -/

section
open VG abi chacha20poly1305asm
open asm (S I)
open Rind.AArch64.ChaCha20Poly1305 (constsName consts sealProg openProg)
open low.aarch64.chacha20poly1305 (Data)

private theorem seal_released : object release.chacha20poly1305.chacha20_poly1305_seal.body =
    ⟨Rind.AArch64.function sealProg⟩ := by release_words
private theorem open_released : object release.chacha20poly1305.chacha20_poly1305_open.body =
    ⟨Rind.AArch64.function openProg⟩ := by release_words
private theorem seal_statics : release.chacha20poly1305.chacha20_poly1305_seal.statics.map (fun t => (t.symbol, t.bytes)) =
    [(constsName, consts.flatMap BitVec.toLEBytes)] := by decide +kernel
private theorem open_statics : release.chacha20poly1305.chacha20_poly1305_open.statics.map (fun t => (t.symbol, t.bytes)) =
    [(constsName, consts.flatMap BitVec.toLEBytes)] := by decide +kernel
private theorem consts_length : (consts.flatMap BitVec.toLEBytes).length = 64 := by decide +kernel

private theorem memoryBytes_add (m : Mem) (p : Addr) (n k : Nat) :
    memoryBytes m p (n + k) = memoryBytes m p n ++ memoryBytes m (p + BitVec.ofNat 64 n) k :=
  spec.poly1305.bytesAt_add m p n k

/-- `Out` says what a routine makes of the key, nonce, AAD and message: the message's new bytes and the tag. The tag
replaces the first half of the key in the data block. -/
private theorem one_pass {Out : (key nonce aad message out tag : List (BitVec 8)) → Prop} {prog : Prog I}
    {Post : S → S → Prop}
    (sail : ∀ s, Pre s → ∃ t u, ArmPilot.Routine.SailRun prog s t u ∧ Post s u ∧ u.vg.dit = s.vg.dit)
    (kept : ∀ {s u}, Post s u → (∀ a, ¬ (bufR s).Contains a 1 → ¬ (tagR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
      u.vg.mem a = s.vg.mem a) ∧ VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29)
    (out : ∀ {s u}, Post s u → Out (keyIn s) (nonceIn s) (aadIn s) (msgIn s)
      (memoryBytes u.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat) (memoryBytes u.vg.mem (s.vg.gpr .x5) 16))
    {inout aad : Slice U8} {data : Data} (hl : inout.length < 2 ^ 62) (ha : aad.length < 2 ^ 63)
    (counter : data.counter.val = 0) {rust : Result (Slice U8 × Data)} {d : model.CallDesc (Slice U8 × Data)}
    (call : Sound (d.sailWith rust prog (fun out (_ : Unit) => out) [(.x1, .x0)]))
    (args : d.args = [(.x0, .refMut (bytes inout)), (.x2, .imm (BitVec.ofNat 64 inout.length)), (.x3, .ref (bytes aad)),
      (.x4, .imm (BitVec.ofNat 64 aad.length)), (.x5, .refMut (bytes data) 16)])
    (stack : d.stack = 64) (statics : d.statics = [(constsName, consts.flatMap BitVec.toLEBytes)])
    (clobbers : d.clobbers = model.volatile) (vectors : d.vectors = model.volatileV) :
    rust ⦃ r => r.1.length = inout.length ∧
      Out (bvs data.key.val) (bvs data.nonce.val) (bvs aad.val) (bvs inout.val) (bvs r.1.val)
        (bvs (r.2.key.val.take 16)) ⦄ := by
  refine call _ ?_
  rintro s ⟨h, same⟩
  have x1 : s.vg.gpr .x1 = s.vg.gpr .x0 := same _ (.head _)
  have flat (l : Slice U8) : bytes l = bvs l.val := flatMap_u8 l.val
  have io : (Arg.refMut (bytes inout)).At s.vg.mem (s.vg.gpr .x0) := h.args (.x0, _) (by simp [args])
  have n : s.vg.gpr .x2 = BitVec.ofNat 64 inout.length := h.args (.x2, .imm _) (by simp [args])
  have ad : (Arg.ref (bytes aad)).At s.vg.mem (s.vg.gpr .x3) := h.args (.x3, _) (by simp [args])
  have an : s.vg.gpr .x4 = BitVec.ofNat 64 aad.length := h.args (.x4, .imm _) (by simp [args])
  have block : (Arg.refMut (bytes data) 16).At s.vg.mem (s.vg.gpr .x5) := h.args (.x5, _) (by simp [args])
  have x2 : (s.vg.gpr .x2).toNat = inout.length := by rw [n, BitVec.toNat_ofNat]; omega
  have x4 : (s.vg.gpr .x4).toNat = aad.length := by rw [an, BitVec.toNat_ofNat]; omega
  have len (l : Slice U8) : (bytes l).length = l.length := by simp
  have muts : refMuts d.args s.vg.gpr = [bufR s, dataR s] := by
    simp [args, refMuts, bufR, dataR, x2]
  have own : d.owned s.vg.gpr s.vg.sp = [frameR s, bufR s, dataR s] := by
    rw [Operands.owned, muts, stack]; rfl
  have shared : refs d.args s.vg.gpr = [adR s] := by simp [args, refs, adR, x4]
  have tables : refs d.tables s.vg.syms = [constsR s] := by
    simp only [model.CallDesc.tables, statics, List.map_cons, List.map_nil, refs, List.filterMap_cons,
      List.filterMap_nil, constsR]
    exact congrArg (fun n => [(⟨s.vg.syms constsName, n⟩ : Region)]) consts_length
  have pairs := h.owned
  rw [own] at pairs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at pairs
  have adF := h.shared (adR s) (by simp [shared]) (frameR s) (by simp [own])
  have constF := h.constant (constsR s) (by simp [tables]) (frameR s) (by simp [own])
  have constB := h.constant (constsR s) (by simp [tables]) (bufR s) (by simp [own])
  have msg : msgIn s = bvs inout.val := by
    rw [msgIn, x2, ← len, io.1, flat]
  have ad : aadIn s = bvs aad.val := by
    rw [aadIn, x4, ← len, ad.1, flat]
  have block : memoryBytes s.vg.mem (s.vg.gpr .x5) 48 = bvs data.key.val ++ bytes data.counter ++ bvs data.nonce.val := by
    have := block.1
    rw [show (bytes data).length = 48 by simp] at this
    rw [this, List.append_assoc]
    exact congrArg₂ (fun k n => k ++ (bytes data.counter ++ n)) (flatMap_u8 _) (flatMap_u8 _)
  rw [show 48 = 32 + 4 + 12 from rfl, memoryBytes_add, memoryBytes_add] at block
  obtain ⟨front, nonce⟩ := List.append_inj block (by simp [memoryBytes_length])
  obtain ⟨key, ctr⟩ := List.append_inj front (by simp [memoryBytes_length])
  have ctr : s.vg.mem.read (s.vg.gpr .x5 + 32#64) 4 = 0 := by
    have := read_le (k := 4) (ws := [data.counter.bv]) (by decide) (ctr.trans (List.append_nil _).symm) 0 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero] at this
    exact this.trans (BitVec.eq_of_toNat_eq counter)
  obtain ⟨t, u, run, post, dit⟩ := sail s
    { x1, ctr, sp := h.align
      rd := by rw [h.rd, shared, tables]; rfl
      wr := by rw [h.wr, own]
      frame := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pairs.1.1.symm, adF, pairs.1.2.symm, constF⟩
      buf := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pairs.2.1, constB.symm⟩
      consts := (congrArg (memoryBytes _ _) consts_length).symm.trans
        (h.statics (constsName, .ref (consts.flatMap BitVec.toLEBytes)) (by simp [model.CallDesc.tables, statics])).1
      len := x2 ▸ hl
      adLen := x4 ▸ ha }
  obtain ⟨mem, abi, x29⟩ := kept post
  refine ⟨t, u, run, .of_abi clobbers vectors abi x29 dit fun a ha => ?_, ?_⟩
  · rw [own] at ha
    refine mem a (ha _ (by simp)) (fun m => ha (dataR s) (by simp) ?_) (ha _ (by simp))
    exact Nat.le_trans m (show 16 ≤ 48 by decide)
  rintro _ ⟨⟨new, data'⟩, back, rfl⟩
  rw [Operands.Returned, muts] at back
  change bytes (new, data') = _ at back
  have back := contents_pair back (.inr (by simp [dataR]))
  have made : new.length = inout.length := by
    simpa [bufR, x2, memoryBytes_length] using congrArg List.length back.1
  have tag : memoryBytes u.vg.mem (s.vg.gpr .x5) 16 = bvs (data'.key.val.take 16) := by
    have whole : bvs data'.key.val ++ (bytes data'.counter ++ bytes data'.nonce) =
        memoryBytes u.vg.mem (s.vg.gpr .x5) 16 ++ memoryBytes u.vg.mem (s.vg.gpr .x5 + 16#64) 32 := by
      rw [← memoryBytes_add]
      exact (congrArg (· ++ _) (flatMap_u8 _).symm).trans (contents_one back.2)
    have := congrArg (List.take 16) whole
    rw [List.take_left' (memoryBytes_length ..), List.take_append_of_le_length (by simp)] at this
    rw [← this, bvs, bvs, List.map_take]
  have result := out post
  rw [msg, ad, tag, show keyIn s = _ from key, show nonceIn s = _ from nonce,
    show memoryBytes u.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat = bvs new.val from back.1.symm.trans (flat new)] at result
  exact ⟨made, result⟩

private theorem data_new (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) :
    Data.new key nonce = ok ⟨key, 0#u32, nonce⟩ := rfl

private theorem data_tag (data : Data) : data.tag ⦃ tag => tag.val = data.key.val.take 16 ⦄ := by
  unfold Data.tag
  step*
  simp_all

private theorem seal_asm_spec {inout aad : Slice U8} {data : Data} (hl : inout.length < 2 ^ 62)
    (ha : aad.length < 2 ^ 63) (counter : data.counter.val = 0) :
    low.aarch64.chacha20poly1305.seal_asm inout aad data ⦃ r => r.1.length = inout.length ∧
      (bvs r.1.val, bvs (r.2.key.val.take 16)) = chacha20poly1305.seal (bvs data.key.val) (bvs data.nonce.val)
        (bvs aad.val) (bvs inout.val) ⦄ :=
  one_pass (Out := fun key nonce aad message out tag => (out, tag) = chacha20poly1305.seal key nonce aad message)
    seal_sail.1 (fun p => ⟨p.mem, p.abi, p.x29⟩) (fun p => p.ct) hl ha counter
    ((aapcs64_call.chacha20poly1305 (.chachaSeal inout aad data hl ha counter)).sailWith seal_released)
    rfl rfl seal_statics rfl rfl

private theorem open_asm_spec {inout aad : Slice U8} {data : Data} (hl : inout.length < 2 ^ 62)
    (ha : aad.length < 2 ^ 63) (counter : data.counter.val = 0) :
    low.aarch64.chacha20poly1305.open_asm inout aad data ⦃ r => r.1.length = inout.length ∧
      bvs r.1.val = chacha20.encrypt (bvs data.key.val) 1 (bvs data.nonce.val) (bvs inout.val) ∧
      bvs (r.2.key.val.take 16) = poly1305.mac (chacha20poly1305.otk (bvs data.key.val) (bvs data.nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄ :=
  one_pass (Out := fun key nonce aad message out tag => out = chacha20.encrypt key 1 nonce message ∧
      tag = poly1305.mac (chacha20poly1305.otk key nonce) (chacha20poly1305.macData aad message))
    open_sail.1 (fun p => ⟨p.mem, p.abi, p.x29⟩) (fun p => ⟨p.out, p.tag⟩) hl ha counter
    ((aapcs64_call.chacha20poly1305 (.chachaOpen inout aad data hl ha counter)).sailWith open_released)
    rfl rfl open_statics rfl rfl

theorem seal_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (ha : aad.length < 2 ^ 63) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.seal_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.aarch64.chacha20poly1305.seal_aws_lc
  simp only [data_new, bind_ok]
  apply WP.spec_bind (seal_asm_spec hl ha rfl)
  rintro ⟨out, data⟩ ⟨len, ct⟩
  apply WP.spec_bind (data_tag data)
  rintro tag eq
  exact (WP.spec_ok _).2 ⟨len, eq ▸ ct⟩

theorem open_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (ha : aad.length < 2 ^ 63) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.open_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
      bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄ := by
  unfold low.aarch64.chacha20poly1305.open_aws_lc
  simp only [data_new, bind_ok]
  apply WP.spec_bind (open_asm_spec hl ha rfl)
  rintro ⟨out, data⟩ ⟨len, pt, mac⟩
  apply WP.spec_bind (data_tag data)
  rintro tag eq
  exact (WP.spec_ok _).2 ⟨len, pt, eq ▸ mac⟩

end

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
