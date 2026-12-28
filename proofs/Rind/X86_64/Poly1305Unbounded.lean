module
/- COPY-BEGIN aarch64
public import Rind.X86_64.Poly1305Finish
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20
abbrev Unbounded := low.generic.poly1305.Poly1305
namespace Unbounded
def new (key : Std.Array U8 32#usize) : Result Unbounded := chacha20.low.generic.poly1305.Poly1305.new key
def update (s : Unbounded) (bytes : Slice U8) : Result Unbounded := chacha20.low.generic.poly1305.Poly1305.add_bytes s bytes
def finish (s : Unbounded) : Result (Std.Array U8 16#usize) := chacha20.low.generic.poly1305.Poly1305.finish s
abbrev Tracks := poly_scalar.Streaming
theorem new_spec (k : Std.Array U8 32#usize) : new k ⦃ s => Tracks (spec.bvs k.val) [] s ⦄ := poly_scalar.new_spec k
theorem update_spec {key msg s} (hs : Tracks key msg s) (bytes : Slice U8) : update s bytes ⦃ out => Tracks key (msg ++ spec.bvs bytes.val) out ⦄ := poly_scalar.update_spec s key msg bytes hs
theorem finish_spec {key msg s} (hs : Tracks key msg s) : finish s ⦃ t => spec.bvs t.val = poly1305.mac key msg ⦄ := rind.x86_64.poly_simd.finish_spec s key msg hs
def updates (s : Unbounded) : List (Slice U8) → Result Unbounded
  | [] => ok s
  | x::xs => do let q ← update s x; updates q xs
theorem updates_spec {key msg s} (hs : Tracks key msg s) (xs : List (Slice U8)) :
    updates s xs ⦃ out => Tracks key (msg ++ spec.bvs (xs.flatMap (·.val))) out ⦄ := by
  induction xs generalizing s msg with
  | nil => simpa [updates,spec.bvs]
  | cons x xs ih =>
    unfold updates
    apply WP.spec_bind (update_spec hs x)
    intro q hq
    simpa only [List.flatMap_cons,spec.bvs,List.map_append,List.append_assoc] using ih hq
theorem mac_spec (k : Std.Array U8 32#usize) (xs : List (Slice U8)) :
    (do let s ← new k; let q ← updates s xs; finish q) ⦃ t =>
      spec.bvs t.val = poly1305.mac (spec.bvs k.val) (spec.bvs (xs.flatMap (·.val))) ⦄ := by
  apply WP.spec_bind (new_spec k)
  intro s hs
  apply WP.spec_bind (updates_spec hs xs)
  intro q hq
  exact finish_spec hq
end Unbounded
end rind.x86_64.poly_simd
COPY-END aarch64 -/
-- COPY-BEGIN x86_64
public import Rind.X86_64.Poly1305Blocks
public import Rind.X86_64.Poly1305Finish
public import Rind.X86_64.Generated.VgPoly1305
public import Rind.X86_64.Abi.VgPoly1305
@[expose] public section

/-!
# `low::x86_64::poly1305::Unbounded`, `aead::Sealer`'s Poly1305

`Unbounded` keeps the generic scalar state and the count of bytes added,
modulo 2^64. A call of 512 bytes or more on a CPU with AVX-512 IFMA or AVX2
hands the whole blocks after the buffered bytes to pyca/verified-garbage's
(VG's) streaming update through `add_bytes_by` (`Rind.X86_64.Poly1305Blocks`),
in a VG state holding the reduced accumulator and the clamped `r` with a
zero `s` and an empty buffer: a state representing, in VG's
`VG.Spec.Poly1305.Buffered`, the whole blocks hashed so far, whose count of
bytes the wrapper passes. VG's contract (`VG.Spec.Poly1305.updatePost`) then
gives the accumulator over those blocks and the new ones, which
`vgAccumulate_eq` equates to `padBlocks`, so each call keeps `Streaming`.

The closed SysV rule `sysv_x86_64_call.vgpoly1305` assumes each wrapper passes the
routine the state's 128 bytes as `poly1305_update_state` lays them out and
the blocks' bytes, and reads back the accumulator's 24 bytes. The specs take
VG's checked executions as `PolyRuns`, which `VgPoly1305Audit` supplies, and
that the CPU checks return (`PolyChecks`).
-/

open rind.spec Aeneas Aeneas.Std Result
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 poly_scalar
open rind.spec.poly1305 (leNum padBlocks clamp)

/-- The CPU checks `Unbounded::add_bytes` makes return. -/
structure PolyChecks : Prop where
  ifma : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o
  avx2 : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o

/-- VG's checked executions of its updates, and the CPU checks. -/
structure RunsPoly : Prop where
  vg : PolyRuns
  checks : PolyChecks

/-! ## VG's accumulator -/

/-- VG's `accumulate` over whole blocks is `padBlocks`. -/
theorem vgAccumulate_eq (r : Nat) (x : List (BitVec 8)) (hx : x.length % 16 = 0) :
    VG.Spec.Poly1305.accumulate r x = padBlocks r 0 x := by
  have h := rind.spec.poly1305.fold_padBlocks r x (x.length / 16) (by omega) (x.length / 16) le_rfl
  rw [List.take_of_length_le (by omega)] at h
  rw [← h]
  have hp : VG.Spec.Poly1305.P = poly1305.p := rfl
  simp only [VG.Spec.Poly1305.accumulate, VG.Spec.Poly1305.numBlocks, VG.Spec.Poly1305.block, hp,
    rind.spec.vg.vgLeNum_eq, rind.spec.vg.leNum_append_one, show (x.length + 15) / 16 = x.length / 16 by omega,
    Nat.mul_comm r, Nat.add_assoc]

/-- Little-endian 64-bit words as a number. -/
theorem leNum_words (l : List U64) :
    VG.Spec.Poly1305.leNum ((l.map (·.bv)).flatMap BitVec.toLEBytes) = Nat.ofDigits (2 ^ 64) (l.map (·.val)) := by
  rw [rind.spec.vg.vgLeNum_eq]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.flatMap_cons, rind.spec.poly1305.leNum_append, rind.spec.poly1305.leNum_toLEBytes, ih,
      List.map_cons, Nat.ofDigits_cons, UScalar.bv_toNat]
    simp

private theorem hv_digits (h : Std.Array U64 3#usize) : hv h = Nat.ofDigits (2 ^ 64) (h.val.map (·.val)) := by
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.mp h.property
  simp [hv, e, Nat.ofDigits_cons]
  ring

private theorem wv_digits (r : Std.Array U64 2#usize) : wv r = Nat.ofDigits (2 ^ 64) (r.val.map (·.val)) := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.mp r.property
  simp [wv, e, Nat.ofDigits_cons]

private theorem words_length (l : List U64) : ((l.map (·.bv)).flatMap BitVec.toLEBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]; ring

/-- `clamp` is idempotent. -/
theorem clamp_clamp (x : Nat) : clamp (clamp x) = clamp x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clamp, Nat.testBit_land, Bool.and_assoc, Bool.and_self]

open VG.Spec.Poly1305 (bytesAt) in
/-- VG's update from a state holding `h` over `head` and the clamped `r`
leaves the accumulator over `head` and the blocks. -/
theorem acc_of_update (h h' : Std.Array U64 3#usize) (r : Std.Array U64 2#usize)
    (hr : clamp (wv r) = wv r) (head : List (BitVec 8)) (blocks : Slice (Std.Array U8 16#usize))
    (hl : head.length % 16 = 0) (hh : hv h = padBlocks (wv r) 0 head)
    (p d : VG.Addr) (m m' : VG.Mem) (n : BitVec 64)
    (hn : n.toNat = 16 * blocks.length) (hst : bytesAt m p 128 = poly1305_update_state h r)
    (hd : bytesAt m d (16 * blocks.length) = poly1305_update_blocks blocks)
    (hout : bytesAt m' p 24 = (h'.val.map (·.bv)).flatMap BitVec.toLEBytes)
    (post : VG.Spec.Poly1305.updatePost 64 p (BitVec.ofNat 64 head.length) d n m m' 0) :
    Acc (wv r) h' (head ++ bvs (blocks.val.flatMap (·.val))) := by
  have hhl : ((h.val.map (·.bv)).flatMap BitVec.toLEBytes).length = 24 := by
    rw [words_length, h.property]; rfl
  have hrl : ((r.val.map (·.bv)).flatMap BitVec.toLEBytes).length = 16 := by
    rw [words_length, r.property]; rfl
  have split : poly1305_update_state h r = (h.val.map (·.bv)).flatMap BitVec.toLEBytes ++
      ((r.val.map (·.bv)).flatMap BitVec.toLEBytes ++
        (List.replicate 11 (0 : BitVec 64)).flatMap BitVec.toLEBytes) := by
    simp only [poly1305_update_state, List.flatMap_append, List.append_assoc]
  have h24 : bytesAt m p 24 = (h.val.map (·.bv)).flatMap BitVec.toLEBytes := by
    rw [← rind.spec.poly1305.bytesAt_take m p (show 24 ≤ 128 by omega), hst, split, List.take_left' hhl]
  let key := bytesAt m (p + 24) 32
  have hkey : VG.Spec.Poly1305.leNum (key.take 16) = wv r := by
    have e : key.take 16 = ((bytesAt m p 128).drop 24).take 16 := by
      rw [rind.spec.poly1305.bytesAt_drop m p (show 24 ≤ 128 by omega),
        rind.spec.poly1305.bytesAt_take _ _ (show 16 ≤ 128 - 24 by omega)]
      exact rind.spec.poly1305.bytesAt_take _ _ (show 16 ≤ 32 by omega)
    rw [e, hst, split, List.drop_left' hhl, List.take_left' hrl, leNum_words, wv_digits]
  have hcl : VG.Spec.Poly1305.clamp = clamp := rfl
  have hin : VG.Spec.Poly1305.Buffered m p key head := by
    have ht : head.take (16 * (head.length / 16)) = head := List.take_of_length_le (by omega)
    refine ⟨?_, ?_⟩
    · rw [ht]
      refine ⟨hl, rfl, ?_⟩
      rw [hkey, hcl, hr, vgAccumulate_eq _ _ hl, ← hh, h24, leNum_words, hv_digits]
    · rw [hl, List.drop_of_length_le (by omega)]
      rfl
  have hout' := post key head hin rfl
  rw [hn, hd] at hout'
  have hx : (head ++ poly1305_update_blocks blocks).length % 16 = 0 := by
    simp only [poly1305_update_blocks, List.length_append, List.length_map, List.length_flatMap]
    have : (List.map (fun a : Std.Array U8 16#usize => a.val.length) blocks.val).sum = 16 * blocks.val.length := by
      induction blocks.val with
      | nil => rfl
      | cons a l ih => simp [List.sum_cons] at ih ⊢; omega
    omega
  obtain ⟨⟨-, -, hacc⟩, -⟩ := hout'
  rw [List.take_of_length_le (l := head ++ poly1305_update_blocks blocks) (by omega), hkey, hcl, hr,
    vgAccumulate_eq _ _ hx, hout, leNum_words, ← hv_digits] at hacc
  have hb : poly1305_update_blocks blocks = bvs (blocks.val.flatMap (·.val)) := rfl
  rw [hb] at hacc
  refine ⟨?_, ?_⟩
  · rw [hacc]
    have := padBlocks_lt' (wv r) (head ++ bvs (blocks.val.flatMap (·.val)))
    unfold poly1305.p at this
    omega
  · rw [hacc, Nat.mod_eq_of_lt (padBlocks_lt' _ _)]

/-- `x &&& !15` clears the low four bits. -/
theorem and_not15 (x : BitVec 64) : (x &&& ~~~15#64).toNat = x.toNat - x.toNat % 16 := by
  have e : x &&& ~~~15#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
    by_cases h4 : i < 4
    · interval_cases i <;> simp
    · have : (15#64).getLsbD i = false := by
        rw [BitVec.getLsbD, BitVec.toNat_ofNat]
        apply Nat.testBit_lt_two_pow
        calc 15 % 2 ^ 64 = 15 := by norm_num
          _ < 2 ^ 4 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [this, h4, show 4 + (i - 4) = i by omega]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The count of a message's bytes rounded up to a block, modulo 2^64. -/
theorem round_up (x : BitVec 64) (n : Nat) (hx : x.toNat = n % 2 ^ 64) :
    (x + 15#64) &&& ~~~15#64 = BitVec.ofNat 64 (16 * ((n + 15) / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_not15, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hx]
  omega

/-! ## The wrappers -/

theorem update_ifma_spec (runs : PolyRuns) (t : low.x86_64.cpu.HaveIfmaForVgPoly1305) (whole : U64)
    (r : Std.Array U64 2#usize) (hr : clamp (wv r) = wv r) (head : List (BitVec 8))
    (h : Std.Array U64 3#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hw : whole.bv = BitVec.ofNat 64 head.length) (hl : head.length % 16 = 0)
    (hh : hv h = padBlocks (wv r) 0 head) (hb : 16 * blocks.length < 2 ^ 63) :
    low.x86_64.poly1305.update_ifma t h r whole blocks ⦃ h' =>
      Acc (wv r) h' (head ++ bvs (blocks.val.flatMap (·.val))) ⦄ := by
  apply WP.spec_mono (vg_poly1305_update_ifma_ffi runs.update_ifma t h r whole blocks
    (sysv_x86_64_call.vgpoly1305 (.poly1305_update_ifma t h r whole blocks hb)))
  rintro h' ⟨p, d, m, m', n, hn, hst, hd, hout, post⟩
  rw [hw] at post
  exact acc_of_update h h' r hr head blocks hl hh p d m m' n hn hst hd hout post

theorem update_avx2_spec (runs : PolyRuns) (t : low.x86_64.cpu.HaveAvx2) (whole : U64)
    (r : Std.Array U64 2#usize) (hr : clamp (wv r) = wv r) (head : List (BitVec 8))
    (h : Std.Array U64 3#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hw : whole.bv = BitVec.ofNat 64 head.length) (hl : head.length % 16 = 0)
    (hh : hv h = padBlocks (wv r) 0 head) (hb : 16 * blocks.length < 2 ^ 63) :
    low.x86_64.poly1305.update_avx2 t h r whole blocks ⦃ h' =>
      Acc (wv r) h' (head ++ bvs (blocks.val.flatMap (·.val))) ⦄ := by
  apply WP.spec_mono (vg_poly1305_update_avx2_ffi runs.update_avx2 t h r whole blocks
    (sysv_x86_64_call.vgpoly1305 (.poly1305_update_avx2 t h r whole blocks hb)))
  rintro h' ⟨p, d, m, m', n, hn, hst, hd, hout, post⟩
  rw [hw] at post
  exact acc_of_update h h' r hr head blocks hl hh p d m m' n hn hst hd hout post

/-! ## `Unbounded` -/

/-- VG's updates take at most half the address space. -/
theorem vg_to_spec : low.x86_64.poly1305.VG_TO ⦃ v => v.val < 2 ^ 63 ⦄ := by
  unfold low.x86_64.poly1305.VG_TO
  step*
  have := Usize.max_succ_eq_pow
  rw [v_post]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at this <;> omega

abbrev Unbounded := low.x86_64.poly1305.Unbounded

namespace Unbounded

def new (key : Std.Array U8 32#usize) : Result Unbounded := low.x86_64.poly1305.Unbounded.new key
def update (s : Unbounded) (bytes : Slice U8) : Result Unbounded :=
  low.x86_64.poly1305.Unbounded.add_bytes s bytes
def finish (s : Unbounded) : Result (Std.Array U8 16#usize) := low.x86_64.poly1305.Unbounded.finish s

/-- `s` has taken `msg` under `key`: its scalar state as `Streaming` says,
and the count of `msg`'s bytes, modulo 2^64. -/
def Tracks (key msg : List (BitVec 8)) (s : Unbounded) : Prop :=
  Streaming key msg s.poly ∧ s.count.val = msg.length % 2 ^ 64

theorem new_spec (k : Std.Array U8 32#usize) : new k ⦃ s => Tracks (spec.bvs k.val) [] s ⦄ := by
  unfold new low.x86_64.poly1305.Unbounded.new
  apply WP.spec_bind (poly_scalar.new_spec k)
  intro p hp
  exact (WP.spec_ok _).2 ⟨hp, rfl⟩

theorem update_spec (runs : RunsPoly) {key msg s} (hs : Tracks key msg s) (bytes : Slice U8) :
    update s bytes ⦃ out => Tracks key (msg ++ spec.bvs bytes.val) out ⦄ := by
  obtain ⟨hst, hc⟩ := hs
  obtain ⟨⟨oi, hoi⟩, ⟨oa, hoa⟩⟩ := runs.checks
  have hcount : (core.num.U64.wrapping_add s.count (UScalar.cast .U64 (Slice.len bytes))).val =
      (msg ++ spec.bvs bytes.val).length % 2 ^ 64 := by
    rw [wadd rfl, UScalar.cast_val_eq, Slice.len_val, hc, List.length_append, length_bvs]
    simp only [UScalarTy.U64_numBits_eq, Slice.length]
    omega
  have generic : (do
      let p ← s.poly.add_bytes bytes
      ok ({ poly := p, count := core.num.U64.wrapping_add s.count (UScalar.cast .U64 (Slice.len bytes)) } :
        Unbounded)) ⦃ out => Tracks key (msg ++ spec.bvs bytes.val) out ⦄ := by
    apply WP.spec_bind (poly_scalar.update_spec _ _ _ _ hst)
    intro q hq
    exact (WP.spec_ok _).2 ⟨hq, hcount⟩
  unfold update low.x86_64.poly1305.Unbounded.add_bytes
  simp only [lift, bind_ok]
  split
  · exact generic
  rename_i hfrom
  apply WP.spec_bind vg_to_spec
  intro top htop
  split
  · exact generic
  rename_i hto
  have h16 : 16 ≤ bytes.length := by
    simp only [low.x86_64.poly1305.VG_FROM] at hfrom; scalar_tac
  have h63 : bytes.length < 2 ^ 63 := by
    scalar_tac
  have hr : clamp (wv s.poly.r) = wv s.poly.r := by rw [hst.2.1, clamp_clamp]
  have hw (head : List (BitVec 8)) (hh : head.length = 16 * ((msg.length + 15) / 16)) :
      (core.num.U64.wrapping_add s.count 15#u64 &&& ~~~15#u64).bv = BitVec.ofNat 64 head.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hh, UScalar.bv_and, UScalar.bv_not, show (15#u64).bv = 15#64 from rfl, and_not15, UScalar.bv_toNat,
      wadd rfl, hc]
    simp only [BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
    scalar_tac
  simp only [hoi, hoa, bind_ok]
  cases oi with
  | some t =>
    simp only
    apply WP.spec_bind (add_bytes_by_spec _ _ s.poly key msg bytes hst h16 ?_)
    · intro q hq
      exact (WP.spec_ok _).2 ⟨hq, hcount⟩
    intro head h blocks hhl hh hb
    exact update_ifma_spec runs.vg t _ s.poly.r hr head h blocks (hw head hhl) (by omega) hh (by omega)
  | none =>
    cases oa with
    | none => exact generic
    | some t =>
      simp only
      apply WP.spec_bind (add_bytes_by_spec _ _ s.poly key msg bytes hst h16 ?_)
      · intro q hq
        exact (WP.spec_ok _).2 ⟨hq, hcount⟩
      intro head h blocks hhl hh hb
      exact update_avx2_spec runs.vg t _ s.poly.r hr head h blocks (hw head hhl) (by omega) hh (by omega)

theorem finish_spec {key msg s} (hs : Tracks key msg s) :
    finish s ⦃ t => spec.bvs t.val = poly1305.mac key msg ⦄ :=
  rind.x86_64.poly_simd.finish_spec s.poly key msg hs.1

def updates (s : Unbounded) : List (Slice U8) → Result Unbounded
  | [] => ok s
  | x::xs => do
    let q ← s.update x
    updates q xs

theorem updates_spec (runs : RunsPoly) {key msg s} (hs : Tracks key msg s) (xs : List (Slice U8)) :
    updates s xs ⦃ out => Tracks key (msg ++ spec.bvs (xs.flatMap (·.val))) out ⦄ := by
  induction xs generalizing s msg with
  | nil => simpa [updates,spec.bvs]
  | cons x xs ih =>
    unfold updates
    apply WP.spec_bind (update_spec runs hs x)
    intro q hq
    simpa only [List.flatMap_cons,spec.bvs,List.map_append,List.append_assoc] using ih hq

/-- RFC 8439 for any sequence of updates, including an incomplete last block. -/
theorem mac_spec_of_runs (runs : RunsPoly) (k : Std.Array U8 32#usize) (xs : List (Slice U8)) :
    (do
      let s ← new k
      let q ← updates s xs
      finish q) ⦃ t =>
      spec.bvs t.val = poly1305.mac (spec.bvs k.val) (spec.bvs (xs.flatMap (·.val))) ⦄ := by
  apply WP.spec_bind (new_spec k)
  intro s hs
  apply WP.spec_bind (updates_spec runs hs xs)
  intro q hq
  exact finish_spec hq

end Unbounded
end rind.x86_64.poly_simd
-- COPY-END x86_64
