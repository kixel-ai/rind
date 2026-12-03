module
public import Rind.Xmd.Refinement
public import Rind.X86_64.Sha512
@[expose] public section

/-!
# RFC 9380 over the translated SHA-2 contexts

Each Xmd instance takes the input block length and digest array size from
its concrete Rust context. The common proof in `Rind.Xmd.Refinement` uses
its constructor, update and finish contracts. `admin/prove` copies this
file for aarch64, where the existing SHA proofs select that target's
block routines.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.xmd

namespace rind.x86_64

private def xmdOps (B : Usize) {C : Type} {L : Usize} (start : Result C)
    (update : C → Slice U8 → Result C) (finish : C → Result (Std.Array U8 L)) : rind.xmd.Ops C where
  blockSize := B.val
  digestSize := L.val
  new := start
  update := fun c bytes =>
    if h : (ofBv bytes).length ≤ Usize.max then update c (Slice.from (ofBv bytes) h)
    else fail .panic
  finish := fun c => do
    let d ← finish c
    ok (bv d.val)

private theorem bv_ofBv (bytes : Bytes) : bv (ofBv bytes) = bytes := by
  simp [bv, ofBv, List.map_map, Function.comp_def]

private theorem xmdContract {C : Type} {B L : Usize}
    {start : Result C} {update : C → Slice U8 → Result C}
    {finish : C → Result (Std.Array U8 L)} (hash : Bytes → Bytes) (maxLen : Nat)
    (absorb : List U8 → C → Prop)
    (hL : 0 < L.val) (hL64 : L.val ≤ 64) (hB : B.val ≤ 128)
    (hmin : 321 ≤ maxLen) (hmax : maxLen ≤ Usize.max)
    (hlen : ∀ m, (hash m).length = L.val)
    (hnew : start ⦃ c => absorb [] c ⦄)
    (hupdate : ∀ m c (bytes : Slice U8), absorb m c → m.length + bytes.length ≤ maxLen →
      update c bytes ⦃ c' => absorb (m ++ bytes.val) c' ⦄)
    (hfinish : ∀ m c, absorb m c → m.length ≤ maxLen →
      finish c ⦃ digest => bv digest.val = hash (bv m) ⦄) :
    rind.xmd.Contract (xmdOps B start update finish) hash maxLen (fun m c => absorb (ofBv m) c) where
  digestPos := hL
  digestBound := hL64
  blockBound := hB
  smallInput := hmin
  digestLength := hlen
  new := hnew
  update := fun m c bytes hc bound => by
    have hs : (ofBv bytes).length ≤ Usize.max := by
      simp only [ofBv, List.length_map]
      omega
    simp only [xmdOps, dite_eq_left hs]
    have := hupdate (ofBv m) c (Slice.from (ofBv bytes) hs) hc (by
      simpa [ofBv, Slice.length] using bound)
    simpa [ofBv] using this
  finish := fun m c hc bound => by
    simp only [xmdOps]
    apply WP.spec_bind (hfinish (ofBv m) c hc (by simpa [ofBv] using bound))
    intro digest hd
    simpa only [WP.spec_ok, bv_ofBv] using hd

open mid.sha2 in
@[no_expose] def sha256Xmd :=
  xmdOps Sha256Context.BLOCK_SZ Sha256Context.new Sha256Context.update Sha256Context.finish

open mid.sha2 in
@[no_expose] def sha384Xmd :=
  xmdOps Sha512Context.BLOCK_SZ Sha384Context.new Sha384Context.update Sha384Context.finish

open mid.sha2 in
@[no_expose] def sha512Xmd :=
  xmdOps Sha512Context.BLOCK_SZ Sha512Context.new Sha512Context.update Sha512Context.finish

private theorem usizeMax64 (h64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, h64]

private theorem sha256XmdContract (h64 : System.Platform.numBits = 64) (hb : Sha256Blocks) :
    rind.xmd.Contract sha256Xmd sha256.hash maxInput (fun m c => Sha256Ctx (ofBv m) c) := by
  unfold sha256Xmd
  apply xmdContract sha256.hash maxInput Sha256Ctx (by decide) (by decide)
    (by simp [mid.sha2.Sha256Context.BLOCK_SZ])
  · simp [maxInput, U64.max_eq]
  · rw [usizeMax64 h64]
    simp [maxInput, U64.max_eq]
  · exact sha256_hash_length
  · unfold mid.sha2.Sha256Context.new
    step with sha256_new_spec as ⟨s, hs⟩
    exact sha256_resume_spec [] s hs
  · exact sha256_ctx_update_spec hb
  · exact sha256_ctx_finish_spec hb

private theorem sha384XmdContract (h64 : System.Platform.numBits = 64) (h : RunsSha512) :
    rind.xmd.Contract sha384Xmd sha384Bytes (2 ^ 64 - 1)
      (fun m c => Hashed sha384Iv c.inner (ofBv m)) := by
  unfold sha384Xmd
  apply xmdContract sha384Bytes (2 ^ 64 - 1) (fun p (c : mid.sha2.Sha384Context) => Hashed sha384Iv c.inner p)
    (by decide) (by decide) (by simp [mid.sha2.Sha512Context.BLOCK_SZ]) (by decide) (by rw [usizeMax64 h64])
  · intro m
    simp [sha384Bytes, bv, sha384, sha512Words_length sha384Iv rfl]
  · simpa only [high.hash.Sha384Context.Insts.RindHighDigestVariant.NEW, Std.bind_pure] using
      sha384_variant_new
  · intro p c bytes hc bound
    unfold mid.sha2.Sha384Context.update
    step with context_update_spec h _ c.inner p bytes hc (by omega) as ⟨c', hc'⟩
    exact hc'
  · intro p c hc _
    unfold mid.sha2.Sha384Context.finish
    step with context_finish_spec h _ c.inner p hc as ⟨d, hd⟩
    step with sha384_truncate_spec d as ⟨t, ht⟩
    rw [ht, hd, sha384Bytes, ofBv_bv, sha384]

private theorem sha512XmdContract (h64 : System.Platform.numBits = 64) (h : RunsSha512) :
    rind.xmd.Contract sha512Xmd sha512Bytes (2 ^ 64 - 1)
      (fun m c => Hashed sha512Iv c (ofBv m)) := by
  unfold sha512Xmd
  apply xmdContract sha512Bytes (2 ^ 64 - 1) (fun p c => Hashed sha512Iv c p)
    (by decide) (by decide) (by simp [mid.sha2.Sha512Context.BLOCK_SZ]) (by decide) (by rw [usizeMax64 h64])
  · intro m
    simp [sha512Bytes, bv, sha512, sha512Words_length sha512Iv rfl]
  · simpa only [high.hash.Sha512Context.Insts.RindHighDigestVariant.NEW, Std.bind_pure] using
      sha512_variant_new
  · intro p c bytes hc bound
    exact context_update_spec h _ c p bytes hc (by omega)
  · intro p c hc _
    apply WP.spec_mono (context_finish_spec h _ c p hc)
    intro d hd
    rw [hd, sha512Bytes, ofBv_bv, sha512]

/-- Copies the borrowed message parts without changing their order or bytes. -/
def xmdParts (msg : Slice (Slice U8)) : List Bytes := msg.val.map (fun part => bv part.val)

theorem expand_message_xmd_sha256 (h64 : System.Platform.numBits = 64) (hb : Sha256Blocks)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (bound : valid out.length 32 dst.length →
      rind.xmd.HashBounds sha256Xmd maxInput (xmdParts msg).flatten (bv dst.val)) :
    rind.xmd.expandMessageXmd sha256Xmd (xmdParts msg) (bv dst.val) (bv out.val) =
      ok (rind.xmd.expected sha256.hash 64 32 (xmdParts msg).flatten (bv dst.val) (bv out.val)) := by
  have result := rind.xmd.expandEq (sha256XmdContract h64 hb) (xmdParts msg) (bv dst.val) (bv out.val)
    (by simpa [bv, sha256Xmd, xmdOps] using bound)
  simpa [sha256Xmd, xmdOps, mid.sha2.Sha256Context.BLOCK_SZ] using result

theorem expand_message_xmd_sha384 (h64 : System.Platform.numBits = 64) (h : RunsSha512)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (bound : valid out.length 48 dst.length →
      rind.xmd.HashBounds sha384Xmd (2 ^ 64 - 1) (xmdParts msg).flatten (bv dst.val)) :
    rind.xmd.expandMessageXmd sha384Xmd (xmdParts msg) (bv dst.val) (bv out.val) =
      ok (rind.xmd.expected sha384Bytes 128 48 (xmdParts msg).flatten (bv dst.val) (bv out.val)) := by
  have result := rind.xmd.expandEq (sha384XmdContract h64 h) (xmdParts msg) (bv dst.val) (bv out.val)
    (by simpa [bv, sha384Xmd, xmdOps] using bound)
  simpa [sha384Xmd, xmdOps, mid.sha2.Sha512Context.BLOCK_SZ] using result

theorem expand_message_xmd_sha512 (h64 : System.Platform.numBits = 64) (h : RunsSha512)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (bound : valid out.length 64 dst.length →
      rind.xmd.HashBounds sha512Xmd (2 ^ 64 - 1) (xmdParts msg).flatten (bv dst.val)) :
    rind.xmd.expandMessageXmd sha512Xmd (xmdParts msg) (bv dst.val) (bv out.val) =
      ok (rind.xmd.expected sha512Bytes 128 64 (xmdParts msg).flatten (bv dst.val) (bv out.val)) := by
  have result := rind.xmd.expandEq (sha512XmdContract h64 h) (xmdParts msg) (bv dst.val) (bv out.val)
    (by simpa [bv, sha512Xmd, xmdOps] using bound)
  simpa [sha512Xmd, xmdOps, mid.sha2.Sha512Context.BLOCK_SZ] using result

end rind.x86_64
