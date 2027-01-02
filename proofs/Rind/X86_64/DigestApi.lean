module
public import Rind.X86_64.Sha
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The translated digest API

The context and output of each algorithm reduce to its concrete mid-level
state and fixed-size array. The streaming argument works for any partition,
including an empty list of chunks. Each caller supplies its own length bounds.
-/

namespace rind.x86_64

section
variable {H S : Type} {n : Usize} (a : high.digest.Algorithm H (Array U8 n) S)

/-- Both byte views of the returned fixed array have the same contents. -/
theorem digest_views (h : a.coreconvertAsRefSelf_OutputSliceU8Inst =
    Array.Insts.CoreConvertAsRefSlice U8 n) (d : Array U8 n) :
    high.digest.Digest.as_bytes a d = ok d ∧
    high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref a d = ok d.to_slice := by
  unfold high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Forking and consuming finish return the same result. Reset also restarts
the context. All three use the translated Rust entry guard. -/
theorem digest_finishes (c : S) (P : Array U8 n → Prop) (Q : S → Prop)
    (hf : high.digest.Context.fork_finish a c ⦃ P ⦄)
    (hn : high.digest.Context.new a ⦃ Q ⦄) :
    (high.digest.Context.finish a c ⦃ P ⦄) ∧
    (high.digest.Context.finish_reset a c ⦃ r => P r.1 ∧ Q r.2 ⦄) := by
  refine ⟨hf, ?_⟩
  unfold high.digest.Context.finish_reset
  step with hf as ⟨d, hd⟩
  step with hn as ⟨c', hc⟩
  exact ⟨hd, hc⟩

theorem digest_updates (C : List U8 → S → Prop) (chunks : List (Slice U8))
    (p : List U8) (c : S) (hc : C p c)
    (hu : ∀ m s b, C m s → b ∈ chunks →
      m.length + b.length ≤ p.length + (chunks.flatMap (·.val)).length →
      high.digest.Context.update a s b ⦃ s' => C (m ++ b.val) s' ⦄) :
    chunks.foldlM (high.digest.Context.update a) c ⦃ c' =>
      C (p ++ chunks.flatMap (·.val)) c' ⦄ := by
  induction chunks generalizing c p with
  | nil => simpa [pure_tc_eq, WP.spec_ok] using hc
  | cons b bs ih =>
    simp only [List.foldlM_cons, List.flatMap_cons, List.length_append] at hu ⊢
    step with hu p c b hc (by simp) (by simp [Slice.length]) as ⟨c', hc'⟩
    rw [← List.append_assoc]
    apply ih _ _ hc'
    intro m s x hs hx hl
    exact hu m s x hs (List.mem_cons_of_mem _ hx) (by rw [List.length_append] at hl; omega)

/-- The public one-shot operation, observed through its byte view. -/
def DigestResult (data : Slice U8) (P : List U8 → Prop) : Prop :=
  (do
    let d ← high.digest.digest a data
    high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref a d) ⦃ b => P b.val ⦄

theorem digest_result (data : Slice U8) (P : List U8 → Prop)
    (ha : a.coreconvertAsRefSelf_OutputSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 n)
    (hh : a.OperationsInst.hash data ⦃ d => P d.val ⦄)
    (he : low.entry.Entry.new_secret ⦃ _ => True ⦄) :
    DigestResult a data P := by
  simp only [DigestResult, high.digest.digest, Std.bind_assoc, bind_ok]
  step with he as ⟨e⟩
  step with hh as ⟨d, hd⟩
  rw [(digest_views a ha d).2]
  exact (WP.spec_ok _).mpr (by simpa [Array.val_to_slice] using hd)

/-- The public streaming operation, observed through its byte view. -/
def StreamResult (chunks : List (Slice U8)) (P : List U8 → Prop) : Prop :=
  (do
    let c ← high.digest.Context.new a
    let c ← chunks.foldlM (high.digest.Context.update a) c
    let d ← high.digest.Context.finish a c
    high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref a d) ⦃ b => P b.val ⦄

theorem stream_result (chunks : List (Slice U8)) (P : List U8 → Prop) (C : List U8 → S → Prop)
    (ha : a.coreconvertAsRefSelf_OutputSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 n)
    (hn : a.OperationsInst.initial ⦃ c => C [] c ⦄)
    (hu : ∀ m s b, C m s → b ∈ chunks →
      m.length + b.length ≤ (chunks.flatMap (·.val)).length →
      a.OperationsInst.update s b ⦃ s' => C (m ++ b.val) s' ⦄)
    (hf : ∀ s, C (chunks.flatMap (·.val)) s → a.OperationsInst.finish s ⦃ d => P d.val ⦄)
    (he : low.entry.Entry.new_secret ⦃ _ => True ⦄) :
    StreamResult a chunks P := by
  unfold StreamResult high.digest.Context.new
  simp only [Std.bind_assoc, bind_ok]
  step with hn as ⟨c, hc⟩
  have update : ∀ m s b, C m s → b ∈ chunks →
      m.length + b.length ≤ ([] : List U8).length + (chunks.flatMap (·.val)).length →
      high.digest.Context.update a s b ⦃ s' => C (m ++ b.val) s' ⦄ := by
    intro m s b hs hb hl
    unfold high.digest.Context.update
    step with hu m s b hs hb (by simpa using hl) as ⟨s', hs'⟩
    exact hs'
  step with digest_updates a C chunks [] c hc update as ⟨s, hs⟩
  simp only [high.digest.Context.finish, high.digest.Context.fork_finish, Std.bind_assoc, bind_ok]
  step with he as ⟨e⟩
  step with hf s hs as ⟨d, hd⟩
  rw [(digest_views a ha d).2]
  exact (WP.spec_ok _).mpr (by simpa [Array.val_to_slice] using hd)

end

abbrev Sha256Algorithm := high.digest.Sha256.Insts.RindHighDigestAlgorithmArrayU832Sha256Context
abbrev Sha256Context := high.digest.Context high.digest.Sha256 (Array U8 32#usize) mid.sha2.Sha256Context

theorem digest_spec (hb : Sha256Blocks) (data : Slice U8) (hl : data.length ≤ maxInput) :
    high.digest.digest Sha256Algorithm data ⦃ d => bv d.val = sha256.hash (bv data.val) ⦄ := by
  obtain ⟨e, he⟩ := hb.entry
  unfold high.digest.digest
  rw [he, bind_ok]
  simp only [high.digest.Sha256.Insts.RindHighDigestOperationsArrayU832Sha256Context.hash]
  step with sha256_new_spec as ⟨s, hs⟩
  step with sha256_finish_with_spec hb [] s data hs
    (by simp only [List.length_nil, Nat.zero_add]; unfold maxInput at hl; omega) as ⟨r, hr⟩
  exact hr

theorem digest_ctx_new_spec :
    high.digest.Context.new Sha256Algorithm ⦃ c => Sha256Ctx [] c ⦄ := by
  simp only [high.digest.Context.new, high.digest.Sha256.Insts.RindHighDigestOperationsArrayU832Sha256Context.initial,
    mid.sha2.Sha256Context.new, Std.bind_assoc]
  step with sha256_new_spec as ⟨s, hs⟩
  step with sha256_resume_spec [] s hs as ⟨c, hc⟩
  exact hc

theorem digest_ctx_update_spec (hb : Sha256Blocks) (p : List U8) (c : Sha256Context)
    (hc : Sha256Ctx p c) (data : Slice U8) (hl : p.length + data.length ≤ maxInput) :
    high.digest.Context.update Sha256Algorithm c data ⦃ c' => Sha256Ctx (p ++ data.val) c' ⦄ := by
  simp only [high.digest.Context.update, high.digest.Sha256.Insts.RindHighDigestOperationsArrayU832Sha256Context.update]
  step with sha256_ctx_update_spec hb p c data hc hl as ⟨c', hc'⟩
  exact hc'

theorem digest_ctx_fork_finish_spec (hb : Sha256Blocks) (p : List U8) (c : Sha256Context)
    (hc : Sha256Ctx p c) (hl : p.length ≤ maxInput) :
    high.digest.Context.fork_finish Sha256Algorithm c ⦃ d => bv d.val = sha256.hash (bv p) ⦄ := by
  obtain ⟨e, he⟩ := hb.entry
  simp only [high.digest.Context.fork_finish, he, bind_ok,
    high.digest.Sha256.Insts.RindHighDigestOperationsArrayU832Sha256Context.finish]
  step with sha256_ctx_finish_spec hb p c hc hl as ⟨r, hr⟩
  exact hr

theorem digest_ctx_finish_spec (hb : Sha256Blocks) (p : List U8) (c : Sha256Context)
    (hc : Sha256Ctx p c) (hl : p.length ≤ maxInput) :
    high.digest.Context.finish Sha256Algorithm c ⦃ d => bv d.val = sha256.hash (bv p) ⦄ :=
  digest_ctx_fork_finish_spec hb p c hc hl

theorem sha256_context (hb : Sha256Blocks) (chunks : List (Slice U8))
    (hl : (chunks.flatMap (·.val)).length ≤ maxInput) :
    (do
      let c ← high.digest.Context.new Sha256Algorithm
      let c ← chunks.foldlM (high.digest.Context.update Sha256Algorithm) c
      let d ← high.digest.Context.finish Sha256Algorithm c
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref Sha256Algorithm d) ⦃ b =>
        b.length = 32 ∧ bv b.val = sha256.hash (bv (chunks.flatMap (·.val))) ⦄ := by
  step with digest_ctx_new_spec as ⟨c, hc⟩
  step with digest_updates Sha256Algorithm Sha256Ctx chunks [] c hc
    (fun m s b hs _hb hm => digest_ctx_update_spec hb m s hs b (by
      exact hm.trans (by simpa using hl)))
    as ⟨c', hc'⟩
  step with digest_ctx_finish_spec hb _ c' hc' (by simpa using hl) as ⟨d, hd⟩
  rw [(digest_views Sha256Algorithm rfl d).2]
  simpa [WP.spec_ok] using hd

abbrev Sha1Algorithm := high.digest.Sha1.Insts.RindHighDigestAlgorithmArrayU820Sha1Context
abbrev Sha1Context := high.digest.Context high.digest.Sha1 (Array U8 20#usize) mid.sha1.Sha1Context

theorem sha1_hash_spec (hb : Sha1Blocks) (data : Slice U8) (hl : data.length ≤ maxInput) :
    high.digest.Sha1.Insts.RindHighDigestOperationsArrayU820Sha1Context.hash data
      ⦃ d => bv d.val = sha1.hash (bv data.val) ⦄ := by
  unfold high.digest.Sha1.Insts.RindHighDigestOperationsArrayU820Sha1Context.hash
  step with sha1_new_spec as ⟨s, hs⟩
  step with sha1_finish_with_spec hb [] s data hs
    (by simp only [List.length_nil, Nat.zero_add]; unfold maxInput at hl; omega) as ⟨r, hr⟩
  exact hr

theorem sha1_digest_spec (hb : Sha1Blocks) (data : Slice U8) (hl : data.length ≤ maxInput) :
    high.digest.digest Sha1Algorithm data ⦃ d => bv d.val = sha1.hash (bv data.val) ⦄ := by
  obtain ⟨e, he⟩ := hb.entry
  unfold high.digest.digest
  rw [he, bind_ok]
  step with sha1_hash_spec hb data hl as ⟨r, hr⟩
  exact hr

theorem sha1_context_new :
    high.digest.Context.new Sha1Algorithm ⦃ c => Sha1Ctx [] c ⦄ := by
  simp only [high.digest.Context.new, high.digest.Sha1.Insts.RindHighDigestOperationsArrayU820Sha1Context.initial,
    mid.sha1.Sha1Context.new, Std.bind_assoc]
  step with sha1_new_spec as ⟨s, hs⟩
  step with sha1_resume_spec [] s hs as ⟨c, hc⟩
  exact hc

theorem sha1_context_update (hb : Sha1Blocks) (p : List U8) (c : Sha1Context)
    (hc : Sha1Ctx p c) (data : Slice U8) (hl : p.length + data.length ≤ maxInput) :
    high.digest.Context.update Sha1Algorithm c data ⦃ c' => Sha1Ctx (p ++ data.val) c' ⦄ := by
  simp only [high.digest.Context.update, high.digest.Sha1.Insts.RindHighDigestOperationsArrayU820Sha1Context.update]
  step with sha1_ctx_update_spec hb p c data hc hl as ⟨c', hc'⟩
  exact hc'

theorem sha1_context_fork_finish (hb : Sha1Blocks) (p : List U8) (c : Sha1Context)
    (hc : Sha1Ctx p c) (hl : p.length ≤ maxInput) :
    high.digest.Context.fork_finish Sha1Algorithm c ⦃ d => bv d.val = sha1.hash (bv p) ⦄ := by
  obtain ⟨e, he⟩ := hb.entry
  simp only [high.digest.Context.fork_finish, he, bind_ok,
    high.digest.Sha1.Insts.RindHighDigestOperationsArrayU820Sha1Context.finish]
  step with sha1_ctx_finish_spec hb p c hc hl as ⟨r, hr⟩
  exact hr

theorem sha1_context_finish (hb : Sha1Blocks) (p : List U8) (c : Sha1Context)
    (hc : Sha1Ctx p c) (hl : p.length ≤ maxInput) :
    high.digest.Context.finish Sha1Algorithm c ⦃ d => bv d.val = sha1.hash (bv p) ⦄ :=
  sha1_context_fork_finish hb p c hc hl

theorem sha1_context (hb : Sha1Blocks) (chunks : List (Slice U8))
    (hl : (chunks.flatMap (·.val)).length ≤ maxInput) :
    (do
      let c ← high.digest.Context.new Sha1Algorithm
      let c ← chunks.foldlM (high.digest.Context.update Sha1Algorithm) c
      let d ← high.digest.Context.finish Sha1Algorithm c
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref Sha1Algorithm d) ⦃ b =>
        b.length = 20 ∧ bv b.val = sha1.hash (bv (chunks.flatMap (·.val))) ⦄ := by
  step with sha1_context_new as ⟨c, hc⟩
  step with digest_updates Sha1Algorithm Sha1Ctx chunks [] c hc
    (fun m s b hs _hb hm => sha1_context_update hb m s hs b (by
      exact hm.trans (by simpa using hl)))
    as ⟨c', hc'⟩
  step with sha1_context_finish hb _ c' hc' (by simpa using hl) as ⟨d, hd⟩
  rw [(digest_views Sha1Algorithm rfl d).2]
  simpa [WP.spec_ok] using hd

end rind.x86_64
