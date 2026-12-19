module
public import Rind.X86_64.Poly1305Kernel
@[expose] public section
open rind.spec Aeneas Aeneas.Std Result rind.spec.poly1305.simd
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 low.generic.poly1305_simd poly_scalar
open low.generic.poly1305 (Poly1305)
open low.generic.blockwise (Blockwise)

theorem wp_spec_eq_ok {α} (m : Result α) (p : α → Prop) (h : m ⦃ p ⦄) :
    ∃ a, m = ok a ∧ p a := by
  induction m using Result.cases with
  | ret a =>
    refine ⟨a, rfl, ?_⟩
    exact (WP.spec_ok a).mp h
  | vis i k => exact False.elim ((WP.spec_vis i k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

def Valid (key msg : List (BitVec 8)) (s : State) : Prop :=
  Streaming key msg s.scalar ∧
  (s.has_powers = true → (Keys.mk (limbs s.r4) (limbs s.r8)).Valid (wv s.scalar.r))

theorem start_spec (key : Std.Array U8 32#usize) :
    State.new key ⦃ s => Valid (bvs key.val) [] s ⦄ := by
  unfold State.new
  apply WP.spec_bind (new_spec key)
  intro p hp
  exact (WP.spec_ok _).2 ⟨hp, by simp⟩

def flush (p : Poly1305) (o : Option (Std.Array U8 16#usize)) (b : Blockwise 16#usize) : Result Poly1305 :=
  match o with
  | none => ok {p with bw := b}
  | some block => Poly1305.process_whole_block {p with bw := b} block

/-- With at least a block still available, add_leading either did nothing
or completed the partial block. Either way no bytes remain buffered. -/
theorem take_spec (p : Poly1305) (b : Blockwise 16#usize) (pre : List (BitVec 8))
    (hl : pre.length % 16 = 0) (ha : Acc (wv p.r) p.h pre) (hr : Clamped p.r)
    (hz : b.used.val = 0 ∨ b.used.val = 16) :
    chacha20.low.generic.blockwise.Blockwise.take b ⦃ o b' =>
      flush p o b'
      ⦃ q => q.r = p.r ∧ q.s = p.s ∧ q.bw.used.val = 0 ∧
        (pre ++ bvs (pending b)).length % 16 = 0 ∧ Acc (wv p.r) q.h (pre ++ bvs (pending b)) ⦄ ⦄ := by
  unfold chacha20.low.generic.blockwise.Blockwise.take flush
  split
  · rename_i he
    simp only [WP.spec_ok]
    apply WP.spec_mono (process_whole_block_spec { p with bw := { b with used := 0#usize } }
      b.buffer pre hl hr ha)
    rintro q ⟨hqr,hqs,hqb,hqh⟩
    rw [hqb,show pending b = b.buffer.val by simp [pending,he]]
    refine ⟨hqr,hqs,rfl,?_,hqh⟩
    have len : b.buffer.val.length = 16 := b.buffer.property
    rw [List.length_append,length_bvs,len]; omega
  · rename_i he
    have hu := hz.resolve_right (fun h => he (UScalar.eq_of_val_eq h))
    simp [pending,hu,bvs,hl,ha]

theorem first_spec (s : Slice U8) (hl : 64 ≤ s.length) :
    core.slice.Slice.split_first_chunk 64#usize s ⦃ o =>
      ∃ a b, o = some (a,b) ∧ a.val ++ b.val = s.val ⦄ := by
  unfold core.slice.Slice.split_first_chunk
  rw [dite_eq_left (show (64#usize).val ≤ s.length from hl)]
  exact (WP.spec_ok _).2 ⟨_,_,rfl,by simp⟩

theorem extra_spec (l : List Four) (h : (l.flatMap (·.val)).length < 128) :
    l.head?.toList = l := by
  rcases l with _ | ⟨x, _ | ⟨y,ys⟩⟩
  · rfl
  · rfl
  · have hx : x.val.length = 64 := x.property
    have hy : y.val.length = 64 := y.property
    simp only [List.flatMap_cons,List.length_append,hx,hy] at h
    omega

theorem cache_spec (s : State) (q : Poly1305)
    (hk : s.has_powers = true → (Keys.mk (limbs s.r4) (limbs s.r8)).Valid (wv q.r)) :
    (if s.has_powers then ok (q,s.r4,s.r8,s.has_powers) else do
      let (a,b) ← compute_powers q.r
      ok (q,a,b,true)) ⦃ p a b cached => p = q ∧ cached = true ∧
        (Keys.mk (limbs a) (limbs b)).Valid (wv q.r) ⦄ := by
  split
  · rename_i h
    exact (WP.spec_ok _).2 ⟨rfl,h,hk h⟩
  · apply WP.spec_bind (powers_spec q.r)
    rintro ⟨a,b⟩ h
    exact (WP.spec_ok _).2 ⟨rfl,rfl,h⟩

theorem simd_spec (o : Layout) (s : State) (key msg : List (BitVec 8)) (bytes : Slice U8)
    (hs : Valid key msg s) (hl : 1024 ≤ bytes.length) :
    s.add_bytes_simd driver bytes o ⦃ out => Valid key (msg ++ bvs bytes.val) out ⦄ := by
  obtain ⟨⟨hr,hrk,hsk,pre,h16,ha,hu,rfl⟩,hk⟩ := hs
  unfold State.add_bytes_simd
  apply WP.spec_bind (leading_spec _ _ hu)
  rintro ⟨rest,b⟩ ⟨hb,hz,hinput⟩
  have len : 64 ≤ rest.length := by
    have := congrArg List.length hinput
    simp only [List.length_append,pending,List.length_take] at this
    unfold Slice.length at *
    omega
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (take_spec _ b pre h16 ha hr (by omega))
  rintro ⟨opt,b'⟩ htake
  simp only [uncurry_apply_pair] at htake ⊢
  unfold flush at htake
  apply WP.spec_bind htake
  rintro q ⟨hqr,hqs,hz',hpre,hacc⟩
  apply WP.spec_bind (first_spec rest len)
  rintro _ ⟨first,more,rfl,he⟩
  simp only [core.option.Option.expect,ofOption,bind_ok,uncurry_apply_pair]
  apply WP.spec_bind (cache_spec s q (by rw [hqr]; exact hk))
  rintro ⟨q1,a,c,cached⟩ ⟨eq1,eq2,hk'⟩
  subst q1 cached
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (init_spec _ first hacc.1)
  intro p hp
  apply WP.spec_bind (rind.as_chunks_spec 128#usize (by decide) more)
  rintro ⟨chunks,rem⟩ ⟨hchunks,hlrem⟩
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (rind.as_chunks_spec 64#usize (by decide) rem)
  rintro ⟨extra,tail⟩ ⟨hextra,hltail⟩
  simp only [uncurry_apply_pair,core.slice.Slice.first,bind_ok]
  rw [← hqr] at hacc
  apply WP.spec_bind (driver_spec o p a c chunks extra.val.head? first _ _ _ hp hk' hpre hacc)
  intro rows hrows
  apply WP.spec_bind (horner_spec rows q.r hrows.1 (by rw [hqr]; exact hr))
  rintro h ⟨hbound,heval⟩
  have short : extra.val.head?.toList = extra.val := by
    apply extra_spec
    have := congrArg List.length hextra
    rw [List.length_append] at this
    change rem.val.length = more.val.length % 128 at hlrem
    exact lt_of_le_of_lt (Nat.le.intro this) (by rw [hlrem]; exact Nat.mod_lt _ (by decide))
  let done := pre ++ bvs (pending b) ++ bvs (first.val ++ dataBytes chunks.val extra.val.head?)
  have bytesEq : first.val ++ dataBytes chunks.val extra.val.head? ++ tail.val = rest.val := by
    simp only [dataBytes,short,List.append_assoc,hextra,hchunks,he]
  have aligned : done.length % 16 = 0 := by
    have l1 := congrArg List.length bytesEq
    have l2 := congrArg List.length he
    have firstLen : first.val.length = 64 := first.property
    simp only [List.length_append] at l1 l2
    change rem.val.length = more.val.length % 128 at hlrem
    change tail.val.length = rem.val.length % 64 at hltail
    unfold done
    simp only [List.length_append,length_bvs] at hpre ⊢
    omega
  have msgEq : pre ++ bvs (pending s.scalar.bw) ++ bvs bytes.val = done ++ bvs tail.val := by
    unfold done
    simp only [bvs,List.append_assoc,← List.map_append,bytesEq,hinput]
  have valid : Streaming key done {q with h := h} := by
    refine ⟨by show Clamped q.r; rwa [hqr], hqr ▸ hrk,hqs ▸ hsk,done,aligned,
      ⟨hbound,heval.trans hrows.2⟩,by change q.bw.used.val < 16; omega,?_⟩
    simp [pending,hz',bvs]
  rw [msgEq]
  have zero : q.bw.used = 0#usize := UScalar.eq_of_val_eq hz'
  suffices (do
      let p ← Poly1305.add_bytes {q with h := h} tail
      ok (State.mk p a c true)) ⦃ out => Valid key (done ++ bvs tail.val) out ⦄ by
    obtain ⟨⟨full,t⟩,splitTail,_⟩ := wp_spec_eq_ok _ _ (rind.as_chunks_spec 16#usize (by decide) tail)
    simp only [Poly1305.add_bytes,chacha20.low.generic.blockwise.Blockwise.add_leading,
      chacha20.low.generic.blockwise.Blockwise.take,zero,↓reduceIte,bind_ok,uncurry_apply_pair,
      show (0#usize) ≠ 16#usize by decide,splitTail,Std.bind_assoc] at this ⊢
    exact this
  apply WP.spec_bind (poly_scalar.update_spec _ _ _ tail valid)
  intro out hout
  apply (WP.spec_ok _).2
  refine ⟨hout,fun _ => ?_⟩
  change (Keys.mk (limbs a) (limbs c)).Valid (wv out.r)
  rw [hout.2.1,← hrk,← hqr]
  exact hk'

theorem add_spec (o : Layout) (s : State) (key msg : List (BitVec 8)) (bytes : Slice U8)
    (hs : Valid key msg s) :
    s.add_bytes driver bytes o ⦃ out => Valid key (msg ++ bvs bytes.val) out ⦄ := by
  unfold State.add_bytes
  simp only
  split
  · apply WP.spec_bind (poly_scalar.update_spec _ _ _ bytes hs.1)
    intro out hout
    apply (WP.spec_ok _).2
    refine ⟨hout,fun h => ?_⟩
    change (Keys.mk (limbs s.r4) (limbs s.r8)).Valid (wv out.r)
    rw [hout.2.1,← hs.1.2.1]
    exact hs.2 h
  · rename_i hl
    exact simd_spec _ _ _ _ _ hs (by unfold MIN_SIMD_BYTES at hl; scalar_tac)

end rind.x86_64.poly_simd
