module
public import Rind.X86_64.Poly1305Init
@[expose] public section
open rind.spec Aeneas Aeneas.Std Result rind.spec.poly1305.simd rind.spec.poly1305
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 low.generic.poly1305_simd poly_scalar

abbrev Four := Std.Array U8 64#usize
abbrev Eight := Std.Array U8 128#usize

def pack (v : simd.Vector) : Rows :=
  let col (f : Lane → Nat) := Std.Array.make 4#usize
    ([0,1,2,3].map fun i => (⟨BitVec.ofNat 32 (f (v i))⟩ : U32))
  Std.Array.make 5#usize [col Lane.x0,col Lane.x1,col Lane.x2,col Lane.x3,col Lane.x4]

theorem pack_row (v : simd.Vector) (h : ∀ i, (v i).bounded) : row (pack v) = v := by
  funext i
  have digit (f : Lane → Nat) :
      (([0,1,2,3].map fun j => (⟨BitVec.ofNat 32 (f (v j))⟩ : U32))[i.val]!).val =
        f (v i) % 2^32 := by fin_cases i <;> rfl
  let get (f : Lane → Nat) := (([0,1,2,3].map fun j =>
    (⟨BitVec.ofNat 32 (f (v j))⟩ : U32))[i.val]!).val
  change Lane.mk (get Lane.x0) (get Lane.x1) (get Lane.x2) (get Lane.x3) (get Lane.x4) = _
  unfold get
  rw [digit Lane.x0,digit Lane.x1,digit Lane.x2,digit Lane.x3,digit Lane.x4]
  obtain ⟨ha,hb,hc,hd,he⟩ := bounded_fits (h i)
  rw [Nat.mod_eq_of_lt (show (v i).x0 < 2^32 by omega),
    Nat.mod_eq_of_lt (show (v i).x1 < 2^32 by omega),
    Nat.mod_eq_of_lt (show (v i).x2 < 2^32 by omega),
    Nat.mod_eq_of_lt (show (v i).x3 < 2^32 by omega),
    Nat.mod_eq_of_lt (show (v i).x4 < 2^32 by omega)]

def pair (x : Eight) := (group (x.val.take 64),group (x.val.drop 64))

def driver : core.ops.function.FnOnce Layout
    (Rows × Limbs × Limbs × Slice Eight × Option Four) Rows :=
  ⟨fun o (p,a,b,chunks,extra) => ok (pack (run o ⟨limbs a,limbs b⟩ (row p)
    (chunks.val.map pair) (extra.map fun x => group x.val)))⟩

theorem serial_spec (r h a : Nat) (l : List U8) (hl : l.length = 64) (ha : h % P = a) :
    serial r h (group l) % P = padBlocks r a (bvs l) := by
  have step (n x : Nat) (hn : n < 4)
      (hx : x % P = padBlocks r a ((bvs l).take (16*n))) :
      (x + block (group l) ⟨n,hn⟩) * r % P = padBlocks r a ((bvs l).take (16*(n+1))) := by
    rw [padBlocks_take_succ _ _ _ _ (by rw [length_bvs,hl]; omega),block_eq,
      show bvs ((l.drop (16*n)).take 16) = ((bvs l).drop (16*n)).take 16 by
        simp [bvs,List.map_drop,List.map_take], ← Nat.add_assoc, ← hx]
    have he : x ≡ x % P [MOD P] := (Nat.mod_mod _ _).symm
    exact ((he.add_right _).add_right _).mul_right _
  have first := step 0 h (by decide) (by simpa using ha)
  have last := step 3 _ (by decide) (step 2 _ (by decide) (step 1 _ (by decide) first))
  rw [List.take_of_length_le (by rw [length_bvs,hl])] at last
  exact last

def dataBytes (chunks : List Eight) (extra : Option Four) :=
  chunks.flatMap (·.val) ++ extra.toList.flatMap (·.val)

theorem chunks_spec (r : Nat) (chunks : List Eight) (extra : Option Four)
    (h a : Nat) (ha : h % P = a) :
    (((chunks.map pair).flatMap fun mn => [mn.1,mn.2]) ++
      (extra.map fun x => group x.val).toList).foldl (serial r) h % P =
      padBlocks r a (bvs (dataBytes chunks extra)) := by
  induction chunks generalizing h a with
  | nil =>
    cases extra with
    | none => simpa [dataBytes,bvs]
    | some x =>
      simpa [dataBytes] using serial_spec r h a x.val x.property ha
  | cons x xs ih =>
    have xl : x.val.length = 128 := x.property
    have h1 : (x.val.take 64).length = 64 := by simp [xl]
    have h2 : (x.val.drop 64).length = 64 := by simp [xl]
    have e := serial_spec r _ _ _ h2 (serial_spec r _ _ _ h1 ha)
    have eq : bvs (dataBytes (x::xs) extra) =
        bvs (x.val.take 64) ++ bvs (x.val.drop 64) ++ bvs (dataBytes xs extra) := by
      simp [dataBytes,bvs,← List.map_append,List.append_assoc, List.map_take,List.map_drop]
    rw [eq,padBlocks_append _ 8 _ _ _ (by simp only [List.length_append,length_bvs,h1,h2]),
      padBlocks_append _ 4 _ _ _ (by rw [length_bvs,h1])]
    simp only [List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons,pair]
    exact ih _ _ e

theorem initial_spec (r h : Nat) (m : simd.Group) (hh : h < 5*2^128) :
    (∀ i, (initial h m i).bounded) ∧
    eval r (Lane.value ∘ initial h m) % P = serial r h m % P := by
  constructor
  · intro i
    unfold initial block
    split
    · rw [← Nat.add_assoc]
      exact (first_lane hh (m i).isLt).1
    · exact tight_bounded (message (m i).isLt).1
  · let v (i : Fin 4) := if i = 0 then h + block m i else block m i
    change _ = eval r v % P
    apply eval_congr
    intro i
    simp only [Function.comp_apply,initial,v]
    split <;> simp only [unpack_value,foldSum_mod]

theorem driver_spec (o : Layout) (p : Rows) (a b : Limbs) (chunks : Slice Eight)
    (extra : Option Four) (first : Four) (r : Nat) (h : Accum) (pre : List (BitVec 8))
    (hp : row p = initial (hv h) (group first.val)) (hk : (Keys.mk (limbs a) (limbs b)).Valid r)
    (hl : pre.length % 16 = 0) (ha : Acc r h pre) :
    driver.call_once o (p,a,b,chunks,extra) ⦃ q =>
      (∀ i, (row q i).bounded) ∧ eval r (Lane.value ∘ row q) % P =
        padBlocks r 0 (pre ++ bvs (first.val ++ dataBytes chunks.val extra)) ⦄ := by
  obtain ⟨hb,he⟩ := initial_spec r _ (group first.val) ha.1
  rw [← hp] at hb he
  obtain ⟨hq,eq⟩ := run_spec o hk (chunks.val.map pair) (extra.map fun x => group x.val) _ hb
  unfold driver
  apply (WP.spec_ok _).2
  rw [pack_row _ hq,eq,padBlocks_append r (pre.length/16) _ _ _ (by omega)]
  refine ⟨hq,?_⟩
  rw [show bvs (first.val ++ dataBytes chunks.val extra) =
          bvs first.val ++ bvs (dataBytes chunks.val extra) by simp [bvs],
    padBlocks_append _ 4 _ _ _ (by rw [length_bvs]; exact first.property)]
  exact chunks_spec _ _ _ _ _ (he.trans (serial_spec _ _ _ _ first.property ha.2))

end rind.x86_64.poly_simd
