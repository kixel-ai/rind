module
public import Rind.X86_64.HpkeSetup
public import Rind.X86_64.P256Agree
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke
open rind.x86_64.setup rind.x86_64.kdf rind.x86_64.curves rind.x86_64.mlkem rind.x86_64.xwing

namespace rind.x86_64.constructors

-- `impl Algorithm for X25519`, which the API's generic functions call.
open rind.x86_64.curves.high.agreement.X25519.Insts renaming RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832 → x25519Algorithm

variable {kem : high.hpke.Kem} {b : Slice U8}

-- COPY-BEGIN assembly
/-! ## Each KEM's constructors

`Kem`'s methods match on its `kind`. `table` names what each arm runs, and the
four `_dispatch` theorems prove the translated `match` runs it. -/

abbrev Fallible (α : Type) := Result (core.result.Result α error.Error)
abbrev Pair := high.hpke.Decap × high.hpke.Encap

/-- `Ok(f(r?)?)`. -/
def liftKey {α β : Type} (f : α → Result β) (r : Fallible α) : Fallible β := do
  let result ← r
  match result with
  | .Err e => ok (.Err e)
  | .Ok x => do
    let y ← f x
    ok (.Ok y)

structure Table where
  generate : Fallible Pair
  derive : high.hpke.Kem → Slice U8 → Fallible Pair
  load : Slice U8 → Fallible Pair
  parse : Slice U8 → Fallible high.hpke.Encap

noncomputable def dh (d : high.hpke.DhKem) : Table where
  generate := high.hpke.DhKem.generate d
  derive := high.hpke.DhKem.derive_dh d
  load := high.hpke.DhKem.load d
  parse := high.hpke.DhKem.parse d

noncomputable def pq {S Dk Ek Ct Ss Seed : Type} (A : high.kem.Algorithm S Dk Ek Ct Ss Seed)
    (sk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Decap)
    (pk : high.kem.EncapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Encap) : Table :=
  let pair := fun k : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed => ok (sk k, pk k.public)
  let load := fun b => liftKey pair (high.kem.DecapsulationKey.from_hpke_seed A b)
  { generate := liftKey pair (high.kem.DecapsulationKey.generate A)
    derive := fun kem ikm =>
      if kem.private_len.val > 66 then ok (.Err .WrongLength) else do
        let (r, seed) ← high.hpke.labeled_derive_seed kem ikm (Array.repeat kem.private_len 0#u8).to_slice
        match r with
        | .Err e => ok (.Err e)
        | .Ok _ => load seed
    load
    parse := fun b => liftKey (fun k => ok (pk k)) (high.kem.EncapsulationKey.new A b) }

noncomputable def table : high.hpke.Kind → Table
  | .Dh d => dh d
  | .MlKem512 => pq (MlKemApi.inst .ML_KEM_512) (.MlKem512 <| some ·) (.MlKem512 <| some ·)
  | .MlKem768 => pq (MlKemApi.inst .ML_KEM_768) (.MlKem768 <| some ·) (.MlKem768 <| some ·)
  | .MlKem1024 => pq (MlKemApi.inst .ML_KEM_1024) (.MlKem1024 <| some ·) (.MlKem1024 <| some ·)
  | .XWing => pq XWing.inst (.XWing <| some ·) (.XWing <| some ·)

section PostQuantum

variable {M S Dk Ek Ct Ss Seed : Type} (P : high.hpke.PostQuantum M S Dk Ek Ct Ss Seed)

/-- A `PostQuantum` impl boxes its keys in `sk` and `pk`, and its public key's
clone is that key. -/
structure Boxes (sk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Decap)
    (pk : high.kem.EncapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Encap) : Prop where
  decap k : P.decap (some k) = ok (sk k)
  encap k : P.encap (some k) = ok (pk k)
  clone k : P.kemAlgorithmInst.corecloneCloneEncapKeyInst.clone k = ok k

variable {P} {sk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Decap}
  {pk : high.kem.EncapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Encap} (hP : Boxes P sk pk)
include hP

private theorem Boxes.pair (k : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed) :
    high.hpke.pair P k = ok (sk k, pk k.public) := by
  simp [high.hpke.pair, high.kem.DecapsulationKey.public_key,
    high.kem.EncapsulationKey.Insts.CoreCloneClone.clone, low.generic.zeroable_box.ZeroableBox.new,
    core.mem.manually_drop.ManuallyDrop.new,
    hP.decap, hP.encap, hP.clone]

theorem Boxes.generate : high.hpke.generate P = (pq P.kemAlgorithmInst sk pk).generate := by
  unfold high.hpke.generate pq liftKey
  congr 1
  funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, hP.pair,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem Boxes.load (b : Slice U8) : high.hpke.from_seed P b = (pq P.kemAlgorithmInst sk pk).load b := by
  unfold high.hpke.from_seed pq liftKey
  congr 1
  funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, hP.pair,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem Boxes.parse (b : Slice U8) : high.hpke.parse P b = (pq P.kemAlgorithmInst sk pk).parse b := by
  unfold high.hpke.parse pq liftKey
  congr 1
  funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, hP.encap,
    low.generic.zeroable_box.ZeroableBox.new,
    core.mem.manually_drop.ManuallyDrop.new,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem Boxes.derive (kem : high.hpke.Kem) (b : Slice U8) :
    high.hpke.derive P kem b = (pq P.kemAlgorithmInst sk pk).derive kem b := by
  have hload := hP.load
  simp only [pq] at hload
  unfold high.hpke.derive pq
  have hlen : (Array.repeat 66#usize 0#u8).to_slice.length = 66 := by simp [Slice.length]
  simp only [Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hlen]
  by_cases h : kem.private_len.val ≤ 66
  · simp only [h, ↓reduceIte, Nat.not_lt.mpr h, bind_ok, uncurry_apply_pair]
    rw [show Slice.from (List.slice 0 kem.private_len.val (Array.repeat 66#usize 0#u8).to_slice.val) _ =
        (Array.repeat kem.private_len 0#u8).to_slice by
      rw [Slice.eq_iff, Array.val_to_slice (Array.repeat kem.private_len _), Array.repeat_val]
      simp only [Slice.from_val, Array.val_to_slice]
      change List.slice 0 _ (List.replicate 66 0#u8) = _
      rw [List.slice, List.drop_zero, List.take_replicate, Nat.sub_zero, Nat.min_eq_left h]]
    refine congrArg (Std.bind _) (funext fun ⟨r, seed⟩ => ?_)
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, hload,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [h, ↓reduceIte, Nat.lt_of_not_le h, bind_ok, uncurry_apply_pair]

end PostQuantum

private theorem mlkem_clone (ps : Spec.MLKEM.ParameterSet)
    (k : MlKemPke.EncapKey ps (MlKemApi.Marker ps)) :
    mid.mlkem.EncapKey.Insts.CoreCloneClone.clone (MlKemApi.params ps) k = ok k := by
  have hP := MlKemApi.params_set ps
  rcases k with ⟨_, _, _, _ | D⟩
  · simp only [mid.mlkem.EncapKey.Insts.CoreCloneClone.clone, hP.ek.clone, bind_ok,
      core.option.Option.Insts.CoreCloneClone.clone]
  · simp only [mid.mlkem.EncapKey.Insts.CoreCloneClone.clone, hP.ek.clone, bind_ok,
      core.option.Option.Insts.CoreCloneClone.clone, alloc.boxed.CloneBox.clone,
      MlKemKem.decoded_clone ps _ hP]

private theorem xwing_clone (k : mid.xwing.EncapKey) :
    mid.xwing.EncapKey.Insts.CoreCloneClone.clone k = ok k := by
  unfold mid.xwing.EncapKey.Insts.CoreCloneClone.clone
  refine (congrArg (Std.bind · _) (mlkem_clone .ML_KEM_768 k.mlkem)).trans ?_
  exact bind_ok _ _

private theorem boxes512 : Boxes
    high.hpke.MlKem512.Insts.RindHighHpkePostQuantumMlKem512DecapKeyMlKem512ArrayMlkemPoly2ArrayMlkemPoly4ArrayU8800ArrayU8768ArrayU81632ArrayMlkemMulCache2ArrayArrayU83842EncapKeyMlKem512ArrayMlkemPoly2ArrayMlkemPoly4ArrayU8800ArrayU8768ArrayU81632ArrayMlkemMulCache2ArrayArrayU83842CiphertextMlKem512ArrayMlkemPoly2ArrayMlkemPoly4ArrayU8800ArrayU8768ArrayU81632ArrayMlkemMulCache2ArrayArrayU83842SharedSecretArrayU864
    (.MlKem512 <| some ·) (.MlKem512 <| some ·) :=
  ⟨fun _ => rfl, fun _ => rfl, mlkem_clone .ML_KEM_512⟩

private theorem boxes768 : Boxes
    high.hpke.MlKem768.Insts.RindHighHpkePostQuantumMlKem768DecapKeyMlKem768ArrayMlkemPoly3ArrayMlkemPoly9ArrayU81184ArrayU81088ArrayU82400ArrayMlkemMulCache3ArrayArrayU83843EncapKeyMlKem768ArrayMlkemPoly3ArrayMlkemPoly9ArrayU81184ArrayU81088ArrayU82400ArrayMlkemMulCache3ArrayArrayU83843CiphertextMlKem768ArrayMlkemPoly3ArrayMlkemPoly9ArrayU81184ArrayU81088ArrayU82400ArrayMlkemMulCache3ArrayArrayU83843SharedSecretArrayU864
    (.MlKem768 <| some ·) (.MlKem768 <| some ·) :=
  ⟨fun _ => rfl, fun _ => rfl, mlkem_clone .ML_KEM_768⟩

private theorem boxes1024 : Boxes
    high.hpke.MlKem1024.Insts.RindHighHpkePostQuantumMlKem1024DecapKeyMlKem1024ArrayMlkemPoly4ArrayMlkemPoly16ArrayU81568ArrayU81568ArrayU83168ArrayMlkemMulCache4ArrayArrayU83844EncapKeyMlKem1024ArrayMlkemPoly4ArrayMlkemPoly16ArrayU81568ArrayU81568ArrayU83168ArrayMlkemMulCache4ArrayArrayU83844CiphertextMlKem1024ArrayMlkemPoly4ArrayMlkemPoly16ArrayU81568ArrayU81568ArrayU83168ArrayMlkemMulCache4ArrayArrayU83844SharedSecretArrayU864
    (.MlKem1024 <| some ·) (.MlKem1024 <| some ·) :=
  ⟨fun _ => rfl, fun _ => rfl, mlkem_clone .ML_KEM_1024⟩

private theorem boxesXWing : Boxes
    high.hpke.XWing.Insts.RindHighHpkePostQuantumXWingDecapKeyEncapKeyCiphertextSharedSecretArrayU832
    (.XWing <| some ·) (.XWing <| some ·) :=
  ⟨fun _ => rfl, fun _ => rfl, xwing_clone⟩

theorem generate_dispatch (kem : high.hpke.Kem) :
    high.hpke.Kem.generate_pair kem = (table kem.kind).generate := by
  unfold high.hpke.Kem.generate_pair table
  cases kem.kind
  · rfl
  · exact boxes512.generate
  · exact boxes768.generate
  · exact boxes1024.generate
  · exact boxesXWing.generate

theorem load_dispatch (kem : high.hpke.Kem) (b : Slice U8) :
    high.hpke.Kem.load kem b = (table kem.kind).load b := by
  unfold high.hpke.Kem.load table
  cases kem.kind
  · rfl
  · exact boxes512.load b
  · exact boxes768.load b
  · exact boxes1024.load b
  · exact boxesXWing.load b

theorem parse_dispatch (kem : high.hpke.Kem) (b : Slice U8) :
    high.hpke.Kem.parse kem b = (table kem.kind).parse b := by
  unfold high.hpke.Kem.parse table
  cases kem.kind
  · rfl
  · exact boxes512.parse b
  · exact boxes768.parse b
  · exact boxes1024.parse b
  · exact boxesXWing.parse b

theorem derive_dispatch (kem : high.hpke.Kem) (b : Slice U8) :
    high.hpke.Kem.derive_pair kem b = (table kem.kind).derive kem b := by
  unfold high.hpke.Kem.derive_pair table
  cases kem.kind
  · rfl
  · exact boxes512.derive kem b
  · exact boxes768.derive kem b
  · exact boxes1024.derive kem b
  · exact boxesXWing.derive kem b

def wrap (k : high.hpke.Kem) : core.result.Result Pair error.Error →
    core.result.Result high.hpke.PrivateKey error.Error
  | .Err e => .Err e
  | .Ok (sk, pk) => .Ok ⟨sk, ⟨k, pk⟩⟩

private theorem finish (kem : high.hpke.Kem) {m : Fallible Pair}
    {P : core.result.Result Pair error.Error → Prop} (h : m ⦃ r => P r ⦄) :
    (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let pk ← high.hpke.PrivateKey.new kem val
        ok (core.result.Result.Ok pk)
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          high.hpke.PrivateKey (core.convert.FromSame error.Error) residual) ⦃ r =>
      ∃ x, P x ∧ r = wrap kem x ⦄ := by
  apply WP.spec_bind h
  intro x hx
  cases x with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, hx, rfl⟩
  | Ok p =>
    rcases p with ⟨sk, pk⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.PrivateKey.new,
      core.mem.manually_drop.ManuallyDrop.new,
      low.generic.zeroise.ZeroableRef.new, Std.uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, hx, rfl⟩

theorem derive (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {P : core.result.Result Pair error.Error → Prop}
    (h : (table kem.kind).derive kem b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄ := by
  obtain ⟨e, he⟩ := he
  simp only [high.hpke.PrivateKey.derive, he, bind_ok, derive_dispatch]
  exact finish kem h

theorem from_bytes (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {P : core.result.Result Pair error.Error → Prop}
    (h : (table kem.kind).load b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄ := by
  obtain ⟨e, he⟩ := he
  simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, load_dispatch]
  exact finish kem h

/-- Generation wraps returned keys and propagates a divergent KEM call. -/
theorem generate_result (he : ∃ e, low.entry.Entry.new_secret = ok e) :
    (∀ {P : core.result.Result Pair error.Error → Prop},
      (table kem.kind).generate ⦃ r => P r ⦄ →
      high.hpke.PrivateKey.generate kem ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄) ∧
    (∀ {S Dk Ek Ct Ss Seed : Type} {A : high.kem.Algorithm S Dk Ek Ct Ss Seed} {sk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Decap}
        {pk : high.kem.EncapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Encap},
      table kem.kind = pq A sk pk →
      high.kem.DecapsulationKey.generate A ⦃ _ => False ⦄div →
      high.hpke.PrivateKey.generate kem ⦃ _ => False ⦄div) := by
  constructor
  · intro P h
    obtain ⟨e, he⟩ := he
    simp only [high.hpke.PrivateKey.generate, he, bind_ok, generate_dispatch]
    exact finish kem h
  · intro _ _ _ _ _ _ A sk pk ht hd
    obtain ⟨_, he⟩ := he
    simp only [high.hpke.PrivateKey.generate, he, bind_ok, generate_dispatch,
      ht, pq, liftKey, divergent hd, bind_div, WP.dspec_div]

theorem generate (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {P : core.result.Result Pair error.Error → Prop}
    (h : (table kem.kind).generate ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.generate kem ⦃ r => ∃ x, P x ∧ r = wrap kem x ⦄ :=
  (generate_result (kem := kem) he).1 h

theorem parse {P : core.result.Result high.hpke.Encap error.Error → Prop}
    (h : (table kem.kind).parse b ⦃ r => P r ⦄) :
    high.hpke.PublicKey.new kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok pk => .Ok ⟨kem, pk⟩
      | .Err e => .Err e ⦄ := by
  unfold high.hpke.PublicKey.new
  rw [parse_dispatch]
  apply WP.spec_bind h
  intro x hx
  cases x <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    low.generic.zeroise.ZeroableRef.new, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hx, rfl⟩

/-! `EncapsulatedKey::from_bytes` validates wire bytes with the selected KEM's
parser, then retains the selected descriptor alongside the wire encoding. -/
noncomputable def encapsulatedParse (kem : high.hpke.Kem) (b : Slice U8) : Fallible high.hpke.Enc :=
  match kem.kind with
  | .Dh d => high.hpke.EncapsulatedKey.parse_dh d b
  | .MlKem512 => high.hpke.EncapsulatedKey.parse_mlkem512 b
  | .MlKem768 => high.hpke.EncapsulatedKey.parse_mlkem768 b
  | .MlKem1024 => high.hpke.EncapsulatedKey.parse_mlkem1024 b
  | .XWing => high.hpke.EncapsulatedKey.parse_xwing b

def wrapEncapsulated (kem : high.hpke.Kem) :
    core.result.Result high.hpke.Enc error.Error → core.result.Result high.hpke.EncapsulatedKey error.Error
  | .Err e => .Err e
  | .Ok enc => .Ok ⟨kem, enc⟩

private theorem finishEncapsulated (kem : high.hpke.Kem) {m : Fallible high.hpke.Enc}
    {P : core.result.Result high.hpke.Enc error.Error → Prop} (h : m ⦃ r => P r ⦄) :
    (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let ek ← high.hpke.EncapsulatedKey.new kem val
        ok (core.result.Result.Ok ek)
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          high.hpke.EncapsulatedKey (core.convert.FromSame error.Error) residual) ⦃ r =>
      ∃ x, P x ∧ r = wrapEncapsulated kem x ⦄ := by
  apply WP.spec_bind h
  intro x hx
  cases x with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, hx, rfl⟩
  | Ok enc =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      high.hpke.EncapsulatedKey.new, low.generic.zeroise.ZeroableRef.new,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, hx, rfl⟩

theorem encapsulated_from_bytes {P : core.result.Result high.hpke.Enc error.Error → Prop}
    (h : encapsulatedParse kem b ⦃ r => P r ⦄) :
    high.hpke.EncapsulatedKey.from_bytes kem b ⦃ r =>
      ∃ x, P x ∧ r = wrapEncapsulated kem x ⦄ := by
  unfold high.hpke.EncapsulatedKey.from_bytes
  simp only [encapsulatedParse] at h
  cases hkind : kem.kind <;>
    simp only [hkind] at h ⊢ <;>
    exact finishEncapsulated kem h
-- COPY-END assembly

abbrev p256 : high.hpke.DhKem := ⟨.P256, .HMAC_SHA256, 65#usize, 32#usize, some 255#u8⟩

theorem p256_kem (hk : high.hpke.DHKEM_P256_HKDF_SHA256 = ok kem) : kem.id.val = 16 ∧ kem.kind = .Dh p256 := by
  unfold high.hpke.DHKEM_P256_HKDF_SHA256 high.hkdf.HKDF_SHA256 at hk
  simp only [high.hmac.HMAC_SHA256, bind_ok, ok.injEq] at hk
  subst hk
  exact ⟨rfl, rfl⟩

-- COPY-BEGIN assembly
theorem derive_p256 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (h : Runs) (hvg : RunsP256) (hr : RunsHmac p256.kdf)
    (hk : high.hpke.DHKEM_P256_HKDF_SHA256 = ok kem) (hi : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x,
      Derived p256 .P256 .P256 p256Key (deriveNist (hmacOf p256.kdf) (tagLen p256.kdf)
        16 32 n256 (bv b.val)) x ∧ r = wrap kem x ⦄ := by
  obtain ⟨hid, hkind⟩ := p256_kem hk
  apply derive he
  rw [hkind]
  exact dh_derive_p256 p256 hr h hvg rfl rfl rfl hid b hi
-- COPY-END assembly

abbrev p384 : high.hpke.DhKem := ⟨.P384, .HMAC_SHA384, 97#usize, 48#usize, some 255#u8⟩

theorem p384_kem (hk : high.hpke.DHKEM_P384_HKDF_SHA384 = ok kem) : kem.id.val = 17 ∧ kem.kind = .Dh p384 := by
  unfold high.hpke.DHKEM_P384_HKDF_SHA384 high.hkdf.HKDF_SHA384 at hk
  simp only [high.hmac.HMAC_SHA384, bind_ok, ok.injEq] at hk
  subst hk
  exact ⟨rfl, rfl⟩

-- COPY-BEGIN assembly
theorem derive_p384 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (h : Runs) (hvg : RunsP384) (hr : RunsHmac p384.kdf)
    (hk : high.hpke.DHKEM_P384_HKDF_SHA384 = ok kem) (hi : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x,
      Derived p384 .P384 .P384 p384Key (deriveNist (hmacOf p384.kdf) (tagLen p384.kdf)
        17 48 n384 (bv b.val)) x ∧ r = wrap kem x ⦄ := by
  obtain ⟨hid, hkind⟩ := p384_kem hk
  apply derive he
  rw [hkind]
  exact dh_derive_p384 p384 hr h hvg rfl rfl rfl hid b hi
-- COPY-END assembly

abbrev p521 : high.hpke.DhKem := ⟨.P521, .HMAC_SHA512, 133#usize, 66#usize, some 1#u8⟩

theorem p521_kem (hk : high.hpke.DHKEM_P521_HKDF_SHA512 = ok kem) : kem.id.val = 18 ∧ kem.kind = .Dh p521 := by
  unfold high.hpke.DHKEM_P521_HKDF_SHA512 high.hkdf.HKDF_SHA512 at hk
  simp only [high.hmac.HMAC_SHA512, bind_ok, ok.injEq] at hk
  subst hk
  exact ⟨rfl, rfl⟩

-- COPY-BEGIN assembly
theorem derive_p521 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (h : Runs) (hr : RunsHmac p521.kdf)
    (hk : high.hpke.DHKEM_P521_HKDF_SHA512 = ok kem) (hi : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ x,
      Derived p521 .P521 .P521 p521Key (deriveNist (hmacOf p521.kdf) (tagLen p521.kdf)
        18 66 n521 (bv b.val)) x ∧ r = wrap kem x ⦄ := by
  obtain ⟨hid, hkind⟩ := p521_kem hk
  apply derive he
  rw [hkind]
  exact dh_derive_p521 p521 hr h rfl rfl rfl hid b hi
-- COPY-END assembly

abbrev x25519 : high.hpke.DhKem := ⟨.X25519, .HMAC_SHA256, 32#usize, 32#usize, none⟩

theorem x25519_kem (hk : high.hpke.DHKEM_X25519_HKDF_SHA256 = ok kem) : kem.id.val = 32 ∧ kem.kind = .Dh x25519 := by
  unfold high.hpke.DHKEM_X25519_HKDF_SHA256 high.hkdf.HKDF_SHA256 at hk
  simp only [high.hmac.HMAC_SHA256, bind_ok, ok.injEq] at hk
  subst hk
  exact ⟨rfl, rfl⟩

-- COPY-BEGIN assembly
theorem derive_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (he : ∃ e, low.entry.Entry.new_secret = ok e) (h : Runs) (hi : CurveIfma o)
    (hr : RunsHmac x25519.kdf) (hk : high.hpke.DHKEM_X25519_HKDF_SHA256 = ok kem) (hlen : b.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key,
      r = .Ok ⟨.Dh (.X25519 key) x25519, ⟨kem, .Dh (.X25519 key.public) x25519⟩⟩ ∧
      x25519Key o (leNat (ofBv (deriveX25519 (hmacOf x25519.kdf) (bv b.val)))) key ⦄ := by
  obtain ⟨hid, hkind⟩ := x25519_kem hk
  have hd := dh_derive_x25519 x25519 hr h hi rfl rfl rfl hid rfl b hlen
  apply WP.spec_mono (derive (kem := kem) (b := b) he (P := fun x => ∃ key,
    x = .Ok (.Dh (.X25519 key) x25519, .Dh (.X25519 key.public) x25519) ∧
    x25519Key o (leNat (ofBv (deriveX25519 (hmacOf x25519.kdf) (bv b.val)))) key)
    (by rw [hkind]; exact hd))
  rintro _ ⟨_, ⟨k, rfl, hk⟩, rfl⟩
  exact ⟨k, rfl, hk⟩
-- COPY-END assembly

/-- Recover a concrete return and its postcondition from a terminating call. -/
theorem returned {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

-- COPY-BEGIN assembly
/-- The PQ callback feeds exactly the labeled SHAKE output to the seed loader.
The loader's postcondition can depend on the derived bytes. -/
theorem derive_pq (he : ∃ e, low.entry.Entry.new_secret = ok e) (h3 : RunsSha3)
    {S Dk Ek Ct Ss Seed : Type} (A : high.kem.Algorithm S Dk Ek Ct Ss Seed) (sk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Decap)
    (pk : high.kem.EncapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Encap)
    (ht : table kem.kind = pq A sk pk) (hl : kem.private_len.val ≤ 66)
    (P : Slice U8 → core.result.Result (high.kem.DecapsulationKey S Dk Ek Ct Ss Seed) error.Error → Prop)
    (load : ∀ seed : Slice U8, seed.length = kem.private_len.val →
      bv seed.val = shake256 (deriveSeedInput kem.id.val (bv b.val) seed.length) seed.length →
      high.kem.DecapsulationKey.from_hpke_seed A seed ⦃ r => P seed r ⦄) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ seed : Slice U8, seed.length = kem.private_len.val ∧
      bv seed.val = shake256 (deriveSeedInput kem.id.val (bv b.val) seed.length) seed.length ∧
      ∃ x, P seed x ∧ r = match x with
        | .Ok k => .Ok ⟨sk k, ⟨kem, pk k.public⟩⟩
        | .Err e => .Err e ⦄ := by
  obtain ⟨e, he⟩ := he
  let out := (Array.repeat kem.private_len 0#u8).to_slice
  have ho : out.length = kem.private_len.val := by simp [out, Slice.length]
  obtain ⟨⟨_, seed⟩, hs, h⟩ := returned (labeled_derive_seed_spec h3 kem b out (by omega))
  simp only at h
  obtain ⟨rfl, hlen, hv⟩ := h
  rw [← hlen] at hv
  obtain ⟨x, hx, hp⟩ := returned (load seed (hlen.trans ho) hv)
  simp only [high.hpke.PrivateKey.derive, he, bind_ok, derive_dispatch, ht, pq,
    ite_eq_right (not_lt.mpr hl), show (Array.repeat kem.private_len 0#u8).to_slice = out from rfl, hs,
    liftKey]
  cases x <;> simp only [hx, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, high.hpke.PrivateKey.new,
    core.mem.manually_drop.ManuallyDrop.new,
    Std.uncurry_apply_pair, low.generic.zeroise.ZeroableRef.new,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨seed, hlen.trans ho, hv, _, hp, rfl⟩

open Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem
open MlKemCoding MlKemLayout MlKemSample MlKemKem MlKemDecapKey MlKemApi
open scoped Spec.Notations

variable {sender : high.hpke.Encap} {recipient : high.hpke.Decap}

/-- The draw's status and the public key's sampler determine the outcome. -/
theorem mlkem_encap_result (kem : high.hpke.Kem) (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgProbe : VgEncapsChecks ps)
    (ek : MlKemApi.EncapsulationKey ps) (handle : PublicHandle (inst ps) ek sender)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E)
    (rng : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hf : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (rng, out)) :
    (rng = .Ok () →
      (ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => ∃ ct sh,
        r = .Ok (⟨kem, ct⟩, sh) ∧
        bv ct.val = (Encaps_internal ps E (toVec 32 out.val hout)).2.toList ∧
        SharedSecretOf kem (Encaps_internal ps E (toVec 32 out.val hout)).1.toList sh ⦄) ∧
    (rng = .Ok () → ek.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ _ => False ⦄div) ∧
    (∀ e, rng = .Err e →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => r = .Err .RngFailed ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl halts
    obtain ⟨_, hk, c, s, rfl, hss, hc⟩ := returned
      ((encapsulate_fips h hs h3 hmcdt ps hvgProbe ek E he (.Ok ()) out hout hf).1 (fun _ => halts))
    obtain ⟨ct, hct, hv⟩ := returned (ciphertext_as_ref_spec ps c)
    apply WP.spec_mono (pq_encap (kem := kem) handle ct s.to_slice (by simp [Slice.length]) (by
      rw [hk, WP.spec_ok]
      exact ⟨c, s, rfl, by rw [hct, WP.spec_ok], by rw [MlKemApi.shared_secret_as_ref_spec, WP.spec_ok]⟩))
    rintro _ ⟨sh, rfl, hsh⟩
    exact ⟨ct, sh, rfl, by rw [hv, ← hc, MlKemCbd.toVec_toList],
      by rw [← hss, MlKemCbd.toVec_toList]; simpa using hsh⟩
  · rintro rfl hd hn
    exact (pq_encap_result (kem := kem) handle).2.1
      ((encapsulate_fips h hs h3 hmcdt ps hvgProbe ek E he (.Ok ()) out hout hf).2 rfl hd hn)
  · rintro e rfl
    apply (pq_encap_result (kem := kem) handle).2.2
    exact (encapsulate_fips h hs h3 hmcdt ps hvgProbe ek E he (.Err e) out hout hf).1 (by simp)

theorem mlkem_encap (kem : high.hpke.Kem) (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgProbe : VgEncapsChecks ps)
    (ek : MlKemApi.EncapsulationKey ps) (handle : PublicHandle (inst ps) ek sender)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E)
    (out : Slice U8) (hout : out.length = 32)
    (hf : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok (), out))
    (halts : ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList) :
    high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => ∃ ct sh,
      r = .Ok (⟨kem, ct⟩, sh) ∧
      bv ct.val = (Encaps_internal ps E (toVec 32 out.val hout)).2.toList ∧
      SharedSecretOf kem (Encaps_internal ps E (toVec 32 out.val hout)).1.toList sh ⦄ :=
  (mlkem_encap_result kem h hs h3 hmcdt ps hvgProbe ek handle E he (.Ok ()) out hout hf).1 rfl halts

theorem mlkem_encap_div (kem : high.hpke.Kem) (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgProbe : VgEncapsChecks ps)
    (ek : MlKemApi.EncapsulationKey ps) (handle : PublicHandle (inst ps) ek sender)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E)
    (out : Slice U8) (hout : out.length = 32)
    (hf : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok (), out))
    (hd : ek.key.decoded = none)
    (hn : ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice E (384 * k ps) 32) #v[(i : Byte)]) #v[(j : Byte)]).toList)) :
    high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ _ => False ⦄div :=
  (mlkem_encap_result kem h hs h3 hmcdt ps hvgProbe ek handle E he (.Ok ()) out hout hf).2.1 rfl hd hn

private theorem pq_decap_div {S Dk Ek Ct Ss Seed : Type} {A : high.kem.Algorithm S Dk Ek Ct Ss Seed} {dk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed} {pub : high.hpke.PublicKey}
    (handle : PrivateHandle A dk recipient) (hd : high.hpke.decapsulate A pub.kem dk b ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ _ => False ⦄div := by
  rwa [pq_decap_dispatch handle]

theorem mlkem_decap_result (h : Runs) (hs : Simd) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgKey : VgKeyPairChecks ps)
    (sk : MlKemApi.DecapsulationKey ps) (handle : PrivateHandle (inst ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps)) :
    ((sk.public.key.decoded = none →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (Vector.append (Vector.append (slice (slice D (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32)
          #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ r => ∃ sh ss,
        r = .Ok sh ∧ Decaps ps D (toVec _ b.val hl) = some ss ∧ SharedSecretOf pub.kem ss.toList sh ⦄) ∧
    (sk.public.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (slice (slice D (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32)
          #v[(i : Byte)]) #v[(j : Byte)]).toList) →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ _ => False ⦄div) := by
  constructor
  · intro halts
    obtain ⟨_, hc, hp⟩ := returned (ciphertext_new_spec ps b)
    rw [ite_eq_left hl] at hp
    obtain ⟨c, rfl, hv⟩ := hp
    obtain ⟨s, hdec, hss⟩ := returned ((decapsulate_fips h hs h3 hmcdt ps sk
      (fun _ => hvgKey) D hk c).1 halts)
    apply WP.spec_mono (pq_decap (wire := b) handle pub s.to_slice (by simp [Slice.length]) (by
      rw [hc, WP.spec_ok]
      refine ⟨c, rfl, ?_⟩
      rw [hdec, WP.spec_ok, MlKemApi.shared_secret_as_ref_spec, WP.spec_ok]))
    rintro _ ⟨sh, rfl, hsh⟩
    rw [MlKemSample.toVec_congr _ _ _ _ hl hv] at hss
    exact ⟨sh, _, rfl, hss, by rw [MlKemCbd.toVec_toList]; simpa using hsh⟩
  · intro hp hn
    obtain ⟨_, hc, hx⟩ := returned (ciphertext_new_spec ps b)
    rw [ite_eq_left hl] at hx
    obtain ⟨c, rfl, _⟩ := hx
    have hdec := (decapsulate_fips h hs h3 hmcdt ps sk (fun _ => hvgKey) D hk c).2 hp hn
    apply pq_decap_div handle
    simp only [high.hpke.decapsulate, hc, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, divergent hdec, bind_div, WP.dspec_div]

theorem mlkem_decap (h : Runs) (hs : Simd) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgKey : VgKeyPairChecks ps)
    (sk : MlKemApi.DecapsulationKey ps) (handle : PrivateHandle (inst ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps))
    (halts : sk.public.key.decoded = none →
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (slice (slice D (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32)
          #v[(i : Byte)]) #v[(j : Byte)]).toList) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ r => ∃ sh ss,
      r = .Ok sh ∧ Decaps ps D (toVec _ b.val hl) = some ss ∧ SharedSecretOf pub.kem ss.toList sh ⦄ :=
  (mlkem_decap_result (b := b) h hs h3 hmcdt ps hvgKey sk handle pub D hk hl).1 halts

theorem mlkem_decap_div (h : Runs) (hs : Simd) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgKey : VgKeyPairChecks ps)
    (sk : MlKemApi.DecapsulationKey ps) (handle : PrivateHandle (inst ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps))
    (hp : sk.public.key.decoded = none)
    (hn : ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice (slice D (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32)
          #v[(i : Byte)]) #v[(j : Byte)]).toList)) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ b ⦃ _ => False ⦄div :=
  (mlkem_decap_result (b := b) h hs h3 hmcdt ps hvgKey sk handle pub D hk hl).2 hp hn

open XWingApi rind.spec.xwing rind.x86_64.xwing
open XWing (arr arr_toList KeyAs EncapsAs)

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

private theorem shared_secret_as_ref (s : mid.xwing.SharedSecret) :
    high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref XWing.inst s ⦃ b => b = s.to_slice ⦄ := by
  unfold high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [show XWing.inst.coreconvertAsRefSelf_SharedSecretArrayU832Inst.as_ref s = ok s from rfl, bind_ok]
  exact (WP.spec_ok _).2 rfl

theorem xwing_encap_result (kem : high.hpke.Kem) (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hc : CurveIfmaLadder o) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (ek : XWing.EncapsulationKey) (pk : 𝔹 1216) (hk : EncapsAs (EkHas .ML_KEM_768) ek.key pk)
    (rng : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hf : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (rng, out)) :
    (rng = .Ok () → (ek.key.mlkem.decoded = none → ParseHalts (slice pk 0 1184)) →
      high.hpke.PublicKey.encapsulate ⟨kem, .XWing (some ek)⟩ ⦃ r => ∃ ct sh,
        r = .Ok (⟨kem, ct⟩, sh) ∧
        let pair := encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val hout)
        bv ct.val = pair.2.toList ∧ SharedSecretOf kem pair.1.toList sh ⦄) ∧
    (rng = .Ok () → ek.key.mlkem.decoded = none → ¬ ParseHalts (slice pk 0 1184) →
      high.hpke.PublicKey.encapsulate ⟨kem, .XWing (some ek)⟩ ⦃ _ => False ⦄div) ∧
    (∀ e, rng = .Err e →
      high.hpke.PublicKey.encapsulate ⟨kem, .XWing (some ek)⟩ ⦃ r => r = .Err .RngFailed ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl halts
    have hb : CurveIfma o := by unfold CurveIfmaLadder at hc; tauto
    obtain ⟨_, he, c, s, rfl, hp⟩ := returned
      (XWing.encapsulate_api CanEncap h h3 hb hc ek pk ⟨hk.1, hk.2.1, hk.2.2, halts⟩ (.Ok ()) out hout hf
        (fun m _ => encaps_holds h3 hmcdt hvgProbe _ m))
    apply WP.spec_mono (pq_encap (kem := kem) (.xwing ek) c.bytes.to_slice s.to_slice
      (by simp [Slice.length]) (by
        rw [he, WP.spec_ok]
        exact ⟨c, s, rfl, (WP.spec_ok _).mpr rfl, shared_secret_as_ref s⟩))
    rintro _ ⟨sh, rfl, hsh⟩
    refine ⟨_, sh, rfl, ?_⟩
    rw [← hp]
    simpa only [arr_toList, Array.val_to_slice, true_and] using And.intro (rfl : bv c.bytes.val = _) hsh
  · rintro rfl hd hn
    have hb : CurveIfma o := by unfold CurveIfmaLadder at hc; tauto
    exact (pq_encap_result (kem := kem) (.xwing ek)).2.1 (XWing.encapsulate_api_div h hb hc ek out hf
      (encaps_div h3 hmcdt hvgProbe _ _ hk.2.2 hd hn))
  · rintro e rfl
    apply (pq_encap_result (kem := kem) (.xwing ek)).2.2
    unfold high.kem.EncapsulationKey.encapsulate
    have failed : mid.xwing.EncapKey.encaps ek.key ⦃ res => res = .Err .RngFailed ⦄ := by
      obtain ⟨_, he⟩ := h.1
      unfold mid.xwing.EncapKey.encaps
      rw [he, bind_ok]
      step with Std.Array.to_slice_mut_spec (Std.Array.repeat 64#usize 0#u8) as ⟨sl, back, hsl, _⟩
      have hs : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
        rw [Slice.eq_iff, hsl, Std.Array.val_to_slice]
      unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
      rw [hs, hf, bind_ok]
      simp [core.result.Result.map_err,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
      run_try
      exact (WP.spec_ok _).2 rfl
    apply WP.spec_bind failed
    rintro _ rfl
    run_try
    exact (WP.spec_ok _).mpr rfl

theorem xwing_encap (kem : high.hpke.Kem) (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hc : CurveIfmaLadder o) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (ek : XWing.EncapsulationKey) (pk : 𝔹 1216) (hk : EncapsAs (EkHas .ML_KEM_768) ek.key pk)
    (halts : ek.key.mlkem.decoded = none → ParseHalts (slice pk 0 1184))
    (out : Slice U8) (hout : out.length = 64)
    (hf : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (.Ok (), out)) :
    high.hpke.PublicKey.encapsulate ⟨kem, .XWing (some ek)⟩ ⦃ r => ∃ ct sh,
      r = .Ok (⟨kem, ct⟩, sh) ∧
      let pair := encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val hout)
      bv ct.val = pair.2.toList ∧ SharedSecretOf kem pair.1.toList sh ⦄ :=
  (xwing_encap_result kem h h3 hmcdt hc hvgProbe ek pk hk (.Ok ()) out hout hf).1 rfl halts

theorem xwing_encap_div (kem : high.hpke.Kem) (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hc : CurveIfmaLadder o) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (ek : XWing.EncapsulationKey) (pk : 𝔹 1216)
    (hk : EncapsAs (EkHas .ML_KEM_768) ek.key pk)
    (out : Slice U8) (hf : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (.Ok (), out))
    (hd : ek.key.mlkem.decoded = none) (hn : ¬ ParseHalts (slice pk 0 1184)) :
    high.hpke.PublicKey.encapsulate ⟨kem, .XWing (some ek)⟩ ⦃ _ => False ⦄div :=
  (xwing_encap_result kem h h3 hmcdt hc hvgProbe ek pk hk (.Ok ()) out (getrandom.fill_length hf) hf).2.1 rfl hd hn

theorem xwing_decap (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hc : CurveIfmaLadder o)
    (hvgKey : VgKeyPairChecks .ML_KEM_768) (sk : XWing.DecapsulationKey)
    (pub : high.hpke.PublicKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs DecapAs EkAs (cpuX25519Base o) sk seed) (hl : b.length = 1120) :
    high.hpke.PrivateKey.decapsulate ⟨.XWing (some sk), pub⟩ b ⦃ r => ∃ sh, r = .Ok sh ∧
      SharedSecretOf pub.kem (rind.spec.xwing.decapsulate (cpuX25519 o) (cpuX25519Base o)
        (toVec 1120 b.val hl) (arr seed)).toList sh ⦄ := by
  obtain ⟨_, hp, hr⟩ := returned (XWing.ciphertext_new b)
  rw [ite_eq_left hl] at hr
  obtain ⟨c, rfl, hv⟩ := hr
  obtain ⟨s, hd, hs⟩ := returned (XWing.xwing_decapsulate h h3 hc DecapAs _ ciphertext_holds
    (decaps_holds h h3 hmcdt hvgKey) sk.key sk.public.key (arr seed) hk.expanded c)
  have eq : arr c.bytes = toVec 1120 b.val hl := by
    apply XWing.vec_eq
    rw [arr_toList, hv]
    exact (MlKemCbd.toVec_toList 1120 b.val hl).symm
  rw [eq] at hs
  rw [← hs, arr_toList]
  rw [← Array.val_to_slice s]
  apply pq_decap (wire := b) (.xwing sk) pub s.to_slice (by simp [Slice.length])
  rw [hp, WP.spec_ok]
  refine ⟨c, rfl, ?_⟩
  unfold high.kem.DecapsulationKey.decapsulate
  refine WP.spec_bind (show XWing.inst.decapsulate () sk.key sk.public.key c ⦃ r => r = s ⦄ from
    by rw [hd, WP.spec_ok]) ?_
  rintro _ rfl
  exact (WP.spec_ok _).2 (shared_secret_as_ref _)
-- COPY-END assembly

/-! ## Agreement, from the random draw or recipient scalar to the KEM transcript -/

abbrev DhKey := high.hpke.DhPrivate
abbrev DhPublic := high.hpke.DhPublic
/-- An agreement's shared secret as bytes. -/
abbrev DhResult := core.result.Result (Slice U8) error.Error

/-- The public key a private key holds. -/
def publicOf : DhKey → DhPublic
  | .X25519 k => .X25519 k.public
  | .P256 k => .P256 k.public
  | .P384 k => .P384 k.public
  | .P521 k => .P521 k.public

/-- `f` of the value, or the same error. -/
def mapOk {α β : Type} (f : α → β) : core.result.Result α error.Error → core.result.Result β error.Error
  | .Ok a => .Ok (f a)
  | .Err e => .Err e

def xAgreement (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma)
    (d : Nat) (peer : List U8) (r : DhResult) : Prop :=
  if cpuX25519 o d (leNat peer) = 0 then r = .Err (.KeyRejected .SmallOrder)
  else ∃ s, r = .Ok s ∧ s.length = 32 ∧ leNat s.val = cpuX25519 o d (leNat peer)

/-- `p256Agreement` with the point an uncompressed encoding names. -/
def p256Shared (d : Nat) (peer : List U8) (r : DhResult) : Prop :=
  ∃ a, p256Agreement d (some (x962Coords peer)) a ∧ r = mapOk Array.to_slice a

/-- `p384Agreement` with the point an uncompressed encoding names. -/
def p384Shared (d : Nat) (peer : List U8) (r : DhResult) : Prop :=
  ∃ a, p384Agreement d (some (p384Coords peer)) a ∧ r = mapOk Array.to_slice a

/-- `p521Agreement` with the point an uncompressed encoding names. -/
def p521Shared (d : Nat) (peer : List U8) (r : DhResult) : Prop :=
  ∃ a, p521Agreement d (some (p521Coords peer)) a ∧ r = mapOk Array.to_slice a

/-- The private scalar, public encoding and agreement result all use one curve. -/
inductive Key : high.hpke.DhKem → DhKey → Nat → (List U8 → Prop) →
    (List U8 → DhResult → Prop) → Prop where
  | x {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} {k d} (hc : CurveIfmaLadder o) (hk : x25519Key o d k) :
      Key x25519 (.X25519 k) d (fun b => b.length = 32 ∧ leNat b = cpuX25519Base o d) (xAgreement o d)
  | p256 {k d} (hd : d < n256) (hk : p256Key d k) : Key p256 (.P256 k) d (p256PublicKey d) (p256Shared d)
  | p384 {k d} (hk : p384Key d k) : Key p384 (.P384 k) d (p384PublicKey d) (p384Shared d)
  | p521 {k d} (hk : p521Key d k) : Key p521 (.P521 k) d (p521PublicKey d) (p521Shared d)

/-- A public key as `PublicKey::new` leaves it: on a NIST curve it holds a point
and that point's encoding, and on X25519 any 32 bytes. -/
inductive Peer : high.hpke.DhKem → DhPublic → Prop where
  | x k : Peer x25519 (.X25519 k)
  | p256 {P k} (hp : p256Peer P k) : Peer p256 (.P256 k)
  | p384 {P k} (hp : p384Peer P k) : Peer p384 (.P384 k)
  | p521 {P k} (hp : p521Peer P k) : Peer p521 (.P521 k)

section Agreement

variable {d : high.hpke.DhKem} {k : DhKey} {n : Nat} {holdsPublic : List U8 → Prop}
  {ag : List U8 → DhResult → Prop} {g : high.hpke.Group} {C Sk Pk Sh Sc : Type}
  {D : high.hpke.DhGroup C Sk Pk Sh Sc}
  {hold : high.agreement.PrivateKey C Sk Pk Sh Sc → high.hpke.DhPrivate}
  {pub : high.agreement.PublicKey C Sk Pk Sh Sc → high.hpke.DhPublic}

/-- A key's encoded public key is its scalar's. -/
theorem Key.public_key (key : Key d k n holdsPublic ag) : holdsPublic (publicBytes (publicOf k)).val := by
  cases key with
  | x _ hk => simpa [publicOf] using hk.2
  | p256 _ hk => simpa [publicOf] using hk.2.encoded
  | p384 hk => simpa [publicOf] using hk.2.encoded
  | p521 hk => simpa [publicOf] using hk.2.encoded

private theorem x_agree {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs) (hc : CurveIfmaLadder o)
    {k} (hk : x25519Key o n k) (peer) :
    high.agreement.PrivateKey.agree x25519Algorithm k peer ⦃ r => xAgreement o n (publicBytes (.X25519 peer)).val (mapOk Array.to_slice r) ⦄ := by
  apply WP.spec_mono (x25519_agree h hc k peer)
  intro r hr
  rw [hk.1] at hr
  rw [publicBytes_x25519]
  unfold xAgreement
  split_ifs at hr ⊢
  · subst hr; rfl
  · obtain ⟨s, rfl, hs⟩ := hr
    exact ⟨_, rfl, by simp [Slice.length], by simpa using hs⟩

private theorem p256_shared (h : Runs) {k : P256PrivateKey} (hn : n < n256) (hk : p256Key n k)
    {P} {peer : P256PublicKey} (hp : p256Peer P peer) :
    high.agreement.PrivateKey.agree p256Algorithm k peer ⦃ r =>
      p256Shared n (publicBytes (.P256 peer)).val (mapOk Array.to_slice r) ⦄ := by
  apply WP.spec_mono (p256_agree h k (by rw [hk.1]; exact hn) peer P hp)
  intro r hr
  rw [hk.1, ← hp.2.2.2] at hr
  exact ⟨r, by simpa using hr, rfl⟩

private theorem p384_shared (h : Runs) {k : P384PrivateKey} (hk : p384Key n k)
    {P} {peer : P384PublicKey} (hp : p384Peer P peer) :
    high.agreement.PrivateKey.agree p384Algorithm k peer ⦃ r =>
      p384Shared n (publicBytes (.P384 peer)).val (mapOk Array.to_slice r) ⦄ := by
  apply WP.spec_mono (p384_agree h k peer P hp)
  intro r hr
  rw [hk.1, ← hp.2.2.2] at hr
  exact ⟨r, by simpa using hr, rfl⟩

private theorem p521_shared (h : Runs) {k : P521PrivateKey} (hk : p521Key n k)
    {P} {peer : P521PublicKey} (hp : p521Peer P peer) :
    high.agreement.PrivateKey.agree p521Algorithm k peer ⦃ r =>
      p521Shared n (publicBytes (.P521 peer)).val (mapOk Array.to_slice r) ⦄ := by
  apply WP.spec_mono (p521_agree h k peer P hp)
  intro r hr
  rw [hk.1, ← hp.2.2.2] at hr
  exact ⟨r, by simpa using hr, rfl⟩

def xGen (holds : Nat → high.agreement.PrivateKey high.agreement.X25519 curve25519.mid.x25519.PrivateKey
      (Std.Array U8 32#usize) (Std.Array U8 32#usize) (Std.Array U8 32#usize) → Prop)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (result : core.result.Result DhKey error.Error) : Prop :=
  match r with
  | .Err _ => result = .Err .RngFailed
  | .Ok _ => ∃ key, result = .Ok (.X25519 key) ∧ holds (leNat out.val) key

/-- What a curve's key generation says of the key HPKE boxes. -/
def Drew {K : Type} (hold : K → DhKey) (keygen : core.result.Result K error.Error → Prop)
    (result : core.result.Result DhKey error.Error) : Prop :=
  ∃ x, keygen x ∧ result = mapOk hold x

/-- Keep the exact key-generation outcome in the encapsulation contract. -/
inductive Random : high.hpke.DhKem → (core.result.Result DhKey error.Error → Prop) → Prop where
  | x {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (hc : CurveIfmaLadder o) (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
      (hf : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
      Random x25519 (xGen (x25519Key o) r out)
  | p256 (hv : RunsP256) (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
      (hf : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
      Random p256 (Drew .P256 (p256Keygen r out))
  | p384 (hv : RunsP384) (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
      (hf : getrandom.fill (Array.repeat 48#usize 0#u8).to_slice = ok (r, out)) :
      Random p384 (Drew .P384 (p384Keygen r out))
  | p521 (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
      (hf : getrandom.fill (Array.repeat 66#usize 0#u8).to_slice = ok (r, out)) :
      Random p521 (Drew .P521 (p521Keygen r out))

variable {G : core.result.Result DhKey error.Error → Prop}

/-- Generation fails only with the random source, and otherwise gives a key. -/
theorem Random.generated (rng : Random d G) {r} (hr : G r) :
    r = .Err .RngFailed ∨ ∃ k n holdsPublic ag, r = .Ok k ∧ Key d k n holdsPublic ag := by
  cases rng with
  | x hc r out _ =>
    cases r with
    | Err _ => exact .inl hr
    | Ok _ =>
      obtain ⟨k, rfl, hk⟩ := hr
      exact .inr ⟨_, _, _, _, rfl, .x hc hk⟩
  | p256 hv r out _ =>
    obtain ⟨x, hr, rfl⟩ := hr
    unfold p256Keygen at hr
    split at hr
    · subst hr; exact .inl rfl
    split at hr
    · rename_i hlt
      obtain ⟨k, rfl, hk⟩ := hr
      exact .inr ⟨_, _, _, _, rfl, .p256 hlt.2 hk⟩
    · obtain rfl | ⟨d, k, hlt, rfl, hk⟩ := hr
      · exact .inl rfl
      · exact .inr ⟨_, _, _, _, rfl, .p256 hlt.2 hk⟩
  | p384 _ r out _ =>
    obtain ⟨x, hr, rfl⟩ := hr
    unfold p384Keygen at hr
    split at hr
    · subst hr; exact .inl rfl
    split at hr
    · obtain ⟨k, rfl, hk⟩ := hr
      exact .inr ⟨_, _, _, _, rfl, .p384 hk⟩
    · obtain rfl | ⟨d, k, hlt, rfl, hk⟩ := hr
      · exact .inl rfl
      · exact .inr ⟨_, _, _, _, rfl, .p384 hk⟩
  | p521 r out _ =>
    obtain ⟨x, hr, rfl⟩ := hr
    unfold p521Keygen at hr
    split at hr
    · subst hr; exact .inl rfl
    split at hr
    · obtain ⟨k, rfl, hk⟩ := hr
      exact .inr ⟨_, _, _, _, rfl, .p521 hk⟩
    · obtain rfl | ⟨d, k, hlt, rfl, hk⟩ := hr
      · exact .inl rfl
      · exact .inr ⟨_, _, _, _, rfl, .p521 hk⟩

/-- RFC 9180 section 4.1's DHKEM shared secret: `ExtractAndExpand(dh,
kem_context)`, where `kem_context` is `enc || pkRm`. -/
def transcript (prf : List Byte → List Byte → List Byte) (hashLen kemId : Nat)
    (dh enc pk : List Byte) : List Byte :=
  extractAndExpand prf hashLen kemId dh (enc ++ pk)

/-- `agree`'s result, for each key that `generate` may return, decides
encapsulation. -/
private theorem encap_on (hg : OnGroup g D hold pub) (kem : high.hpke.Kem) (hr : RunsHmac d.kdf)
    (peer : high.agreement.PublicKey C Sk Pk Sh Sc) {raw : Sh → Slice U8}
    (hraw : ∀ s, high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst s =
      ok (raw s) ∧ (raw s).length ≤ 66)
    (gen : high.agreement.PrivateKey.generate D.agreementAlgorithmInst ⦃ r => G (mapOk hold r) ⦄)
    {ag : DhKey → DhResult → Prop}
    (agree : ∀ k, G (.Ok (hold k)) →
      high.agreement.PrivateKey.agree D.agreementAlgorithmInst k peer ⦃ r => ag (hold k) (mapOk raw r) ⦄) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh (pub peer) d⟩ ⦃ r => ∃ x, G x ∧ match x with
      | .Err e => r = .Err e
      | .Ok k => ∃ a, ag k a ∧ match a with
        | .Err e => r = .Err e
        | .Ok s => ∃ sh, r = .Ok (⟨kem, publicBytes (publicOf k)⟩, sh) ∧
            SharedSecretOf kem (transcript (hmacOf d.kdf) (tagLen d.kdf) kem.id.val
              (bv s.val) (bv (publicBytes (publicOf k)).val) (bv (publicBytes (pub peer)).val)) sh ⦄ := by
  have hpub : ∀ k, publicOf (hold k) = pub k.«public» := by cases hg <;> exact fun _ => rfl
  obtain ⟨shared, failed, refused⟩ := dh_encap_result (kem := kem) hg d hr peer
  obtain ⟨x, hx, hG⟩ := returned gen
  cases x with
  | Err e =>
    rw [failed e hx, WP.spec_ok]
    exact ⟨_, hG, rfl⟩
  | Ok k =>
    obtain ⟨a, ha, hag⟩ := returned (agree k hG)
    cases a with
    | Err e =>
      rw [refused k e hx ha, WP.spec_ok]
      exact ⟨_, hG, _, hag, rfl⟩
    | Ok s =>
      apply WP.spec_mono (shared k s (raw s) hx ha (hraw s).1 ((hraw s).2.trans (by decide)))
      intro r hr
      exact ⟨_, hG, _, hag, by rw [hpub]; exact hr⟩

private theorem array_raw {n : Usize} (hn : n.val ≤ 66) (s : Std.Array U8 n) :
    (ok s.to_slice : Result (Slice U8)) = ok (Array.to_slice s) ∧ (Array.to_slice s).length ≤ 66 :=
  ⟨rfl, by simpa [Slice.length] using hn⟩

theorem encap_dh (kem : high.hpke.Kem) (h : Runs) (hr : RunsHmac d.kdf) (rng : Random d G)
    (peer : DhPublic) (hp : Peer d peer) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ ⦃ r =>
      (G (.Err .RngFailed) ∧ r = .Err .RngFailed) ∨
      ∃ k n holdsPublic ag, G (.Ok k) ∧ Key d k n holdsPublic ag ∧ ∃ a, ag (publicBytes peer).val a ∧ match a with
        | .Err e => r = .Err e
        | .Ok s => ∃ sh, r = .Ok (⟨kem, publicBytes (publicOf k)⟩, sh) ∧
            SharedSecretOf kem (transcript (hmacOf d.kdf) (tagLen d.kdf) kem.id.val
              (bv s.val) (bv (publicBytes (publicOf k)).val) (bv (publicBytes peer).val)) sh ⦄ := by
  have finish : ∀ {m : Fallible (high.hpke.EncapsulatedKey × high.hpke.SharedSecret)}
      {done : DhKey → DhResult → core.result.Result (high.hpke.EncapsulatedKey × high.hpke.SharedSecret) error.Error → Prop},
      m ⦃ r => ∃ x, G x ∧ match x with
        | .Err e => r = .Err e
        | .Ok k => ∃ a, (∃ n holdsPublic ag, Key d k n holdsPublic ag ∧ ag (publicBytes peer).val a) ∧ done k a r ⦄ →
      m ⦃ r => (G (.Err .RngFailed) ∧ r = .Err .RngFailed) ∨
        ∃ k n holdsPublic ag, G (.Ok k) ∧ Key d k n holdsPublic ag ∧ ∃ a, ag (publicBytes peer).val a ∧ done k a r ⦄ := by
    intro m done hm
    apply WP.spec_mono hm
    rintro r ⟨x, hG, hx⟩
    obtain rfl | ⟨k, _, _, _, rfl, _⟩ := rng.generated hG
    · exact .inl ⟨hG, hx⟩
    · obtain ⟨a, ⟨n, holdsPublic, ag, key, ha⟩, hx⟩ := hx
      exact .inr ⟨k, n, holdsPublic, ag, hG, key, a, ha, hx⟩
  apply finish
  cases rng with
  | x hc r out hf =>
    rename_i o
    cases hp with | x peer =>
    refine encap_on .x25519 kem hr peer (array_raw (by decide))
      (WP.spec_mono (x25519_generate (o := o) h (by unfold CurveIfmaLadder at hc; tauto) r out hf) ?_) ?_
    · intro x hx
      cases r with
      | Err _ => subst hx; rfl
      | Ok _ => obtain ⟨k, rfl, hk⟩ := hx; exact ⟨k, rfl, hk⟩
    · intro k hk
      cases r with
      | Err _ => cases hk
      | Ok _ =>
        obtain ⟨_, hk, hkey⟩ := hk
        cases hk
        exact WP.spec_mono (x_agree h hc hkey peer) fun _ ha => ⟨_, _, _, .x hc hkey, ha⟩
  | p256 hv r out hf =>
    have rng := Random.p256 hv r out hf
    cases hp with | p256 hp =>
    refine encap_on .p256 kem hr _ (array_raw (by decide))
      (WP.spec_mono (p256_generate h hv r out hf) fun x hx => ⟨x, hx, rfl⟩) ?_
    intro k hk
    obtain hk | ⟨_, _, _, _, hk, key⟩ := rng.generated hk
    · cases hk
    cases hk
    cases key with | p256 hn hkey =>
    exact WP.spec_mono (p256_shared h hn hkey hp) fun _ ha => ⟨_, _, _, .p256 hn hkey, ha⟩
  | p384 hv r out hf =>
    have rng := Random.p384 hv r out hf
    cases hp with | p384 hp =>
    refine encap_on .p384 kem hr _ (array_raw (by decide))
      (WP.spec_mono (p384_generate h hv r out hf) fun x hx => ⟨x, hx, rfl⟩) ?_
    intro k hk
    obtain hk | ⟨_, _, _, _, hk, key⟩ := rng.generated hk
    · cases hk
    cases hk
    cases key with | p384 hkey =>
    exact WP.spec_mono (p384_shared h hkey hp) fun _ ha => ⟨_, _, _, .p384 hkey, ha⟩
  | p521 r out hf =>
    have rng := Random.p521 r out hf
    cases hp with | p521 hp =>
    refine encap_on .p521 kem hr _ (array_raw (by decide))
      (WP.spec_mono (p521_generate h r out hf) fun x hx => ⟨x, hx, rfl⟩) ?_
    intro k hk
    obtain hk | ⟨_, _, _, _, hk, key⟩ := rng.generated hk
    · cases hk
    cases hk
    cases key with | p521 hkey =>
    exact WP.spec_mono (p521_shared h hkey hp) fun _ ha => ⟨_, _, _, .p521 hkey, ha⟩

/-- `PublicKey::new` on the group `d` names, as HPKE boxes the key. -/
def Parsed (d : high.hpke.DhKem) (b : Slice U8) (r : core.result.Result DhPublic error.Error) : Prop :=
  match d.group with
  | .X25519 => if b.length = 32 then ∃ k, r = .Ok (.X25519 k) ∧ k.val = b.val
      else r = .Err (.KeyRejected .WrongLength)
  | .P256 => P256.sec1Outcome b.val (fun P r => ∃ k, r = .P256 k ∧ p256Peer P k) r
  | .P384 => P384.sec1Outcome b.val (fun P r => ∃ k, r = .P384 k ∧ p384Peer P k) r
  | .P521 => P521.sec1Outcome b.val (fun P r => ∃ k, r = .P521 k ∧ p521Peer P k) r

private theorem p256_boxed {bytes : List U8} {r} (hr : P256.sec1Outcome bytes p256Peer r) :
    P256.sec1Outcome bytes (fun P r => ∃ k, r = high.hpke.DhPublic.P256 k ∧ p256Peer P k) (mapOk .P256 r) := by
  unfold P256.sec1Outcome at hr ⊢
  repeat' split at hr
  all_goals try (unfold P256.x962Outcome at hr ⊢; repeat' split at hr)
  all_goals simp_all [mapOk]
  all_goals (obtain ⟨a, rfl, ha⟩ := hr; simp_all)

private theorem p384_boxed {bytes : List U8} {r} (hr : P384.sec1Outcome bytes p384Peer r) :
    P384.sec1Outcome bytes (fun P r => ∃ k, r = high.hpke.DhPublic.P384 k ∧ p384Peer P k) (mapOk .P384 r) := by
  unfold P384.sec1Outcome at hr ⊢
  repeat' split at hr
  all_goals try (unfold P384.x962Outcome at hr ⊢; repeat' split at hr)
  all_goals simp_all [mapOk]
  all_goals (obtain ⟨a, rfl, ha⟩ := hr; simp_all)

private theorem p521_boxed {bytes : List U8} {r} (hr : P521.sec1Outcome bytes p521Peer r) :
    P521.sec1Outcome bytes (fun P r => ∃ k, r = high.hpke.DhPublic.P521 k ∧ p521Peer P k) (mapOk .P521 r) := by
  unfold P521.sec1Outcome at hr ⊢
  repeat' split at hr
  all_goals try (unfold P521.x962Outcome at hr ⊢; repeat' split at hr)
  all_goals simp_all [mapOk]
  all_goals (obtain ⟨a, rfl, ha⟩ := hr; simp_all)

theorem public_parsed (h : Runs) (held : Held) (hg : OnGroup g D hold pub) (hd : d.group = g) (b : Slice U8) :
    high.agreement.PublicKey.new D.agreementAlgorithmInst b ⦃ r => Parsed d b (mapOk pub r) ⦄ := by
  unfold Parsed
  cases hg <;> rw [hd]
  · apply WP.spec_mono (x25519_public_key_new h b)
    intro r hr
    dsimp only
    split_ifs at hr ⊢
    · obtain ⟨k, rfl, hk⟩ := hr
      exact ⟨k, rfl, hk⟩
    · subst hr; rfl
  · exact WP.spec_mono (p256_public_key_new h held b) fun _ hr => p256_boxed hr
  · exact WP.spec_mono (p384_public_key_new h b) fun _ hr => p384_boxed hr
  · exact WP.spec_mono (p521_public_key_new h b) fun _ hr => p521_boxed hr

/-- Every encoding `PublicKey::new` takes is short. -/
theorem parsed_bound {peer : DhPublic} (hp : Parsed d b (.Ok peer)) : b.length ≤ 133 := by
  by_contra hn
  simp only [Slice.length] at hn ⊢
  unfold Parsed at hp
  cases he : b.val with
  | nil => simp [he] at hn
  | cons t xs =>
    rw [he, List.length_cons] at hn
    simp only [he, Slice.length] at hp
    cases ha : d.group <;> simp [ha, P256.sec1Outcome, P384.sec1Outcome, P521.sec1Outcome,
      P256.x962Outcome, P384.x962Outcome, P521.x962Outcome, P256Decompress.decompress,
      P384Decompress.decompress, P521.decompress, show xs.length ≠ 32 by omega,
      show xs.length ≠ 48 by omega, show xs.length ≠ 66 by omega,
      show xs.length ≠ 64 by omega, show xs.length ≠ 96 by omega, show xs.length ≠ 132 by omega,
      show xs.length ≠ 31 by omega] at hp

/-- The parse, then `agree` on the key it gives, decide decapsulation. -/
private theorem decap_on (hg : OnGroup g D hold pub) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey C Sk Pk Sh Sc) (pk : high.hpke.PublicKey) {raw : Sh → Slice U8}
    (hraw : ∀ s, high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst s =
      ok (raw s) ∧ (raw s).length ≤ 66)
    (parse : high.agreement.PublicKey.new D.agreementAlgorithmInst b ⦃ r => Parsed d b (mapOk pub r) ⦄)
    (agree : ∀ peer, Parsed d b (.Ok (pub peer)) →
      high.agreement.PrivateKey.agree D.agreementAlgorithmInst k peer ⦃ r =>
        ag (publicBytes (pub peer)).val (mapOk raw r) ⦄) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh (hold k) d, pk⟩ b ⦃ r =>
      ∃ p, Parsed d b p ∧ match p with
      | .Err e => r = .Err e
      | .Ok peer => ∃ a, ag (publicBytes peer).val a ∧ match a with
        | .Err e => r = .Err e
        | .Ok s => ∃ sh, r = .Ok sh ∧ SharedSecretOf pk.kem (transcript (hmacOf d.kdf) (tagLen d.kdf) pk.kem.id.val
            (bv s.val) (bv b.val) (bv (publicBytes (publicOf (hold k))).val)) sh ⦄ := by
  have hpub : publicOf (hold k) = pub k.«public» := by cases hg <;> rfl
  obtain ⟨shared, failed, refused⟩ := dh_decap_result (wire := b) hg d hr k pk
  obtain ⟨p, hp, hv⟩ := returned parse
  cases p with
  | Err e =>
    rw [failed e hp, WP.spec_ok]
    exact ⟨_, hv, rfl⟩
  | Ok peer =>
    obtain ⟨a, ha, hag⟩ := returned (agree peer hv)
    cases a with
    | Err e =>
      rw [refused peer e hp ha, WP.spec_ok]
      exact ⟨_, hv, _, hag, rfl⟩
    | Ok s =>
      apply WP.spec_mono (shared peer s (raw s) hp ha (hraw s).1 ((hraw s).2.trans (by decide))
        ((parsed_bound hv).trans (by decide)))
      intro r hr
      exact ⟨_, hv, _, hag, by rw [hpub]; exact hr⟩

private theorem Parsed.peer {peer : DhPublic} (hp : Parsed d b (.Ok peer)) :
    match d.group, peer with
    | .X25519, .X25519 _ => True
    | .P256, .P256 k => ∃ P, p256Peer P k
    | .P384, .P384 k => ∃ P, p384Peer P k
    | .P521, .P521 k => ∃ P, p521Peer P k
    | _, _ => False := by
  unfold Parsed at hp
  cases hd : d.group <;> simp only [hd] at hp ⊢
  · split at hp
    · obtain ⟨k, hk, _⟩ := hp; cases hk; trivial
    · cases hp
  all_goals
    simp only [P256.sec1Outcome, P384.sec1Outcome, P521.sec1Outcome,
      P256.x962Outcome, P384.x962Outcome, P521.x962Outcome] at hp
    repeat' split at hp
    all_goals
      first
      | (cases hp; done)
      | (obtain ⟨_, h⟩ := hp; cases h; done)
      | (obtain ⟨_, he, k, rfl, hk⟩ := hp; cases he; exact ⟨_, hk⟩)

/-- Parse before agreement, preserving both rejection paths and hashing the
received encoding even when SEC 1 normalization changed it. -/
theorem decap_dh (h : Runs) (held : Held) (hr : RunsHmac d.kdf)
    (key : Key d k n holdsPublic ag) (pk : high.hpke.PublicKey) (b : Slice U8) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pk⟩ b ⦃ r =>
      ∃ p, Parsed d b p ∧ match p with
      | .Err e => r = .Err e
      | .Ok peer => ∃ a, ag (publicBytes peer).val a ∧ match a with
        | .Err e => r = .Err e
        | .Ok s => ∃ sh, r = .Ok sh ∧ SharedSecretOf pk.kem (transcript (hmacOf d.kdf) (tagLen d.kdf) pk.kem.id.val
            (bv s.val) (bv b.val) (bv (publicBytes (publicOf k)).val)) sh ⦄ := by
  cases key with
  | x hc hk =>
    exact decap_on .x25519 hr _ pk (array_raw (by decide)) (public_parsed h held .x25519 rfl b)
      fun peer _ => x_agree h hc hk peer
  | p256 hn hk =>
    exact decap_on .p256 hr _ pk (array_raw (by decide)) (public_parsed h held .p256 rfl b)
      fun peer hp => p256_shared h hn hk hp.peer.choose_spec
  | p384 hk =>
    exact decap_on .p384 hr _ pk (array_raw (by decide)) (public_parsed h held .p384 rfl b)
      fun peer hp => p384_shared h hk hp.peer.choose_spec
  | p521 hk =>
    exact decap_on .p521 hr _ pk (array_raw (by decide)) (public_parsed h held .p521 rfl b)
      fun peer hp => p521_shared h hk hp.peer.choose_spec

-- COPY-BEGIN assembly
/-! ## Loading keys through the public API -/

theorem load_dh (he : ∃ e, low.entry.Entry.new_secret = ok e) (hg : OnGroup g D hold pub)
    (hd : d.group = g) (ht : table kem.kind = dh d)
    {P : core.result.Result (high.agreement.PrivateKey C Sk Pk Sh Sc) error.Error → Prop}
    (load : high.agreement.PrivateKey.from_scalar D.agreementAlgorithmInst b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok k => .Ok ⟨.Dh (hold k) d, ⟨kem, .Dh (pub k.public) d⟩⟩
      | .Err e => .Err e ⦄ := by
  obtain ⟨x, hx, hp⟩ := returned load
  obtain ⟨e, he⟩ := he
  cases x <;> simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, load_dispatch,
    ht, dh, hg.load d hd, hx, boxed, Std.uncurry_apply_pair, core.mem.manually_drop.ManuallyDrop.new,
    high.hpke.PrivateKey.new, low.generic.zeroise.ZeroableRef.new,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hp, rfl⟩

theorem load_x25519 (h : Runs) (hc : CurveIfma o) (hk : high.hpke.DHKEM_X25519_HKDF_SHA256 = ok kem) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r =>
      if b.length = 32 then ∃ k, r = .Ok ⟨.Dh (.X25519 k) x25519, ⟨kem, .Dh (.X25519 k.public) x25519⟩⟩ ∧
        x25519Key o (leNat b.val) k
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (load_dh (kem := kem) (d := x25519) h.1 .x25519 rfl (by rw [(x25519_kem hk).2]; rfl)
    (x25519_from_scalar h hc b))
  rintro _ ⟨x, hx, rfl⟩
  split at hx
  · obtain ⟨k, rfl, hk⟩ := hx
    rw [ite_eq_left (by assumption)]
    exact ⟨_, rfl, hk⟩
  · subst x; simp [*]

theorem load_nist (he : ∃ e, low.entry.Entry.new_secret = ok e) (hg : OnGroup g D hold pub)
    (hd : d.group = g) (ht : table kem.kind = dh d) (order : Nat)
    (holds : Nat → high.agreement.PrivateKey C Sk Pk Sh Sc → Prop)
    (load : LoadsScalar D.agreementAlgorithmInst d.scalar_len.val order holds) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r =>
      if b.length = d.scalar_len.val then
        if 0 < beNat b.val ∧ beNat b.val < order then
          ∃ k, r = .Ok ⟨.Dh (hold k) d, ⟨kem, .Dh (pub k.public) d⟩⟩ ∧ holds (beNat b.val) k
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (load_dh he hg hd ht (load b))
  rintro _ ⟨x, hx, rfl⟩
  split_ifs at hx ⊢
  · obtain ⟨k, rfl, hk⟩ := hx
    exact ⟨k, rfl, hk⟩
  · subst x; rfl
  · subst x; rfl
-- COPY-END assembly

end Agreement

-- COPY-BEGIN assembly
variable {S Dk Ek Ct Ss Seed : Type} {A : high.kem.Algorithm S Dk Ek Ct Ss Seed} {sk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Decap}
  {pk : high.kem.EncapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Encap}

theorem load_pq_result (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.kind = pq A sk pk) :
    (∀ {P : core.result.Result (high.kem.DecapsulationKey S Dk Ek Ct Ss Seed) error.Error → Prop},
      high.kem.DecapsulationKey.from_hpke_seed A b ⦃ r => P r ⦄ →
      high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = match x with
        | .Ok k => .Ok ⟨sk k, ⟨kem, pk k.public⟩⟩
        | .Err e => .Err e ⦄) ∧
    (high.kem.DecapsulationKey.from_hpke_seed A b ⦃ _ => False ⦄div →
      high.hpke.PrivateKey.from_bytes kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro P load
    obtain ⟨x, hx, hp⟩ := returned load
    obtain ⟨e, he⟩ := he
    cases x <;> simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, load_dispatch,
      ht, pq, liftKey, hx, Std.uncurry_apply_pair, high.hpke.PrivateKey.new, low.generic.zeroise.ZeroableRef.new,
      core.mem.manually_drop.ManuallyDrop.new,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hp, rfl⟩
  · intro hd
    obtain ⟨_, he⟩ := he
    simp only [high.hpke.PrivateKey.from_bytes, he, bind_ok, load_dispatch,
      ht, pq, liftKey, divergent hd, bind_div, WP.dspec_div]

theorem load_pq (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.kind = pq A sk pk)
    {P : core.result.Result (high.kem.DecapsulationKey S Dk Ek Ct Ss Seed) error.Error → Prop}
    (load : high.kem.DecapsulationKey.from_hpke_seed A b ⦃ r => P r ⦄) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok k => .Ok ⟨sk k, ⟨kem, pk k.public⟩⟩
      | .Err e => .Err e ⦄ :=
  (load_pq_result (b := b) he ht).1 load

theorem load_pq_div (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.kind = pq A sk pk)
    (hd : high.kem.DecapsulationKey.from_hpke_seed A b ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.from_bytes kem b ⦃ _ => False ⦄div :=
  (load_pq_result (b := b) he ht).2 hd

theorem parse_pq_result (ht : table kem.kind = pq A sk pk) :
    (∀ {P : core.result.Result (high.kem.EncapsulationKey S Dk Ek Ct Ss Seed) error.Error → Prop},
      high.kem.EncapsulationKey.new A b ⦃ r => P r ⦄ →
      high.hpke.PublicKey.new kem b ⦃ r => ∃ x, P x ∧ r = match x with
        | .Ok k => .Ok ⟨kem, pk k⟩
        | .Err e => .Err e ⦄) ∧
    (high.kem.EncapsulationKey.new A b ⦃ _ => False ⦄div →
      high.hpke.PublicKey.new kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro P load
    obtain ⟨x, hx, hp⟩ := returned load
    cases x <;> simp only [high.hpke.PublicKey.new, bind_ok, parse_dispatch, ht, pq, liftKey, hx,
      low.generic.zeroise.ZeroableRef.new, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hp, rfl⟩
  · intro hd
    simp only [high.hpke.PublicKey.new, parse_dispatch, ht, pq, liftKey,
      divergent hd, bind_div, WP.dspec_div]

theorem parse_pq (ht : table kem.kind = pq A sk pk)
    {P : core.result.Result (high.kem.EncapsulationKey S Dk Ek Ct Ss Seed) error.Error → Prop}
    (load : high.kem.EncapsulationKey.new A b ⦃ r => P r ⦄) :
    high.hpke.PublicKey.new kem b ⦃ r => ∃ x, P x ∧ r = match x with
      | .Ok k => .Ok ⟨kem, pk k⟩
      | .Err e => .Err e ⦄ :=
  (parse_pq_result (b := b) ht).1 load

theorem parse_pq_div (ht : table kem.kind = pq A sk pk)
    (hd : high.kem.EncapsulationKey.new A b ⦃ _ => False ⦄div) :
    high.hpke.PublicKey.new kem b ⦃ _ => False ⦄div :=
  (parse_pq_result (b := b) ht).2 hd

private theorem derive_pq_div (he : ∃ e, low.entry.Entry.new_secret = ok e) (h3 : RunsSha3)
    (ht : table kem.kind = pq A sk pk) (hl : kem.private_len.val ≤ 66)
    (hd : ∀ seed : Slice U8, seed.length = kem.private_len.val →
      bv seed.val = shake256 (deriveSeedInput kem.id.val (bv b.val) seed.length) seed.length →
      high.kem.DecapsulationKey.from_hpke_seed A seed ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div := by
  obtain ⟨_, he⟩ := he
  let out := (Array.repeat kem.private_len 0#u8).to_slice
  have ho : out.length = kem.private_len.val := by simp [out, Slice.length]
  obtain ⟨⟨_, seed⟩, hs, h⟩ := returned (labeled_derive_seed_spec h3 kem b out (by omega))
  simp only at h
  obtain ⟨rfl, hlen, hv⟩ := h
  rw [← hlen] at hv
  simp only [high.hpke.PrivateKey.derive, he, bind_ok, derive_dispatch, ht, pq,
    ite_eq_right (not_lt.mpr hl), show (Array.repeat kem.private_len 0#u8).to_slice = out from rfl, hs,
    liftKey]
  apply WP.dspec_bind (Pₘ := fun _ => False)
  · exact WP.dspec_bind (hd seed (hlen.trans ho) hv) (fun _ hf => hf.elim)
  exact fun _ hf => hf.elim

theorem derive_mlkem_result (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgKey : VgKeyPairChecks ps)
    (sk : MlKemApi.DecapsulationKey ps → high.hpke.Decap)
    (pk : MlKemApi.EncapsulationKey ps → high.hpke.Encap)
    (ht : table kem.kind = pq (inst ps) sk pk) (hl : kem.private_len.val = 64) :
    ((∀ s : Std.Array U8 64#usize, bv s.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 64) 64 →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1
          (384 * k ps) 32) #v[(j : Byte)]) #v[(i : Byte)]).toList) →
      high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : MlKemApi.DecapsulationKey ps,
        r = .Ok ⟨sk key, ⟨kem, pk key.public⟩⟩ ∧ bv key.seed.bytes.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 64) 64 ∧
        key.seed.held = 1#u64 ∧
        KeyHolds ps key (KeyGen_internal ps (slice (toVec 64 key.seed.bytes.val key.seed.bytes.property) 0 32)
          (slice (toVec 64 key.seed.bytes.val key.seed.bytes.property) 32 32)).2 ⦄) ∧
    (∀ (s : Std.Array U8 64#usize),
      bv s.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 64) 64 →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (Vector.append (Vector.append (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1
          (384 * k ps) 32) #v[(j : Byte)]) #v[(i : Byte)]).toList) →
      high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro halts
    let P := fun (seed : Slice U8) (x : core.result.Result (MlKemApi.DecapsulationKey ps) error.Error) =>
      ∃ key, x = .Ok key ∧ key.seed.bytes.val = seed.val ∧ key.seed.held = 1#u64 ∧
        KeyHolds ps key (KeyGen_internal ps (slice (toVec 64 key.seed.bytes.val key.seed.bytes.property) 0 32)
          (slice (toVec 64 key.seed.bytes.val key.seed.bytes.property) 32 32)).2
    apply WP.spec_mono (derive_pq (b := b) h.1 h3 _ sk pk ht (by omega) P ?_)
    · rintro _ ⟨seed, hn, hv, _, ⟨key, rfl, he, hh, hk⟩, rfl⟩
      rw [hn, hl] at hv
      exact ⟨key, rfl, by rw [he]; exact hv, hh, hk⟩
    intro seed hn hv'
    rw [hl] at hn
    rw [hn] at hv'
    apply WP.spec_mono ((from_seed_fips h hs h3 hmcdt ps hvgKey seed).1 (fun s he =>
      halts s (by rw [he]; exact hv')))
    intro x hx
    rw [ite_eq_left hn] at hx
    obtain ⟨key, he, hb, hh, hk, _⟩ := hx
    exact ⟨key, he, hb, hh, hk⟩
  · intro s he hn
    apply derive_pq_div h.1 h3 ht (by omega)
    intro seed len hv'
    rw [len, hl, ← he] at hv'
    apply (from_seed_fips h hs h3 hmcdt ps hvgKey seed).2 s _ hn
    rw [← ofBv_bv s.val, ← hv', ofBv_bv]

theorem derive_mlkem (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgKey : VgKeyPairChecks ps)
    (sk : MlKemApi.DecapsulationKey ps → high.hpke.Decap)
    (pk : MlKemApi.EncapsulationKey ps → high.hpke.Encap)
    (ht : table kem.kind = pq (inst ps) sk pk) (hl : kem.private_len.val = 64)
    (halts : ∀ s : Std.Array U8 64#usize, bv s.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 64) 64 →
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1
          (384 * k ps) 32) #v[(j : Byte)]) #v[(i : Byte)]).toList) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : MlKemApi.DecapsulationKey ps,
      r = .Ok ⟨sk key, ⟨kem, pk key.public⟩⟩ ∧ bv key.seed.bytes.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 64) 64 ∧
      key.seed.held = 1#u64 ∧
      KeyHolds ps key (KeyGen_internal ps (slice (toVec 64 key.seed.bytes.val key.seed.bytes.property) 0 32)
          (slice (toVec 64 key.seed.bytes.val key.seed.bytes.property) 32 32)).2 ⦄ :=
  (derive_mlkem_result (b := b) h hs h3 hmcdt ps hvgKey sk pk ht hl).1 halts

theorem derive_mlkem_div (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgKey : VgKeyPairChecks ps)
    (sk : MlKemApi.DecapsulationKey ps → high.hpke.Decap)
    (pk : MlKemApi.EncapsulationKey ps → high.hpke.Encap)
    (ht : table kem.kind = pq (inst ps) sk pk) (hl : kem.private_len.val = 64)
    (s : Std.Array U8 64#usize) (he : bv s.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 64) 64)
    (hn : ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (Vector.append (Vector.append (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1
          (384 * k ps) 32) #v[(j : Byte)]) #v[(i : Byte)]).toList)) :
    high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div :=
  (derive_mlkem_result (b := b) h hs h3 hmcdt ps hvgKey sk pk ht hl).2 s he hn

theorem derive_xwing_result (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hc : CurveIfma o)
    (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (hk : kem.kind = .XWing) (hl : kem.private_len.val = 32) :
    ((∀ seed : 𝔹 32, seed.toList = shake256 (deriveSeedInput kem.id.val (bv b.val) 32) 32 →
        KeygenHalts (slice (expanded seed) 0 32)) →
      high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : XWing.DecapsulationKey,
        r = .Ok ⟨.XWing (some key), ⟨kem, .XWing (some key.public)⟩⟩ ∧ ∃ seed : Std.Array U8 32#usize,
          bv seed.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 32) 32 ∧ KeyAs DecapAs EkAs (cpuX25519Base o) key seed ⦄) ∧
    (∀ (s : 𝔹 32),
      s.toList = shake256 (deriveSeedInput kem.id.val (bv b.val) 32) 32 →
      ¬ KeygenHalts (slice (expanded s) 0 32) →
      high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div) := by
  constructor
  · intro halts
    let P := fun (seed : Slice U8) (x : core.result.Result (XWing.DecapsulationKey) error.Error) =>
      ∃ key s, x = .Ok key ∧ s.val = seed.val ∧ KeyAs DecapAs EkAs (cpuX25519Base o) key s
    apply WP.spec_mono (derive_pq (kem := kem) (b := b) h.1 h3 XWing.inst (.XWing <| some ·) (.XWing <| some ·)
      (by rw [hk]; rfl) (by omega) P ?_)
    · rintro _ ⟨seed, hn, hv, _, ⟨key, s, rfl, he, hk⟩, rfl⟩
      rw [hn, hl] at hv
      exact ⟨key, rfl, s, by rw [he]; exact hv, hk⟩
    intro seed hn hv'
    rw [hl] at hn
    rw [hn] at hv'
    have hh := (XWingApi.from_seed h h3 hmcdt hvgKey hc seed).1 (fun len =>
      halts _ (by rw [MlKemCbd.toVec_toList]; exact hv'))
    simpa only [hn, ↓reduceIte] using hh
  · intro s he hn
    apply derive_pq_div (A := XWing.inst) (sk := (.XWing <| some ·)) (pk := (.XWing <| some ·)) h.1 h3 (by rw [hk]; rfl) (by omega)
    intro seed len hv'
    rw [hl] at len
    rw [len, ← he] at hv'
    apply (XWingApi.from_seed h h3 hmcdt hvgKey hc seed).2 len
    have eq : toVec 32 seed.val len = s := by
      apply XWing.vec_eq
      rwa [MlKemCbd.toVec_toList]
    rwa [eq]

theorem derive_xwing (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hc : CurveIfma o)
    (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (hk : kem.kind = .XWing) (hl : kem.private_len.val = 32)
    (halts : ∀ seed : 𝔹 32, seed.toList = shake256 (deriveSeedInput kem.id.val (bv b.val) 32) 32 →
      KeygenHalts (slice (expanded seed) 0 32)) :
    high.hpke.PrivateKey.derive kem b ⦃ r => ∃ key : XWing.DecapsulationKey,
      r = .Ok ⟨.XWing (some key), ⟨kem, .XWing (some key.public)⟩⟩ ∧ ∃ seed : Std.Array U8 32#usize,
        bv seed.val = shake256 (deriveSeedInput kem.id.val (bv b.val) 32) 32 ∧ KeyAs DecapAs EkAs (cpuX25519Base o) key seed ⦄ :=
  (derive_xwing_result (kem := kem) (b := b) h h3 hmcdt hc hvgKey hk hl).1 halts

theorem derive_xwing_div (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hc : CurveIfma o)
    (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (hk : kem.kind = .XWing) (hl : kem.private_len.val = 32)
    (s : 𝔹 32) (he : s.toList = shake256 (deriveSeedInput kem.id.val (bv b.val) 32) 32)
    (hn : ¬ KeygenHalts (slice (expanded s) 0 32)) :
    high.hpke.PrivateKey.derive kem b ⦃ _ => False ⦄div :=
  (derive_xwing_result (kem := kem) (b := b) h h3 hmcdt hc hvgKey hk hl).2 s he hn

/-! ## Nonterminating SampleNTT

The primitive contracts distinguish divergence from a panic. No key wrapping,
key schedule or export follows a divergent operation. -/

theorem generate_pq_div (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.kind = pq A sk pk)
    (hd : high.kem.DecapsulationKey.generate A ⦃ _ => False ⦄div) :
    high.hpke.PrivateKey.generate kem ⦃ _ => False ⦄div :=
  (generate_result (kem := kem) he).2 ht hd

theorem sender_div (he : ∃ e, low.entry.Entry.new_secret = ok e) (suite : high.hpke.Suite)
    (pk : high.hpke.PublicKey) (info : Slice U8) (hd : high.hpke.PublicKey.encapsulate pk ⦃ _ => False ⦄div) :
    high.hpke.Sender.new suite pk info ⦃ _ => False ⦄div ∧
    high.hpke.Exporter.sender suite.kdf pk info ⦃ _ => False ⦄div :=
  (sender_result he suite.kdf pk info).2.2.2 suite.aead hd

theorem recipient_div (he : ∃ e, low.entry.Entry.new_secret = ok e) (suite : high.hpke.Suite)
    (sk : high.hpke.PrivateKey) (enc : high.hpke.EncapsulatedKey) (info : Slice U8)
    (hkem : sk.public.kem.id = enc.kem.id)
    (hd : high.hpke.PrivateKey.decapsulate sk enc.enc ⦃ _ => False ⦄div) :
    high.hpke.Recipient.new suite sk enc info ⦃ _ => False ⦄div ∧
    high.hpke.Exporter.recipient suite.kdf sk enc info ⦃ _ => False ⦄div :=
  (recipient_result he suite.kdf sk enc info hkem).2.2.2 suite.aead hd
-- COPY-END assembly

end rind.x86_64.constructors
