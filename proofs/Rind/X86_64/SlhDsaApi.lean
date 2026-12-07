module
public import Rind.X86_64.SlhDsaHt
public import Rind.X86_64.SlhDsaMessage
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's verification, `mid::slhdsa::verify`, against FIPS 205's
`slh_verify_internal` (algorithm 20) for every parameter set of table 2. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaApi

open mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaVerify SlhDsaChains SlhDsaHt SlhDsaMessage

/-! ## The parameter sets -/

/-- `inst`'s constants are those of the parameter set `P`. -/
structure Consts {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) : Prop where
  shake : inst.SHAKE = ok (P.family == .shake)
  n : ∃ v : Usize, inst.N = ok v ∧ v.val = P.n
  h : ∃ v : Usize, inst.H = ok v ∧ v.val = P.h
  d : ∃ v : Usize, inst.D = ok v ∧ v.val = P.d
  a : ∃ v : Usize, inst.A = ok v ∧ v.val = P.a
  k : ∃ v : Usize, inst.K = ok v ∧ v.val = P.k
  hp : ∃ v : Usize, inst.HP = ok v ∧ v.val = P.hp
  len : ∃ v : Usize, inst.LEN = ok v ∧ v.val = P.len
  fors_len : ∃ v : Usize, inst.FORS_LEN = ok v ∧ v.val = P.k * (P.a + 1) * P.n
  xmss_len : ∃ v : Usize, inst.XMSS_LEN = ok v ∧ v.val = xmssLen P
  sig_len : ∃ v : Usize, inst.SIG_LEN = ok v ∧ v.val = P.sigLen

private theorem mem_all (P : Params) (hP : P ∈ all) :
    P = sha2_128s ∨ P = sha2_128f ∨ P = sha2_192s ∨ P = sha2_192f ∨ P = sha2_256s ∨
      P = sha2_256f ∨ P = shake_128s ∨ P = shake_128f ∨ P = shake_192s ∨ P = shake_192f ∨
      P = shake_256s ∨ P = shake_256f := by
  simpa [all] using hP

theorem msgBounds (P : Params) (hP : P ∈ all) : MsgBounds P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem forsBounds (P : Params) (hP : P ∈ all) : ForsBounds P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem htBounds (P : Params) (hP : P ∈ all) : HtBounds P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- A signature is `R`, then FORS's, then the hypertree's `d` layers. -/
theorem sigLen_eq (P : Params) (hP : P ∈ all) :
    P.sigLen = P.n + P.k * (P.a + 1) * P.n + P.d * xmssLen P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-! ## The hasher -/

/-- What the multilane glue owes: `thash` computes the first `lanes` of
eight hashes at once, each under its own address, for a hasher that
`Hasher::new` keyed. -/
def Lanes {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) : Prop :=
  ∀ (hasher : mid.slhdsa.Hasher X PK SK), Keyed P hasher →
    ∀ {S : Usize} (inputs : Std.Array (Std.Array U8 S) 8#usize) (len lanes : Usize)
      (addrs : Std.Array Address 8#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize),
      0 < lanes.val → lanes.val ≤ 8 → P.n ≤ len.val → len.val ≤ S.val → S.val ≤ 2144 →
      mid.slhdsa.Hasher.thash inst hasher inputs len lanes addrs out ⦃ r => ∀ j < lanes.val,
        nodeBytes P.n r.val[j]! = Th P (nodeBytes P.n hasher.pk_seed) (bytes addrs.val[j]!)
          ((inputs.val[j]!.val.take len.val).map (·.bv)) ⦄

/-- A keyed hasher computes FIPS 205's hashes, given the multilane glue's. -/
theorem hashes_of_keyed (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (P : Params) (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n) (hS : inst.SHAKE = ok (P.family == .shake))
    (hL : Lanes inst P) (hasher : mid.slhdsa.Hasher X PK SK) (hk : Keyed P hasher) :
    Hashes inst P hasher (nodeBytes P.n hasher.pk_seed) (nodeBytes P.n hasher.sk_seed) :=
  ⟨rfl, fun input addr h1 h2 => thash1_spec hb h512 h3 inst P hasher hk n hN hn hP hS input addr h1 h2,
    fun inputs len lanes addrs out h1 h2 h3 h4 h5 =>
      hL hasher hk inputs len lanes addrs out h1 h2 h3 h4 h5⟩

/-! ## FORS reads the digest's first bytes -/

private theorem getElem!_take (X : List Byte) (t i : Nat) (hi : i < t) : (X.take t)[i]! = X[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

/-- `base_2b` reads only the bytes that hold its `outLen b` bits. -/
theorem base2b_take (X : List Byte) (b outLen t : Nat) (hb : 0 < b) (ht : outLen * b ≤ 8 * t) :
    base2b (X.take t) b outLen = base2b X b outLen := by
  rw [base2b_eq_bitsAt _ _ _ hb, base2b_eq_bitsAt _ _ _ hb]
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range] at hm
  apply bitsAt_congr
  intro j hj
  have hmb : (m + 1) * b ≤ outLen * b := Nat.mul_le_mul_right b hm
  have hlt : (m * b + j) / 8 < t := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    rw [Nat.add_mul, one_mul] at hmb
    omega
  simp only [bitAt]
  rw [getElem!_take _ _ _ hlt]

theorem forsPkFromSig_take (P : Params) (ha : 0 < P.a) (sigFors md pkSeed ADRS : List Byte) (t : Nat)
    (ht : P.k * P.a ≤ 8 * t) :
    forsPkFromSig P sigFors (md.take t) pkSeed ADRS = forsPkFromSig P sigFors md pkSeed ADRS := by
  have : forsRoot P sigFors (md.take t) pkSeed ADRS = forsRoot P sigFors md pkSeed ADRS := by
    funext i
    simp only [forsRoot, base2b_take md P.a P.k t ha ht]
  rw [forsPkFromSig_eq, forsPkFromSig_eq, this]

/-! ## Verification -/

private theorem bne_usize (x y : Usize) : (x != y) = true ↔ x.val ≠ y.val := by
  rw [bne_iff_ne]
  constructor
  · intro h h'
    exact h (UScalar.eq_of_val_eq h')
  · intro h h'
    exact h (by rw [h'])

private theorem len_val (s : Slice U8) : (Slice.len s).val = s.length := by
  simp [Slice.len, Slice.length]

private theorem bv_inj (x y : List U8) (h : bv x = bv y) : x = y := by
  have hx : (bv x).map (fun b => (⟨b⟩ : U8)) = x := by simp [bv, List.map_map, Function.comp_def]
  have hy : (bv y).map (fun b => (⟨b⟩ : U8)) = y := by simp [bv, List.map_map, Function.comp_def]
  rw [← hx, ← hy, h]

private theorem length_bv (x : List U8) : (bv x).length = x.length := by simp [bv]

/-- `verify`: FIPS 205's `slh_verify_internal(prefix || M, SIG, PK)`, for any
parameter set of table 2, given the multilane glue's hashes. -/
theorem verify_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (h8 : ∃ b8, low.generic.keccak4x.sha3_keccak8x_available = ok b8)
    {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) (hP : P ∈ all)
    (hc : Consts inst P) (hL : Lanes inst P) (pk pre message signature : Slice U8)
    (hmsg : pre.length + message.length ≤ maxInput - 96) :
    mid.slhdsa.verify inst pk pre message signature ⦃ r =>
      r = if verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val)
        then .Ok () else .Err .BadSignature ⦄ := by
  obtain ⟨e, he⟩ := hent
  have hS := hc.shake
  obtain ⟨n, hN, hn⟩ := hc.n
  obtain ⟨hz, hHz, hhz⟩ := hc.h
  obtain ⟨d, hD, hd⟩ := hc.d
  obtain ⟨a, hA, ha⟩ := hc.a
  obtain ⟨k, hK, hk⟩ := hc.k
  obtain ⟨hp, hHP, hhp⟩ := hc.hp
  obtain ⟨len, hLEN, hlen⟩ := hc.len
  obtain ⟨fl, hFL, hfl⟩ := hc.fors_len
  obtain ⟨xl, hXL, hxl⟩ := hc.xmss_len
  obtain ⟨sl, hSL, hsl⟩ := hc.sig_len
  have hM := msgBounds P hP
  have hF := forsBounds P hP
  have hT := htBounds P hP
  have hsig := sigLen_eq P hP
  have hn32 : P.n ≤ 32 := by rcases hM.n with h | h | h <;> omega
  have hm := hM.m
  have hm49 := hM.m49
  have hka : P.k * P.a ≤ 400 := by omega
  unfold mid.slhdsa.verify
  simp only [he, hN, bind_ok]
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    rw [bne_usize, len_val, hi1, hn] at hne
    have hv : verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val) = false := by
      simp [verifyInternal, length_bv, hne]
    simp [hv]
  · rename_i hpkl
    have hpkl' : pk.length = 2 * P.n := by
      rw [bne_usize, len_val, hi1, hn] at hpkl
      omega
    simp only [hSL, bind_ok]
    split
    · rename_i hne
      rw [bne_usize, len_val, hsl] at hne
      have hv : verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val) = false := by
        simp [verifyInternal, length_bv, hne]
      simp [hv]
    · rename_i hsigl
      have hsigl' : signature.length = P.sigLen := by
        rw [bne_usize, len_val, hsl] at hsigl
        omega
      have hsigl2 : n.val ≤ signature.length := by rw [hsigl', hsig, hn]; omega
      step with core.slice.Slice.split_at.spec pk n (by rw [hpkl', hn]; omega)
        as ⟨pk_seed, pk_root, hpsl, hprl, hps, hpr⟩
      step as ⟨s, hs⟩
      step with core.slice.Slice.split_at.spec s n (by simp [Slice.length, hs, hn]; omega)
        as ⟨s1, s1', hs1l, _, _, _⟩
      step with SlhDsaHash.new_spec hb h512 inst P n hN hn hM.n hS pk_seed s1 (by rw [hpsl, hn])
        (by rw [hs1l, hn]) as ⟨hasher, hhps, hhss, hkey⟩
      have hHs := hashes_of_keyed hb h512 h3 inst P hM.n n hN hn hS hL hasher hkey
      rw [hhps, hhss] at hHs
      step with core.slice.Slice.split_at.spec signature n hsigl2 as ⟨r, sig1, hrl, hsig1l, hr, hsig1⟩
      step with hash_message_spec hb h512 h3 inst P hM n k a hz hp hN hn hK hk hA ha hHz hhz hHP hhp hS
        r pk_seed pk_root pre message (by rw [hrl, hn]) (by rw [hpsl, hn])
        (by rw [hprl, hpkl', hn]; omega) hmsg as ⟨md, tree, idx_leaf, hmd, htree, hleaf⟩
      step with SlhDsaAddress.new_spec as ⟨fa, hfa⟩
      have hfa' : bytes fa = adrs 0 0 3 0 0 0 := by
        rw [hfa, adrs0_eq, setTypeAndClear_adrs]
        simp [mid.slhdsa.FORS_TREE]
      step with set_tree_spec fa tree (by rw [hfa']; simp [adrs, toByte_zero]) as ⟨fa1, hfa1⟩
      step with set_keypair_spec fa1 idx_leaf as ⟨fa2, hfa2⟩
      have hfa2' : bytes fa2 = adrs 0 tree.val 3 idx_leaf.val 0 0 := by
        rw [hfa2, hfa1, hfa', setTreeAddress_adrs, setKeyPairAddress_adrs]
      simp only [hFL, bind_ok]
      have hsiglv : signature.length = signature.val.length := rfl
      step with core.slice.Slice.split_at.spec sig1 fl (by rw [hsig1l, hfl, hsigl', hsig]; omega)
        as ⟨fors, layers, hforsl, hlayl, hfors, hlay⟩
      step as ⟨s2, hs2⟩
      have hs2v : s2.val = md.val := by rw [hs2]; simp
      have hs2l : s2.length = 49 := by simp [Slice.length, hs2v]
      step with fors_pk_from_sig_spec inst P hF hasher _ _ hHs n a k hN hn hA ha hK hk fors s2
        (le_of_eq (by rw [hforsl, hfl, Nat.mul_assoc])) (by rw [hs2l]; omega) fa2 0 tree.val 3
        idx_leaf.val 0 0 (by scalar_tac) hfa2' as ⟨fpk, hfpk⟩
      step with ht_verify_spec inst P hT hasher _ _ hHs (lanes_spec inst _ hS h8) n len hp d xl hN hn
        hLEN hlen hHP hhp hD hd hXL hxl layers
        (by rw [hlayl, hsig1l, hfl, hsigl', hsig, hn]; omega) fpk tree idx_leaf as ⟨root, hroot⟩
      step as ⟨s3, hs3⟩
      step with core.slice.Slice.split_at.spec s3 n (by simp [Slice.length, hs3]; omega)
        as ⟨s4, s4', hs4l, _, hs4, _⟩
      step with core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s4 pk_root
        (fun x y => by simp [liftFun2]) as ⟨b, hbq⟩
      -- The spec's pieces of `PK` and `SIG` are rind's slices.
      have hPKs : (bv pk.val).take P.n = bv pk_seed.val := by
        rw [hps, hn]
        simp [bv, List.map_take]
      have hPKr : ((bv pk.val).drop P.n).take P.n = bv pk_root.val := by
        rw [hpr, hn, List.take_of_length_le (by simp [bv]; simp [Slice.length] at hpkl'; omega)]
        simp [bv, List.map_drop]
      have hR : (bv signature.val).take P.n = bv r.val := by
        rw [hr, hn]
        simp [bv, List.map_take]
      have hFs : ((bv signature.val).drop P.n).take (P.k * (1 + P.a) * P.n) = bv fors.val := by
        rw [hfors, hsig1, hfl, hn, Nat.add_comm 1 P.a]
        simp [bv, List.map_take, List.map_drop]
      have hLs : (bv signature.val).drop (P.n + P.k * (1 + P.a) * P.n) = bv layers.val := by
        rw [hlay, hsig1, hfl, hn, Nat.add_comm 1 P.a, List.drop_drop]
        simp [bv, List.map_drop]
      have hcond : ¬ ((bv signature.val).length ≠ P.sigLen ∨ (bv pk.val).length ≠ 2 * P.n) := by
        rw [length_bv, length_bv]
        have : pk.length = pk.val.length := rfl
        omega
      have hD : digestIndices P (Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val)
          (bv pre.val ++ bv message.val)) =
          ((Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val)).take
            ((P.k * P.a + 7) / 8), tree.val, idx_leaf.val) := by
        rw [htree, hleaf]
        rfl
      have hADRS : setKeyPairAddress (setTypeAndClear (setTreeAddress adrs0 tree.val)
          rind.spec.slhdsa.FORS_TREE) idx_leaf.val =
          adrs 0 tree.val rind.spec.slhdsa.FORS_TREE idx_leaf.val 0 0 := by
        rw [adrs0_eq, setTreeAddress_adrs, setTypeAndClear_adrs, setKeyPairAddress_adrs]
      have hmdt : (Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val)).take
          ((P.k * P.a + 7) / 8) = (bv s2.val).take ((P.k * P.a + 7) / 8) := by
        rw [← hmd, List.take_take, Nat.min_eq_left (by omega), hs2v]
      have hv : verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val) = b := by
        unfold verifyInternal
        simp only [hcond, ↓reduceIte]
        simp only [hPKs, hPKr, hR, hFs, hLs, hD, hADRS, hmdt]
        rw [forsPkFromSig_take P hF.a0 _ _ _ _ _ (by omega), ← hfpk, htVerify_eq P hT.d0, ← hroot]
        rw [Bool.eq_iff_iff, beq_iff_eq, hbq]
        have hs4v : bv s4.val = nodeBytes P.n root := by
          rw [hs4, hs3, hn]
          simp [nodeBytes, bv, List.map_take]
        rw [← hs4v, Slice.eq_iff]
        exact ⟨fun heq => bv_inj _ _ heq, fun heq => by rw [heq]⟩
      cases b <;> simp [hv]

end rind.x86_64.SlhDsaApi
