module
public import Rind.X86_64.VpaesFfi
public import Rind.X86_64.VpaesCtr
public import Rind.X86_64.VpaesCbc
import Rind.X86_64.SysVProof
@[expose] public section

/-!
# From the in-place mode calls to their block equations

The call bindings use the slice length, equal input and output pointers
and a shared schedule. CBC's writable IV is the copy local to the Rust
wrapper. Its value after the call is unobservable by the caller.
-/

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.aes
open rind.x86_64.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes

private theorem slice_block_read {m : VG.Mem} {p : VG.Addr} {blocks : Slice Block}
    (h : memoryBytes m p (16 * blocks.length) = abi.bytes blocks) {i : Nat} (hi : i < blocks.length) :
    m.readW (p + shiftIndex i) 128 = loadBytes blocks.val[i]!.val := by
  have part := abi.part_held (k := 16) (fun x : Block => by simp) h (by simpa [Slice.length] using hi)
  exact readW_128_of_block part

private theorem slice_block_in {p : VG.Addr} {n i : Nat} (hi : i < n) (hn : 16 * n < 2 ^ 63) :
    (⟨p, 16 * n⟩ : VG.Region).Contains (p + shiftIndex i) 16 := by
  simp only [VG.Region.Contains, shiftIndex, add_sub_cancel_left, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem slice_block_sub {p : VG.Addr} {n i : Nat} (hi : i < n) (hn : 16 * n < 2 ^ 63)
    {r : VG.Region} (h : (⟨p, 16 * n⟩ : VG.Region).Disjoint r) :
    (⟨p + shiftIndex i, 16⟩ : VG.Region).Disjoint r := fun x hx hxr => by
  apply h x _ hxr
  simp only [VG.Region.Contains, shiftIndex] at hx ⊢
  have hsplit : x - p = (x - (p + BitVec.ofNat 64 (16 * i))) + BitVec.ofNat 64 (16 * i) := by bv_omega
  rw [hsplit, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem KeyIs.ctr32 {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length < 2 ^ 63) :
    VpaesKey.Insts.RindLowGenericCtrCtr32.ctr32 k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt a kw (aesCtr32Block (loadBytes iv.val) i) ⦄ := by
  unfold VpaesKey.Insts.RindLowGenericCtrCtr32.ctr32 VpaesKey.ctr32
  refine sysv_x86_64_call.vpaes (.vpaesCtr32 k iv blocks hn (rounds_mem h)) _ fun s e => ?_
  have hvalid := cipher_valid (dec := false) (keyReg := .rcx) e h
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (.head _) rfl rfl rfl rfl
  have hsame : s.vg.gpr .rsi = s.vg.gpr .rdi := e.same (.rsi, .rdi) (by simp)
  have hcnt : s.vg.gpr .rdx = BitVec.ofNat 64 blocks.length := e.args (.rdx, .imm _) (by simp)
  have hblks := e.args (.rdi, .refMut (abi.bytes blocks)) (by simp)
  dsimp only [abi.Arg.At] at hblks
  have hiv := e.ref (r := .r8) (b := abi.bytes iv) (align := 1) (by simp)
  have hmuts : abi.refMuts [(.rdi, .refMut (abi.bytes blocks)), (.rdx, .imm (BitVec.ofNat 64 blocks.length)),
      (.rcx, .ref (abi.bytes k) 16), (.r8, .ref (abi.bytes iv))] s.vg.gpr =
      [⟨s.vg.gpr .rdi, 16 * blocks.length⟩] := by
    simp [abi.refMuts, Slice.length]
  have hown := e.owned
  rw [abi.Operands.owned, hmuts] at hown
  have hsep_buf : (⟨s.vg.gpr .rdi, 16 * blocks.length⟩ : VG.Region).Disjoint ⟨s.vg.gpr .rsp - 8, 8⟩ :=
    ((List.pairwise_cons.mp hown).1 _ List.mem_cons_self).symm
  let p : Stack := ⟨s.vg.gpr .rsp, 0, [⟨s.vg.gpr .rdi, 16 * blocks.length⟩]⟩
  have hvalid' : (Cipher.mk s p a kw (s.vg.gpr .rcx)).Valid false := by
    dsimp only [p]; rw [← hmuts]; exact hvalid
  let b := batch a kw iv blocks s p (s.vg.gpr .rcx)
  have hb : b.Valid false := {
    toValid := hvalid'
    inplace := hsame
    keyPtr := rfl
    bound := hn
    read := fun i hi => by
      change s.vg.mem.readW (s.vg.gpr .rdi + shiftIndex i) 128 = loadBytes blocks.val[i]!.val
      exact slice_block_read (by simpa [Slice.length] using hblks.1) hi
    write := fun i hi => ⟨_, List.mem_cons_self, slice_block_in hi hn⟩
    sep := fun i hi => slice_block_sub hi hn hsep_buf
    ivRead := by
      change s.vg.load128 (s.vg.gpr .r8) = some (loadBytes iv.val)
      have hin : VG.InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16 :=
        ⟨_, List.mem_append_left _ (by simpa using hiv.2.2), VG.Region.contains_self _ _⟩
      rw [VG.X86_64.State.load128, ite_eq_left hin, readW_128_of_block (by simpa using hiv.1)] }
  obtain ⟨t, u, run, hu⟩ := ctr_spec hb hcnt
  refine ⟨t, u, run, frame_of_saved rfl rfl rfl rfl hu.keep hb.stack.toAt hu.stack hu.frame ?_, fun r hr => ?_⟩
  · intro r' hr' x hx
    exact ⟨r', by simp [b, batch, p, Cipher.changes, Stack.slot, abi.Operands.owned, hmuts] at hr' ⊢; exact hr', hx⟩
  · have hr' : memoryBytes u.vg.mem (s.vg.gpr .rdi) (16 * blocks.length) = abi.bytes r :=
      (by simpa [abi.refMuts, Slice.length] using abi.contents_one hr : abi.bytes r = _).symm
    have hlen : r.length = blocks.length := by
      have hl := congrArg List.length hr'
      simp [abi.memoryBytes_length, Slice.length] at hl
      change r.val.length = blocks.val.length
      omega
    refine ⟨hlen, fun i hi => ?_⟩
    rw [← slice_block_read (hlen ▸ hr') (hlen ▸ hi)]
    exact hu.result i hi

private theorem cbc_leaf {a kw} {K : Type} [abi.Layout K] {rd_key : Std.Array U32 60#usize} {rounds : U32}
    {key : K} {dec : Bool} {rust : Result (Slice Block × Block)}
    {iv : Block} {blocks : Slice Block} {d : sysv.CallDesc (Slice Block × Block)} {Q : Slice Block → Prop}
    (link : VpaesLinked (d.call rust Rind.X86_64.Vpaes.cbcEncrypt))
    (hbytes : abi.bytes key = abi.bytes rd_key ++ abi.bytes rounds)
    (hkey : Holds ⟨rounds.bv, fun i => raw (rd_key.val.map (·.bv)) (4 * i)⟩ a
      (if dec then decKey a kw else encKey a kw))
    (hargs : d.args = [(.rdi, .refMut (abi.bytes blocks)), (.rdx, .imm (BitVec.ofNat 64 (16 * blocks.length))),
      (.rcx, .ref (abi.bytes key) 16), (.r8, .refMut (abi.bytes iv)), (.r9, .imm32 (if dec then 0 else 1))])
    (hsame : d.same = [(.rsi, .rdi)])
    (hconst : ∀ s : State, (s.vg.syms constsName, .ref (abi.le Vpaes.consts) 64) ∈ d.constants s)
    (hclob : d.clobbers = sysv.volatile) (hlow : d.low = true) (hhigh : d.high = true) (hmasks : d.masks = true)
    (hstack : d.stack = 8) (hret : d.ret = false) (hlim : d.limit = some (2 ^ 64))
    (hn : 16 * blocks.length < 2 ^ 63)
    (hq : ∀ (s : State) (p : Stack) (ptr : VG.Addr) (r : Slice Block),
      r.length = blocks.length →
      (∀ i < blocks.length, loadBytes r.val[i]!.val = (batch a kw iv blocks s p ptr).cbc dec i) → Q r) :
    rust ⦃ r => Q r.1 ⦄ := by
  refine sysv_x86_64_call.vpaes link _ fun s e => ?_
  have hvalid := cipher_valid (dec := dec) (keyReg := .rcx) e hkey (by rw [hargs, ← hbytes]; simp) (hconst s) hstack hret hlim rfl
  have hsame' : s.vg.gpr .rsi = s.vg.gpr .rdi := e.same (.rsi, .rdi) (by rw [hsame]; simp)
  have hlen_arg : s.vg.gpr .rdx = BitVec.ofNat 64 (16 * blocks.length) :=
    e.args (.rdx, .imm (BitVec.ofNat 64 (16 * blocks.length))) (by rw [hargs]; simp)
  have hdir : (s.vg.gpr .r9).setWidth 32 = if dec then 0 else 1 :=
    e.args (.r9, .imm32 (if dec then 0 else 1)) (by rw [hargs]; simp)
  have hblks := e.args (.rdi, .refMut (abi.bytes blocks)) (by rw [hargs]; simp)
  have hiv := e.args (.r8, .refMut (abi.bytes iv)) (by rw [hargs]; simp)
  dsimp only [abi.Arg.At] at hblks hiv
  have hmuts : abi.refMuts d.args s.vg.gpr = [⟨s.vg.gpr .rdi, 16 * blocks.length⟩, ⟨s.vg.gpr .r8, 16⟩] := by
    rw [hargs]; simp [abi.refMuts, Slice.length]
  have hwr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: [⟨s.vg.gpr .rdi, 16 * blocks.length⟩, ⟨s.vg.gpr .r8, 16⟩] := by
    rw [e.wr, hret, hstack, hmuts]; rfl
  have hown := e.owned
  rw [abi.Operands.owned, hstack, hmuts] at hown
  simp only [List.pairwise_cons, List.forall_mem_cons] at hown
  let p : Stack := ⟨s.vg.gpr .rsp, 0, [⟨s.vg.gpr .rdi, 16 * blocks.length⟩, ⟨s.vg.gpr .r8, 16⟩]⟩
  have hvalid' : (Cipher.mk s p a kw (s.vg.gpr .rcx)).Valid dec := by
    dsimp only [p]; rw [← hmuts]; exact hvalid
  let b := batch a kw iv blocks s p (s.vg.gpr .rcx)
  have hb : b.CbcCall dec := {
    toValid := hvalid'
    inplace := hsame'
    keyPtr := rfl
    bound := hn
    read := fun i hi => by
      change s.vg.mem.readW (s.vg.gpr .rdi + shiftIndex i) 128 = loadBytes blocks.val[i]!.val
      exact slice_block_read (by simpa [Slice.length] using hblks.1) hi
    write := fun i hi => ⟨_, List.mem_cons_self, slice_block_in hi hn⟩
    sep := fun i hi => slice_block_sub hi hn hown.1.1.symm
    ivRead := by
      change s.vg.load128 (s.vg.gpr .r8) = some (loadBytes iv.val)
      have hin : VG.InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16 :=
        ⟨_, List.mem_append_right _ (by rw [hwr]; simp), VG.Region.contains_self _ _⟩
      rw [VG.X86_64.State.load128, ite_eq_left hin, readW_128_of_block (by simpa using hiv.1)]
    len := hlen_arg
    dir := hdir
    writeIV := ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, VG.Region.contains_self _ _⟩
    apartIV := fun j hj => slice_block_sub hj hn hown.2.1.1 }
  obtain ⟨t, u, run, hu, _⟩ := cbc_spec hb
  refine ⟨t, u, run, frame_of_saved hclob hlow hhigh hmasks hu.keep hb.stack.toAt hu.stack hu.frame ?_, fun r hr => ?_⟩
  · intro r' hr' x hx
    exact ⟨r', by simp [b, batch, p, Cipher.changes, Stack.slot, abi.Operands.owned, hstack, hmuts] at hr' ⊢; exact hr', hx⟩
  · change abi.bytes r = abi.contents u.vg.mem (abi.refMuts d.args s.vg.gpr) at hr
    rw [hmuts] at hr
    obtain ⟨hres, _⟩ := abi.contents_pair hr (.inr (by simp))
    have hlen : r.1.length = blocks.length := by
      have hl := congrArg List.length hres
      simp [abi.memoryBytes_length, Slice.length] at hl
      change r.1.val.length = blocks.val.length
      omega
    refine hq s p (s.vg.gpr .rcx) r.1 hlen fun i hi => ?_
    rw [← slice_block_read (hlen ▸ hres.symm) (hlen ▸ hi)]
    exact hu.result i hi

theorem KeyIs.cbc_encrypt {a kw k} (h : KeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesKey.cbc_encrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt a kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i-1]!.val) ⦄ := by
  have hlt : 16 * blocks.length < 2 ^ 63 := by
    have hu : Usize.max < 2 ^ 64 := by
      rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
    omega
  unfold VpaesKey.cbc_encrypt
  apply WP.spec_bind (cbc_leaf (dec := false)
    (Q := fun r => r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
      aesEncrypt a kw (loadBytes blocks.val[i]!.val ^^^
        if i = 0 then loadBytes iv.val else loadBytes r.val[i-1]!.val))
    (.vpaesCbcEncrypt blocks k iv hlt (rounds_mem h))
    rfl h rfl rfl (fun _ => .head _)
    rfl rfl rfl rfl rfl rfl rfl hlt fun s p ptr r hl hr => ⟨hl, fun i hi => by
      rw [hr i hi]
      cases i with
      | zero => rfl
      | succ i =>
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, hr i (by omega)]
        rfl⟩)
  rintro ⟨r, _⟩ hres
  exact (WP.spec_ok r).mpr hres

theorem DecKeyIs.cbc_decrypt {a kw k} (h : DecKeyIs a kw k) (iv : Block) (blocks : Slice Block)
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    VpaesDecKey.cbc_decrypt k iv blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesDecrypt a kw (loadBytes blocks.val[i]!.val) ^^^
          if i = 0 then loadBytes iv.val else loadBytes blocks.val[i-1]!.val ⦄ := by
  have hlt : 16 * blocks.length < 2 ^ 63 := by
    have hu : Usize.max < 2 ^ 64 := by
      rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp [U32.max_eq, U64.max_eq]
    omega
  unfold VpaesDecKey.cbc_decrypt
  apply WP.spec_bind (cbc_leaf (dec := true)
    (Q := fun r => r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val =
      aesDecrypt a kw (loadBytes blocks.val[i]!.val) ^^^
        if i = 0 then loadBytes iv.val else loadBytes blocks.val[i-1]!.val)
    (.vpaesCbcDecrypt blocks k iv hlt (rounds_mem h))
    rfl h rfl rfl (fun _ => .head _)
    rfl rfl rfl rfl rfl rfl rfl hlt fun s p ptr r hl hr => ⟨hl, fun i hi => by
      rw [hr i hi]
      cases i <;> rfl⟩)
  rintro ⟨r, _⟩ hres
  exact (WP.spec_ok r).mpr hres

end rind.x86_64.vpaes
