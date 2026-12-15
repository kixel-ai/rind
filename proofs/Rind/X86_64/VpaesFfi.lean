module
public import Rind.X86_64.VpaesBlock
public import Rind.X86_64.ValeAesGcm
@[expose] public section

/-!
# System V bindings for vpaes setup and single blocks

The opaque projections view the fields of the two repr(C) key types.
A setup call returns the low 32 bits of RAX and the output buffer.
Only the words the assembly writes and subsequent calls read need to
be related across calls. The decryption block call aliases its pointers.
-/

namespace rind.x86_64.vpaes
open Aeneas Aeneas.Std Result rind.vale rind.simd
open rind.x86_64.symmetric
open rind.x86_64.low.x86_64.vpaes_x86_64
open rind.x86_64.symmetric.low.x86_64.vpaes_x86_64
open Rind.X86_64 Rind.X86_64.Vpaes Rind.X86_64.Ssse3

structure Schedule where
  rounds : BitVec 32
  row : Nat → Quad32
  deriving Inhabited

/-- VpaesKey.rounds and consecutive four-word loads from rd_key. -/
opaque forward : VpaesKey → Schedule
/-- VpaesDecKey.rounds and consecutive four-word loads from rd_key. -/
opaque inverse : VpaesDecKey → Schedule

def Holds (s : Schedule) (a : Algorithm) (keys : Nat → Quad32) :=
  s.rounds = BitVec.ofNat 32 (nr a - 1) ∧ ∀ i ≤ nr a, s.row i = keys i

def KeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesKey) :=
  Holds (forward k) a (encKey a kw)

def DecKeyIs (a : Algorithm) (kw : List (BitVec 32)) (k : VpaesDecKey) :=
  Holds (inverse k) a (decKey a kw)

def raw (kw : List (BitVec 32)) (i : Nat) :=
  mkfour kw[i]! kw[i+1]! kw[i+2]! kw[i+3]!

structure RawInput (c : KeyCall) : Prop where
  first : Source c.start c.changes (c.start.vg.gpr .rdi) (raw c.key 0)
  extra192 : c.alg = .AES_192 → Source c.start c.changes (c.start.vg.gpr .rdi + 8) (raw c.key 2)
  extra256 : c.alg = .AES_256 → Source c.start c.changes (c.start.vg.gpr .rdi + 16) (raw c.key 4)

theorem RawInput.valid {c : KeyCall} (h : RawInput c) (hc : c.Layout) : c.Valid := by
  have first : roundKey c.alg c.key 0 = raw c.key 0 := by
    cases c.alg <;> simp (disch := decide) only [roundKey, raw, keyWord_key]
  refine ⟨hc, ⟨first.symm ▸ h.first, ?_, ?_⟩⟩
  · intro e
    have eq : window192 c.key 0 = raw c.key 2 := by
      simp (disch := decide) only [window192, rind.vale.key192, raw, (lane32_mkfour _ _ _ _).2.2.1,
        (lane32_mkfour _ _ _ _).2.2.2, keyWord_key]
    rw [eq]
    exact h.extra192 e
  · intro e
    have eq : roundKey .AES_256 c.key 1 = raw c.key 4 := by
      simp (disch := decide) only [roundKey, raw, keyWord_key]
    rw [eq]
    exact h.extra256 e

def Setup {K : Type} (view : K → Schedule) (prog : VG.Prog isa)
    (a : Algorithm) (key : Slice U8) (Q : BitVec 32 × K → Prop) :=
  ∀ s p, let c : KeyCall := ⟨s, p, a, seqNat8ToSeqNat32LE (bvs key.val)⟩
    c.Layout → RawInput c → VG.WP isa prog s fun u =>
      saved u = saved s ∧ p.At u ∧ VG.Frame c.changes s.vg.mem u.vg.mem ∧
      ∀ k, (view k).rounds = u.vg.mem.readW (c.out + 240) 32 →
        (∀ i ≤ nr a, (view k).row i = u.vg.mem.readW (c.out + shiftIndex i) 128) →
        Q ((u.vg.gpr .rax).setWidth 32, k)

/-- Bind the raw System V arguments and output of `set_encrypt_key_spec`. -/
axiom set_encrypt_ffi (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (Q : BitVec 32 × VpaesKey → Prop) (run : Setup forward setEncryptKey a key Q) :
    set_encrypt_key key (bits a) ⦃ r => Q r ⦄

/-- Bind the raw System V arguments and output of `set_decrypt_key_spec`. -/
axiom set_decrypt_ffi (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (Q : BitVec 32 × VpaesDecKey → Prop) (run : Setup inverse setDecryptKey a key Q) :
    set_decrypt_key key (bits a) ⦃ r => Q r ⦄

private theorem setup {K : Type} (view : K → Schedule) (prog : VG.Prog isa)
    (keys : Algorithm → List (BitVec 32) → Nat → Quad32)
    (spec : ∀ {c : KeyCall}, c.Valid → VG.WP isa prog c.start (c.Result (keys c.alg c.key)))
    (a : Algorithm) (key : Slice U8) : Setup view prog a key fun r =>
      r.1 = 0 ∧ Holds (view r.2) a (keys a (seqNat8ToSeqNat32LE (bvs key.val))) := by
  intro s p c hc hi
  refine VG.WP.mono (spec (hi.valid hc)) fun u hu =>
    ⟨hu.keep, hu.stack, hu.frame, fun k count rows => ⟨?_, count.trans hu.count, ?_⟩⟩
  · simp [hu.ret]
  · exact fun i h => (rows i h).trans (hu.keysAt i h)

private theorem key_bits_eq (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a) :
    key_bits key = ok (bits a) := by
  unfold key_bits
  rw [hk]
  cases a <;> rfl

theorem new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (cpu : low.x86_64.cpu.HaveSsse3) :
    VpaesKey.new key cpu ⦃ k => KeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  simp only [VpaesKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (set_encrypt_ffi a key hk _ (setup _ _ _ @set_encrypt_key_spec a key))
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0 at hr
  subst ret
  apply (WP.spec_ok k).mpr
  exact hs

theorem dec_new_spec (a : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk a)
    (cpu : low.x86_64.cpu.HaveSsse3) :
    VpaesDecKey.new key cpu ⦃ k => DecKeyIs a (seqNat8ToSeqNat32LE (bvs key.val)) k ⦄ := by
  simp only [VpaesDecKey.new, key_bits_eq a key hk, bind_ok]
  apply WP.spec_bind (set_decrypt_ffi a key hk _ (setup _ _ _ @set_decrypt_key_spec a key))
  rintro ⟨ret, k⟩ ⟨hr, hs⟩
  change ret = 0 at hr
  subst ret
  apply (WP.spec_ok k).mpr
  exact hs

abbrev Block := Std.Array U8 16#usize

def Single (prog : VG.Prog isa) (a : Algorithm) (kw : List (BitVec 32)) (dec : Bool)
    (b : Block) (Q : Block → Prop) :=
  ∀ s p ptr, let c : Cipher := ⟨s, p, a, kw, ptr⟩
    c.Block dec (loadBytes b.val) → VG.WP isa prog s fun u =>
      saved u = saved s ∧ p.At u ∧ VG.Frame [p.slot, ⟨s.vg.gpr .rsi, 16⟩] s.vg.mem u.vg.mem ∧
        Q (storeBytes (u.vg.mem.readW (s.vg.gpr .rsi) 128))

/-- Marshal the Rust key and block into the call of `encrypt_spec`. -/
axiom encrypt_ffi {a kw k} (h : KeyIs a kw k) (b : Block) (Q : Block → Prop)
    (run : Single encrypt a kw false b Q) : VpaesKey.encrypt_block k b ⦃ r => Q r ⦄

/-- Marshal the Rust key and in-place block into the call of `decrypt_spec`. -/
axiom decrypt_ffi {a kw k} (h : DecKeyIs a kw k) (b : Block) (Q : Block → Prop)
    (run : Single decrypt a kw true b Q) : VpaesDecKey.decrypt_block k b ⦃ r => Q r ⦄

theorem KeyIs.encrypt {a kw k} (h : KeyIs a kw k) (b : Block) :
    VpaesKey.encrypt_block k b ⦃ r => r = storeBytes (aesEncrypt a kw (loadBytes b.val)) ⦄ := by
  apply encrypt_ffi h
  intro s p ptr c hc
  exact VG.WP.mono (encrypt_spec hc) fun u hu =>
    ⟨hu.keep, hu.stack, hu.frame, congrArg storeBytes hu.value⟩

theorem DecKeyIs.decrypt {a kw k} (h : DecKeyIs a kw k) (b : Block) :
    VpaesDecKey.decrypt_block k b ⦃ r => r = storeBytes (aesDecrypt a kw (loadBytes b.val)) ⦄ := by
  apply decrypt_ffi h
  intro s p ptr c hc
  exact VG.WP.mono (decrypt_spec hc) fun u hu =>
    ⟨hu.keep, hu.stack, hu.frame, congrArg storeBytes hu.value⟩

end rind.x86_64.vpaes
