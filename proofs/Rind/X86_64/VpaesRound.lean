module
public import Rind.X86_64.VpaesBasis
import Std.Tactic.BVDecide
@[expose] public section

/-!
# The two vpaes key expansion steps

The low step consumes a replicated word. The full step rotates the last
word of XMM0 and incorporates Rcon before the prefix XOR. Both return
four consecutive new words in the input basis in XMM0 and XMM7.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale rind.simd

/-- The preheated registers read by the schedule. -/
structure Hot (s : State) : Prop where
  mask : s.vg.xmm .xmm9 = row 2
  inv : s.vg.xmm .xmm10 = row 0
  inva : s.vg.xmm .xmm11 = row 1
  sbhi : s.vg.xmm .xmm12 = row 6
  sblo : s.vg.xmm .xmm13 = row 5

theorem load_static {s : State} {op : XBinOp} {d : XReg} {disp : Int} {i : Nat}
    (h : Constants s) (hi : i < 52) (hd : BitVec.ofInt 64 disp = BitVec.ofNat 64 (16 * i)) :
    isa.exec (.xload op d (.sym ⟨constsName, disp⟩)) s =
      some { s with vg := s.vg.setXmm d (op.eval (s.vg.xmm d) (row i)) } := by
  obtain ⟨ha, hv⟩ := h i hi
  simp only [isa, Rind.X86_64.exec, Mem.ea, hd, ha, ite_true, hv, Option.map_some]

/-- The four copies of the input to SubWord. -/
def replicateWord (w : BitVec 32) := mkfour w w w w

private theorem replicate_sub (w : BitVec 32) :
    subBytes (replicateWord w) = replicateWord (subWord w) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_subBytes _ hi, replicateWord, replicateWord, byte_mkfour _ _ _ _ hi, byte_mkfour _ _ _ _ hi]
  simp only [ite_self, wbyte_subWord _ (show i % 4 < 4 by omega)]

private theorem next_eq (old : Quad32) (w : BitVec 32) :
    nextKey old w = replicateWord w ^^^ xorPrefix old := by
  unfold nextKey lane32 replicateWord mkfour xorPrefix
  bv_decide

private theorem low_eq (old : Quad32) (w : BitVec 32) :
    substitute 5 (encode (replicateWord w)) ^^^ (xorPrefix (encode old) ^^^ row 24) =
      encode (nextKey old (subWord w)) := by
  rw [substitute_encode, replicate_sub, next_eq, encode_xor, encode_prefix]
  bv_decide

/-- XMM1–4 are scratch. In particular XMM5 and XMM6 survive the low
step, which lets AES-256 keep the other half of the key live. -/
def Expanded (s t : State) (key rc : Quad32) : Prop :=
  ∃ a b c d : Quad32, t = { s with vg :=
    (s.vg.setXmm .xmm0 (encode key) |>.setXmm .xmm1 a |>.setXmm .xmm2 b
      |>.setXmm .xmm3 c |>.setXmm .xmm4 d |>.setXmm .xmm7 (encode key) |>.setXmm .xmm8 rc) }

theorem run_static {op : XBinOp} {d : XReg} {disp : Int} {i : Nat} {is : List Instr} {s : State}
    (hi : i < 52) (hd : BitVec.ofInt 64 disp = BitVec.ofNat 64 (16 * i)) (h : Constants s) :
    runBlock isa (.xload op d (.sym ⟨constsName, disp⟩) :: is : List Instr) s =
      runBlock isa is { s with vg := s.vg.setXmm d (op.eval (s.vg.xmm d) (row i)) } := by
  rw [runBlock, load_static h hi hd, Option.bind_some]

theorem syms_set (g : VG.X86_64.State) (d : XReg) (v : Quad32) :
    (g.setXmm d v).syms = g.syms := rfl

theorem load_set (g : VG.X86_64.State) (d : XReg) (v : Quad32) (a : Addr) :
    (g.setXmm d v).load128 a = g.load128 a := rfl

private theorem pre (a : Quad32) :
    XShiftOp.eval .pslldq (XShiftOp.eval .pslldq a 4 ^^^ a) 8 ^^^
      (XShiftOp.eval .pslldq a 4 ^^^ a) = xorPrefix a := by
  change (a <<< 32 ^^^ a) <<< 64 ^^^ (a <<< 32 ^^^ a) = xorPrefix a
  unfold xorPrefix
  bv_decide

theorem low_round_spec (s : State) (old : Quad32) (w : BitVec 32)
    (hs : Constants s) (h : Hot s) (h0 : s.vg.xmm .xmm0 = encode (replicateWord w))
    (h7 : s.vg.xmm .xmm7 = encode old) :
    WP isa scheduleLowRound s fun t => Expanded s t (nextKey old (subWord w)) (s.vg.xmm .xmm8) := by
  simp only [scheduleLowRound, x]
  apply WP.of_runBlock
  simp only [run_vector]
  rw [run_static (disp := 384) (i := 24) (by decide) rfl]
  rotate_left
  · simpa only [Constants, ReadRow, XOp.exec, syms_set, load_set] using hs
  simp only [run_vector, run_nil]
  refine ⟨_, rfl, ?_⟩
  let v := encode (replicateWord w)
  refine ⟨(v >>> 4) &&& row 2, (indices v).1, (indices v).2, selectRow 5 (indices v).1, ?_⟩
  simp only [XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    show ∀ a b, XBinOp.eval .movdqa a b = b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pandn a b = ~~~a &&& b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pand a b = a &&& b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pxor a b = a ^^^ b from fun _ _ => rfl,
    h.mask, h.inv, h.inva, h.sblo, h.sbhi, h0, h7, high_nibbles, pre]
  rw [← low_eq]
  simp only [VG.X86_64.State.setXmm]
  congr 2
  funext r
  -- Reduce the register choices explicitly so replay need not normalize the shuffle circuit.
  cases r <;> simp only [ite_true, reduceCtorEq, ite_false, v, substitute, indices, selectRow]

/-- Row 23, rotated once per full schedule round. -/
def rcon : Nat → Quad32
  | 0 => row 23
  | i + 1 => alignRight (rcon i) (rcon i) 15

theorem rcon_step {i : Nat} (hi : i < 10) :
    alignRight 0#128 (rcon i) 15 = encode ((aesRcon i).setWidth 128) := by
  have h : ∀ j : Fin 10, alignRight 0#128 (rcon j.val) 15 =
      encode ((aesRcon j.val).setWidth 128) := by decide +kernel
  exact h ⟨i, hi⟩

/-- The input transform restricted to a column. -/
def encodeWord (w : BitVec 32) := lane32 (encode (replicateWord w)) 0

private theorem encode_word (w : BitVec 32) {i : Nat} (hi : i < 4) :
    wbyte (encodeWord w) i = changeByte 3 (wbyte w i) := by
  rw [encodeWord, wbyte_lane32 _ _ hi, Nat.mul_zero, Nat.zero_add,
    byte_encode _ (by omega), replicateWord, byte_mkfour _ _ _ _ (by omega)]
  simp only [ite_self, Nat.mod_eq_of_lt hi]

theorem encode_lane (v : Quad32) {j : Nat} (hj : j < 4) :
    lane32 (encode v) j = encodeWord (lane32 v j) := by
  apply eq_of_wbyte_eq
  intro i hi
  rw [wbyte_lane32 _ _ hi, byte_encode _ (by omega), encode_word _ hi, wbyte_lane32 _ _ hi]

theorem encode_four (a b c d : BitVec 32) :
    encode (mkfour a b c d) = mkfour (encodeWord a) (encodeWord b) (encodeWord c) (encodeWord d) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_encode _ hi, byte_mkfour _ _ _ _ hi, byte_mkfour _ _ _ _ hi]
  split_ifs <;> rw [encode_word _ (by omega)]

theorem encodeWord_xor (a b : BitVec 32) :
    encodeWord (a ^^^ b) = encodeWord a ^^^ encodeWord b := by
  have rep : replicateWord (a ^^^ b) = replicateWord a ^^^ replicateWord b := by
    unfold replicateWord mkfour
    bv_decide
  rw [encodeWord, rep, encode_xor, encodeWord, encodeWord]
  unfold lane32
  bv_decide

theorem replicate_last (v : Quad32) :
    shufDwords (encode v) 0xff = encode (replicateWord (lane32 v 3)) := by
  change replicateWord (lane32 (encode v) 3) = _
  rw [encode_lane _ (by decide), replicateWord, replicateWord, encode_four]

private theorem rotate (w : BitVec 32) :
    alignRight (encode (replicateWord w)) (encode (replicateWord w)) 1 =
      encode (replicateWord (rotWord w)) := by
  have hr : encodeWord (rotWord w) = rotWord (encodeWord w) := by
    apply eq_of_wbyte_eq
    intro i hi
    rw [encode_word _ hi, wbyte_rotWord _ hi, wbyte_rotWord _ hi, encode_word _ (by omega)]
  rw [replicateWord, encode_four, replicateWord, encode_four, hr]
  unfold alignRight mkfour rotWord
  bv_decide

private theorem rcon_next (old : Quad32) (c w : BitVec 32) :
    nextKey (old ^^^ c.setWidth 128) w = nextKey old (w ^^^ c) := by
  unfold nextKey lane32 mkfour
  bv_decide

/-- Full expansion step for all key lengths. The last input word can come
from a different register window than the four words being extended. -/
theorem round_spec (s : State) (old src : Quad32) (i : Nat) (hi : i < 10)
    (hs : Constants s) (h : Hot s) (h0 : s.vg.xmm .xmm0 = encode src)
    (h7 : s.vg.xmm .xmm7 = encode old) (h8 : s.vg.xmm .xmm8 = rcon i) :
    WP isa scheduleRound s fun t =>
      Expanded s t (nextKey old (subWord (rotWord (lane32 src 3)) ^^^ aesRcon i)) (rcon (i + 1)) := by
  unfold scheduleRound x
  apply WP.seq
  apply WP.of_runBlock
  simp only [run_vector, run_nil]
  refine ⟨_, rfl, ?_⟩
  simp only [XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false, XBinOp.eval, BitVec.xor_self,
    h0, h7, h8, replicate_last, rotate]
  rw [rcon_step hi, ← encode_xor]
  refine WP.mono (low_round_spec _ (old ^^^ (aesRcon i).setWidth 128) (rotWord (lane32 src 3))
    ?_ ?_ ?_ ?_) ?_
  · simpa only [Constants, ReadRow, syms_set, load_set] using hs
  · constructor <;> simp only [xmm_set, reduceCtorEq, ite_false, h.mask, h.inv, h.inva, h.sbhi, h.sblo]
  · simp only [xmm_set, ite_true]
  · simp only [xmm_set, ite_true, reduceCtorEq, ite_false]
  rintro t ⟨a, b, c, d, rfl⟩
  refine ⟨a, b, c, d, ?_⟩
  rw [rcon_next]
  simp only [VG.X86_64.State.setXmm]
  congr 2
  funext r
  cases r <;> rfl

end Rind.X86_64.Vpaes
