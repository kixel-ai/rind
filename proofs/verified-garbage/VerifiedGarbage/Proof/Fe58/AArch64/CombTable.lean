module

public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Weierstrass.OddComb
public import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Framework.AArch64.InterleaveTable
public import VerifiedGarbage.Impl.Weave
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The comb's tables (AArch64)

What the multiples of the generator on P-384 and P-521 have in common: products with a table's entries selected meanwhile, and digits.
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave
open VG.Proof.Mont (off word ofs)
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb

variable {b : Addr}

theorem _root_.VG.Proof.Fe58.AArch64.Kv.mono {rs : List Reg} {vs vs' : List VReg} {W : Nat → Prop} {m m' : M} (h : Kv rs vs W m m') (hv : ∀ r ∈ vs, r ∈ vs') : Kv rs vs' W m m' :=
  ⟨h.g, fun r hr => h.v r fun c => hr (hv r c), h.w⟩

theorem _root_.VG.Proof.Fe58.AArch64.Kv.mono' {rs rs' : List Reg} {vs : List VReg} {W W' : Nat → Prop} {m m' : M} (h : Kv rs vs W m m') (hr : ∀ r ∈ rs, r ∈ rs')
    (hW : ∀ i, W i → W' i) : Kv rs' vs W' m m' :=
  ⟨fun r h' => h.g r fun c => h' (hr r c), h.v, fun i hi => h.w i fun c => hi (hW i c)⟩

theorem _root_.VG.Proof.Fe58.AArch64.T.env' {c : Prog isa} {m : M} {Q : M → Prop} (h : T b c m Q) : T b c m fun m' => Q m' ∧ m'.e = m.e :=
  T.env (T.mono h fun _ q e => ⟨q, e⟩)

/-! ## A product and loads from the table, woven -/

/-- A scalar instruction that stores only into the area, at `x0` or where the result goes. -/
def scal1 (op : Reg) (i : Instr) : Bool :=
  scalOk .x0 .x30 1024 i && scalOk .x0 op 1024 i || scalOk op .x30 1024 i && scalOk op .x0 1024 i

/-- The table's next `T` bytes are apart from where the product's instructions store. -/
structure Ap (op : Reg) (T : Nat) (s : State) : Prop where
  x0 : TabApart .x0 .x30 1024 T s
  op : TabApart op .x30 1024 T s

/-- A pair of loads or stores as two. -/
def two : Instr → Option (Instr × Instr)
  | .ldp t t' n o => if t ≠ t' ∧ t ≠ n ∧ o % 8 = 0 ∧ o ≤ 504 then some (.ldr .x t n o, .ldr .x t' n (o + 8)) else none
  | .stp t t' n o => if o % 8 = 0 ∧ o ≤ 504 then some (.str .x t n o, .str .x t' n (o + 8)) else none
  | _ => none

theorem addr_x (s : State) (n : Reg) {o : Nat} (h : o % 8 = 0) (h' : o < 8 * 4096) : addr s Size.x.bytes n o = some (s.gpr n + BitVec.ofNat 64 o) :=
  ite_eq_left ⟨h, h'⟩

theorem two_ok {i x y : Instr} (h : two i = some (x, y)) (s : State) : exec i s = (exec x s).bind (exec y) := by
  unfold two at h
  split at h
  · rename_i t t' n o
    split at h
    · rename_i c
      cases h
      have e2 (x : BitVec 64) : (s.write .x t x).gpr n + BitVec.ofNat 64 (o + 8) = s.gpr n + BitVec.ofNat 64 o + 8 := by
        rw [show (s.write .x t x).gpr n = s.gpr n from ite_eq_right fun e => c.2.1 e.symm, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      refine (ite_eq_left ⟨c.1, c.2.2⟩).trans ?_
      show _ = ((addr s Size.x.bytes n o).bind _).bind _
      rw [addr_x s n c.2.2.1 (by omega)]
      show (s.load (s.gpr n + BitVec.ofNat 64 o) 8).bind _ = ((s.load (s.gpr n + BitVec.ofNat 64 o) 8).map _).bind _
      cases s.load (s.gpr n + BitVec.ofNat 64 o) 8 with
      | none => rfl
      | some v =>
        show _ = (addr _ Size.x.bytes n (o + 8)).bind _
        rw [addr_x _ n (by omega) (by omega)]
        show _ = ((s.write .x t v).load ((s.write .x t v).gpr n + BitVec.ofNat 64 (o + 8)) 8).map _
        rw [e2]
        rfl
    · cases h
  · rename_i t t' n o
    split at h
    · rename_i c
      cases h
      refine (ite_eq_left c).trans ?_
      show _ = ((addr s Size.x.bytes n o).bind _).bind _
      rw [addr_x s n c.1 (by omega)]
      show _ = (s.store (s.gpr n + BitVec.ofNat 64 o) 8 _).bind _
      refine Option.bind_congr fun u hu => ?_
      have k : u.gpr = s.gpr := by
        unfold State.store at hu
        split at hu
        · cases hu; rfl
        · cases hu
      show _ = (addr u Size.x.bytes n (o + 8)).bind _
      rw [addr_x u n (by omega) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
      show _ = u.store _ 8 ((u.gpr t').setWidth 64)
      rw [k]
      rfl
    · cases h
  · cases h

/-- The product's instructions: no vector registers, and stores only into the area. -/
def scal (op : Reg) (i : Instr) : Bool := match two i with
  | some (x, y) => scal1 op x && scal1 op y
  | none => scal1 op i

section
variable {op : Reg} {T : Nat}

theorem scal1_keeps {i : Instr} (h : scal1 op i = true) {s s' : State} (e : exec i s = some s') (a : Ap op T s) : Ap op T s' := by
  have k : s'.gpr .x0 = s.gpr .x0 ∧ s'.gpr op = s.gpr op ∧ s'.gpr .x30 = s.gpr .x30 := by
    simp only [scal1, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨(Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxt⟩
    · exact ⟨(Interleave.scal_keeps q e).hxt, (Interleave.scal_keeps p e).hxb, (Interleave.scal_keeps p e).hxt⟩
  exact ⟨fun o ho t ht => by rw [k.1, k.2.2]; exact a.x0 o ho t ht, fun o ho t ht => by rw [k.2.1, k.2.2]; exact a.op o ho t ht⟩

theorem scal_keeps {i : Instr} (h : scal op i = true) {s s' : State} (e : exec i s = some s') (a : Ap op T s) : Ap op T s' := by
  unfold scal at h
  split at h
  · rename_i x y t
    rw [two_ok t] at e
    cases k : exec x s with
    | none => rw [k] at e; cases e
    | some u => rw [k] at e; exact scal1_keeps (Bool.and_eq_true_iff.mp h).2 e (scal1_keeps (Bool.and_eq_true_iff.mp h).1 k a)
  · exact scal1_keeps h e a

theorem vec_keeps {i : Instr} (h : vecOk .x30 T i = true) {s s' : State} (e : exec i s = some s') (a : Ap op T s) : Ap op T s' :=
  ⟨Interleave.vec_preserves h s s' a.x0 e, Interleave.vec_preserves h s s' a.op e⟩

theorem comm1 {x y : Instr} (hx : scal1 op x = true) (hy : vecOk .x30 T y = true) : VG.Interleave.CommuteOn isa (Ap op T) x y := fun s a => by
  simp only [scal1, Bool.or_eq_true, Bool.and_eq_true] at hx
  rcases hx with ⟨p, -⟩ | ⟨p, -⟩
  · exact Interleave.comm_tab p hy s a.x0
  · exact Interleave.comm_tab p hy s a.op

theorem comm {x y : Instr} (hx : scal op x = true) (hy : vecOk .x30 T y = true) : VG.Interleave.CommuteOn isa (Ap op T) x y := fun s a => by
  unfold scal at hx
  split at hx
  · rename_i x1 x2 t
    have h1 : (exec x1 s).bind (exec y) = (exec y s).bind (exec x1) := comm1 (Bool.and_eq_true_iff.mp hx).1 hy s a
    show (exec x s).bind (exec y) = (exec y s).bind (exec x)
    rw [two_ok t, show exec x = fun u => (exec x1 u).bind (exec x2) from funext (two_ok t)]
    refine Eq.trans ?_ ((congrArg (·.bind (exec x2)) h1).trans (Option.bind_assoc ..))
    cases k : exec x1 s with
    | none => rfl
    | some u => exact comm1 (Bool.and_eq_true_iff.mp hx).2 hy u (scal1_keeps (Bool.and_eq_true_iff.mp hx).1 k a)
  · exact comm1 hx hy s a

/-- A product woven with loads from the table runs as the loads and then the product. -/
theorem weave_ok {x y : List Instr} (hx : x.all (scal op) = true) (hy : y.all (vecOk .x30 T) = true) {s : State} (a : Ap op T s) {Q : State → Prop}
    (h : WP isa (.block (y ++ x)) s Q) : WP isa (.block (Impl.Weave.weave x y)) s Q :=
  VG.Interleave.WP.merge (Interleave.merge_swap (VG.Interleave.weave_merge x y))
    ⟨fun y h _ _ a e => vec_keeps (List.all_eq_true.mp hy y h) e a, fun x h _ _ a e => scal_keeps (List.all_eq_true.mp hx x h) e a,
      fun y hy' x hx' s a => (comm (List.all_eq_true.mp hx x hx') (List.all_eq_true.mp hy y hy') s a).symm⟩ a h

end

/-! ## Entries of a table -/

/-- A table of `N` bytes at `τ`, outside the area, which can be read. -/
structure Tn (N : Nat) (b : Addr) (E : Env) (τ : Addr) : Prop where
  rd : ∀ o, o + 16 ≤ N → InRegions E.rg (τ + BitVec.ofNat 64 o) 16
  ap : ∀ o < N, 4096 ≤ ofs b (τ + BitVec.ofNat 64 o)

theorem ldq_ok {m : M} {τ : Addr} {N : Nat} (H : Tn N b m.e τ) {n : Reg} {u o : Nat} (hn : m.g n = τ + BitVec.ofNat 64 u) (h : u + o + 16 ≤ N) (ho : o % 16 = 0 ∧ o < 65536) (t : VReg) :
    ex b (.ldrq t n o) m = some (m.setV t (m.e.o.read (τ + BitVec.ofNat 64 (u + o)) 16)) := by
  have e : m.g n + BitVec.ofNat 64 o = τ + BitVec.ofNat 64 (u + o) := by rw [hn, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx : m.ix b n o = none := by
    refine ite_eq_right fun c => ?_
    have k := H.ap (u + o) (by omega)
    rw [← e] at k
    have k' : 4096 ≤ (m.g n + BitVec.ofNat 64 o - b).toNat := k
    have e' : m.g n + BitVec.ofNat 64 o - b = (m.g n - b) + BitVec.ofNat 64 o := by grind
    rw [e', BitVec.toNat_add, BitVec.toNat_ofNat] at k'
    have c2 : (m.g n - b).toNat + o < 4096 := c.2.2
    omega_using [c2, k']
  have ht : m.tab b (τ + BitVec.ofNat 64 (u + o)) = some (m.e.o.read (τ + BitVec.ofNat 64 (u + o)) 16) :=
    ite_eq_left ⟨H.rd _ h, fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact H.ap _ (by omega)⟩
  simp only [ex, ho.1, ite_true, hx, e, ht, ho.2, Option.map_some]

/-! ## Vectors -/

/-- What changes only vector registers. -/
structure Vs (vs : List VReg) (m m' : M) : Prop where
  g : m'.g = m.g
  w : m'.w = m.w
  e : m'.e = m.e
  v : ∀ r, r ∉ vs → m'.v r = m.v r

theorem Vs.trans {vs : List VReg} {m m' m'' : M} (h : Vs vs m m') (k : Vs vs m' m'') : Vs vs m m'' :=
  ⟨k.g.trans h.g, k.w.trans h.w, k.e.trans h.e, fun r hr => (k.v r hr).trans (h.v r hr)⟩

theorem Vs.set {vs : List VReg} {m m' : M} (h : Vs vs m m') {d : VReg} (hd : d ∈ vs) (x : BitVec 128) : Vs vs m (m'.setV d x) :=
  ⟨h.g, h.w, h.e, fun r hr => (M.vn _ _ fun e => hr (by rw [e]; exact hd)).trans (h.v r hr)⟩

/-- The lanes of `v29`, with one written. -/
theorem ln29 (x : BitVec 128) (y : BitVec 64) {i j : Nat} (hi : i < 2) (hj : j < 2) : (setLane x 64 i y).extractLsb' (64 * j) 64 = if i = j then y else x.extractLsb' (64 * j) 64 := by
  exact extract_setLane64 x y hi hj

theorem bif_mask (d n : BitVec 128) (c : Prop) [Decidable c] : VSelOp.bif.eval d n (if c then BitVec.allOnes 128 else 0) = if c then d else n := by
  by_cases h : c
  · simp [VSelOp.eval, h]
  · simp only [VSelOp.eval, h, ite_false]
    rw [show ~~~(0 : BitVec 128) = BitVec.allOnes 128 from rfl, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-! ## Digits -/

/-- A digit's magnitude. -/
def mag (d : Nat) : Nat := if 128 ≤ d then (256 - d) / 2 else (d + 1) / 2

theorem mag_bv : ∀ d < 256, ((((BitVec.ofNat 64 d ^^^ (0#64 - BitVec.ofNat 64 d >>> 7)) &&& 255#64) + 1#64) >>> 1) - 1#64 = BitVec.ofNat 64 (mag d) - 1 := by decide +kernel

theorem mag_le {d : Nat} (hd : d < 256) : mag d ≤ 64 := by unfold mag; split <;> omega

/-- The bits from digit `j` on. -/
abbrev dS (S j : Nat) : Nat := S / 2 ^ (7 * j)

theorem dS_next (S j : Nat) : dS S j / 128 = dS S (j + 1) := by
  rw [dS, dS, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add]

theorem mag_b (k j : Nat) : mag (dS (2 * k) j % 256) = bmag 7 k j := (dbits_mag k j).symm

end VG.Proof.Fe58.AArch64.Comb
