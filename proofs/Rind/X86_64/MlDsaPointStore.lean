module
public import Rind.X86_64.MlDsaPointMemory
@[expose] public section

open VG VG.X86_64 Rind.X86_64.MlDsa
open rind.x86_64.asm rind.spec.s2n.mldsa

namespace rind.x86_64.point

def put (s : S) (m : Mem) : S := { s with vg := { s.vg with mem := m } }

theorem store_run (s : S) (o : Nat) (r : XReg) (ha : (addr s .rdi o).toNat % 32 = 0)
    (hw : InRegions s.vg.wr (addr s .rdi o) 32) :
    Runs [store o r] s (put s (s.vg.mem.write (addr s .rdi o) 32 (s.vg.ymm r))) := by
  unfold addr at *
  refine ⟨[.addr (s.vg.gpr .rdi + BitVec.ofNat 64 o)], ?_⟩
  rw [execBlock_acc]
  simp only [store, execAcc_cons, Rind.X86_64.exec, State.ea, BitVec.ofInt_natCast, ha, hw,
    State.store256, ↓reduceIte, Option.map_some, Mem.writeW, Nat.reduceDiv, BitVec.setWidth_eq,
    execAcc_nil, Rind.X86_64.addrs]
  rfl

theorem Done.write {s : S} {m : Mem} {n p : Nat} (d : Done s n p m) (hp : p+8 ≤ 256)
    (x : BitVec 256) (ok : ∀ i < 2, ∀ j < 4,
      (dword (half x i) j).toInt ≡
        accSum (input s .rsi) (input s .rdx) (p + 4*i+j) n * montInv [ZMOD 8380417] ∧
      |(dword (half x i) j).toInt| ≤ 8380416) :
    Done s n (p+8) (m.write (addr s .rdi (4*p)) 32 x) := by
  constructor
  · intro a ha
    have := rind.asm.outside ha
    rw [write_other _ _ _ _ _ (by unfold addr; bv_omega), d.mem _ ha]
  · intro l hl
    by_cases old : l < p
    · have eq : coeff (m.write (addr s .rdi (4*p)) 32 x) (s.vg.gpr .rdi) l =
          coeff m (s.vg.gpr .rdi) l := by
        unfold coeff addr
        rw [Mem.read_write_sep _ (by decide)]
        intro a ha hb
        bv_omega
      unfold ResultAt
      rw [eq]
      exact d.result l old
    · obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 2 ∧ j < 4 ∧ l = p + 4*i + j :=
        ⟨(l-p)/4, (l-p)%4, by omega, by omega, by omega⟩
      have same : (m.write (addr s .rdi (4*p)) 32 x).read (addr s .rdi (4*p)) 32 = x := by
        apply Mem.read_eq_of_bytes
        intro k hk
        simp only [Mem.write, Mem.sub_ofNat_toNat _ (show k < 2^64 by omega), hk, ↓reduceIte]
      have eq := read_word (m.write (addr s .rdi (4*p)) 32 x) (addr s .rdi (4*p)) i j hi hj
      rw [same] at eq
      unfold addr at eq
      rw [addOff, show 4*p + 4*(4*i+j) = 4*(p+4*i+j) by omega] at eq
      unfold ResultAt coeff addr
      rw [← eq]
      exact ok i hi j hj

def writes (n : Nat) := (List.range n).map fun k => store (32*k) (even k)

theorem write_run {s u : S} {n p : Nat} (h : Pre n s) (c : Cursor s n p u)
    (l : Nat) (hp : p + 8*l ≤ 256)
    (ok : ∀ k < l, ∀ i < 2, ∀ j < 4,
      (dword (half (output u k) i) j).toInt ≡
        accSum (input s .rsi) (input s .rdx) (p + 8*k + 4*i+j) n * montInv [ZMOD 8380417] ∧
      |(dword (half (output u k) i) j).toInt| ≤ 8380416) :
    ∃ m, Runs (writes l) u (put u m) ∧ Done s n (p + 8*l) m := by
  induction l with
  | zero => exact ⟨u.vg.mem, ⟨[], rfl⟩, by simpa using c.done⟩
  | succ l ih =>
    obtain ⟨m, e, d⟩ := ih (by omega) (fun k hk => ok k (by omega))
    have eq : addr (put u m) .rdi (32*l) = addr s .rdi (4*(p + 8*l)) := by
      change u.vg.gpr .rdi + _ = _
      rw [c.c]
      unfold addr
      rw [addOff, show 4*p + 32*l = 4*(p+8*l) by omega]
    have ha : (addr (put u m) .rdi (32*l)).toNat % 32 = 0 := by
      rw [eq]; apply aligned h.alignC; have := c.aligned; omega
    have hw : InRegions (put u m).vg.wr (addr (put u m) .rdi (32*l)) 32 := by
      change InRegions u.vg.wr _ _
      rw [eq, c.frame.wr, h.wr]
      exact ⟨out s, List.mem_cons_self, contains _ (by omega)⟩
    have wr := store_run (put u m) (32*l) (even l) ha hw
    rw [eq] at wr
    refine ⟨m.write (addr s .rdi (4*(p+8*l))) 32 (output u l), ?_, ?_⟩
    · simp only [writes, List.range_succ, List.map_append, List.map_singleton]
      exact e.append wr
    · rw [show p + 8*(l+1) = p + 8*l + 8 by omega]
      exact d.write (by omega) (output u l) (ok l (by omega))

theorem residue {s : S} {n : Nat} (h : Pre n s) (hn : n ≤ 7) (l : Nat) (hl : l < 256) :
    let x := accSum (input s .rsi) (input s .rdx) l n
    (accReduce (BitVec.ofInt 64 x)).toInt ≡ x * montInv [ZMOD 8380417] ∧
    |(accReduce (BitVec.ofInt 64 x)).toInt| ≤ 8380416 := by
  have a := h.a
  by_cases one : n = 1
  · subst n
    apply accReduce_correct
    simp only [accSum, Nat.mul_zero, Nat.add_zero, zero_add, abs_mul]
    exact mul_le_mul (a l hl) (h.b l hl) (abs_nonneg _) (by decide)
  · rw [ite_eq_right one] at a
    exact acc_correct _ _ _ _ hn hl a h.b

def Batch.code (b : Batch) (n : Nat) := b.products n ++ b.reduction ++ writes b.count

theorem batch_run {s u : S} {n p : Nat} (h : Pre n s) (c : Cursor s n p u)
    (b : Batch) (hb : b.valid n) (hp : p + 8*b.count ≤ 256) :
    ∃ v, Runs (b.code n) u v ∧ Preserved u v ∧ Done s n (p + 8*b.count) v.vg.mem ∧
      v.vg.gpr = u.vg.gpr ∧ Constants v := by
  obtain ⟨v, e, f, z⟩ := products_run h c b hb hp
  obtain ⟨w, ew, fw, r⟩ := reduce_run v b (c.keeps f).constants
  have cw := c.keeps (f.trans fw)
  have hn : n ≤ 7 := by cases b <;> simp [Batch.valid] at hb <;> omega
  obtain ⟨m, em, dm⟩ := write_run h cw b.count hp (by
    intro k hk i hi j hj
    rw [r k hk i hi j hj, z k hk i hi j hj]
    exact residue h hn _ (by omega))
  exact ⟨put w m, (e.append ew).append em, (f.trans fw).frame.trans (v := put w m) ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, dm, (f.trans fw).regs, cw.constants⟩

end rind.x86_64.point
