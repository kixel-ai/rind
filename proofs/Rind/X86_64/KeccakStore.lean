module
public import Rind.X86_64.KeccakStoreBinding
@[expose] public section

open VG VG.X86_64 Rind.X86_64.KeccakTranspose

namespace rind.x86_64.keccakStore

local notation "S" => Rind.X86_64.State
local notation "I" => Rind.X86_64.isa

structure Pre (s : S) : Prop where
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 128⟩]

/-- One transposed row in increasing byte order. -/
def digest (v : BitVec 256) : Aeneas.Std.Array Aeneas.Std.U8 32#usize :=
  Aeneas.Std.Array.make 32#usize ((List.range 32).map fun i => ⟨v.extractLsb' (8 * i) 8⟩) (by simp)

def digests (v : List (BitVec 256)) :=
  (keccak4x.regs (keccak4x.run (keccak4x.input v))).map digest

structure Post (s u : S) : Prop where
  frame : frame s u
  high : ∀ i : XReg, 8 ≤ i.ctorIdx → u.vg.zmm i = s.vg.zmm i
  mem : abi.Outside [⟨s.vg.gpr .rdi, 128⟩] s.vg.mem u.vg.mem
  out : outputs u.vg.mem (s.vg.gpr .rdi) = digests (keccak4x.regs s.vg)

private def put (m : Mem) (a : Addr) (v : BitVec 256) : Mem := m.writeW a v

private theorem own (m : Mem) (a : Addr) (v : BitVec 256) :
    bytes (put m a v) a = digest v := by
  apply Aeneas.Std.Array.ext
  simp only [bytes, digest, Aeneas.Std.Array.make_val]
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have off : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [rind.asm.add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [put, Mem.writeW, Mem.write, off, Nat.reduceDiv, lt, ↓reduceIte, Nat.reduceMul, BitVec.setWidth_eq]

private theorem earlier (m : Mem) (a b : Addr) (v : BitVec 256)
    (h : 32 ≤ (b - a).toNat) (h' : (b - a).toNat ≤ 96) :
    bytes (put m b v) a = bytes m a := by
  apply Aeneas.Std.Array.ext
  simp only [bytes, Aeneas.Std.Array.make_val]
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have hi' : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sep : 32 ≤ (a + BitVec.ofNat 64 i - b).toNat := by bv_omega
  rw [show put m b v (a + BitVec.ofNat 64 i) = _ from rind.asm.write_other m b 32 v _ sep]

private theorem outside (m : Mem) (a b x : Addr) (v : BitVec 256)
    (hx : 128 ≤ (x - a).toNat) (hb : (b - a).toNat ≤ 96) : put m b v x = m x :=
  rind.asm.write_other m b 32 v x (by bv_omega)

private def written (g : State) (a : Addr) :=
  put (put (put (put g.mem a (g.ymm .xmm0)) (a + 32) (g.ymm .xmm1))
    (a + 64) (g.ymm .xmm2)) (a + 96) (g.ymm .xmm3)

private def trace (a : Addr) : List Leak := [.addr a, .addr (a+32), .addr (a+64), .addr (a+96)]

private theorem stores (s : S) (h : Pre s) :
    Exec I writes s (trace (s.vg.gpr .rdi))
      { s with vg := { s.vg with mem := written s.vg (s.vg.gpr .rdi) } } := by
  let a := s.vg.gpr .rdi
  have wr (b : Addr) (hb : (b - a).toNat ≤ 96) : InRegions s.vg.wr b 32 := by
    rw [h.wr]
    exact ⟨_, List.mem_singleton_self _, rind.asm.contains_of hb (by decide)⟩
  have w0 := wr a (by simp)
  have w1 := wr (a+32#64) (by rw [rind.asm.add_sub_left]; decide)
  have w2 := wr (a+64#64) (by rw [rind.asm.add_sub_left]; decide)
  have w3 := wr (a+96#64) (by rw [rind.asm.add_sub_left]; decide)
  refine .block ?_
  simp only [execBlock, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, State.store256,
    State.ea, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.add_zero, w0, w1, w2, w3, ↓reduceIte,
    Rind.X86_64.addrs, VG.X86_64.addrs, Option.map_some, a]
  rfl

private theorem result (g : State) (a : Addr) :
    outputs (written g a) a = (keccak4x.regs g).map digest := by
  simp (disch := first | rw [rind.asm.add_sub_left]; decide | rw [rind.asm.add_sub_add]; decide)
    only [outputs, written, earlier, own, keccak4x.regs, List.map_cons, List.map_nil]

private theorem same (g : State) :
    keccak4x.regs (keccak4x.run g) = keccak4x.regs (keccak4x.run (keccak4x.input (keccak4x.regs g))) := by
  rw [keccak4x.run_regs, keccak4x.run_regs]
  simp only [keccak4x.input, keccak4x.regs, State.lane, State.ymm, XReg.ctorIdx,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

private theorem run (s : S) (h : Pre s) :
    ∃ u, Exec I store s (trace (s.vg.gpr .rdi)) u ∧ Post s u := by
  have e₁ := keccak4x.run_exec s
  obtain ⟨hf, hh⟩ := keccak4x.run_frame s.vg
  have ho := same s.vg
  generalize keccak4x.run s.vg = g at e₁ hf hh ho
  have eq := congrArg (fun t : State => { t with xmm := g.xmm, ymmHi := g.ymmHi, zmmHi := g.zmmHi }) hf
  change g = { s.vg with xmm := g.xmm, ymmHi := g.ymmHi, zmmHi := g.zmmHi } at eq
  rw [eq] at e₁ hh ho
  let t : S := { s with vg := { s.vg with xmm := g.xmm, ymmHi := g.ymmHi, zmmHi := g.zmmHi } }
  let a := s.vg.gpr .rdi
  have e := stores t ⟨h.wr⟩
  refine ⟨_, .seq e₁ e, rfl, hh, ?_, ?_⟩
  · intro x hx
    have ha := rind.asm.outside (hx _ (List.mem_singleton_self _))
    change written t.vg a x = t.vg.mem x
    unfold written
    rw [outside _ a (a+96) _ _ ha (by rw [rind.asm.add_sub_left]; decide),
        outside _ a (a+64) _ _ ha (by rw [rind.asm.add_sub_left]; decide),
        outside _ a (a+32) _ _ ha (by rw [rind.asm.add_sub_left]; decide),
        outside _ a a _ _ ha (by simp)]
  · change outputs (written t.vg a) a = _
    rw [result]
    exact congrArg (List.map digest) ho

/-- Four unaligned writes whose addresses depend only on the destination. -/
theorem store_correct :
    (∀ s, Pre s → ∃ tr u, Exec I store s tr u ∧ Post s u) ∧
    ConstantTime I Pre (fun s t => s.vg.gpr .rdi = t.vg.gpr .rdi) store ∧ ∃ s, Pre s := by
  refine ⟨fun s h => ⟨_, run s h⟩, ?_, ?_⟩
  · intro s t _ _ _ _ hs ht hp es et
    obtain ⟨_, e, _⟩ := run s hs
    obtain ⟨_, f, _⟩ := run t ht
    rw [(rind.asm.exec_det es e).1, (rind.asm.exec_det et f).1, hp]
  · exact ⟨{ vg := { keccak4x.input [] with wr := [⟨0, 128⟩] }, lo := 0 }, ⟨rfl⟩⟩

end rind.x86_64.keccakStore
