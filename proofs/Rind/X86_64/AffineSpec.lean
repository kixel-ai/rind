module
public import Rind.X86_64.AffineBody
@[expose] public section

/-! System V contract of the in-place P-256 mixed additions. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm rind.spec
open rind.x86_64.mul4x (wa)

def one : Words := ⟨1,0xffffffff00000000,0xffffffffffffffff,0xfffffffe⟩

theorem one_val : one.val = 2^256 % p256 := by decide +kernel

def triple (m : Mem) (p : Addr) := (load m p, load m (wa p 4), load m (wa p 8))
def pair (m : Mem) (q : Addr) := ((load m q).val, (load m (wa q 4)).val)

def Outside (p : Addr) (n : Nat) (sp : Addr) :=
  p.toNat + n ≤ 2^64 ∧ (p.toNat + n ≤ sp.toNat - 544 ∨ sp.toNat + 8 ≤ p.toNat)

/-- Only the six words actually used are constrained. The symbol and its
full 200 bytes are checked against the object by the assembly registry. -/
def Poly (m : Mem) (k : Addr) :=
  m.readW (wa k 1) 64 = 0xffffffff ∧ m.readW (wa k 3) 64 = 0xffffffff00000001 ∧
  load m (wa k 16) = one

structure Pre (s : S) : Prop where
  inplace : s.vg.gpr .rsi = s.vg.gpr .rdi
  wr : ∃ rest, s.vg.wr = ⟨s.vg.gpr .rsp,8⟩ :: rest ∧ ⟨s.vg.gpr .rdi,96⟩ ∈ rest
  rd : ⟨s.vg.gpr .rdx,64⟩ ∈ s.vg.rd
  static : ⟨s.vg.syms polyName,200⟩ ∈ s.vg.rd
  lo : s.lo.toNat + 544 ≤ (s.vg.gpr .rsp).toNat
  sp : (s.vg.gpr .rsp).toNat + 8 ≤ 2^64
  aligned : (s.vg.gpr .rsp).toNat % 16 = 8
  alignK : (s.vg.syms polyName).toNat % 16 = 0
  outP : Outside (s.vg.gpr .rdi) 96 (s.vg.gpr .rsp)
  outQ : Outside (s.vg.gpr .rdx) 64 (s.vg.gpr .rsp)
  outK : Outside (s.vg.syms polyName) 200 (s.vg.gpr .rsp)
  poly : Poly s.vg.mem (s.vg.syms polyName)

def Correct (a : Nat × Nat × Nat) (q : Nat × Nat) (d : Nat × Nat × Nat) :=
  a.1 < p256 → a.2.1 < p256 → a.2.2 < p256 → q.1 < p256 → q.2 < p256 → Result a q d

structure Post (s t : S) : Prop where
  mem : ∀ y, 96 ≤ (y - s.vg.gpr .rdi).toNat →
    544 ≤ (y - (s.vg.gpr .rsp - 544)).toNat → t.vg.mem y = s.vg.mem y
  abi : abiPreserved s.vg t.vg
  wr : t.vg.wr = s.vg.wr
  rd : t.vg.rd = s.vg.rd
  result : Correct (values (triple s.vg.mem (s.vg.gpr .rdi))) (pair s.vg.mem (s.vg.gpr .rdx))
    (values (triple t.vg.mem (s.vg.gpr .rdi)))

def choose (x y z u v : Words) (d : Words × Words × Words) :=
  if (u.val,v.val) = (0,0) then (x,y,z) else if z.val = 0 then (u,v,one) else d

theorem choose_ok (adx : Bool) (x y z u v : Words) :
    Correct (values (x,y,z)) (u.val,v.val) (values (choose x y z u v (compute adx x y z u v))) := by
  intro hx hy hz hu hv
  let a : XYZ := ⟨dec x.val,dec y.val,dec z.val⟩
  let b := dec u.val
  let d := dec v.val
  have ex : x.val = enc a.x := (enc_dec _ hx).symm
  have ey : y.val = enc a.y := (enc_dec _ hy).symm
  have ez : z.val = enc a.z := (enc_dec _ hz).symm
  have eu : u.val = enc b := (enc_dec _ hu).symm
  have ev : v.val = enc d := (enc_dec _ hv).symm
  have e : values (compute adx x y z u v) = encode (body a b d) := compute_val adx ex ey ez eu ev
  have eq (r : F) : enc r = 0 ↔ r = 0 := by
    refine ⟨fun h => ?_,fun h => h.symm ▸ enc_zero⟩
    rw [← dec_enc r,h]; simp [dec]
  have h := selected a b d
  have out : values (x,y,z) = encode a := by simp only [values,encode,ex,ey,ez]
  rw [out,choose,eu,ev,ez]
  simp only [select, Prod.mk.injEq, eq] at h ⊢
  split_ifs at h ⊢
  · rwa [out]
  · have he : values (u,v,one) = encode ⟨b,d,1⟩ := by simp only [values,encode,eu,ev,one_val,enc_one]
    rwa [he]
  · rwa [e]

/-- The table constants are exactly the indicated entries of the registered static. -/
theorem table_words :
    poly[1]? = some 0xffffffff ∧ poly[3]? = some 0xffffffff00000001 ∧
    (poly.drop 16).take 4 = [one.a,one.b,one.c,one.d] ∧ poly.length * 8 = 200 := by decide +kernel

def witness : S where
  vg := { gpr := fun r => if r = .rsp then 0x1008 else if r = .rdx then 0x3000 else 0x2000
          cf := none, zf := none, sf := none, of := none
          syms := fun _ => 0x4000
          mem := store (store (fun _ => 0) 0x4000 Words.modulus) 0x4080 one
          rd := [⟨0x3000,64⟩, ⟨0x4000,200⟩]
          wr := [⟨0x1008,8⟩, ⟨0x2000,96⟩] }
  lo := 0

theorem pre_witness : Pre witness := by
  refine ⟨rfl,⟨[⟨0x2000,96⟩],rfl,List.mem_cons_self⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [Outside]; decide)
  all_goals try decide
  change Poly (store (store (fun _ => 0) 0x4000 Words.modulus) 0x4080 one) 0x4000
  have he : wa 0x4000 16 = 0x4080 := by decide
  rw [Poly,he,load_store]
  exact ⟨rfl,rfl,rfl⟩

end rind.x86_64.affine
