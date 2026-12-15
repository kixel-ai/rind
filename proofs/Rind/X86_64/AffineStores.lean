module
public import Rind.X86_64.AffineSelect
public import Rind.X86_64.AffineSpec
@[expose] public section

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa FrameX)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def writes (m : Mem) (p : Addr) (d : Words × Words × Words) :=
  save (save (save m (wa p 8) d.2.2) p d.1) (wa p 4) d.2.1

theorem writes_ok (m : Mem) (p : Addr) (d : Words × Words × Words) :
    Keeps m (writes m p d) p 96 ∧ triple (writes m p d) p = d := by
  constructor
  · intro y h
    unfold writes
    repeat' rw [save_keeps _ _ _ y (by bv_omega)]
  · simp (disch := (simp only [wa]; constructor <;> bv_omega)) only [writes,triple,load_save,load_save_other]

def stores := finish.take 23 ++ (finish.drop 23).take 22 ++ (finish.drop 45).take 22

theorem stores_split : finish = stores ++ finish.drop 67 := by rfl

theorem stores_ok (s : S) (b p k : Addr)
    (rF : (⟨b,544⟩ : Region) ∈ s.vg.wr) (rP : (⟨p,96⟩ : Region) ∈ s.vg.wr)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr)
    (ha : b.toNat % 16 = 0) (hk : k.toNat % 16 = 0)
    (hb : b.toNat + 544 ≤ 2^64) (hl : p.toNat + 96 ≤ 2^64)
    (sep : p.toNat + 96 ≤ b.toNat ∨ b.toNat + 544 ≤ p.toNat)
    (hp : s.vg.gpr .rsp = b) (ho : s.vg.xmm .xmm0 = 0#64 ++ p) (hs : s.vg.syms polyName = k)
    (h1 : load s.vg.mem (wa k 16) = one)
    (l r : Prop) [Decidable l] [Decidable r]
    (hl5 : s.vg.xmm .xmm5 = mask l) (hr4 : s.vg.xmm .xmm4 = mask r) :
    let a := (load s.vg.mem (wa b 40),load s.vg.mem (wa b 44),load s.vg.mem (wa b 48))
    let q := (load s.vg.mem (wa b 52),load s.vg.mem (wa b 56),one)
    let d := (load s.vg.mem (wa b 28),load s.vg.mem (wa b 32),load s.vg.mem (wa b 36))
    ∃ t, (∃ tr, execBlock I stores s = some (t,tr)) ∧ FrameX s t [.rdi] ∧
      t.vg.mem = writes s.vg.mem p (if r then a else if l then q else d) := by
  obtain ⟨z,ez,mz,nz,dz,wz,fz⟩ := z_ok s b p k rF rP rN ha hk hp ho hs
  rw [h1,hl5,hr4,saveMix_eq] at wz
  obtain ⟨x,ex,mx,nx,wx,fx⟩ := xy_ok z b p .x (by rw [fz.wr]; exact rF) (by rw [fz.wr]; exact rP)
    ha ((fz.gpr _ (by decide)).trans hp) dz
  rw [mz,nz,hl5,hr4,saveMix_eq,mul4x.wa_zero,wz] at wx
  obtain ⟨y,ey,_,_,wy,fy⟩ := xy_ok x b p .y (by rw [fx.wr,fz.wr]; exact rF) (by rw [fx.wr,fz.wr]; exact rP)
    ha ((fx.gpr _ (by decide)).trans ((fz.gpr _ (by decide)).trans hp)) ((fx.gpr _ (by decide)).trans dz)
  rw [mx,nx,mz,nz,hl5,hr4,saveMix_eq,wx] at wy
  simp (disch := (unfold wa; constructor <;> bv_omega)) only [load_save_other] at wy
  refine ⟨y,append_run (append_run ez ex) ey,fz.trans ((fx.trans fy).mono (by simp)),?_⟩
  rw [wy]
  split_ifs <;> rfl

end rind.x86_64.affine
