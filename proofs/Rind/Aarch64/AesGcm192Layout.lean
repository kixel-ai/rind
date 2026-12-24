module
public import Rind.Aarch64.AsmLayout
public import RindIsa.AArch64.AesGcm8x192
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm
namespace rind.aarch64.gcm8x192

/-- Block `i` of the 128 bytes at `a`. -/
def block (m : Mem) (a : Addr) (i : Nat) : BitVec 128 := m.read (a + BitVec.ofNat 64 (16 * i)) 16

/-- The branch over the full groups. -/
def fullProg (enc : Bool) : Prog I :=
  .ite (.flags .hs) (.block [])
    (.seq (.block (if enc then AesGcm8x192.encFirst else AesGcm8x192.decFirst))
      (.seq (.ite (.flags .hs) (.block []) (if enc then AesGcm8x192.encMainLoop else AesGcm8x192.decMainLoop))
        (.block (if enc then AesGcm8x192.encPrepretail else AesGcm8x192.decPrepretail))))

/-- The `n` blocks, in place at `x0`. -/
def bufR (s : S) (n : Nat) : Region := ⟨s.vg.gpr .x0, 16 * n⟩
/-- The tag at `x3`. -/
def xiR (s : S) : Region := ⟨s.vg.gpr .x3, 16⟩
/-- The counter block at `x4`. -/
def ivecR (s : S) : Region := ⟨s.vg.gpr .x4, 16⟩
/-- The 13 round keys at `x5`. -/
def keysR (s : S) : Region := ⟨s.vg.gpr .x5, 208⟩
/-- The 12-entry table at `x6`. -/
def tableR (s : S) : Region := ⟨s.vg.gpr .x6, 192⟩
/-- The 80 bytes below the stack pointer the routine saves `d8` to `d15` and the constant to. -/
def frameR (s : S) : Region := ⟨s.vg.sp - 80#64, 80⟩

/-- Both programs, by direction. -/
def kernelProg (enc : Bool) : Prog I :=
  .ite (.vg (.zero .x .x1)) (.block [.vg (.movz .w .x0 0 0)])
    (.seq (.block AesGcm8x192.enter) <| .seq (.block (if enc then AesGcm8x192.encPrologue else AesGcm8x192.decPrologue)) <|
      .seq (fullProg enc) <| .seq (.block (if enc then AesGcm8x192.encTail else AesGcm8x192.decTail)) <|
      .seq (if enc then AesGcm8x192.encChain else AesGcm8x192.decChain) <|
      .seq (.block (if enc then AesGcm8x192.encLast else AesGcm8x192.decLast)) (.block AesGcm8x192.leave))

end rind.aarch64.gcm8x192
