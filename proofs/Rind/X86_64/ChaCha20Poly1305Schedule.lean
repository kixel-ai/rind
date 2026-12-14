module
public import Rind.X86_64.ChaCha20Poly1305Interleave
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm
open rind.x86_64.polyhashad (execBlock_append_of)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# The schedules of the fused ChaCha20-Poly1305 rounds

`Split` checks the order of both subsequences against the generated programs.
The scalar list includes the pointer updates and loop control. In particular,
several blocks advance the pointer between the add and the multiply.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- A double round on four SSE blocks with the scalar result in the registers. -/
theorem Split.sse {code hash : List Ins} (d : Split .sse code hash (col4Sse ++ diag4Sse))
    {s s' : S} {t : List Leak} (hs : execBlock I hash s = some (s', t))
    (hm : Masks s.vg) (hp : Spill s.vg) (hc : Clear .sse s.vg t) :
    ∃ w, execBlock I code s =
      some (mix s' { s with vg := half4Out diagV (half4Out colV s.vg) }, w) :=
  d.exec hs (execBlock_append_of (col4Sse_eq s hm hp)
    (diag4Sse_eq { s with vg := half4Out colV s.vg } (masks_half4Out _ _ hm hp) (spill_half4Out _ _ hp))) hc

/-- A double round on eight AVX2 blocks with the scalar result in the registers. -/
theorem Split.avx2 {code hash : List Ins} (d : Split .avx2 code hash (col4Avx2 ++ diag4Avx2))
    {s s' : S} {t : List Leak} (hs : execBlock I hash s = some (s', t))
    (hm : MasksY s.vg) (hp : SpillY s.vg) (hc : Clear .avx2 s.vg t) :
    ∃ w, execBlock I code s =
      some (mix s' { s with vg := half4OutY diagV (half4OutY colV s.vg) }, w) :=
  d.exec hs (execBlock_append_of (col4Avx2_eq s hm hp)
    (diag4Avx2_eq { s with vg := half4OutY colV s.vg } (masksY_half4OutY _ _ hm hp) (spillY_half4OutY _ _ hp))) hc

theorem sealSse_main : Split .sse SealSse.mainRounds
    (addAt (m .rdi 0) ++ mul ++ [.lea .rdi (m .rdi 16), .dec .r8])
    (col4Sse ++ diag4Sse) := ⟨rfl, rfl, rfl⟩

theorem openSse_main : Split .sse OpenSse.mainLoopRounds
    (addAt (m .r8 0) ++ [.lea .r8 (m .r8 16)] ++ mul ++ [.dec .rcx])
    (col4Sse ++ diag4Sse) := ⟨rfl, rfl, rfl⟩

theorem openAvx2_main : Split .avx2 OpenAvx2.mainLoopRounds
    (addAt (mi .rsi .rcx 0) ++ polyMulx ++ addAt (mi .rsi .rcx 16) ++ polyMulx ++
      addAt (mi .rsi .rcx 32) ++ [.lea .rcx (m .rcx 48)] ++ polyMulx ++ [.vg (.alu .cmp .rcx (.imm 480))])
    (col4Avx2 ++ diag4Avx2) := ⟨rfl, rfl, rfl⟩

theorem sealAvx2_tail512 : Split .avx2 SealAvx2.tail512RoundsAnd2xhash
    (addAt (m .rdi 0) ++ polyMulx ++ addAt (m .rdi 16) ++ polyMulx ++ [.lea .rdi (m .rdi 32), .dec .rcx])
    (col4Avx2 ++ diag4Avx2) := ⟨rfl, rfl, rfl⟩

theorem openAvx2_tail512 : Split .avx2 OpenAvx2.tail512RoundsAndX1hash
    (addAt (m .r8 0) ++ polyMulx ++ addAt (m .r8 16) ++ polyMulx ++ [.lea .r8 (m .r8 32), .inc .rcx])
    (col4Avx2 ++ diag4Avx2) := ⟨rfl, rfl, rfl⟩

/-! ## The AVX2 seal starts its column round before the loop header. -/

/-- The part of each scalar iteration that follows the header. -/
def sealEntryHash : List Ins :=
  addAt (m .rdi 16) ++ polyMulx ++ addAt (m .rdi 32) ++ [.lea .rdi (m .rdi 48)] ++ polyMulx ++ [.dec .rcx]

theorem sealAvx2_entry : Split .avx2 SealAvx2.mainLoopRoundsEntry sealEntryHash
    (col4Avx2.drop 41 ++ diag4Avx2) := ⟨rfl, rfl, rfl⟩

theorem sealAvx2_next : Split .avx2 SealAvx2.mainLoopRounds
    (addAt (m .rdi 0) ++ polyMulx) (col4Avx2.take 41) := ⟨rfl, rfl, rfl⟩

/-- The initial setup uses the same 21 loads, moves, adds and stores as the outer loop. -/
theorem sealAvx2_init :
    SealAvx2.initRounds_6 = SealAvx2.mainLoop.take 21 ++ col4Avx2 ++ diag4Avx2 ++
      (col4Avx2.take 41 ++ [.vg (.alu .sub .rdi (.imm 16)), .vg (.mov .rcx (.imm 9))]) := rfl

/-- Joining at the header restores a whole vector round, whether the first
41 instructions came from the initial setup or from a previous iteration. -/
theorem sealAvx2_join {pre hash : List Ins} (h : Split .avx2 pre hash (col4Avx2.take 41)) :
    Split .avx2 (pre ++ SealAvx2.mainLoopRoundsEntry) (hash ++ sealEntryHash) (col4Avx2 ++ diag4Avx2) := by
  refine ⟨by rw [List.filter_append, h.hash_eq, sealAvx2_entry.hash_eq], ?_, by rfl⟩
  rw [List.filter_append, h.rounds_eq, sealAvx2_entry.rounds_eq, ← List.append_assoc, List.take_append_drop]

theorem sealAvx2_first : Split .avx2
    ((col4Avx2.take 41 ++ [.vg (.alu .sub .rdi (.imm 16)), .vg (.mov .rcx (.imm 9))]) ++
      SealAvx2.mainLoopRoundsEntry)
    ([.vg (.alu .sub .rdi (.imm 16)), .vg (.mov .rcx (.imm 9))] ++ sealEntryHash)
    (col4Avx2 ++ diag4Avx2) :=
  sealAvx2_join ⟨rfl, rfl, rfl⟩

/-- The continuing path tests the count after the first part of the column round. -/
theorem sealAvx2_again : Split .avx2
    ((SealAvx2.mainLoopRounds ++ SealAvx2.testqRcxRcx) ++ SealAvx2.mainLoopRoundsEntry)
    ((addAt (m .rdi 0) ++ polyMulx ++ SealAvx2.testqRcxRcx) ++ sealEntryHash)
    (col4Avx2 ++ diag4Avx2) :=
  sealAvx2_join ⟨rfl, rfl, rfl⟩

/-! ## Tails -/

/-- One half of the SSE open's four-block tail. The first three groups use
`xmm11` as scratch, then the last group borrows `xmm9` instead. -/
def tail4 (half : XReg → XReg → XReg → XReg → XReg → List Ins) : List Ins :=
  [.movdqaStore (m .rbp 80) .xmm11] ++
  half .xmm0 .xmm4 .xmm8 .xmm12 .xmm11 ++
  half .xmm1 .xmm5 .xmm9 .xmm13 .xmm11 ++
  half .xmm2 .xmm6 .xmm10 .xmm14 .xmm11 ++
  [.movdqaLoad .xmm11 (m .rbp 80), .movdqaStore (m .rbp 80) .xmm9] ++
  half .xmm3 .xmm7 .xmm11 .xmm15 .xmm9 ++
  [.movdqaLoad .xmm9 (m .rbp 80)]

theorem openSse_tail256 : Split .sse OpenSse.tail256RoundsAndX1hash
    (addAt (mi .rsi .r8 0) ++ mul ++ [.vg (.alu .add .r8 (.imm 16)), .vg (.alu .cmp .r8 (.imm 160))])
    (tail4 colSse ++ tail4 diagSse) := ⟨rfl, rfl, rfl⟩

/-- The smaller tails have a free scratch register and need no spill. -/
inductive Group | first | second | third

/-- Supply the same four rows and scratch register to a program or to its effect. -/
def Group.apply {α : Type} (f : XReg → XReg → XReg → XReg → XReg → α) : Group → α
  | .first => f .xmm0 .xmm4 .xmm8 .xmm12 .xmm3
  | .second => f .xmm1 .xmm5 .xmm9 .xmm13 .xmm3
  | .third => f .xmm2 .xmm6 .xmm10 .xmm14 .xmm3

/-- A column and diagonal round on the selected groups, in order. -/
def rounds (groups : List Group) (col diag : XReg → XReg → XReg → XReg → XReg → List Ins) : List Ins :=
  groups.flatMap (Group.apply col) ++ groups.flatMap (Group.apply diag)

theorem sealSse_tail64 : Split .regs SealSse.tail64RoundsAndX1hash SealSse.mainRounds_1
    (rounds [.first] colSse diagSse) := ⟨rfl, rfl, rfl⟩

theorem sealSse_tail128 : Split .regs SealSse.tail128RoundsAndX1hash SealSse.mainRounds_1
    (rounds [.first, .second] colSse diagSse) := ⟨rfl, rfl, rfl⟩

theorem sealSse_tail192 : Split .regs SealSse.tail192RoundsAndX1hash SealSse.mainRounds_1
    (rounds [.first, .second, .third] colSse diagSse) := ⟨rfl, rfl, rfl⟩

theorem openSse_tail64 : Split .regs OpenSse.tail64Rounds [.vg (.alu .add .r8 (.imm 16))]
    (rounds [.first] colSse diagSse) := ⟨rfl, rfl, rfl⟩

theorem openSse_tail128 : Split .regs OpenSse.tail128Rounds [.vg (.alu .add .r8 (.imm 16))]
    (rounds [.first, .second] colSse diagSse) := ⟨rfl, rfl, rfl⟩

theorem openSse_tail192 : Split .regs OpenSse.tail192Rounds [.vg (.alu .add .r8 (.imm 16))]
    (rounds [.first, .second, .third] colSse diagSse) := ⟨rfl, rfl, rfl⟩

/-- Two full Poly1305 blocks and the seal tail's pointer and count updates. -/
def sealPair (multiply : List Ins) : List Ins :=
  addAt (m .rdi 0) ++ multiply ++ addAt (m .rdi 16) ++ multiply ++ [.lea .rdi (m .rdi 32), .dec .rcx]

theorem sealAvx2_tail128 : Split .regs SealAvx2.tail128RoundsAnd2xhash (sealPair polyMulx)
    (rounds [.first] colAvx2 diagAvx2) := ⟨rfl, rfl, rfl⟩

theorem sealAvx2_tail256 : Split .regs SealAvx2.tail256RoundsAnd2xhash (sealPair mul)
    (rounds [.first, .second] colAvx2 diagAvx2) := ⟨rfl, rfl, rfl⟩

theorem sealAvx2_tail384 : Split .regs SealAvx2.tail384RoundsAnd2xhash (sealPair mul)
    (rounds [.first, .second, .third] colAvx2 diagAvx2) := ⟨rfl, rfl, rfl⟩

theorem openAvx2_tail128 : Split .regs OpenAvx2.tail128Rounds [.vg (.alu .add .r8 (.imm 16))]
    (rounds [.first] colAvx2 diagAvx2) := ⟨rfl, rfl, rfl⟩

/-- This body also runs a diagonal round on a third, unused pair of blocks. -/
theorem openAvx2_tail256 : Split .regs OpenAvx2.tail256Rounds [.inc .r8]
    (rounds [.first, .second] colAvx2 diagAvx2 ++ Group.apply diagAvx2 .third) := ⟨rfl, rfl, rfl⟩

theorem openAvx2_tail384 : Split .regs OpenAvx2.tail384RoundsAndX1hash
    (addAt (m .rbx 0) ++ mul ++ [.lea .rbx (m .rbx 16), .inc .r8])
    (rounds [.third, .second, .first] colAvx2 diagAvx2) := ⟨rfl, rfl, rfl⟩

end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Split.avx2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Split.avx2
