module
public import RindIsa.AArch64
@[expose] public section

namespace Rind.AArch64.Argon2
open VG VG.AArch64

def v (o : VOp) : Instr := .vg (.vop o)

def mix (sha : Bool) (a b c d : VReg) : List Instr :=
  [v (.perm .uzp1 .s4 .v24 a b), v (.perm .uzp1 .s4 .v25 c d)] ++
  (if sha then
    [v (.mov .v26 c), v (.mov .v27 d),
     v (.umlal false a .v24 .v25), v (.umlal true b .v24 .v25),
     v (.umlal false .v26 .v24 .v25), v (.umlal true .v27 .v24 .v25)]
  else
    [v (.umull false .v26 .v24 .v25), v (.umull true .v27 .v24 .v25),
     v (.add .d2 a a c), v (.add .d2 b b d),
     v (.add .d2 .v26 .v26 .v26), v (.add .d2 .v27 .v27 .v27)]) ++
  [v (.add .d2 a a .v26), v (.add .d2 b b .v27)]

def rot (sha : Bool) (d a : VReg) (n : Nat) : List Instr :=
  if sha then [v (.xar d d a n)]
  else v (.logic .eor .v28 d a) ::
    if n = 32 then [v (.rev .rev64s d .v28)]
    else [v (.shift .shl .d2 d .v28 (64 - n)), v (.shift .sri .d2 d .v28 n)]

def scalar (a b c d e f g h i j k l : Reg) (n : Nat) : List Instr :=
  [.vg (.umull .x25 a e), .vg (.umull .x26 b f), .vg (.umull .x27 c g), .vg (.umull .x28 d h),
   .vg (.add .x a a e), .vg (.add .x b b f), .vg (.add .x c c g), .vg (.add .x d d h),
   .addLsl a a .x25 1, .addLsl b b .x26 1, .addLsl c c .x27 1, .addLsl d d .x28 1,
   .vg (.logic .eor .x i i a), .vg (.logic .eor .x j j b),
   .vg (.logic .eor .x k k c), .vg (.logic .eor .x l l d),
   .vg (.extr .x i i i n), .vg (.extr .x j j j n), .vg (.extr .x k k k n), .vg (.extr .x l l l n)]

def half (sha : Bool) (c d g h : VReg) (r s : Nat) : List Instr :=
  mix sha .v0 .v1 .v2 .v3 ++
  (if sha then mix sha .v16 .v17 .v18 .v19
   else if c = .v4 then scalar .x8 .x9 .x10 .x11 .x12 .x13 .x14 .x15 .x21 .x22 .x23 .x24 r
   else scalar .x8 .x9 .x10 .x11 .x13 .x14 .x15 .x12 .x24 .x21 .x22 .x23 r) ++
  rot sha .v6 .v0 r ++ rot sha .v7 .v1 r ++
  (if sha then rot sha .v22 .v16 r ++ rot sha .v23 .v17 r else []) ++
  mix sha c d .v6 .v7 ++
  (if sha then mix sha g h .v22 .v23
   else if c = .v4 then scalar .x16 .x17 .x19 .x20 .x21 .x22 .x23 .x24 .x12 .x13 .x14 .x15 s
   else scalar .x19 .x20 .x16 .x17 .x24 .x21 .x22 .x23 .x13 .x14 .x15 .x12 s) ++
  rot sha .v2 c s ++ rot sha .v3 d s ++
  (if sha then rot sha .v18 g s ++ rot sha .v19 h s else [])

def align (left : Bool) (a b : VReg) : List Instr :=
  [v (.ext .v29 (if left then a else b) (if left then b else a) 8),
   v (.ext b (if left then b else a) (if left then a else b) 8), v (.mov a .v29)]

def rounds (sha : Bool) : List Instr :=
  half sha .v4 .v5 .v20 .v21 32 24 ++ half sha .v4 .v5 .v20 .v21 16 63 ++
  align true .v2 .v3 ++ (if sha then align true .v18 .v19 else []) ++ align false .v6 .v7 ++ (if sha then align false .v22 .v23 else []) ++
  half sha .v5 .v4 .v21 .v20 32 24 ++ half sha .v5 .v4 .v21 .v20 16 63 ++
  align true .v6 .v7 ++ (if sha then align true .v22 .v23 else []) ++ align false .v2 .v3 ++ (if sha then align false .v18 .v19 else [])

def pairs (sha rows : Bool) (f : VReg → VReg → Fin 64 → List Instr) : List Instr :=
  if rows then
    f .v0 .v1 0 ++ f .v2 .v3 2 ++ f .v4 .v5 4 ++ f .v6 .v7 6 ++
    (if sha then f .v16 .v17 8 ++ f .v18 .v19 10 ++ f .v20 .v21 12 ++ f .v22 .v23 14 else [])
  else
    f .v0 .v16 0 ++ f .v1 .v17 8 ++ f .v2 .v18 16 ++ f .v3 .v19 24 ++
    f .v4 .v20 32 ++ f .v5 .v21 40 ++ f .v6 .v22 48 ++ f .v7 .v23 56

def lanes (f : VReg → Reg → Reg → Nat → List Instr) : List Instr :=
  f .v0 .x8 .x9 0 ++ f .v1 .x10 .x11 1 ++ f .v2 .x12 .x13 2 ++ f .v3 .x14 .x15 3 ++
  f .v4 .x16 .x17 4 ++ f .v5 .x19 .x20 5 ++ f .v6 .x21 .x22 6 ++ f .v7 .x23 .x24 7

def rider (sha : Bool) (f : Reg → Reg → Nat → List Instr) :=
  if sha then [] else lanes fun _ a b i => f a b (128 + 16 * i)

def read (sha : Bool) : List Instr := (pairs sha true fun a b i =>
  [.ldpQ a b .x1 (16 * i.val : Nat), .ldpQ .v24 .v25 .x2 (16 * i.val : Nat),
   v (.logic .eor a a .v24), v (.logic .eor b b .v25)]) ++
  rider sha fun a b i =>
    [.vg (.ldp a b .x1 i), .vg (.ldp .x25 .x26 .x2 i),
     .vg (.logic .eor .x a a .x25), .vg (.logic .eor .x b b .x26)]

def store (sha : Bool) (base : Reg) : List Instr :=
  (pairs sha true fun a b i => [.stpQ a b base i]) ++
  rider sha fun a b i => [.vg (.stp a b base i)]

def feed (sha rows : Bool) (src dst : Reg) : List Instr := (pairs sha rows fun a b i =>
  [.ldpQ .v24 .v25 src (16 * i.val : Nat), v (.logic .eor .v24 a .v24),
   v (.logic .eor .v25 b .v25), .stpQ .v24 .v25 dst i]) ++
  rider sha fun a b i =>
    [.vg (.ldp .x25 .x26 src i), .vg (.logic .eor .x .x25 a .x25),
     .vg (.logic .eor .x .x26 b .x26), .vg (.stp .x25 .x26 dst i)]

def gather (sha : Bool) : List Instr :=
  if sha then pairs true false fun a b i => [.ldpQ a b .x4 (16 * i.val : Nat)]
  else lanes fun q a b j =>
    let i := 128 * j
    [.vg (.ldrq q .x4 i), .vg (.ldr .x a .x4 (i+16)), .vg (.ldr .x b .x4 (i+24))]

def emit (sha : Bool) : List Instr :=
  if sha then feed true false .x5 .x0
  else lanes fun q a b j =>
    let i := 128 * j
    [.vg (.ldrq .v24 .x5 i), .vg (.ldr .x .x25 .x5 (i+16)), .vg (.ldr .x .x26 .x5 (i+24)),
     v (.logic .eor .v24 q .v24), .vg (.logic .eor .x .x25 a .x25), .vg (.logic .eor .x .x26 b .x26),
     .vg (.strq .v24 .x0 i), .vg (.str .x .x25 .x0 (i+16)), .vg (.str .x .x26 .x0 (i+24))]

def spills (op : Reg → Reg → Reg → Nat → VG.AArch64.Instr) : List Instr :=
  [.vg (.addSp .x7 0), .vg (op .x19 .x20 .x7 0), .vg (op .x21 .x22 .x7 16),
   .vg (op .x23 .x24 .x7 32), .vg (op .x25 .x26 .x7 48), .vg (op .x27 .x28 .x7 64)]

def advance (r : Reg) (n : Nat) : Instr := .vg (.addImm .x r r n)

def rowBody (sha : Bool) : Prog isa :=
  .seq (.block (read sha)) (.seq
    (.ite (.vg (.nonzero .x .x3)) (.block (feed sha true .x6 .x5)) (.block (store sha .x5)))
    (.block (rounds sha ++ store sha .x4 ++ [advance .x1 256, advance .x2 256, advance .x4 256,
      advance .x5 256, advance .x6 256, .subsImm .x7 .x7 1])))

def colBody (sha : Bool) : Prog isa :=
  .block (gather sha ++
    rounds sha ++ emit sha ++
    [advance .x4 32, advance .x5 32, advance .x0 32, .subsImm .x7 .x7 1])

def prog (sha : Bool) : Prog isa :=
  .seq (.block ((if sha then [] else .subSp 80 :: spills .stp) ++
    [.subSp 2048, .vg (.addSp .x4 0), .vg (.addSp .x5 1024),
    .movReg .x6 .x0, .vg (.movz .x .x7 4 0)])) <|
  .seq (.loop (rowBody sha) (.flags .ne)) <|
  .seq (.block [.vg (.addSp .x4 0), .vg (.addSp .x5 1024), .vg (.movz .x .x7 4 0)]) <|
  .seq (.loop (colBody sha) (.flags .ne))
    (.block (.addSp 2048 :: if sha then [] else spills .ldp ++ [.addSp 80]))

end Rind.AArch64.Argon2
