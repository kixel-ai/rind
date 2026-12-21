module
public import Rind.SpecTest.Framing
public import Rind.ExecWitness
public import Rind.Mcu.Sha256IramModel
public import Rind.Mcu.Poly1305Model
public import Rind.Argon2.Block
public import Rind.Argon2Avx2.Block
public import Rind.Argon2Avx512.Block
public import Rind.Argon2Ssse3.Block
public import RindIsa.AArch64.Argon2
public import Rind.X86_64.Aes.Funs
public import Rind.X86_64.Simd
public import Rind.X86_64.Sha256x8Model
public import Rind.Aarch64.Neon
public import Rind.GcmStreamModel
@[expose] public section

open Aeneas Aeneas.Std rind.spec

namespace rind.spec.server

/-- Only the core oracle compares panics. Every other model must return a value. -/
def modelOutput {T : Type} (render : T → String) (r : Std.Result T) : Except String String :=
  match r.match with
  | .ok v => .ok (render v)
  | .vis (.fail e) _ => .error s!"model failure {repr e}"
  | .div => .error "model diverged"

/-- Decode two full registers and return the intrinsic's result in memory order. -/
def binaryVector (n : Nat)
    (op : BitVec (8*n) → BitVec (8*n) → Std.Result (BitVec (8*n)))
    (a b : Arg) : Except String String := do
  let x := (BitVec.fromLEBytes (← bytesN n a)).setWidth (8*n)
  let y := (BitVec.fromLEBytes (← bytesN n b)).setWidth (8*n)
  modelOutput (fun z => hex z.toLEBytes) (op x y)

def wordsLE (n : Usize) (bytes : List Byte) : Std.Array U32 n :=
  Std.Array.from (List.ofFn fun i : Fin n.val =>
    (⟨(BitVec.fromLEBytes ((bytes.drop (4*i.val)).take 4)).setWidth 32⟩ : U32)) (by simp)

open rind.mcu.low.portable.sha.iram in
/-- Read all four groups of constants and message blocks. Reverse the window
reads to observe each slot separately after the writes. -/
def iram (data : Slice U8) : Std.Result String := do
  let k ← RoundConstants.first (wordsLE 64#usize (ofU8 data.val))
  let b ← Blocks.new data
  let w ← Window.new
  let slots : List Usize := (List.range 16).map fun i => ⟨BitVec.ofNat _ i⟩
  let (_, _, _, out) ← (List.range 4).foldlM (fun (k, b, w, out) _ => do
    let block ← Blocks.block b
    let w ← slots.foldlM (fun w i => do
      let word ← RoundConstants.get i k
      Window.set w i word) w
    let words ← slots.reverse.mapM (Window.get w)
    let k ← RoundConstants.next k
    let b ← Blocks.next b
    Std.Result.ok (k, b, w, out ++ ofU8 block.val ++ words.flatMap fun x => x.bv.toLEBytes))
    (k, b, w, [])
  Std.Result.ok (hex out)

/-- Check the word cast for aligned input. The address predicate is opaque. -/
def polyWords (data : Slice U8) : Std.Result String := do
  let cast := rind.mcu.low.generic.poly1305_32.words.cast
  let aligned ← cast true data
  let render := fun (x : Option (Slice U32)) => x.elim "none" fun words =>
    hex (words.val.flatMap fun w => w.bv.toBEBytes)
  Std.Result.ok (render aligned)

/-- Decode the table once for all implementations of a row selection. -/
def tableWords (arg : Arg) : Except String (Slice U64) := do
  let data ← bytes arg
  if data.length % 8 ≠ 0 then throw "partial table word"
  coreModel.asSlice ((vale.chunksUpTo 8 data).map fun b => (⟨(BitVec.fromLEBytes b).setWidth 64⟩ : U64))

def tableHex (words : List U64) := hex (words.flatMap fun w => w.bv.toLEBytes)

namespace ArgonAvx2
open VG rind.x86_64.asm rind.x86_64.argon2avx2asm Rind.X86_64.Argon2Avx2
open rind.argon2.low.generic.argon2 Rind.Argon2.Avx2

def fill (m : VG.Mem) (a : Addr) (b : Argon2Block) :=
  (List.finRange 32).foldl (fun mem i => mem.writeW (ptr a i.val) (load b i)) m

/-- Separate aligned input, output, static and stack regions. -/
def compress (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := fill (fill (fun _ => 0) 1024 x) 2048 y
  let m := old.elim m (fill m 3072)
  let s : S := { lo := 8192, vg := {
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | .rcx => if old.isSome then 1 else 0
      | _ => 0
    cf := none, sf := none, zf := none, of := none
    mem := (m.writeW 4096 mask24).writeW 4128 mask16
    syms := fun n => if n = rot24Name then 4096 else if n = rot16Name then 4128 else 0
    rd := [⟨1024,2048⟩, ⟨4096,64⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }}
  -- Five enclosing sequences, four loop iterations and three levels in the body.
  match rind.witness.finish I 12 prog s with
  | some t => Std.Result.ok (store (blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

end ArgonAvx2

namespace ArgonAvx512
open VG rind.x86_64.asm rind.x86_64.argon2avx512asm Rind.X86_64.Argon2Avx512
open rind.argon2.low.generic.argon2 Rind.Argon2.Avx512

def fill (m : VG.Mem) (a : Addr) (b : Argon2Block) :=
  (List.finRange 16).foldl (fun mem i => mem.writeW (ptr a i.val) (load b i)) m

/-- Separate input, output and stack regions. -/
def compress (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := fill (fill (fun _ => 0) 1024 x) 2048 y
  let s : S := { lo := 8192, vg := {
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | .rcx => if old.isSome then 1 else 0
      | _ => 0
    cf := none, sf := none, zf := none, of := none
    mem := old.elim m (fill m 3072)
    rd := [⟨1024,2048⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }}
  -- Five enclosing sequences, two loop iterations and three levels in the body.
  match rind.witness.finish I 10 prog s with
  | some t => Std.Result.ok (store (blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

end ArgonAvx512

namespace ArgonSsse3
open Rind.X86_64.Argon2Avx2 (rot24Name rot16Name)
open VG rind.x86_64.asm rind.x86_64.argon2ssse3asm Rind.X86_64.Argon2Ssse3
open rind.argon2.low.generic.argon2 Rind.Argon2.Ssse3

def fill (m : VG.Mem) (a : Addr) (b : Argon2Block) :=
  (List.finRange 64).foldl (fun mem i => mem.writeW (ptr a i.val) (load b i)) m

/-- Separate aligned input, output, static and stack regions. -/
def compress (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := fill (fill (fun _ => 0) 1024 x) 2048 y
  let m := old.elim m (fill m 3072)
  let s : S := { lo := 8192, vg := {
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | .rcx => if old.isSome then 1 else 0
      | _ => 0
    cf := none, sf := none, zf := none, of := none
    mem := (m.writeW 4096 mask24).writeW 4128 mask16
    syms := fun n => if n = rot24Name then 4096 else if n = rot16Name then 4128 else 0
    rd := [⟨1024,2048⟩, ⟨4096,64⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }}
  -- Five enclosing sequences, eight loop iterations and three levels in the body.
  match rind.witness.finish I 16 prog s with
  | some t => Std.Result.ok (store (blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

end ArgonSsse3

open rind.argon2.low.generic.argon2 in
/-- Run the entire AArch64 compression program with separate block and stack regions. -/
def argonArm (sha : Bool) (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := ArgonSsse3.fill (ArgonSsse3.fill (fun _ => 0) 1024 x) 2048 y
  let s : Rind.AArch64.State := { x29 := 0, vg := {
    gpr := fun
      | .x0 => 3072 | .x1 => 1024 | .x2 => 2048
      | .x3 => if old.isSome then 1 else 0
      | _ => 0
    sp := 8192
    mem := old.elim m (ArgonSsse3.fill m 3072)
    rd := [⟨1024,2048⟩], wr := [⟨3072,1024⟩, ⟨8192 - 2128,2128⟩] }}
  match rind.witness.finish Rind.AArch64.isa 12 (Rind.AArch64.Argon2.prog sha) s with
  | some t => Std.Result.ok (Rind.Argon2.Ssse3.store (rind.x86_64.argon2ssse3asm.blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

open rind.argon2.low.generic.argon2 Rind.Argon2 in
/-- Run every Argon2 compression driver with the same destination mode. -/
def argonBlock (x y : Argon2Block) (old : Option Argon2Block) : Std.Result String := do
  let results ← [Rind.Argon2.portableCompress, ArgonAvx2.compress, ArgonAvx512.compress, ArgonSsse3.compress,
    argonArm false, argonArm true].mapM fun f => f x y old
  Std.Result.ok (String.intercalate " " (results.map fun b => tableHex b.val))

def argonInput (arg : Arg) : Except String rind.argon2.low.generic.argon2.Argon2Block := do
  let words ← tableWords arg
  if h : words.val.length = 128 then return Std.Array.from words.val h
  else throw "invalid Argon2 block"

open rind.x86_64.aes.low.x86_64.aes_nohw in
/-- Run both SSE2 chaining loops independently on whole blocks supplied by Rust. -/
def nohwCbc (key : Slice U8) (iv : Std.Array U8 16#usize)
    (plain cipher : Slice (Std.Array U8 16#usize)) : Std.Result String := do
  let k ← NohwKey.new key
  let c ← NohwKey.cbc_encrypt k iv plain
  let m ← NohwKey.cbc_decrypt k iv cipher
  Std.Result.ok (hex (ofU8 (c.val.flatMap (·.val))) ++ " " ++ hex (ofU8 (m.val.flatMap (·.val))))

def cbcBlocks (arg : Arg) : Except String (Slice (Std.Array U8 16#usize)) := do
  let data ← bytes arg
  if data.length % 16 ≠ 0 then throw "partial CBC block"
  coreModel.asSlice ((vale.chunksUpTo 16 data).map fun b => coreModel.array 16#usize (toU8 b))

open rind.x86_64.low.x86_64.aes_nohw.word in
/-- Return both registers before the store so reversed loads and stores cannot cancel. -/
def aesLayout (block mask : List Byte) : Std.Result String := do
  let input := coreModel.array 16#usize (toU8 block)
  let key ← splat (wordsLE 4#usize mask)
  let data ← compact_block input
  let out ← uncompact_block input (Std.Array.from [key] (by simp))
  Std.Result.ok (hex data.val[0]!.toLEBytes ++ " " ++ hex key.toLEBytes ++ " " ++ hex (ofU8 out.val))

/-- Run the AVX2 transpose, compression and inverse transpose on distinct lanes. -/
def sha256x8 (states blocks : List Byte) : Std.Result String := do
  let rows := List.ofFn fun j : Fin 8 => wordsLE 8#usize (states.drop (32*j.val))
  let data := List.ofFn fun j : Fin 8 =>
    coreModel.array 64#usize (toU8 ((blocks.drop (64*j.val)).take 64))
  let out ← rind.x86_64.low.x86_64.sha256x8.compress
    (Std.Array.from rows (by simp [rows])) (Std.Array.from data (by simp [data]))
  Std.Result.ok (hex (out.val.flatMap fun row => row.val.flatMap fun word => word.bv.toLEBytes))

open rind.x86_64.aes.low.x86_64 rind.x86_64.low.x86_64.aes Aeneas.Std.Result in
/-- Expand the keys with translated code without fabricating a CPU feature token. -/
def hwKey (key : List U8) : Std.Result HwKey := do
  match key.length with
  | 16 =>
    let ks ← aes.aes128_expand (coreModel.array 16#usize key) (Std.Array.repeat 11#usize 0)
    ok (.Aes128 ⟨ks, Std.Array.repeat 4#usize 0, 9#u32⟩)
  | 24 =>
    let ks ← aes.aes192_expand (coreModel.array 24#usize key)
    ok (.Aes192 ⟨ks, Std.Array.repeat 2#usize 0, 11#u32⟩)
  | 32 =>
    let ks ← aes.aes256_expand (coreModel.array 32#usize key) (Std.Array.repeat 15#usize 0)
    ok (.Aes256 ⟨ks, 13#u32⟩)
  | _ => fail .panic

open rind.x86_64.aes.low.x86_64 rind.vale rind.simd Aeneas.Std.Result in
/-- Both directions take independent inputs from Rust, including the short path. -/
def gcmKernels (key : Slice U8) (iv : Std.Array U8 12#usize) (aad plain cipher : Slice U8) :
    Std.Result String := do
  let hw ← hwKey key.val
  let sw ← aes_nohw.NohwKey.new key
  let h ← aes.HwKey.encrypt_block hw (Std.Array.repeat 16#usize 0#u8)
  let powers ← ghash.ClmulTable.impl.powers ⟨reverseBytesQuad32 (loadBytes h.val)⟩
  let y0 ← aes_gcm.counter_block iv
  let results ← [rind.x86_64.low.x86_64.aes.AesKey.Hw hw, .Nohw sw].mapM fun k => do
    let (tag, c) ← aes_gcm.tagged_from true k (.Clmul ⟨powers⟩) y0 aad plain
    let (check, m) ← aes_gcm.tagged_from false k (.Clmul ⟨powers⟩) y0 aad cipher
    ok (String.intercalate " " [hex (ofU8 c.val), hex (ofU8 tag.val), hex (ofU8 m.val), hex (ofU8 check.val)])
  ok (String.intercalate " " results)

open rind.vale rind.simd Aeneas.Std.Result rind.x86_64.aes.low.x86_64 in
/-- Run the cursor with translated CTR and GHASH, including the PCLMUL tail. -/
def streamSeal (key : Slice U8) (iv : Std.Array U8 12#usize) (aad first second : List Byte) :
    Std.Result String := do
  let sw ← aes_nohw.NohwKey.new key
  let h ← aes_nohw.NohwKey.encrypt_block sw (Std.Array.repeat 16#usize 0#u8)
  let powers ← ghash.ClmulTable.impl.powers ⟨reverseBytesQuad32 (loadBytes h.val)⟩
  let ctx : rind.x86_64.aes.mid.aes_gcm.AesGcm := ⟨.Nohw sw, .Clmul ⟨powers⟩⟩
  let k := rind.gcm.methods (ctx.ctr iv) ctx.ghash
  let s ← rind.gcm.start k (toU8 aad)
  let (cursor, a) ← rind.gcm.piece k s.cursor 0 (toU8 first)
  let (cursor, b) ← rind.gcm.piece k cursor (first.length % 16) (toU8 second)
  let tag ← rind.gcm.finish k { s with cursor, len := first.length + second.length }
  ok (hex (ofU8 (a ++ b)) ++ " " ++ hex (ofU8 tag))

def modelAnswer (args : List Arg) (_binary : Bool) : Except String String := do
  match args with
  | [.text "sha256x8", states, blocks] =>
    modelOutput id (sha256x8 (← bytesN 256 states) (← bytesN 512 blocks))
  | [.text "iram", data] =>
    modelOutput id (iram (← coreModel.asSlice (toU8 (← bytesN 256 data))))
  | [.text "poly-words", data] =>
    modelOutput id (polyWords (← coreModel.asSlice (toU8 (← bytes data))))
  | [.text "argon-block", x, y, old] =>
    let dest ← if (← bytes old).isEmpty then pure none else some <$> argonInput old
    modelOutput id (argonBlock (← argonInput x) (← argonInput y) dest)
  | [.text "nohw-cbc", key, iv, m, c] =>
    modelOutput id (nohwCbc (← coreModel.asSlice (toU8 (← bytes key)))
      (coreModel.array 16#usize (toU8 (← bytesN 16 iv))) (← cbcBlocks m) (← cbcBlocks c))
  | [.text "aes-layout", block, mask] =>
    modelOutput id (aesLayout (← bytesN 16 block) (← bytesN 16 mask))
  | [.text "pshufb", a, b] => binaryVector 16 core.core_arch.x86.ssse3._mm_shuffle_epi8 a b
  | [.text "vpshufb256", a, b] => binaryVector 32 core.core_arch.x86.avx2._mm256_shuffle_epi8 a b
  | [.text "vpshufb512", a, b] => binaryVector 64 core.core_arch.x86.avx512bw._mm512_shuffle_epi8 a b
  | [.text "tbl", a, b] => binaryVector 16 core.core_arch.aarch64.neon.generated.vqtbl1q_u8 a b
  | [.text "pclmulqdq", imm, a, b] =>
    let i ← nat imm
    unless i < 256 do throw "expected an 8-bit immediate"
    binaryVector 16 (core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128 ⟨BitVec.ofNat 32 i⟩) a b
  | [.text "pmull", a, b] =>
    let x := (BitVec.fromLEBytes (← bytesN 8 a)).setWidth 64
    let y := (BitVec.fromLEBytes (← bytesN 8 b)).setWidth 64
    modelOutput (fun z : Std.U128 => hex z.bv.toLEBytes)
      (core.core_arch.aarch64.neon.generated.vmull_p64 ⟨x⟩ ⟨y⟩)
  | [.text "gcm-kernels", key, iv, aad, m, c] =>
    let slice := fun arg => do coreModel.asSlice (toU8 (← bytes arg))
    modelOutput id (gcmKernels (← slice key) (coreModel.array 12#usize (toU8 (← bytesN 12 iv)))
      (← slice aad) (← slice m) (← slice c))
  | [.text "gcm-stream", key, iv, aad, a, b] =>
    let k ← coreModel.asSlice (toU8 (← bytes key))
    modelOutput id (streamSeal k (coreModel.array 12#usize (toU8 (← bytesN 12 iv)))
      (← bytes aad) (← bytes a) (← bytes b))
  | _ => throw s!"no request {args.map Arg.asText}"

end rind.spec.server

open rind.spec.server in
def main := serve "model-check" modelAnswer
