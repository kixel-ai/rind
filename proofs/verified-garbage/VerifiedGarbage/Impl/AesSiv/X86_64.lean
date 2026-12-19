module

public import VerifiedGarbage.Impl.CmacAes.Stream.X86_64

/-!
# AES-SIV: x86-64 implementation

`vg_aes_siv_init(key = rdi, key_len = rsi, ctx = rdx, scratch = rcx)`,
`vg_aes_siv_encrypt(ctx = rdi, rounds = rsi, ads = rdx, ads_count = rcx, data = r8, len = r9, siv = [rsp + 8], work = [rsp + 16])`
and `vg_aes_siv_decrypt` with the same arguments (see `VG.Spec.Siv.initContract`
and the others), with the working space (`scratch` or `work`) as a last
argument, which a frame on the stack allocates
(`Impl.StackScratch.X86_64.withStackScratch`, `withStackArgScratch`),
composed of calls of the verified `vg_aes_expand_key_scratch`,
`vg_cmac_aes_subkeys`, `vg_cmac_aes_update`, `vg_cmac_aes_finalize` and
`vg_aes_ctr32`. Like those, they are generic over the implementation of AES
they call (`Ctr32`, the `ExpandKey` that goes with it, and `sfx`, the suffix
of the names of the CMAC functions made with it); `encrypt` and `decrypt`
also over the implementation of `vg_cmac_aes_update` they call (`Update`).

The key context (`VG.Spec.Siv.KeyRepr`) is `K1`'s schedule (bytes 0–239), its
CMAC subkeys (240–271) and `K2`'s schedule (272–511), so bytes 0–271 are
`vg_cmac_aes_finalize`'s `key`. The working space (`scratch`, 2560 bytes, or
`work`, 2576): `[0, 16)` the synthetic IV, `[16, 32)` a zero block,
`[32, 64)` the last bytes of S2V's last string (`tail`), `[64, 80)` the
counter `Q + i` (as two byte-reversed words), `[80, 96)` a keystream block,
`[96, 112)` the counter block passed to `vg_aes_ctr32`, `[112, 128)` the next descriptor's address and how
many are left while S2V absorbs the associated data, then the IV `decrypt`
computes, `[128, 144)` a CMAC state, `[144, 160)` `dbl(D)`, `[160, 208)` our
caller's callee-saved registers, `[208, 232)` the data, its length and the
key context, `[256, 2432)` the working space of the functions called, and
`[2560, 2576)` S2V's state `D`. Over implementations of `vg_aes_ctr32` and
`vg_cmac_aes_update` that need no working space, the functions called write
only `vg_cmac_aes_finalize`'s counter block, which is then `[256, 272)`
(`csImmF`), and `D` is `[272, 288)` (`dOffF`): a working space of 288 bytes.
Over the bitsliced `vg_aes_ctr32`, which they give its working space 512
bytes into their scratch buffers, the functions called write only
`[256, 1920)` (`csImmS`), and `D` is `[1920, 1936)` (`dOffS`): a working
space of 1936 bytes.

* `init` expands `K1` into the context, derives its subkeys after it and
  expands `K2` after them. Over implementations of AES that need no working
  space (`initF`), its scratch buffer is only the 72 bytes of the registers it
  saves and of `vg_cmac_aes_subkeys`'s counter block and saved registers.
  Over the bitsliced AES (`initS`), its scratch buffer is 1920 bytes.
* `encrypt` and `decrypt` start S2V with `D = AES-CMAC(K1, <zero>)`
  (`vg_cmac_aes_finalize` of the zero block from a zero state), then, for
  each component `S` of associated data, compute `AES-CMAC(K1, S)` into the
  CMAC state with `vg_cmac_aes_update` over the whole blocks of `S` but its
  last 1 to 16 bytes and `vg_cmac_aes_finalize` of those (`cmacOf`), and
  replace `D` with `dbl(D)` XOR it.
* `encrypt` then finishes S2V with the plaintext into the IV (`finish`) and
  encrypts the plaintext in place with CTR from the IV with two bits
  cleared, `Q` (`ctr`): one call of `vg_aes_ctr32` from the counter block
  `Q` encrypts the first `k = ⌊len / 16⌋ mod 2³¹` whole blocks (`ctrWhole`),
  and `k` is added to the counter as a 128-bit big-endian integer. As
  `vg_aes_ctr32` increments only the last 32 bits of its counter block, this
  needs them not to wrap around: `Q`'s are below `2³¹`, its bit 31 being one
  of the two cleared, and `k < 2³¹`. The rest is done a block at a time:
  `vg_aes_ctr32` on a zero block with the counter block `Q + i` gives the
  keystream, whose first `min(16, left)` bytes are XORed into the data, and
  the counter is incremented as a 128-bit integer. That is the last
  `len mod 16` bytes, and whole blocks only for data of `2³⁵` bytes or more.
  After restoring the registers it copies the IV to `siv` (`sivOut`).
* `decrypt` then copies the IV it is given from `siv` to the working space
  (`sivIn`), decrypts with CTR from it, finishes S2V with the plaintext into
  `[112, 128)`, compares the two IVs without a branch and ANDs the data with
  the mask of the result, a word at a time and then its last `len mod 8`
  bytes one at a time (`maskData`).

`finish`, for a string `P` of `L` bytes: if `L < 16`, the tail is
`pad(P) XOR dbl(D)` and its CMAC is that of one complete block; otherwise,
with `nb = ⌊(L − 1) / 16⌋` whole blocks before the last 1 to 16 bytes,
`k = max(nb, 1) − 1` and `j = min(nb, 1)`, the tail is the last
`L − 16 k` bytes of `P` with `D` XORed into its last 16 (`P xorend D`), and
the CMAC chains the `k` blocks of `P`, then the first `j` blocks of the
tail, and finalizes the rest of the tail.

Only the pointers, `rounds`, the key length, `ads_count`, `len` and where
the components of associated data are can affect timing: the branches are on
them, and so are the numbers of calls, bytes copied and blocks chained or
encrypted. In particular, how CTR splits the data between `ctrWhole` and the
blocks after it depends on `len` alone, not on `Q`, which the IV, a secret
before `encrypt` returns it, determines.
-/

@[expose] public section

namespace VG.Impl.AesSiv.X86_64

open VG.X86_64
open VG.Impl.Aes.X86_64 (Ctr32 ExpandKey)
open VG.Impl.CmacAes.X86_64 (at_)

/-! ## The working space -/

/-- The offset of the working space of the functions called. -/
def csOff : Nat := 256

/-- What `encrypt` and `decrypt` add to the working space's address for the
scratch pointer of the functions they call: `csOff`. -/
def csImm : BitVec 32 := BitVec.ofNat 32 csOff

/-- … over implementations of `vg_aes_ctr32` and `vg_cmac_aes_update` that need
no working space: `2048` before `csOff`, so that the counter block of
`vg_cmac_aes_finalize`, at `2048` from its scratch pointer and all it then
writes of it, is the 16 bytes at `csOff` (compare `initFOff`). -/
def csImmF : BitVec 32 := BitVec.ofInt 32 ((csOff : Int) - 2048)

/-- … over the bitsliced `vg_aes_ctr32`, which the functions called give its
working space 512 bytes into their scratch buffer (`Ctr32.scrOff`), and so
never touch its first 512 bytes: `512` before `csOff`, so that what they
write starts at `csOff` (compare `csImmF`). -/
def csImmS : BitVec 32 := BitVec.ofInt 32 ((csOff : Int) - 512)
def zOff : Nat := 16
def tailOff : Nat := 32
def cntOff : Nat := 64
def ksOff : Nat := 80
def cbOff : Nat := 96
def tOff : Nat := 112
def stOff : Nat := 128
def dbOff : Nat := 144
def saveOff : Nat := 160
def dataOff : Nat := 208
def lenOff : Nat := 216
def ctxOff : Nat := 224

def imm (n : Nat) : Src := .imm (BitVec.ofNat 32 n)

/-- The calls of `vg_cmac_aes_update`, and of the CMAC functions made with `c`. -/
def callUpdate (u : Impl.CmacAes.X86_64.Update) : Prog isa := .call u.name u.code

def callFinalize (c : Ctr32) (sfx : String) : Prog isa :=
  .call ("vg_cmac_aes_finalize" ++ sfx) (Impl.CmacAes.X86_64.finalize c)

/-- `mov [b + d], r` for each `(r, d)` of `l` (`VG.X86_64.Spill.saveCode`). -/
def saveCode (b : Reg) (l : List (Reg × Nat)) : List Instr :=
  l.map fun p => .store { base := b, disp := p.2 } p.1

/-- `mov r, [b + d]` for each `(r, d)` of `l` (`VG.X86_64.Spill.restoreCode`). -/
def restoreCode (b : Reg) (l : List (Reg × Nat)) : List Instr :=
  l.map fun p => .mov p.1 (.mem { base := b, disp := p.2 })

def saved : List (Reg × Nat) :=
  [(.rbx, saveOff), (.rbp, saveOff + 8), (.r12, saveOff + 16), (.r13, saveOff + 24),
   (.r14, saveOff + 32), (.r15, saveOff + 40)]

/-- Saves the registers in the working space at `w`. -/
def save (w : Reg) : List Instr := saveCode w saved

/-- Restores the registers, with `r15` (restored last) the working space. -/
def restore : List Instr := restoreCode .r15 saved

/-- The 16 bytes at `b + d` zeroed (`rax` zero). -/
def zero16 (b : Reg) (d : Nat) : List Instr :=
  [.alu32 .xor .rax (.reg .rax), .store (at_ b d) .rax, .store (at_ b (d + 8)) .rax]

/-! ## `vg_aes_siv_init` -/

def initSaved : List (Reg × Nat) :=
  [(.rbx, saveOff), (.rbp, saveOff + 8), (.r12, saveOff + 16), (.r13, saveOff + 24),
   (.r14, saveOff + 32)]

/-- `initSaved` with `r13`, the base, last. -/
def initRestored : List (Reg × Nat) :=
  [(.rbx, saveOff), (.rbp, saveOff + 8), (.r12, saveOff + 16), (.r14, saveOff + 32),
   (.r13, saveOff + 24)]

/-- Saves the registers and keeps the key in `rbx`, the half length
(`key_len / 2`) in `rbp`, the context in `r12`, the working space in `r13`
and the rounds (`key_len / 8 + 6`) in `r14`; then the arguments of
`vg_aes_expand_key_scratch(key = rdi, key_len = rsi, schedule = rdx, scratch = rcx)`
for `K1`. -/
def initPre : List Instr :=
  saveCode .rcx initSaved ++
  ([.mov .rbx (.reg .rdi), .mov .rbp (.reg .rsi), .shift .shr .rbp 1, .mov .r12 (.reg .rdx),
   .mov .r13 (.reg .rcx), .mov .r14 (.reg .rsi), .shift .shr .r14 3, .alu .add .r14 (imm 6),
   .mov .rsi (.reg .rbp), .alu .add .rcx (imm csOff)] : List Instr)

/-- The arguments of `vg_cmac_aes_subkeys(schedule = rdi, rounds = rsi, subkeys = rdx, scratch = rcx)`,
its scratch buffer at `x` (sign-extended) from the working space. -/
def initMid₁At (x : BitVec 32) : List Instr :=
  [.mov .rdi (.reg .r12), .mov .rsi (.reg .r14), .mov .rdx (.reg .r12), .alu .add .rdx (imm 240),
   .mov .rcx (.reg .r13), .alu .add .rcx (.imm x)]

/-- … at `csOff`, with the working space of the functions called. -/
def initMid₁ : List Instr := initMid₁At (BitVec.ofNat 32 csOff)

/-- The arguments of `vg_aes_expand_key_scratch` for `K2`. -/
def initMid₂ : List Instr :=
  [.mov .rdi (.reg .rbx), .alu .add .rdi (.reg .rbp), .mov .rsi (.reg .rbp), .mov .rdx (.reg .r12),
   .alu .add .rdx (imm 272), .mov .rcx (.reg .r13), .alu .add .rcx (imm csOff)]

/-- The registers restored, with `r13` (restored last) the working space. -/
def initPost : List Instr := restoreCode .r13 initRestored

/-- `init`, with `vg_cmac_aes_subkeys`'s scratch buffer at `x` from the working space. -/
def initAt (x : BitVec 32) (e : ExpandKey) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (.block initPre)
    (.seq (.call e.name e.code)
      (.seq (.block (initMid₁At x))
        (.seq (.call ("vg_cmac_aes_subkeys" ++ sfx) (Impl.CmacAes.X86_64.subkeys c))
          (.seq (.block initMid₂) (.seq (.call e.name e.code) (.block initPost))))))

def init (e : ExpandKey) (c : Ctr32) (sfx : String) : Prog isa := initAt (BitVec.ofNat 32 csOff) e c sfx

/-- `init` over the bitsliced `vg_aes_ctr32`, which `vg_cmac_aes_subkeys`
gives its working space 512 bytes into its scratch buffer, never touching
the first 512: that scratch buffer at `csImmS`, so that what it writes
starts at `csOff`, as `vg_aes_expand_key_scratch`'s working space does, and
the working space is 1920 bytes. -/
def initS (e : ExpandKey) (c : Ctr32) (sfx : String) : Prog isa := initAt csImmS e c sfx

/-- Where `initF` puts `vg_cmac_aes_subkeys`'s scratch buffer, from the working
space less `saveOff`: its counter block and the registers it saves, at
`2048` from there, then follow ours. -/
def initFOff : BitVec 32 := BitVec.ofInt 32 ((saveOff : Int) + 40 - 2048)

/-- `init` over implementations of `vg_aes_ctr32` and `vg_aes_expand_key_scratch`
that need no working space, given `scratch - saveOff`: our saved registers
are then the first 40 bytes of the scratch buffer, and `vg_cmac_aes_subkeys`,
given a scratch buffer at `initFOff` from there, writes only the 32 bytes
after them, so that our scratch buffer is those 72 bytes. -/
def initF (e : ExpandKey) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (.block [.alu .sub .rcx (imm saveOff)]) (initAt initFOff e c sfx)

/-! ## S2V's first state -/

/-- The zero block at `work + 16`, `D` zeroed, and the arguments of
`vg_cmac_aes_finalize(key = rdi, rounds = rsi, state = rdx, last = rcx, last_len = r8, scratch = r9)`
for the zero block (the key and the rounds are ours). -/
def startPre (x : BitVec 32) : List Instr :=
  zero16 .rcx zOff ++ ([.store (at_ .rdx 0) .rax, .store (at_ .rdx 8) .rax,
    .mov .r9 (.reg .rcx), .alu .add .r9 (.imm x), .alu .add .rcx (imm zOff), .mov32 .r8 (imm 16)] : List Instr)

/-! ## The CMAC of a string -/

/-- With the key context in `rbx`, the rounds in `rbp`, the string at `r13`
(`r14` bytes) and the working space in `r15`: the CMAC state at
`r15 + st` zeroed, `16 nb` in `rcx` for the `nb` whole blocks before the
last 1 to 16 bytes (none for the empty string), and the arguments of
`vg_cmac_aes_update` for them. -/
def cmacPre (x : BitVec 32) (st : Nat) : Prog isa :=
  .seq (.block (zero16 .r15 st ++ ([.alu32 .xor .rcx (.reg .rcx), .alu .test .r14 (.reg .r14)] : List Instr)))
    (.seq (.ite .e (.block [])
        (.block [.mov .rcx (.reg .r14), .alu .sub .rcx (imm 1), .mov .rax (.reg .rcx),
          .alu .and .rax (imm 15), .alu .sub .rcx (.reg .rax)]))
      (.block [.mov .r8 (.reg .rcx), .shift .shr .r8 4, .store (at_ .r15 dbOff) .rcx,
        .mov .rdi (.reg .rbx), .mov .rsi (.reg .rbp), .mov .rdx (.reg .r15), .alu .add .rdx (imm st),
        .mov .rcx (.reg .r13), .mov .r9 (.reg .r15), .alu .add .r9 (.imm x)]))

/-- The arguments of `vg_cmac_aes_finalize` for the last bytes: `16 nb` back
from `r15 + 144`, where `cmacPre` stored it. -/
def cmacMid (x : BitVec 32) (st : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .r15 dbOff)), .mov .rcx (.reg .r13), .alu .add .rcx (.reg .rax),
   .mov .r8 (.reg .r14), .alu .sub .r8 (.reg .rax), .mov .rdi (.reg .rbx), .mov .rsi (.reg .rbp),
   .mov .rdx (.reg .r15), .alu .add .rdx (imm st), .mov .r9 (.reg .r15), .alu .add .r9 (.imm x)]

/-- `AES-CMAC(K1, S)` into the 16 bytes at `r15 + st`. -/
def cmacOf (x : BitVec 32) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) (st : Nat) : Prog isa :=
  .seq (cmacPre x st) (.seq (callUpdate u) (.seq (.block (cmacMid x st)) (callFinalize c sfx)))

/-! ## Finishing S2V -/

/-- The `rcx` bytes at `r13` copied to `rdx` (`Impl.CmacAes.Stream.X86_64.copy`). -/
def copy : Prog isa := Impl.CmacAes.Stream.X86_64.copy

/-- The short case, `L < 16`: the tail is `pad(P)`, then `dbl(D)` (computed at
`r15 + 144` with `rbx` holding the working space, the context saved at
`r15 + 224`) is XORed into it. -/
def shortTail : Prog isa :=
  .seq (.block (zero16 .r15 tailOff ++ ([.mov .rdx (.reg .r15), .alu .add .rdx (imm tailOff),
      .mov .rcx (.reg .r14)] : List Instr)))
    (.seq copy
      (.block (([.mov32 .rax (imm 0x80), .store8 { base := .r15, index := some .r14, disp := tailOff } .rax,
        .mov .rax (.mem (at_ .r12 0)), .store (at_ .r15 dbOff) .rax, .mov .rax (.mem (at_ .r12 8)),
        .store (at_ .r15 (dbOff + 8)) .rax, .store (at_ .r15 ctxOff) .rbx, .mov .rbx (.reg .r15)] : List Instr) ++
        Impl.CmacAes.X86_64.dbl dbOff dbOff ++
        ([.mov .rbx (.mem (at_ .r15 ctxOff)),
         .mov .rax (.mem (at_ .r15 tailOff)), .alu .xor .rax (.mem (at_ .r15 dbOff)),
         .store (at_ .r15 tailOff) .rax, .mov .rax (.mem (at_ .r15 (tailOff + 8))),
         .alu .xor .rax (.mem (at_ .r15 (dbOff + 8))), .store (at_ .r15 (tailOff + 8)) .rax] : List Instr))))

/-- The long case, `L ≥ 16`: `16 k` in `rax`, saved at `r15 + 144` and kept
in `r11`; the last `L − 16 k` bytes copied to the tail (the string pointer
advanced by `16 k` for the copy and back after it); `D` XORed into the last
16 bytes of the tail. -/
def longTail : Prog isa :=
  .seq (.block [.alu .cmp .r14 (imm 17)])
    (.seq (.ite .b (.block [.alu32 .xor .rax (.reg .rax)])
        (.block [.mov .rcx (.reg .r14), .alu .sub .rcx (imm 1), .shift .shr .rcx 4,
          .alu .sub .rcx (imm 1), .mov .rax (.reg .rcx), .alu .add .rax (.reg .rax),
          .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax)]))
      (.seq (.block [.store (at_ .r15 dbOff) .rax, .alu .add .r13 (.reg .rax), .mov .rcx (.reg .r14),
          .alu .sub .rcx (.reg .rax), .mov .rdx (.reg .r15), .alu .add .rdx (imm tailOff), .mov .r11 (.reg .rax)])
        (.seq copy
          (.block [.alu .sub .r13 (.reg .r11), .mov .rcx (.reg .r14),
            .alu .sub .rcx (.reg .r11), .alu .add .rcx (.reg .r15),
            .mov .rax (.mem (at_ .rcx (tailOff - 16))), .alu .xor .rax (.mem (at_ .r12 0)),
            .store (at_ .rcx (tailOff - 16)) .rax, .mov .rax (.mem (at_ .rcx (tailOff - 8))),
            .alu .xor .rax (.mem (at_ .r12 8)), .store (at_ .rcx (tailOff - 8)) .rax]))))

/-- The long case's calls: `vg_cmac_aes_update` over the `k` blocks of `P`,
then over the first `j` blocks of the tail (`j` is 1 if `L > 16`, else 0),
then `vg_cmac_aes_finalize` of the rest of the tail, into `r15 + out`. -/
def longMac (x : BitVec 32) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) (out : Nat) : Prog isa :=
  .seq (.block (zero16 .r15 out ++
      ([.mov .r8 (.mem (at_ .r15 dbOff)), .shift .shr .r8 4, .mov .rdi (.reg .rbx), .mov .rsi (.reg .rbp),
       .mov .rdx (.reg .r15), .alu .add .rdx (imm out), .mov .rcx (.reg .r13), .mov .r9 (.reg .r15),
       .alu .add .r9 (.imm x)] : List Instr)))
    (.seq (callUpdate u)
      (.seq (.block [.alu32 .xor .r8 (.reg .r8), .alu .cmp .r14 (imm 17)])
        (.seq (.ite .b (.block []) (.block [.mov32 .r8 (imm 1)]))
          (.seq (.block [.mov .rdi (.reg .rbx), .mov .rsi (.reg .rbp), .mov .rdx (.reg .r15),
              .alu .add .rdx (imm out), .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff),
              .mov .r9 (.reg .r15), .alu .add .r9 (.imm x), .store (at_ .r15 (dbOff + 8)) .r8])
            (.seq (callUpdate u)
              (.seq (.block [.mov .rax (.mem (at_ .r15 (dbOff + 8))), .alu .add .rax (.reg .rax),
                  .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax),
                  .mov .r8 (.reg .r14), .alu .sub .r8 (.mem (at_ .r15 dbOff)), .alu .sub .r8 (.reg .rax),
                  .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .alu .add .rcx (.reg .rax),
                  .mov .rdi (.reg .rbx), .mov .rsi (.reg .rbp), .mov .rdx (.reg .r15),
                  .alu .add .rdx (imm out), .mov .r9 (.reg .r15), .alu .add .r9 (.imm x)])
                (callFinalize c sfx)))))))

/-- The short case's call: `vg_cmac_aes_finalize` of the tail, one complete
block, from a zero state at `r15 + out`. -/
def shortMac (x : BitVec 32) (c : Ctr32) (sfx : String) (out : Nat) : Prog isa :=
  .seq (.block (zero16 .r15 out ++
      ([.mov .rdi (.reg .rbx), .mov .rsi (.reg .rbp), .mov .rdx (.reg .r15), .alu .add .rdx (imm out),
       .mov .rcx (.reg .r15), .alu .add .rcx (imm tailOff), .mov32 .r8 (imm 16), .mov .r9 (.reg .r15),
       .alu .add .r9 (.imm x)] : List Instr)))
    (callFinalize c sfx)

/-- S2V finished with the string at `r13` (`r14` bytes) from `D` at `r12`,
into the 16 bytes at `r15 + out`. -/
def finish (x : BitVec 32) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) (out : Nat) : Prog isa :=
  .seq (.block [.alu .cmp .r14 (imm 16)])
    (.ite .b (.seq shortTail (shortMac x c sfx out)) (.seq longTail (longMac x u c sfx out)))

/-! ## CTR -/

/-- The counter `Q`: the IV at `r15 + src` with bit 7 of its bytes 8 and 12
cleared, at `r15 + 64`. -/
def counter (src : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .r15 src)), .store (at_ .r15 cntOff) .rax, .mov .rax (.mem (at_ .r15 (src + 8))),
   .movImm64 .rdx 0xffffff7fffffff7f, .alu .and .rax (.reg .rdx), .store (at_ .r15 (cntOff + 8)) .rax]

/-- `[r13 + r10]` and `[r15 + r10 + 80]`. -/
def dataByte : MemOp := { base := .r13, index := some .r10 }
def ksByte : MemOp := { base := .r15, index := some .r10, disp := ksOff }

/-- The first `rcx` bytes of the keystream block (`rcx` from 1 to 16) XORed
into the data at `r13`. -/
def xorBytes : Prog isa :=
  .seq (.block [.alu32 .xor .r10 (.reg .r10)])
    (.loop (.block [.movzx8 .rax dataByte, .movzx8 .rdx ksByte, .alu .xor .rax (.reg .rdx),
      .store8 dataByte .rax, .alu .add .r10 (imm 1), .alu .cmp .r10 (.reg .rcx)]) .ne)

/-- The keystream block zeroed, the counter block `Q + i` passed to
`vg_aes_ctr32`, and its arguments: `K2`'s schedule, the rounds, the counter
block, the keystream block, one block and the working space. -/
def ctrPre (x : BitVec 32) : List Instr :=
  zero16 .r15 ksOff ++
  ([.mov .rax (.mem (at_ .r15 cntOff)), .store (at_ .r15 cbOff) .rax,
   .mov .rax (.mem (at_ .r15 (cntOff + 8))), .store (at_ .r15 (cbOff + 8)) .rax,
   .mov .rdi (.reg .rbx), .alu .add .rdi (imm 272), .mov .rsi (.reg .rbp), .mov .rdx (.reg .r15),
   .alu .add .rdx (imm cbOff), .mov .rcx (.reg .r15), .alu .add .rcx (imm ksOff), .mov32 .r8 (imm 1),
   .mov .r9 (.reg .r15), .alu .add .r9 (.imm x)] : List Instr)

/-- `min(16, left)` in `rcx`. -/
def ctrMin : Prog isa :=
  .seq (.block [.mov32 .rcx (imm 16), .alu .cmp .r14 (.reg .rcx)])
    (.ite .b (.block [.mov .rcx (.reg .r14)]) (.block []))

/-- The counter incremented as a 128-bit big-endian integer; the data
advanced past the block (ZF set when no data is left). -/
def ctrPost : List Instr :=
  [.mov .rax (.mem (at_ .r15 (cntOff + 8))), .bswap .rax, .mov .rdx (.mem (at_ .r15 cntOff)), .bswap .rdx,
   .alu .add .rax (imm 1), .alu .adc .rdx (imm 0), .bswap .rax, .bswap .rdx,
   .store (at_ .r15 cntOff) .rdx, .store (at_ .r15 (cntOff + 8)) .rax,
   .alu .add .r13 (imm 16), .alu .sub .r14 (.reg .rcx)]

/-- One block of CTR. -/
def ctrBody (x : BitVec 32) (c : Ctr32) : Prog isa :=
  .seq (.block (ctrPre x)) (.seq (Impl.CmacAes.X86_64.ctrCall c) (.seq ctrMin (.seq xorBytes (.block ctrPost))))

/-- `k = ⌊left / 16⌋ mod 2³¹` in `rcx`: the whole blocks `ctrWhole` does. -/
def wholeCount : List Instr :=
  [.mov .rcx (.reg .r14), .shift .shr .rcx 4, .alu .and .rcx (imm 0x7fffffff)]

/-- The counter block `Q` passed to `vg_aes_ctr32`, and its arguments:
`K2`'s schedule, the rounds, the counter block, the data, `k` blocks and
the working space. -/
def wholePre (x : BitVec 32) : List Instr :=
  ([.mov .rax (.mem (at_ .r15 cntOff)), .store (at_ .r15 cbOff) .rax,
   .mov .rax (.mem (at_ .r15 (cntOff + 8))), .store (at_ .r15 (cbOff + 8)) .rax] : List Instr) ++ wholeCount ++
  ([.mov .r8 (.reg .rcx), .mov .rdi (.reg .rbx), .alu .add .rdi (imm 272), .mov .rsi (.reg .rbp),
   .mov .rdx (.reg .r15), .alu .add .rdx (imm cbOff), .mov .rcx (.reg .r13), .mov .r9 (.reg .r15),
   .alu .add .r9 (.imm x)] : List Instr)

/-- `k` again; the counter `Q + k` as a 128-bit big-endian integer; the data
advanced past the `16 k` bytes done (ZF set when no data is left). -/
def wholePost : List Instr :=
  wholeCount ++
  ([.mov .rax (.mem (at_ .r15 (cntOff + 8))), .bswap .rax, .mov .rdx (.mem (at_ .r15 cntOff)), .bswap .rdx,
   .alu .add .rax (.reg .rcx), .alu .adc .rdx (imm 0), .bswap .rax, .bswap .rdx,
   .store (at_ .r15 cntOff) .rdx, .store (at_ .r15 (cntOff + 8)) .rax,
   .alu .add .rcx (.reg .rcx), .alu .add .rcx (.reg .rcx), .alu .add .rcx (.reg .rcx),
   .alu .add .rcx (.reg .rcx), .alu .add .r13 (.reg .rcx), .alu .sub .r14 (.reg .rcx)] : List Instr)

/-- The first `k` whole blocks of the data, by one call of `vg_aes_ctr32`
from `Q` (none if `k` is 0). `Q`'s last 32 bits are below `2³¹` and
`k < 2³¹`, so its counter blocks do not wrap around. -/
def ctrWhole (x : BitVec 32) (c : Ctr32) : Prog isa :=
  .seq (.block (wholePre x)) (.seq (Impl.CmacAes.X86_64.ctrCall c) (.block wholePost))

/-- The data at `r13` (`r14` bytes) XORed with the keystream of CTR under
`K2` from the counter at `r15 + 64`: its first `k` whole blocks by
`ctrWhole`, then the rest (the last `len mod 16` bytes, and more only for
data of `2³⁵` bytes or more) a block at a time; `r13` and `r14` then back
from `r15 + 208` and `r15 + 216`. -/
def ctr (x : BitVec 32) (c : Ctr32) : Prog isa :=
  .seq (ctrWhole x c)
    (.seq (.ite .e (.block []) (.loop (ctrBody x c) .ne))
      (.block [.mov .r13 (.mem (at_ .r15 dataOff)), .mov .r14 (.mem (at_ .r15 lenOff))]))

/-! ## Comparing the IVs and masking the data -/

/-- `rax = 1` if the IVs at `r15` and `r15 + 112` are equal, else 0
(`(¬a ∧ (a − 1)) >> 63` for `a` the OR of the XORs of their halves), saved at
`r15 + 144`, and the mask `0 − rax` in `r11`. -/
def compare : List Instr :=
  [.mov .rax (.mem (at_ .r15 0)), .alu .xor .rax (.mem (at_ .r15 tOff)), .mov .rdx (.mem (at_ .r15 8)),
   .alu .xor .rdx (.mem (at_ .r15 (tOff + 8))), .alu .or .rax (.reg .rdx), .mov .rdx (.reg .rax),
   .alu .sub .rdx (imm 1), .mov .rcx (.reg .rax), .alu .xor .rcx (.imm 0xffffffff),
   .alu .and .rcx (.reg .rdx), .mov .rax (.reg .rcx),
   .shift .shr .rax 63, .alu32 .xor .r11 (.reg .r11), .alu .sub .r11 (.reg .rax), .store (at_ .r15 dbOff) .rax]

/-- `[r13 + r10]`. -/
def maskByte : MemOp := { base := .r13, index := some .r10 }

/-- The data (`r14` bytes) ANDed with the mask in `r11`: its `⌊len / 8⌋`
whole words (counted down in `rcx`), then its last `len mod 8` bytes. -/
def maskData : Prog isa :=
  .seq (.block [.alu32 .xor .r10 (.reg .r10), .mov .rcx (.reg .r14), .shift .shr .rcx 3, .alu .test .rcx (.reg .rcx)])
    (.seq (.ite .e (.block [])
        (.loop (.block [.mov .rax (.mem maskByte), .alu .and .rax (.reg .r11), .store maskByte .rax,
          .alu .add .r10 (imm 8), .alu .sub .rcx (imm 1)]) .ne))
      (.seq (.block [.alu .cmp .r10 (.reg .r14)])
        (.ite .e (.block [])
          (.loop (.block [.movzx8 .rax maskByte, .alu .and .rax (.reg .r11), .store8 maskByte .rax,
            .alu .add .r10 (imm 1), .alu .cmp .r10 (.reg .r14)]) .ne))))

/-! ## `vg_aes_siv_encrypt` and `vg_aes_siv_decrypt`

The whole of `SIV-ENCRYPT` and `SIV-DECRYPT`, for the functions called given
a scratch pointer at `x` (sign-extended) from the working space `W`, and
S2V's state `D` at `W + dO`: `csImm` and `dOff`, after the 2560 bytes the
rest uses, or `csImmF` and `dOffF`, after the 272 it then uses; the
descriptor of the next component of associated data and the number left
are at `W + 112` and `W + 120` while S2V absorbs them (`T`'s place, which
`decrypt` fills only after). -/

def adsOff : Nat := tOff
def leftOff : Nat := tOff + 8
def dOff : Nat := 2560

/-- Where `D` is when the functions called need no working space. -/
def dOffF : Nat := 272

/-- … and when they write only the 1664 bytes from `csOff` (`csImmS`). -/
def dOffS : Nat := 1920

/-- Saves the registers in the working space (whose address, the eighth
argument, is on the stack above the return address and `siv`) and keeps the
arguments in them: the context in `rbx`, the rounds in `rbp`, `D` in `r12`,
the data in `r13` (`r14` bytes) and the working space in `r15`; the data and
its length also at `r15 + 208` and `r15 + 216`, and the descriptors of the
components and their number at `r15 + 112` and `r15 + 120`. Then the
arguments of `startPre`: the context, the rounds, `D` and the working
space. -/
def encPre (dO : Nat) : List Instr :=
  ([.mov .rax (.mem (at_ .rsp 16))] : List Instr) ++ save .rax ++
  ([.mov .rbx (.reg .rdi), .mov .rbp (.reg .rsi), .mov .r15 (.reg .rax), .mov .r12 (.reg .rax),
   .alu .add .r12 (imm dO), .mov .r13 (.reg .r8), .mov .r14 (.reg .r9),
   .store (at_ .r15 dataOff) .r13, .store (at_ .r15 lenOff) .r14,
   .store (at_ .r15 adsOff) .rdx, .store (at_ .r15 leftOff) .rcx,
   .mov .rdx (.reg .r12), .mov .rcx (.reg .r15)] : List Instr)

/-- The next component: its address in `r13` and its length in `r14`, from
the descriptor `r15 + 112` points to. -/
def adNext : List Instr :=
  [.mov .rax (.mem (at_ .r15 adsOff)), .mov .r13 (.mem (at_ .rax 0)), .mov .r14 (.mem (at_ .rax 8))]

/-- `D = dbl(D) XOR` the CMAC state (`dbl` in place, with the context kept
at `r15 + 224` while `rbx` holds `D`); then the next
descriptor, and one fewer left (ZF set when none is). -/
def adStep : List Instr :=
  ([.store (at_ .r15 ctxOff) .rbx, .mov .rbx (.reg .r12)] : List Instr) ++ Impl.CmacAes.X86_64.dbl 0 0 ++
  ([.mov .rax (.mem (at_ .r12 0)), .alu .xor .rax (.mem (at_ .r15 stOff)), .store (at_ .r12 0) .rax,
   .mov .rax (.mem (at_ .r12 8)), .alu .xor .rax (.mem (at_ .r15 (stOff + 8))),
   .store (at_ .r12 8) .rax, .mov .rbx (.mem (at_ .r15 ctxOff)),
   .mov .rax (.mem (at_ .r15 adsOff)), .alu .add .rax (imm 16), .store (at_ .r15 adsOff) .rax,
   .mov .rax (.mem (at_ .r15 leftOff)), .alu .sub .rax (imm 1), .store (at_ .r15 leftOff) .rax] : List Instr)

/-- S2V of the components of associated data, from `D`'s first state. -/
def s2vAds (x : BitVec 32) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (.block [.mov .rax (.mem (at_ .r15 leftOff)), .alu .test .rax (.reg .rax)])
    (.ite .e (.block [])
      (.loop (.seq (.block adNext) (.seq (cmacOf x u c sfx stOff) (.block adStep))) .ne))

/-- The registers' saving, S2V's first state (from the arguments `encPre`
leaves) and S2V of the associated data,
then the data and its length back in `r13` and `r14`. -/
def encS2v (x : BitVec 32) (dO : Nat) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (.block (encPre dO ++ startPre x))
    (.seq (callFinalize c sfx)
      (.seq (s2vAds x u c sfx) (.block [.mov .r13 (.mem (at_ .r15 dataOff)), .mov .r14 (.mem (at_ .r15 lenOff))])))

/-- `encrypt` up to the copy of the IV: S2V, CTR and the restore of the
registers, with the IV in the first 16 bytes of the working space. -/
def encryptCore (x : BitVec 32) (dO : Nat) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (encS2v x dO u c sfx)
    (.seq (finish x u c sfx 0) (.seq (.block (counter 0)) (.seq (ctr x c) (.block restore))))

/-- The IV, the first 16 bytes of the working space (`[rsp + 16]`), copied to
`siv` (`[rsp + 8]`), through `rax`, `r10` and `r11`. -/
def sivOut : List Instr :=
  [.mov .rax (.mem (at_ .rsp 8)), .mov .r10 (.mem (at_ .rsp 16)), .mov .r11 (.mem (at_ .r10 0)),
   .store (at_ .rax 0) .r11, .mov .r11 (.mem (at_ .r10 8)), .store (at_ .rax 8) .r11]

def encrypt (x : BitVec 32) (dO : Nat) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (encryptCore x dO u c sfx) (.block sivOut)

/-- The received IV at `siv` (`[rsp + 8]`) copied to the first 16 bytes of the
working space, through `rax` and `rcx`. -/
def sivIn : List Instr :=
  [.mov .rax (.mem (at_ .rsp 8)), .mov .rcx (.mem (at_ .rax 0)), .store (at_ .r15 0) .rcx,
   .mov .rcx (.mem (at_ .rax 8)), .store (at_ .r15 8) .rcx]

/-- `decrypt` from the received IV in the first 16 bytes of the working space
on: CTR, S2V's end, the comparison, the mask and the restore. -/
def openTail (x : BitVec 32) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (.block (counter 0))
    (.seq (ctr x c)
      (.seq (finish x u c sfx tOff)
        (.seq (.block compare)
          (.seq maskData (.block (([.mov .rax (.mem (at_ .r15 dbOff))] : List Instr) ++ restore))))))

def decrypt (x : BitVec 32) (dO : Nat) (u : Impl.CmacAes.X86_64.Update) (c : Ctr32) (sfx : String) : Prog isa :=
  .seq (encS2v x dO u c sfx) (.seq (.block sivIn) (openTail x u c sfx))

end VG.Impl.AesSiv.X86_64
