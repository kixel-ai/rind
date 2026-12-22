module
@[expose] public section

/-!
# Shared spec and model server protocol

The executable `admin/spec-tests` drives: it reads one request a line on
stdin, a spec's name and its inputs, and answers each with the spec's output
on one line. Byte strings are lowercase hex, `-` for none, and numbers
decimal. `Rind.SpecTest` supplies executable twins proven equal to specs
that cannot run at vector-test scale. Ed25519 uses the executable group
operations in `Rind.Exec.Upstream`.
An undefined result, such as a point off the curve, gets a word explaining
the refusal. A malformed line request gets `error`, which fails the driver.

With `--binary`, each request or reply starts with a u32 little-endian
payload length, between 1 and 131072 bytes. A request is a sequence of up
to 64 fields, starting with the spec name. Each field is a kind byte
(0 for UTF-8 text, 1 for raw bytes), a u32 little-endian field length, and
the field bytes. Names, selectors and decimal numbers use at most 128 text
bytes per field. Byte
arguments use raw bytes, with zero length for an empty argument.

A reply starts with a kind byte (0 for output, 1 for a named refusal,
2 for an error), followed by the same UTF-8 answer as in line mode,
without a newline or an `error ` prefix. EOF between frames exits cleanly.
A malformed request emits an error frame and exits unsuccessfully.
-/


namespace rind.spec.server

abbrev Byte := BitVec 8

/-- The bytes a hex string spells, `-` for none. -/
def parseHex (s : String) : Except String (List Byte) := do
  if s == "-" then return []
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw s!"not hex: {s}"
  let rec go : List Char → Except String (List Byte)
    | a :: b :: rest => do
      let hi ← digit a
      let lo ← digit b
      return BitVec.ofNat 8 (16 * hi + lo) :: (← go rest)
    | [] => pure []
    | [_] => throw s!"odd hex: {s}"
  go s.toList

/-- `bytes` as hex, `-` for none. -/
def hex (bytes : List Byte) : String :=
  if bytes.isEmpty then "-"
  else
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

inductive Arg where
  | text (value : String)
  | raw (value : List Byte)

def Arg.asText : Arg → String
  | .text s => s
  | .raw _ => ""

def bytes : Arg → Except String (List Byte)
  | .text s => parseHex s
  | .raw b => pure b

def nat (arg : Arg) : Except String Nat :=
  let s := arg.asText
  match s.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {s}"

/-- `b`, refused unless it is `n` bytes: the models index fixed-length
inputs, such as a ChaCha20 key's eight words, without checking. -/
def sized (n : Nat) (b : List Byte) : Except String (List Byte) :=
  if b.length = n then pure b else throw s!"{b.length} bytes, not {n}"

/-- The argument's bytes, refused unless their length is `n`. -/
def bytesN (n : Nat) (s : Arg) : Except String (List Byte) := do sized n (← bytes s)

def outputLength (binary : Bool) (arg : Arg) : Except String Nat := do
  let n ← nat arg
  if binary && n > 16384 then throw "binary SHAKE output limit exceeded"
  return n

abbrev Handler := List Arg → Bool → Except String String

def maxFrame : Nat := 128 * 1024

def lengthOf (buf : ByteArray) (offset : Nat) : Nat :=
  (List.range 4).foldl (fun n i => n + buf[offset + i]!.toNat * 256 ^ i) 0

def decode (frame : ByteArray) : Except String (List Arg) := do
  let mut offset := 0
  let mut args := #[]
  while offset < frame.size do
    if args.size == 64 then throw "too many request fields"
    if offset + 5 > frame.size then throw "truncated field header"
    let kind := frame[offset]!
    let len := lengthOf frame (offset + 1)
    let first := offset + 5
    if first + len > frame.size then throw "truncated field payload"
    let data := frame.extract first (first + len)
    let arg ← match kind with
      | 0 =>
        if len > 128 then throw "text field exceeds 128 bytes"
        match String.fromUTF8? data with
        | some s => pure (Arg.text s)
        | none => throw "invalid UTF-8 field"
      | 1 =>
        if args.isEmpty then throw "expected a text spec name"
        pure (Arg.raw (data.toList.map (·.toBitVec)))
      | _ => throw "unknown field kind"
    args := args.push arg
    offset := first + len
  return args.toList

/-- Reads up to `len` bytes, including when a pipe supplies them in pieces. -/
def readFrameBytes (input : IO.FS.Stream) (len : Nat) : IO ByteArray := do
  let mut data := ByteArray.empty
  while data.size < len do
    let next ← input.read (len - data.size).toUSize
    if next.isEmpty then break
    data := data ++ next
  return data

def readRequest (input : IO.FS.Stream) : IO (Except String (Option ByteArray)) := do
  let header ← readFrameBytes input 4
  if header.isEmpty then return .ok none
  if header.size != 4 then return .error "truncated frame header"
  let len := lengthOf header 0
  if len == 0 || len > maxFrame then return .error s!"invalid frame length {len}"
  let data ← readFrameBytes input len
  if data.size != len then return .error "truncated frame payload"
  return .ok (some data)

def writeReply (output : IO.FS.Stream) (kind : UInt8) (body : ByteArray) : IO Unit := do
  let len := body.size + 1
  let header := (List.range 4).foldl (fun b i => b.push (UInt8.ofNat (len / 256 ^ i))) ByteArray.empty
  output.write (header.push kind ++ body)
  output.flush

def binaryLoop (answer : Handler) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let request ← readRequest input
    let reply := do
      let some frame ← request | return none
      return some (← answer (← decode frame) true)
    match reply with
    | .ok none => return 0
    | .ok (some value) =>
      let body := value.toUTF8
      if body.size < maxFrame then
        let refusal := ["none", "offcurve", "badkey", "infinity", "panic"].contains value
        writeReply output (if refusal then 1 else 0) body
      else
        writeReply output 2 "reply exceeds frame limit".toUTF8
        return 1
    | .error e =>
      let body := e.toUTF8
      writeReply output 2 (if body.size < maxFrame then body else "invalid request".toUTF8)
      return 1
  return 0

def lineLoop (answer : Handler) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let args := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
    match answer (args.map Arg.text) false with
    | .ok out => stdout.putStrLn out
    | .error e => stdout.putStrLn s!"error {e}"
    stdout.flush
  return 0


def serve (program : String) (answer : Handler) (args : List String) : IO UInt32 := do
  match args with
  | [] => lineLoop answer
  | ["--binary"] => binaryLoop answer
  | _ => do
    IO.eprintln s!"usage: {program} [--binary]"
    return 2

end rind.spec.server
