module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Aeneas
public import Rind.Argon2.HaclBlake2
meta import Aeneas
meta import Rind.Argon2.HaclBlake2
@[expose] public section

/-! `Rind.Argon2.HaclBlake2` against digests CPython's `hashlib.blake2b`
computes, apart from HACL* and rind, of the bytes `7 * i + 3` mod 256. -/

namespace rind.hacl.blake2.test

def msg (n : Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (i * 7 + 3)

def key (k : Nat) (start : Nat) : List (BitVec 8) := (List.range k).map fun i => BitVec.ofNat 8 (start + i)

-- The empty message.
#guard blake2b (msg 0) 0 [] 64 = (0x786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce#512).toBEBytes

-- RFC 7693 Appendix A's "abc".
#guard blake2b ("abc".toList.map fun c => BitVec.ofNat 8 c.toNat) 0 [] 64 = (0xba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923#512).toBEBytes

-- One exact block, which stays the last.
#guard blake2b (msg 128) 0 [] 64 = (0x2d9e329f42afa3601d646692b81c13e87fcaff5bf15972e9813d7373cb6d181f9599f4d513d4af4fd6ebd37497aceb29aba5ee23ed764d8510b552bd088814fb#512).toBEBytes

-- A block and a byte.
#guard blake2b (msg 129) 0 [] 32 = (0xa34a4e1e03c541dfbf3099c4b6c143c022ced65c28bd7e8a10e0a098461aecf0#256).toBEBytes

-- Two exact blocks.
#guard blake2b (msg 256) 0 [] 64 = (0x91019c558584980249ca43eceed27e19f1c3c24161b93eed1eee2a6a774f60bf8a81b43750870bee1698feac9c5336ae4d5c842e7ead159bf3916387e8ded9ae#512).toBEBytes

-- A one-byte digest.
#guard blake2b (msg 300) 0 [] 1 = (0xa1#8).toBEBytes

-- A 64-byte key and no message: the key block is the last.
#guard blake2b (msg 0) 64 (key 64 0) 64 = (0x10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568#512).toBEBytes

-- A 32-byte key before two blocks.
#guard blake2b (msg 200) 32 (key 32 1) 48 = (0x8b4da9da016ad789b29168b0950c134fc4822128274e95b3e1fab3edbaaebf05c65fe38bf9f84a811135e60ee6e48c59#384).toBEBytes

end rind.hacl.blake2.test
