def bind(b, table):
    module = b.rust.parse((b.ROOT / "rind/src/low/x86_64/chacha20poly1305.rs").read_text(), "x86_64")
    # RFC 8439's bound on the message, whose blocks a 32-bit counter numbers from 1.
    lengths = {"inout": "inout.length ≤ 2 ^ 38 - 64", "aad": "aad.length < 2 ^ 63"}
    for cpu in ("avx2", "sse"):
        for direction in ("seal", "open"):
            symbol = f"{direction}_{cpu}"
            checks, call = b.function_call(module, "rind::low::x86_64::chacha20poly1305", f"{symbol}_call", symbol,
                                           stack=368, family="chacha20.", tokens=("HaveSse41",),
                                           lengths=lengths, ret="true")
            b.expect(symbol, checks, [])
            table.describe(direction + cpu.capitalize(), "Rind.X86_64.ChaCha20.FunsExternal", call)
