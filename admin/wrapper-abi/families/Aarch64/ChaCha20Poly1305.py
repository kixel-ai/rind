def bind(b, table, folder, drivers):
    table.modules.add("Rind.Aarch64.ChaCha20Poly1305Binding")
    module = "Rind.Aarch64.AssemblyProof"
    chacha_ns = "rind.aarch64.chacha20poly1305binding"
    for direction, symbol, regs, counter_at, nonce_at in b.chacha_arm():
        result = ("rw [← hout, ← htag, post.ct, hk, hn, had, hm]" if direction == "seal" else
                  "constructor\n    · rw [← hout, post.out, hk, hn, hm]\n    · rw [← htag, post.tag, hk, hn, had, hm]")
        proof = f"""rintro s ⟨x1, ctr, sp, rd, wr, frame, buf, consts, an, n, hk, hn, had, hm⟩
    obtain ⟨t, u, run, post⟩ := RUN s
      ⟨⟨x1, ctr, sp, rd, wr, frame, buf, consts⟩, n.symm ▸ hl, an.symm ▸ ha⟩
    refine ⟨t, u, run, ⟨post.mem, post.abi, post.x29⟩, ?_⟩
    rintro r ⟨hlen, hout, htag⟩
    refine ⟨hlen, ?_⟩
    {result}"""
        stem = "ChaCha20Poly1305" + direction.capitalize()
        drivers.append(b.declaration(
            folder, "Aarch64", stem, module, f"rind.aarch64.{symbol}_spec_generated",
            f"rind::low::aarch64::chacha20poly1305::{symbol}",
            f"rind.aarch64.chacha20poly1305asm.{direction}_sail", f"{chacha_ns}.{direction}Call", "inout",
            f"{chacha_ns}.binding " + " ".join("." + reg for reg in regs) + f" {counter_at} {nonce_at}",
            link=(table, "chacha" + direction.capitalize(), "key nonce aad inout", "hl ha", "hl ha", proof),
            bounds=" (hl : inout.length < 2 ^ 62) (ha : aad.length < 2 ^ 63)",
        ))
