// Copyright (c) Individual contributors.
// SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
//
// Mnemonic transcription of pyca/verified-garbage vg_chacha20_apply_neon.
// admin/vg-bytes checks the assembled routine against the pinned original.

    // Check for counter exhaustion and count bytes left in the buffered block.
    ldr    x9, [x0, #128]
    subs   x13, x9, x2
    mov    x11, #0
    adcs   x11, x11, x11
    lsl    x10, x9, #58
    lsr    x10, x10, #58
    subs   x13, x10, x2
    mov    x12, #0
    adcs   x12, x12, x12
    cbz    x11, 20f

    // Save the callee-saved registers and the new byte count in state scratch.
    str    x21, [x0, #576]
    str    x22, [x0, #584]
    str    x23, [x0, #592]
    str    x30, [x0, #600]
    add    x21, x0, #0
    add    x22, x1, #0
    add    x23, x2, #0
    sub    x9, x9, x2
    str    x9, [x21, #608]

    // XOR min(len, buffered) bytes, starting at the unused suffix.
    cbz    x12, 22f
    b      23f
22:
    add    x2, x10, #0
23:
    add    x1, x21, #128
    sub    x1, x1, x10
    cbz    x2, 24f
25:
    ldrb   w9, [x22]
    ldrb   w10, [x1]
    eor    w9, w9, w10
    strb   w9, [x22]
    add    x22, x22, #1
    add    x1, x1, #1
    sub    x2, x2, #1
    sub    x23, x23, #1
    cbnz   x2, 25b

    // Pass complete blocks to the NEON routine with a private state copy.
24:
    lsr    x2, x23, #6
    lsl    x2, x2, #6
    cbz    x2, 26f
    ldr    x9, [x21]
    ldr    x10, [x21, #8]
    ldr    x11, [x21, #16]
    ldr    x12, [x21, #24]
    ldr    x13, [x21, #32]
    ldr    x14, [x21, #40]
    ldr    x15, [x21, #48]
    ldr    x16, [x21, #56]
    str    x9, [x21, #192]
    str    x10, [x21, #200]
    str    x11, [x21, #208]
    str    x12, [x21, #216]
    str    x13, [x21, #224]
    str    x14, [x21, #232]
    str    x15, [x21, #240]
    str    x16, [x21, #248]

    // Advance the original counter before the call. x23 keeps the tail size.
    lsr    x17, x2, #6
    add    w15, w15, w17
    str    w15, [x21, #48]
    add    x0, x21, #192
    add    x1, x22, #0
    add    x3, x21, #256
    add    x22, x22, x2
    sub    x23, x23, x2
    add    x4, x1, #0
    bl     {vg_chacha20_xor_neon}

    // Generate one last block if needed and buffer its unused suffix.
26:
    cbz    x23, 27f
    add    x0, x21, #0
    add    x1, x21, #64
    bl     {vg_chacha20_block}
    ldr    w9, [x21, #48]
    add    w9, w9, #1
    str    w9, [x21, #48]
    add    x1, x21, #64
    add    x2, x23, #0
    cbz    x2, 28f
29:
    ldrb   w9, [x22]
    ldrb   w10, [x1]
    eor    w9, w9, w10
    strb   w9, [x22]
    add    x22, x22, #1
    add    x1, x1, #1
    sub    x2, x2, #1
    sub    x23, x23, #1
    cbnz   x2, 29b

    // Commit the new byte count, restore registers and report success.
28:
27:
    ldr    x9, [x21, #608]
    str    x9, [x21, #128]
    ldr    x30, [x21, #600]
    ldr    x22, [x21, #584]
    ldr    x23, [x21, #592]
    ldr    x21, [x21, #576]
    mov    x0, #1
    b      21f

    // Reject an overlong request without touching the data or state.
20:
    mov    x0, #0

    // Clear volatile registers, flags and the high halves of v8 and v9.
21:
    mov    x1, #0
    mov    x2, #0
    mov    x3, #0
    mov    x4, #0
    mov    x5, #0
    mov    x6, #0
    mov    x7, #0
    mov    x8, #0
    mov    x9, #0
    mov    x10, #0
    mov    x11, #0
    mov    x12, #0
    mov    x13, #0
    mov    x14, #0
    mov    x15, #0
    mov    x16, #0
    mov    x17, #0
    movi   v0.2d, #0
    movi   v1.2d, #0
    movi   v2.2d, #0
    movi   v3.2d, #0
    movi   v4.2d, #0
    movi   v5.2d, #0
    movi   v6.2d, #0
    movi   v7.2d, #0
    movi   v16.2d, #0
    movi   v17.2d, #0
    movi   v18.2d, #0
    movi   v19.2d, #0
    movi   v20.2d, #0
    movi   v21.2d, #0
    movi   v22.2d, #0
    movi   v23.2d, #0
    movi   v24.2d, #0
    movi   v25.2d, #0
    movi   v26.2d, #0
    movi   v27.2d, #0
    movi   v28.2d, #0
    movi   v29.2d, #0
    movi   v30.2d, #0
    movi   v31.2d, #0
    tst    x1, x1
    mov    v8.d[1], x1
    mov    v9.d[1], x1
    add    w0, w0, #0
    ret
.p2align 6
