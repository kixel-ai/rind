// Copyright (c) Individual contributors.
// SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
//
// Mnemonic transcription of pyca/verified-garbage vg_chacha20_init.
// admin/vg-bytes checks the assembled routine against the pinned original.

    // Copy the key into words 4–11 of the RFC 8439 state.
    ldr    x9, [x1]
    ldr    x10, [x1, #8]
    ldr    x11, [x1, #16]
    ldr    x12, [x1, #24]
    str    x9, [x0, #16]
    str    x10, [x0, #24]
    str    x11, [x0, #32]
    str    x12, [x0, #40]

    // Words 12–15 hold the little-endian block counter and nonce.
    add    x1, x2, #0
    ldr    x9, [x1]
    ldr    x10, [x1, #8]
    ldr    w11, [x1]
    str    x9, [x0, #48]
    str    x10, [x0, #56]

    // Words 0–3 spell "expand 32-byte k".
    mov    x12, #0x7865
    movk   x12, #0x6170, lsl #16
    movk   x12, #0x646e, lsl #32
    movk   x12, #0x3320, lsl #48
    str    x12, [x0]
    mov    x12, #0x2d32
    movk   x12, #0x7962, lsl #16
    movk   x12, #0x6574, lsl #32
    movk   x12, #0x6b20, lsl #48
    str    x12, [x0, #8]

    // Keep the number of available bytes at state + 128.
    mov    x13, #0x100000000
    sub    x13, x13, x11
    lsl    x13, x13, #6
    str    x13, [x0, #128]

    // Clear the registers that held the key or counter and nonce.
    mov    x9, #0
    mov    x10, #0
    mov    x11, #0
    mov    x13, #0
    ret
.p2align 6
