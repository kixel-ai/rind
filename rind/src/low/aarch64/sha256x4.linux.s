.text
.p2align 2
.globl {sha256_compress_x4}
.type {sha256_compress_x4}, %function
{sha256_compress_x4}:
    stp x29, x30, [sp, #-80]!
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    stp x25, x26, [sp, #64]
    mov x19, x0
    mov x20, x1
    mov x21, x2
    adr x3, .Lsha256x4_k256
.Lsha256x4_block:
    ldr x22, [x20, #0]
    ldr x23, [x20, #8]
    ldr x24, [x20, #16]
    ldr x25, [x20, #24]
    ldr q2, [x22], #16
    ldr q3, [x22], #16
    ldr q4, [x22], #16
    ldr q5, [x22], #16
    rev32 v2.16b, v2.16b
    rev32 v3.16b, v3.16b
    rev32 v4.16b, v4.16b
    rev32 v5.16b, v5.16b
    ldr q0, [x19, #0]
    ldr q1, [x19, #16]
    ldr q8, [x23], #16
    ldr q9, [x23], #16
    ldr q10, [x23], #16
    ldr q11, [x23], #16
    rev32 v8.16b, v8.16b
    rev32 v9.16b, v9.16b
    rev32 v10.16b, v10.16b
    rev32 v11.16b, v11.16b
    ldr q6, [x19, #32]
    ldr q7, [x19, #48]
    ldr q14, [x24], #16
    ldr q15, [x24], #16
    ldr q16, [x24], #16
    ldr q17, [x24], #16
    rev32 v14.16b, v14.16b
    rev32 v15.16b, v15.16b
    rev32 v16.16b, v16.16b
    rev32 v17.16b, v17.16b
    ldr q12, [x19, #64]
    ldr q13, [x19, #80]
    ldr q20, [x25], #16
    ldr q21, [x25], #16
    ldr q22, [x25], #16
    ldr q23, [x25], #16
    rev32 v20.16b, v20.16b
    rev32 v21.16b, v21.16b
    rev32 v22.16b, v22.16b
    rev32 v23.16b, v23.16b
    ldr q18, [x19, #96]
    ldr q19, [x19, #112]
    ldr q28, [x3], #16
    add v29.4s, v2.4s, v28.4s
.inst 0x5e282862
.inst 0x5e056082
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v8.4s, v28.4s
.inst 0x5e282928
.inst 0x5e0b6148
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v14.4s, v28.4s
.inst 0x5e2829ee
.inst 0x5e11620e
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v20.4s, v28.4s
.inst 0x5e282ab4
.inst 0x5e1762d4
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v3.4s, v28.4s
.inst 0x5e282883
.inst 0x5e0260a3
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v9.4s, v28.4s
.inst 0x5e282949
.inst 0x5e086169
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v15.4s, v28.4s
.inst 0x5e282a0f
.inst 0x5e0e622f
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v21.4s, v28.4s
.inst 0x5e282ad5
.inst 0x5e1462f5
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v4.4s, v28.4s
.inst 0x5e2828a4
.inst 0x5e036044
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v10.4s, v28.4s
.inst 0x5e28296a
.inst 0x5e09610a
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v16.4s, v28.4s
.inst 0x5e282a30
.inst 0x5e0f61d0
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v22.4s, v28.4s
.inst 0x5e282af6
.inst 0x5e156296
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v5.4s, v28.4s
.inst 0x5e282845
.inst 0x5e046065
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v11.4s, v28.4s
.inst 0x5e28290b
.inst 0x5e0a612b
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v17.4s, v28.4s
.inst 0x5e2829d1
.inst 0x5e1061f1
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v23.4s, v28.4s
.inst 0x5e282a97
.inst 0x5e1662b7
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v2.4s, v28.4s
.inst 0x5e282862
.inst 0x5e056082
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v8.4s, v28.4s
.inst 0x5e282928
.inst 0x5e0b6148
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v14.4s, v28.4s
.inst 0x5e2829ee
.inst 0x5e11620e
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v20.4s, v28.4s
.inst 0x5e282ab4
.inst 0x5e1762d4
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v3.4s, v28.4s
.inst 0x5e282883
.inst 0x5e0260a3
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v9.4s, v28.4s
.inst 0x5e282949
.inst 0x5e086169
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v15.4s, v28.4s
.inst 0x5e282a0f
.inst 0x5e0e622f
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v21.4s, v28.4s
.inst 0x5e282ad5
.inst 0x5e1462f5
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v4.4s, v28.4s
.inst 0x5e2828a4
.inst 0x5e036044
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v10.4s, v28.4s
.inst 0x5e28296a
.inst 0x5e09610a
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v16.4s, v28.4s
.inst 0x5e282a30
.inst 0x5e0f61d0
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v22.4s, v28.4s
.inst 0x5e282af6
.inst 0x5e156296
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v5.4s, v28.4s
.inst 0x5e282845
.inst 0x5e046065
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v11.4s, v28.4s
.inst 0x5e28290b
.inst 0x5e0a612b
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v17.4s, v28.4s
.inst 0x5e2829d1
.inst 0x5e1061f1
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v23.4s, v28.4s
.inst 0x5e282a97
.inst 0x5e1662b7
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v2.4s, v28.4s
.inst 0x5e282862
.inst 0x5e056082
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v8.4s, v28.4s
.inst 0x5e282928
.inst 0x5e0b6148
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v14.4s, v28.4s
.inst 0x5e2829ee
.inst 0x5e11620e
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v20.4s, v28.4s
.inst 0x5e282ab4
.inst 0x5e1762d4
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v3.4s, v28.4s
.inst 0x5e282883
.inst 0x5e0260a3
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v9.4s, v28.4s
.inst 0x5e282949
.inst 0x5e086169
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v15.4s, v28.4s
.inst 0x5e282a0f
.inst 0x5e0e622f
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v21.4s, v28.4s
.inst 0x5e282ad5
.inst 0x5e1462f5
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v4.4s, v28.4s
.inst 0x5e2828a4
.inst 0x5e036044
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v10.4s, v28.4s
.inst 0x5e28296a
.inst 0x5e09610a
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v16.4s, v28.4s
.inst 0x5e282a30
.inst 0x5e0f61d0
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v22.4s, v28.4s
.inst 0x5e282af6
.inst 0x5e156296
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v5.4s, v28.4s
.inst 0x5e282845
.inst 0x5e046065
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v11.4s, v28.4s
.inst 0x5e28290b
.inst 0x5e0a612b
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v17.4s, v28.4s
.inst 0x5e2829d1
.inst 0x5e1061f1
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v23.4s, v28.4s
.inst 0x5e282a97
.inst 0x5e1662b7
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v2.4s, v28.4s
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v8.4s, v28.4s
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v14.4s, v28.4s
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v20.4s, v28.4s
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v3.4s, v28.4s
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v9.4s, v28.4s
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v15.4s, v28.4s
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v21.4s, v28.4s
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v4.4s, v28.4s
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v10.4s, v28.4s
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v16.4s, v28.4s
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v22.4s, v28.4s
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q28, [x3], #16
    add v29.4s, v5.4s, v28.4s
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
    add v29.4s, v11.4s, v28.4s
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
    add v29.4s, v17.4s, v28.4s
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
    add v29.4s, v23.4s, v28.4s
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
    ldr q24, [x19, #0]
    add v0.4s, v0.4s, v24.4s
    ldr q24, [x19, #16]
    add v1.4s, v1.4s, v24.4s
    str q0, [x19, #0]
    str q1, [x19, #16]
    ldr q25, [x19, #32]
    add v6.4s, v6.4s, v25.4s
    ldr q25, [x19, #48]
    add v7.4s, v7.4s, v25.4s
    str q6, [x19, #32]
    str q7, [x19, #48]
    ldr q26, [x19, #64]
    add v12.4s, v12.4s, v26.4s
    ldr q26, [x19, #80]
    add v13.4s, v13.4s, v26.4s
    str q12, [x19, #64]
    str q13, [x19, #80]
    ldr q27, [x19, #96]
    add v18.4s, v18.4s, v27.4s
    ldr q27, [x19, #112]
    add v19.4s, v19.4s, v27.4s
    str q18, [x19, #96]
    str q19, [x19, #112]
    sub x3, x3, #256
    subs x21, x21, #1
    b.ne .Lsha256x4_block
    ldp x21, x22, [sp, #32]
    ldp x19, x20, [sp, #16]
    ldp x23, x24, [sp, #48]
    ldp x25, x26, [sp, #64]
    ldp x29, x30, [sp], #80
    ret

    .p2align 4
.Lsha256x4_k256:
    .word 0x428a2f98
    .word 0x71374491
    .word 0xb5c0fbcf
    .word 0xe9b5dba5
    .word 0x3956c25b
    .word 0x59f111f1
    .word 0x923f82a4
    .word 0xab1c5ed5
    .word 0xd807aa98
    .word 0x12835b01
    .word 0x243185be
    .word 0x550c7dc3
    .word 0x72be5d74
    .word 0x80deb1fe
    .word 0x9bdc06a7
    .word 0xc19bf174
    .word 0xe49b69c1
    .word 0xefbe4786
    .word 0x0fc19dc6
    .word 0x240ca1cc
    .word 0x2de92c6f
    .word 0x4a7484aa
    .word 0x5cb0a9dc
    .word 0x76f988da
    .word 0x983e5152
    .word 0xa831c66d
    .word 0xb00327c8
    .word 0xbf597fc7
    .word 0xc6e00bf3
    .word 0xd5a79147
    .word 0x06ca6351
    .word 0x14292967
    .word 0x27b70a85
    .word 0x2e1b2138
    .word 0x4d2c6dfc
    .word 0x53380d13
    .word 0x650a7354
    .word 0x766a0abb
    .word 0x81c2c92e
    .word 0x92722c85
    .word 0xa2bfe8a1
    .word 0xa81a664b
    .word 0xc24b8b70
    .word 0xc76c51a3
    .word 0xd192e819
    .word 0xd6990624
    .word 0xf40e3585
    .word 0x106aa070
    .word 0x19a4c116
    .word 0x1e376c08
    .word 0x2748774c
    .word 0x34b0bcb5
    .word 0x391c0cb3
    .word 0x4ed8aa4a
    .word 0x5b9cca4f
    .word 0x682e6ff3
    .word 0x748f82ee
    .word 0x78a5636f
    .word 0x84c87814
    .word 0x8cc70208
    .word 0x90befffa
    .word 0xa4506ceb
    .word 0xbef9a3f7
    .word 0xc67178f2
    .word 0x00000000
