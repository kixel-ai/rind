// Copyright (c) Individual contributors.
// SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
2:
    ldr q2, [x1], #16
    ldr q3, [x1], #16
    ldr q4, [x1], #16
    ldr q5, [x1], #16
    rev32 v2.16b, v2.16b
    rev32 v3.16b, v3.16b
    rev32 v4.16b, v4.16b
    rev32 v5.16b, v5.16b
    ldr q0, [x0, #0]
    ldr q1, [x0, #16]
    ldr q8, [x2], #16
    ldr q9, [x2], #16
    ldr q10, [x2], #16
    ldr q11, [x2], #16
    rev32 v8.16b, v8.16b
    rev32 v9.16b, v9.16b
    rev32 v10.16b, v10.16b
    rev32 v11.16b, v11.16b
    ldr q6, [x0, #32]
    ldr q7, [x0, #48]
    ldr q14, [x3], #16
    ldr q15, [x3], #16
    ldr q16, [x3], #16
    ldr q17, [x3], #16
    rev32 v14.16b, v14.16b
    rev32 v15.16b, v15.16b
    rev32 v16.16b, v16.16b
    rev32 v17.16b, v17.16b
    ldr q12, [x0, #64]
    ldr q13, [x0, #80]
    ldr q20, [x4], #16
    ldr q21, [x4], #16
    ldr q22, [x4], #16
    ldr q23, [x4], #16
    rev32 v20.16b, v20.16b
    rev32 v21.16b, v21.16b
    rev32 v22.16b, v22.16b
    rev32 v23.16b, v23.16b
    ldr q18, [x0, #96]
    ldr q19, [x0, #112]
    ldr q28, [x16], #16
    add v29.4s, v2.4s, v28.4s
.inst 0x5e282862
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e056082
    add v29.4s, v8.4s, v28.4s
.inst 0x5e282928
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e0b6148
    add v29.4s, v14.4s, v28.4s
.inst 0x5e2829ee
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e11620e
    add v29.4s, v20.4s, v28.4s
.inst 0x5e282ab4
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1762d4
    ldr q28, [x16], #16
    add v29.4s, v3.4s, v28.4s
.inst 0x5e282883
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e0260a3
    add v29.4s, v9.4s, v28.4s
.inst 0x5e282949
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e086169
    add v29.4s, v15.4s, v28.4s
.inst 0x5e282a0f
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e0e622f
    add v29.4s, v21.4s, v28.4s
.inst 0x5e282ad5
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1462f5
    ldr q28, [x16], #16
    add v29.4s, v4.4s, v28.4s
.inst 0x5e2828a4
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e036044
    add v29.4s, v10.4s, v28.4s
.inst 0x5e28296a
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e09610a
    add v29.4s, v16.4s, v28.4s
.inst 0x5e282a30
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e0f61d0
    add v29.4s, v22.4s, v28.4s
.inst 0x5e282af6
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e156296
    ldr q28, [x16], #16
    add v29.4s, v5.4s, v28.4s
.inst 0x5e282845
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e046065
    add v29.4s, v11.4s, v28.4s
.inst 0x5e28290b
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e0a612b
    add v29.4s, v17.4s, v28.4s
.inst 0x5e2829d1
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e1061f1
    add v29.4s, v23.4s, v28.4s
.inst 0x5e282a97
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1662b7
    ldr q28, [x16], #16
    add v29.4s, v2.4s, v28.4s
.inst 0x5e282862
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e056082
    add v29.4s, v8.4s, v28.4s
.inst 0x5e282928
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e0b6148
    add v29.4s, v14.4s, v28.4s
.inst 0x5e2829ee
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e11620e
    add v29.4s, v20.4s, v28.4s
.inst 0x5e282ab4
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1762d4
    ldr q28, [x16], #16
    add v29.4s, v3.4s, v28.4s
.inst 0x5e282883
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e0260a3
    add v29.4s, v9.4s, v28.4s
.inst 0x5e282949
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e086169
    add v29.4s, v15.4s, v28.4s
.inst 0x5e282a0f
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e0e622f
    add v29.4s, v21.4s, v28.4s
.inst 0x5e282ad5
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1462f5
    ldr q28, [x16], #16
    add v29.4s, v4.4s, v28.4s
.inst 0x5e2828a4
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e036044
    add v29.4s, v10.4s, v28.4s
.inst 0x5e28296a
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e09610a
    add v29.4s, v16.4s, v28.4s
.inst 0x5e282a30
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e0f61d0
    add v29.4s, v22.4s, v28.4s
.inst 0x5e282af6
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e156296
    ldr q28, [x16], #16
    add v29.4s, v5.4s, v28.4s
.inst 0x5e282845
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e046065
    add v29.4s, v11.4s, v28.4s
.inst 0x5e28290b
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e0a612b
    add v29.4s, v17.4s, v28.4s
.inst 0x5e2829d1
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e1061f1
    add v29.4s, v23.4s, v28.4s
.inst 0x5e282a97
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1662b7
    ldr q28, [x16], #16
    add v29.4s, v2.4s, v28.4s
.inst 0x5e282862
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e056082
    add v29.4s, v8.4s, v28.4s
.inst 0x5e282928
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e0b6148
    add v29.4s, v14.4s, v28.4s
.inst 0x5e2829ee
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e11620e
    add v29.4s, v20.4s, v28.4s
.inst 0x5e282ab4
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1762d4
    ldr q28, [x16], #16
    add v29.4s, v3.4s, v28.4s
.inst 0x5e282883
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e0260a3
    add v29.4s, v9.4s, v28.4s
.inst 0x5e282949
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e086169
    add v29.4s, v15.4s, v28.4s
.inst 0x5e282a0f
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e0e622f
    add v29.4s, v21.4s, v28.4s
.inst 0x5e282ad5
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1462f5
    ldr q28, [x16], #16
    add v29.4s, v4.4s, v28.4s
.inst 0x5e2828a4
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e036044
    add v29.4s, v10.4s, v28.4s
.inst 0x5e28296a
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e09610a
    add v29.4s, v16.4s, v28.4s
.inst 0x5e282a30
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e0f61d0
    add v29.4s, v22.4s, v28.4s
.inst 0x5e282af6
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e156296
    ldr q28, [x16], #16
    add v29.4s, v5.4s, v28.4s
.inst 0x5e282845
    orr v24.16b, v0.16b, v0.16b
.inst 0x5e1d4020
.inst 0x5e1d5301
.inst 0x5e046065
    add v29.4s, v11.4s, v28.4s
.inst 0x5e28290b
    orr v25.16b, v6.16b, v6.16b
.inst 0x5e1d40e6
.inst 0x5e1d5327
.inst 0x5e0a612b
    add v29.4s, v17.4s, v28.4s
.inst 0x5e2829d1
    orr v26.16b, v12.16b, v12.16b
.inst 0x5e1d41ac
.inst 0x5e1d534d
.inst 0x5e1061f1
    add v29.4s, v23.4s, v28.4s
.inst 0x5e282a97
    orr v27.16b, v18.16b, v18.16b
.inst 0x5e1d4272
.inst 0x5e1d5373
.inst 0x5e1662b7
    ldr q28, [x16], #16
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
    ldr q28, [x16], #16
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
    ldr q28, [x16], #16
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
    ldr q28, [x16], #16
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
    ldr q24, [x0, #0]
    add v0.4s, v0.4s, v24.4s
    ldr q24, [x0, #16]
    add v1.4s, v1.4s, v24.4s
    str q0, [x0, #0]
    str q1, [x0, #16]
    ldr q25, [x0, #32]
    add v6.4s, v6.4s, v25.4s
    ldr q25, [x0, #48]
    add v7.4s, v7.4s, v25.4s
    str q6, [x0, #32]
    str q7, [x0, #48]
    ldr q26, [x0, #64]
    add v12.4s, v12.4s, v26.4s
    ldr q26, [x0, #80]
    add v13.4s, v13.4s, v26.4s
    str q12, [x0, #64]
    str q13, [x0, #80]
    ldr q27, [x0, #96]
    add v18.4s, v18.4s, v27.4s
    ldr q27, [x0, #112]
    add v19.4s, v19.4s, v27.4s
    str q18, [x0, #96]
    str q19, [x0, #112]
    sub x16, x16, #256
    sub x5, x5, #1
    cbnz x5, 2b
    ldp d14, d15, [sp, #48]
    ldp d12, d13, [sp, #32]
    ldp d10, d11, [sp, #16]
    ldp d8, d9, [sp], #64
    ret
