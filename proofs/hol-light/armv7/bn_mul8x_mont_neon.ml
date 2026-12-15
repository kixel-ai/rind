(*
 * Copyright 2007-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
needs "armv7/lib.ml";;
needs "armv7/montgomery.ml";;
needs "armv7/bn_mul_mont_nohw.ml";;

(* The A32 bytes of aws-lc's bn_mul8x_mont_neon, as extracted from rind's
   armv7-unknown-linux-gnueabihf release build. *)
let bn_mul8x_mont_neon_mc = define_assert_word_list "bn_mul8x_mont_neon_mc"
  (term_of_bytes (load_file "armv7/bn_mul8x_mont_neon.bin"))
[
  0xe1a0c00d; (* 0x000: mov ip, sp *)
  0xe92d0ff0; (* 0x004: push {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xed2d8b10; (* 0x008: vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe89c0030; (* 0x00c: ldm ip, {r4, r5} *)
  0xe1a0c00d; (* 0x010: mov ip, sp *)
  0xe3550008; (* 0x014: cmp r5, #8 *)
  0x8a00005c; (* 0x018: bhi 0x190 *)

  0xf4e2c83d; (* 0x01c: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3088118; (* 0x020: veor d8, d8, d8 *)
  0xe04d7205; (* 0x024: sub r7, sp, r5, lsl #4 *)
  0xf421028d; (* 0x028: vld1.32 {d0, d1, d2, d3}, [r1]! *)
  0xe3c7703f; (* 0x02c: bic r7, r7, #63 *)
  0xf4e4e83f; (* 0x030: vld1.32 {d30[0]}, [r4:32] *)
  0xe1a0d007; (* 0x034: mov sp, r7 *)
  0xf3f6c188; (* 0x038: vzip.16 d28, d8 *)
  0xf3accac0; (* 0x03c: vmull.u32 q6, d28, d0[0] *)
  0xf3aceae0; (* 0x040: vmull.u32 q7, d28, d0[1] *)
  0xf3ec0ac1; (* 0x044: vmull.u32 q8, d28, d1[0] *)
  0xf2d0d59d; (* 0x048: vshl.i64 d29, d13, #16 *)
  0xf3ec2ae1; (* 0x04c: vmull.u32 q9, d28, d1[1] *)
  0xf27dd88c; (* 0x050: vadd.i64 d29, d29, d12 *)
  0xf3088118; (* 0x054: veor d8, d8, d8 *)
  0xf26dd9be; (* 0x058: vmul.i32 d29, d29, d30 *)
  0xf3ec4ac2; (* 0x05c: vmull.u32 q10, d28, d2[0] *)
  0xf423428d; (* 0x060: vld1.32 {d4, d5, d6, d7}, [r3]! *)
  0xf3ec6ae2; (* 0x064: vmull.u32 q11, d28, d2[1] *)
  0xf3ec8ac3; (* 0x068: vmull.u32 q12, d28, d3[0] *)
  0xf3f6d188; (* 0x06c: vzip.16 d29, d8 *)
  0xf3ecaae3; (* 0x070: vmull.u32 q13, d28, d3[1] *)
  0xf3adc2c4; (* 0x074: vmlal.u32 q6, d29, d4[0] *)
  0xe2459001; (* 0x078: sub r9, r5, #1 *)
  0xf3ade2e4; (* 0x07c: vmlal.u32 q7, d29, d4[1] *)
  0xf3ed02c5; (* 0x080: vmlal.u32 q8, d29, d5[0] *)
  0xf3ed22e5; (* 0x084: vmlal.u32 q9, d29, d5[1] *)
  0xf3ed42c6; (* 0x088: vmlal.u32 q10, d29, d6[0] *)
  0xf22ca15c; (* 0x08c: vorr q5, q6, q6 *)
  0xf3ed62e6; (* 0x090: vmlal.u32 q11, d29, d6[1] *)
  0xf22ec15e; (* 0x094: vorr q6, q7, q7 *)
  0xf3ed82c7; (* 0x098: vmlal.u32 q12, d29, d7[0] *)
  0xf220e1f0; (* 0x09c: vorr q7, q8, q8 *)
  0xf3eda2e7; (* 0x0a0: vmlal.u32 q13, d29, d7[1] *)
  0xf26201f2; (* 0x0a4: vorr q8, q9, q9 *)
  0xf26421f4; (* 0x0a8: vorr q9, q10, q10 *)
  0xf3b0a09a; (* 0x0ac: vshr.u64 d10, d10, #16 *)
  0xf26641f6; (* 0x0b0: vorr q10, q11, q11 *)
  0xf26861f8; (* 0x0b4: vorr q11, q12, q12 *)
  0xf23aa80b; (* 0x0b8: vadd.i64 d10, d10, d11 *)
  0xf26a81fa; (* 0x0bc: vorr q12, q13, q13 *)
  0xf34aa1fa; (* 0x0c0: veor q13, q13, q13 *)
  0xf3b0a09a; (* 0x0c4: vshr.u64 d10, d10, #16 *)
  0xea000000; (* 0x0c8: b 0xd0 *)
  0xe320f000; (* 0x0cc: nop *)

  0xf4e2c83d; (* 0x0d0: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3088118; (* 0x0d4: veor d8, d8, d8 *)
  0xf3f6c188; (* 0x0d8: vzip.16 d28, d8 *)
  0xf23cc80a; (* 0x0dc: vadd.i64 d12, d12, d10 *)
  0xf3acc2c0; (* 0x0e0: vmlal.u32 q6, d28, d0[0] *)
  0xf3ace2e0; (* 0x0e4: vmlal.u32 q7, d28, d0[1] *)
  0xf3ec02c1; (* 0x0e8: vmlal.u32 q8, d28, d1[0] *)
  0xf2d0d59d; (* 0x0ec: vshl.i64 d29, d13, #16 *)
  0xf3ec22e1; (* 0x0f0: vmlal.u32 q9, d28, d1[1] *)
  0xf27dd88c; (* 0x0f4: vadd.i64 d29, d29, d12 *)
  0xf3088118; (* 0x0f8: veor d8, d8, d8 *)
  0xe2599001; (* 0x0fc: subs r9, r9, #1 *)
  0xf26dd9be; (* 0x100: vmul.i32 d29, d29, d30 *)
  0xf3ec42c2; (* 0x104: vmlal.u32 q10, d28, d2[0] *)
  0xf3ec62e2; (* 0x108: vmlal.u32 q11, d28, d2[1] *)
  0xf3ec82c3; (* 0x10c: vmlal.u32 q12, d28, d3[0] *)
  0xf3f6d188; (* 0x110: vzip.16 d29, d8 *)
  0xf3eca2e3; (* 0x114: vmlal.u32 q13, d28, d3[1] *)
  0xf3adc2c4; (* 0x118: vmlal.u32 q6, d29, d4[0] *)
  0xf3ade2e4; (* 0x11c: vmlal.u32 q7, d29, d4[1] *)
  0xf3ed02c5; (* 0x120: vmlal.u32 q8, d29, d5[0] *)
  0xf3ed22e5; (* 0x124: vmlal.u32 q9, d29, d5[1] *)
  0xf3ed42c6; (* 0x128: vmlal.u32 q10, d29, d6[0] *)
  0xf22ca15c; (* 0x12c: vorr q5, q6, q6 *)
  0xf3ed62e6; (* 0x130: vmlal.u32 q11, d29, d6[1] *)
  0xf22ec15e; (* 0x134: vorr q6, q7, q7 *)
  0xf3ed82c7; (* 0x138: vmlal.u32 q12, d29, d7[0] *)
  0xf220e1f0; (* 0x13c: vorr q7, q8, q8 *)
  0xf3eda2e7; (* 0x140: vmlal.u32 q13, d29, d7[1] *)
  0xf26201f2; (* 0x144: vorr q8, q9, q9 *)
  0xf26421f4; (* 0x148: vorr q9, q10, q10 *)
  0xf3b0a09a; (* 0x14c: vshr.u64 d10, d10, #16 *)
  0xf26641f6; (* 0x150: vorr q10, q11, q11 *)
  0xf26861f8; (* 0x154: vorr q11, q12, q12 *)
  0xf23aa80b; (* 0x158: vadd.i64 d10, d10, d11 *)
  0xf26a81fa; (* 0x15c: vorr q12, q13, q13 *)
  0xf34aa1fa; (* 0x160: veor q13, q13, q13 *)
  0xf3b0a09a; (* 0x164: vshr.u64 d10, d10, #16 *)
  0x1affffd8; (* 0x168: bne 0xd0 *)

  0xf23cc80a; (* 0x16c: vadd.i64 d12, d12, d10 *)
  0xe1a0700d; (* 0x170: mov r7, sp *)
  0xf3b0a09c; (* 0x174: vshr.u64 d10, d12, #16 *)
  0xe1a08005; (* 0x178: mov r8, r5 *)
  0xf23dd80a; (* 0x17c: vadd.i64 d13, d13, d10 *)
  0xe28d6060; (* 0x180: add r6, sp, #96 *)
  0xf3b0a09d; (* 0x184: vshr.u64 d10, d13, #16 *)
  0xf3b6c18d; (* 0x188: vzip.16 d12, d13 *)
  0xea0001eb; (* 0x18c: b 0x940 *)

  0xf30cc15c; (* 0x190: veor q6, q6, q6 *)
  0xe24d7080; (* 0x194: sub r7, sp, #128 *)
  0xf30ee15e; (* 0x198: veor q7, q7, q7 *)
  0xe0477205; (* 0x19c: sub r7, r7, r5, lsl #4 *)
  0xf34001f0; (* 0x1a0: veor q8, q8, q8 *)
  0xe3c7703f; (* 0x1a4: bic r7, r7, #63 *)
  0xf34221f2; (* 0x1a8: veor q9, q9, q9 *)
  0xe1a0d007; (* 0x1ac: mov sp, r7 *)
  0xf34441f4; (* 0x1b0: veor q10, q10, q10 *)
  0xe2877c01; (* 0x1b4: add r7, r7, #256 *)
  0xf34661f6; (* 0x1b8: veor q11, q11, q11 *)
  0xe2458008; (* 0x1bc: sub r8, r5, #8 *)
  0xf34881f8; (* 0x1c0: veor q12, q12, q12 *)
  0xf34aa1fa; (* 0x1c4: veor q13, q13, q13 *)

  0xf407c2fd; (* 0x1c8: vst1.64 {d12, d13, d14, d15}, [r7:256]! *)
  0xe2588008; (* 0x1cc: subs r8, r8, #8 *)
  0xf44702fd; (* 0x1d0: vst1.64 {d16, d17, d18, d19}, [r7:256]! *)
  0xf44742fd; (* 0x1d4: vst1.64 {d20, d21, d22, d23}, [r7:256]! *)
  0xf44782fd; (* 0x1d8: vst1.64 {d24, d25, d26, d27}, [r7:256]! *)
  0x1afffff9; (* 0x1dc: bne 0x1c8 *)

  0xe28d6c01; (* 0x1e0: add r6, sp, #256 *)
  0xf421028d; (* 0x1e4: vld1.32 {d0, d1, d2, d3}, [r1]! *)
  0xe28da008; (* 0x1e8: add r10, sp, #8 *)
  0xf4e4e83f; (* 0x1ec: vld1.32 {d30[0]}, [r4:32] *)
  0xe1a09005; (* 0x1f0: mov r9, r5 *)
  0xea000001; (* 0x1f4: b 0x200 *)
  0xe320f000; (* 0x1f8: nop *)
  0xe320f000; (* 0x1fc: nop *)

  0xf4e2c83d; (* 0x200: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3088118; (* 0x204: veor d8, d8, d8 *)
  0xf3f6c188; (* 0x208: vzip.16 d28, d8 *)
  0xe28d7080; (* 0x20c: add r7, sp, #128 *)
  0xf423428d; (* 0x210: vld1.32 {d4, d5, d6, d7}, [r3]! *)
  0xf3acc2c0; (* 0x214: vmlal.u32 q6, d28, d0[0] *)
  0xf3ace2e0; (* 0x218: vmlal.u32 q7, d28, d0[1] *)
  0xf3088118; (* 0x21c: veor d8, d8, d8 *)
  0xf3ec02c1; (* 0x220: vmlal.u32 q8, d28, d1[0] *)
  0xf2d0d59d; (* 0x224: vshl.i64 d29, d13, #16 *)
  0xf3ec22e1; (* 0x228: vmlal.u32 q9, d28, d1[1] *)
  0xf27dd88c; (* 0x22c: vadd.i64 d29, d29, d12 *)
  0xf3ec42c2; (* 0x230: vmlal.u32 q10, d28, d2[0] *)
  0xf26dd9be; (* 0x234: vmul.i32 d29, d29, d30 *)
  0xf3ec62e2; (* 0x238: vmlal.u32 q11, d28, d2[1] *)
  0xf44dc79f; (* 0x23c: vst1.32 {d28}, [sp:64] *)
  0xf3ec82c3; (* 0x240: vmlal.u32 q12, d28, d3[0] *)
  0xf3f6d188; (* 0x244: vzip.16 d29, d8 *)
  0xf3eca2e3; (* 0x248: vmlal.u32 q13, d28, d3[1] *)
  0xf4e2c83d; (* 0x24c: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3adc2c4; (* 0x250: vmlal.u32 q6, d29, d4[0] *)
  0xf30aa11a; (* 0x254: veor d10, d10, d10 *)
  0xf3ade2e4; (* 0x258: vmlal.u32 q7, d29, d4[1] *)
  0xf3f6c18a; (* 0x25c: vzip.16 d28, d10 *)
  0xf3ed02c5; (* 0x260: vmlal.u32 q8, d29, d5[0] *)
  0xf3b0c09c; (* 0x264: vshr.u64 d12, d12, #16 *)
  0xf3ed22e5; (* 0x268: vmlal.u32 q9, d29, d5[1] *)
  0xf3ed42c6; (* 0x26c: vmlal.u32 q10, d29, d6[0] *)
  0xf23cc80d; (* 0x270: vadd.i64 d12, d12, d13 *)
  0xf3ed62e6; (* 0x274: vmlal.u32 q11, d29, d6[1] *)
  0xf3b0c09c; (* 0x278: vshr.u64 d12, d12, #16 *)
  0xf3ed82c7; (* 0x27c: vmlal.u32 q12, d29, d7[0] *)
  0xf3eda2e7; (* 0x280: vmlal.u32 q13, d29, d7[1] *)
  0xf23ee80c; (* 0x284: vadd.i64 d14, d14, d12 *)
  0xf44ad79d; (* 0x288: vst1.32 {d29}, [r10:64]! *)
  0xf3ace2c0; (* 0x28c: vmlal.u32 q7, d28, d0[0] *)
  0xf426caed; (* 0x290: vld1.64 {d12, d13}, [r6:128]! *)
  0xf3ec02e0; (* 0x294: vmlal.u32 q8, d28, d0[1] *)
  0xf3088118; (* 0x298: veor d8, d8, d8 *)
  0xf3ec22c1; (* 0x29c: vmlal.u32 q9, d28, d1[0] *)
  0xf2d0d59f; (* 0x2a0: vshl.i64 d29, d15, #16 *)
  0xf3ec42e1; (* 0x2a4: vmlal.u32 q10, d28, d1[1] *)
  0xf27dd88e; (* 0x2a8: vadd.i64 d29, d29, d14 *)
  0xf3ec62c2; (* 0x2ac: vmlal.u32 q11, d28, d2[0] *)
  0xf26dd9be; (* 0x2b0: vmul.i32 d29, d29, d30 *)
  0xf3ec82e2; (* 0x2b4: vmlal.u32 q12, d28, d2[1] *)
  0xf44ac79d; (* 0x2b8: vst1.32 {d28}, [r10:64]! *)
  0xf3eca2c3; (* 0x2bc: vmlal.u32 q13, d28, d3[0] *)
  0xf3f6d188; (* 0x2c0: vzip.16 d29, d8 *)
  0xf3acc2e3; (* 0x2c4: vmlal.u32 q6, d28, d3[1] *)
  0xf4e2c83d; (* 0x2c8: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3ade2c4; (* 0x2cc: vmlal.u32 q7, d29, d4[0] *)
  0xf30aa11a; (* 0x2d0: veor d10, d10, d10 *)
  0xf3ed02e4; (* 0x2d4: vmlal.u32 q8, d29, d4[1] *)
  0xf3f6c18a; (* 0x2d8: vzip.16 d28, d10 *)
  0xf3ed22c5; (* 0x2dc: vmlal.u32 q9, d29, d5[0] *)
  0xf3b0e09e; (* 0x2e0: vshr.u64 d14, d14, #16 *)
  0xf3ed42e5; (* 0x2e4: vmlal.u32 q10, d29, d5[1] *)
  0xf3ed62c6; (* 0x2e8: vmlal.u32 q11, d29, d6[0] *)
  0xf23ee80f; (* 0x2ec: vadd.i64 d14, d14, d15 *)
  0xf3ed82e6; (* 0x2f0: vmlal.u32 q12, d29, d6[1] *)
  0xf3b0e09e; (* 0x2f4: vshr.u64 d14, d14, #16 *)
  0xf3eda2c7; (* 0x2f8: vmlal.u32 q13, d29, d7[0] *)
  0xf3adc2e7; (* 0x2fc: vmlal.u32 q6, d29, d7[1] *)
  0xf270088e; (* 0x300: vadd.i64 d16, d16, d14 *)
  0xf44ad79d; (* 0x304: vst1.32 {d29}, [r10:64]! *)
  0xf3ec02c0; (* 0x308: vmlal.u32 q8, d28, d0[0] *)
  0xf426eaed; (* 0x30c: vld1.64 {d14, d15}, [r6:128]! *)
  0xf3ec22e0; (* 0x310: vmlal.u32 q9, d28, d0[1] *)
  0xf3088118; (* 0x314: veor d8, d8, d8 *)
  0xf3ec42c1; (* 0x318: vmlal.u32 q10, d28, d1[0] *)
  0xf2d0d5b1; (* 0x31c: vshl.i64 d29, d17, #16 *)
  0xf3ec62e1; (* 0x320: vmlal.u32 q11, d28, d1[1] *)
  0xf27dd8a0; (* 0x324: vadd.i64 d29, d29, d16 *)
  0xf3ec82c2; (* 0x328: vmlal.u32 q12, d28, d2[0] *)
  0xf26dd9be; (* 0x32c: vmul.i32 d29, d29, d30 *)
  0xf3eca2e2; (* 0x330: vmlal.u32 q13, d28, d2[1] *)
  0xf44ac79d; (* 0x334: vst1.32 {d28}, [r10:64]! *)
  0xf3acc2c3; (* 0x338: vmlal.u32 q6, d28, d3[0] *)
  0xf3f6d188; (* 0x33c: vzip.16 d29, d8 *)
  0xf3ace2e3; (* 0x340: vmlal.u32 q7, d28, d3[1] *)
  0xf4e2c83d; (* 0x344: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3ed02c4; (* 0x348: vmlal.u32 q8, d29, d4[0] *)
  0xf30aa11a; (* 0x34c: veor d10, d10, d10 *)
  0xf3ed22e4; (* 0x350: vmlal.u32 q9, d29, d4[1] *)
  0xf3f6c18a; (* 0x354: vzip.16 d28, d10 *)
  0xf3ed42c5; (* 0x358: vmlal.u32 q10, d29, d5[0] *)
  0xf3f000b0; (* 0x35c: vshr.u64 d16, d16, #16 *)
  0xf3ed62e5; (* 0x360: vmlal.u32 q11, d29, d5[1] *)
  0xf3ed82c6; (* 0x364: vmlal.u32 q12, d29, d6[0] *)
  0xf27008a1; (* 0x368: vadd.i64 d16, d16, d17 *)
  0xf3eda2e6; (* 0x36c: vmlal.u32 q13, d29, d6[1] *)
  0xf3f000b0; (* 0x370: vshr.u64 d16, d16, #16 *)
  0xf3adc2c7; (* 0x374: vmlal.u32 q6, d29, d7[0] *)
  0xf3ade2e7; (* 0x378: vmlal.u32 q7, d29, d7[1] *)
  0xf27228a0; (* 0x37c: vadd.i64 d18, d18, d16 *)
  0xf44ad79d; (* 0x380: vst1.32 {d29}, [r10:64]! *)
  0xf3ec22c0; (* 0x384: vmlal.u32 q9, d28, d0[0] *)
  0xf4660aed; (* 0x388: vld1.64 {d16, d17}, [r6:128]! *)
  0xf3ec42e0; (* 0x38c: vmlal.u32 q10, d28, d0[1] *)
  0xf3088118; (* 0x390: veor d8, d8, d8 *)
  0xf3ec62c1; (* 0x394: vmlal.u32 q11, d28, d1[0] *)
  0xf2d0d5b3; (* 0x398: vshl.i64 d29, d19, #16 *)
  0xf3ec82e1; (* 0x39c: vmlal.u32 q12, d28, d1[1] *)
  0xf27dd8a2; (* 0x3a0: vadd.i64 d29, d29, d18 *)
  0xf3eca2c2; (* 0x3a4: vmlal.u32 q13, d28, d2[0] *)
  0xf26dd9be; (* 0x3a8: vmul.i32 d29, d29, d30 *)
  0xf3acc2e2; (* 0x3ac: vmlal.u32 q6, d28, d2[1] *)
  0xf44ac79d; (* 0x3b0: vst1.32 {d28}, [r10:64]! *)
  0xf3ace2c3; (* 0x3b4: vmlal.u32 q7, d28, d3[0] *)
  0xf3f6d188; (* 0x3b8: vzip.16 d29, d8 *)
  0xf3ec02e3; (* 0x3bc: vmlal.u32 q8, d28, d3[1] *)
  0xf4e2c83d; (* 0x3c0: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3ed22c4; (* 0x3c4: vmlal.u32 q9, d29, d4[0] *)
  0xf30aa11a; (* 0x3c8: veor d10, d10, d10 *)
  0xf3ed42e4; (* 0x3cc: vmlal.u32 q10, d29, d4[1] *)
  0xf3f6c18a; (* 0x3d0: vzip.16 d28, d10 *)
  0xf3ed62c5; (* 0x3d4: vmlal.u32 q11, d29, d5[0] *)
  0xf3f020b2; (* 0x3d8: vshr.u64 d18, d18, #16 *)
  0xf3ed82e5; (* 0x3dc: vmlal.u32 q12, d29, d5[1] *)
  0xf3eda2c6; (* 0x3e0: vmlal.u32 q13, d29, d6[0] *)
  0xf27228a3; (* 0x3e4: vadd.i64 d18, d18, d19 *)
  0xf3adc2e6; (* 0x3e8: vmlal.u32 q6, d29, d6[1] *)
  0xf3f020b2; (* 0x3ec: vshr.u64 d18, d18, #16 *)
  0xf3ade2c7; (* 0x3f0: vmlal.u32 q7, d29, d7[0] *)
  0xf3ed02e7; (* 0x3f4: vmlal.u32 q8, d29, d7[1] *)
  0xf27448a2; (* 0x3f8: vadd.i64 d20, d20, d18 *)
  0xf44ad79d; (* 0x3fc: vst1.32 {d29}, [r10:64]! *)
  0xf3ec42c0; (* 0x400: vmlal.u32 q10, d28, d0[0] *)
  0xf4662aed; (* 0x404: vld1.64 {d18, d19}, [r6:128]! *)
  0xf3ec62e0; (* 0x408: vmlal.u32 q11, d28, d0[1] *)
  0xf3088118; (* 0x40c: veor d8, d8, d8 *)
  0xf3ec82c1; (* 0x410: vmlal.u32 q12, d28, d1[0] *)
  0xf2d0d5b5; (* 0x414: vshl.i64 d29, d21, #16 *)
  0xf3eca2e1; (* 0x418: vmlal.u32 q13, d28, d1[1] *)
  0xf27dd8a4; (* 0x41c: vadd.i64 d29, d29, d20 *)
  0xf3acc2c2; (* 0x420: vmlal.u32 q6, d28, d2[0] *)
  0xf26dd9be; (* 0x424: vmul.i32 d29, d29, d30 *)
  0xf3ace2e2; (* 0x428: vmlal.u32 q7, d28, d2[1] *)
  0xf44ac79d; (* 0x42c: vst1.32 {d28}, [r10:64]! *)
  0xf3ec02c3; (* 0x430: vmlal.u32 q8, d28, d3[0] *)
  0xf3f6d188; (* 0x434: vzip.16 d29, d8 *)
  0xf3ec22e3; (* 0x438: vmlal.u32 q9, d28, d3[1] *)
  0xf4e2c83d; (* 0x43c: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3ed42c4; (* 0x440: vmlal.u32 q10, d29, d4[0] *)
  0xf30aa11a; (* 0x444: veor d10, d10, d10 *)
  0xf3ed62e4; (* 0x448: vmlal.u32 q11, d29, d4[1] *)
  0xf3f6c18a; (* 0x44c: vzip.16 d28, d10 *)
  0xf3ed82c5; (* 0x450: vmlal.u32 q12, d29, d5[0] *)
  0xf3f040b4; (* 0x454: vshr.u64 d20, d20, #16 *)
  0xf3eda2e5; (* 0x458: vmlal.u32 q13, d29, d5[1] *)
  0xf3adc2c6; (* 0x45c: vmlal.u32 q6, d29, d6[0] *)
  0xf27448a5; (* 0x460: vadd.i64 d20, d20, d21 *)
  0xf3ade2e6; (* 0x464: vmlal.u32 q7, d29, d6[1] *)
  0xf3f040b4; (* 0x468: vshr.u64 d20, d20, #16 *)
  0xf3ed02c7; (* 0x46c: vmlal.u32 q8, d29, d7[0] *)
  0xf3ed22e7; (* 0x470: vmlal.u32 q9, d29, d7[1] *)
  0xf27668a4; (* 0x474: vadd.i64 d22, d22, d20 *)
  0xf44ad79d; (* 0x478: vst1.32 {d29}, [r10:64]! *)
  0xf3ec62c0; (* 0x47c: vmlal.u32 q11, d28, d0[0] *)
  0xf4664aed; (* 0x480: vld1.64 {d20, d21}, [r6:128]! *)
  0xf3ec82e0; (* 0x484: vmlal.u32 q12, d28, d0[1] *)
  0xf3088118; (* 0x488: veor d8, d8, d8 *)
  0xf3eca2c1; (* 0x48c: vmlal.u32 q13, d28, d1[0] *)
  0xf2d0d5b7; (* 0x490: vshl.i64 d29, d23, #16 *)
  0xf3acc2e1; (* 0x494: vmlal.u32 q6, d28, d1[1] *)
  0xf27dd8a6; (* 0x498: vadd.i64 d29, d29, d22 *)
  0xf3ace2c2; (* 0x49c: vmlal.u32 q7, d28, d2[0] *)
  0xf26dd9be; (* 0x4a0: vmul.i32 d29, d29, d30 *)
  0xf3ec02e2; (* 0x4a4: vmlal.u32 q8, d28, d2[1] *)
  0xf44ac79d; (* 0x4a8: vst1.32 {d28}, [r10:64]! *)
  0xf3ec22c3; (* 0x4ac: vmlal.u32 q9, d28, d3[0] *)
  0xf3f6d188; (* 0x4b0: vzip.16 d29, d8 *)
  0xf3ec42e3; (* 0x4b4: vmlal.u32 q10, d28, d3[1] *)
  0xf4e2c83d; (* 0x4b8: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3ed62c4; (* 0x4bc: vmlal.u32 q11, d29, d4[0] *)
  0xf30aa11a; (* 0x4c0: veor d10, d10, d10 *)
  0xf3ed82e4; (* 0x4c4: vmlal.u32 q12, d29, d4[1] *)
  0xf3f6c18a; (* 0x4c8: vzip.16 d28, d10 *)
  0xf3eda2c5; (* 0x4cc: vmlal.u32 q13, d29, d5[0] *)
  0xf3f060b6; (* 0x4d0: vshr.u64 d22, d22, #16 *)
  0xf3adc2e5; (* 0x4d4: vmlal.u32 q6, d29, d5[1] *)
  0xf3ade2c6; (* 0x4d8: vmlal.u32 q7, d29, d6[0] *)
  0xf27668a7; (* 0x4dc: vadd.i64 d22, d22, d23 *)
  0xf3ed02e6; (* 0x4e0: vmlal.u32 q8, d29, d6[1] *)
  0xf3f060b6; (* 0x4e4: vshr.u64 d22, d22, #16 *)
  0xf3ed22c7; (* 0x4e8: vmlal.u32 q9, d29, d7[0] *)
  0xf3ed42e7; (* 0x4ec: vmlal.u32 q10, d29, d7[1] *)
  0xf27888a6; (* 0x4f0: vadd.i64 d24, d24, d22 *)
  0xf44ad79d; (* 0x4f4: vst1.32 {d29}, [r10:64]! *)
  0xf3ec82c0; (* 0x4f8: vmlal.u32 q12, d28, d0[0] *)
  0xf4666aed; (* 0x4fc: vld1.64 {d22, d23}, [r6:128]! *)
  0xf3eca2e0; (* 0x500: vmlal.u32 q13, d28, d0[1] *)
  0xf3088118; (* 0x504: veor d8, d8, d8 *)
  0xf3acc2c1; (* 0x508: vmlal.u32 q6, d28, d1[0] *)
  0xf2d0d5b9; (* 0x50c: vshl.i64 d29, d25, #16 *)
  0xf3ace2e1; (* 0x510: vmlal.u32 q7, d28, d1[1] *)
  0xf27dd8a8; (* 0x514: vadd.i64 d29, d29, d24 *)
  0xf3ec02c2; (* 0x518: vmlal.u32 q8, d28, d2[0] *)
  0xf26dd9be; (* 0x51c: vmul.i32 d29, d29, d30 *)
  0xf3ec22e2; (* 0x520: vmlal.u32 q9, d28, d2[1] *)
  0xf44ac79d; (* 0x524: vst1.32 {d28}, [r10:64]! *)
  0xf3ec42c3; (* 0x528: vmlal.u32 q10, d28, d3[0] *)
  0xf3f6d188; (* 0x52c: vzip.16 d29, d8 *)
  0xf3ec62e3; (* 0x530: vmlal.u32 q11, d28, d3[1] *)
  0xf4e2c83d; (* 0x534: vld1.32 {d28[0]}, [r2:32]! *)
  0xf3ed82c4; (* 0x538: vmlal.u32 q12, d29, d4[0] *)
  0xf30aa11a; (* 0x53c: veor d10, d10, d10 *)
  0xf3eda2e4; (* 0x540: vmlal.u32 q13, d29, d4[1] *)
  0xf3f6c18a; (* 0x544: vzip.16 d28, d10 *)
  0xf3adc2c5; (* 0x548: vmlal.u32 q6, d29, d5[0] *)
  0xf3f080b8; (* 0x54c: vshr.u64 d24, d24, #16 *)
  0xf3ade2e5; (* 0x550: vmlal.u32 q7, d29, d5[1] *)
  0xf3ed02c6; (* 0x554: vmlal.u32 q8, d29, d6[0] *)
  0xf27888a9; (* 0x558: vadd.i64 d24, d24, d25 *)
  0xf3ed22e6; (* 0x55c: vmlal.u32 q9, d29, d6[1] *)
  0xf3f080b8; (* 0x560: vshr.u64 d24, d24, #16 *)
  0xf3ed42c7; (* 0x564: vmlal.u32 q10, d29, d7[0] *)
  0xf3ed62e7; (* 0x568: vmlal.u32 q11, d29, d7[1] *)
  0xf27aa8a8; (* 0x56c: vadd.i64 d26, d26, d24 *)
  0xf44ad79d; (* 0x570: vst1.32 {d29}, [r10:64]! *)
  0xf3eca2c0; (* 0x574: vmlal.u32 q13, d28, d0[0] *)
  0xf4668aed; (* 0x578: vld1.64 {d24, d25}, [r6:128]! *)
  0xf3acc2e0; (* 0x57c: vmlal.u32 q6, d28, d0[1] *)
  0xf3088118; (* 0x580: veor d8, d8, d8 *)
  0xf3ace2c1; (* 0x584: vmlal.u32 q7, d28, d1[0] *)
  0xf2d0d5bb; (* 0x588: vshl.i64 d29, d27, #16 *)
  0xf3ec02e1; (* 0x58c: vmlal.u32 q8, d28, d1[1] *)
  0xf27dd8aa; (* 0x590: vadd.i64 d29, d29, d26 *)
  0xf3ec22c2; (* 0x594: vmlal.u32 q9, d28, d2[0] *)
  0xf26dd9be; (* 0x598: vmul.i32 d29, d29, d30 *)
  0xf3ec42e2; (* 0x59c: vmlal.u32 q10, d28, d2[1] *)
  0xf44ac79d; (* 0x5a0: vst1.32 {d28}, [r10:64]! *)
  0xf3ec62c3; (* 0x5a4: vmlal.u32 q11, d28, d3[0] *)
  0xf3f6d188; (* 0x5a8: vzip.16 d29, d8 *)
  0xf3ec82e3; (* 0x5ac: vmlal.u32 q12, d28, d3[1] *)
  0xf46dc79f; (* 0x5b0: vld1.32 {d28}, [sp:64] *)
  0xf3eda2c4; (* 0x5b4: vmlal.u32 q13, d29, d4[0] *)
  0xf421028d; (* 0x5b8: vld1.32 {d0, d1, d2, d3}, [r1]! *)
  0xf3adc2e4; (* 0x5bc: vmlal.u32 q6, d29, d4[1] *)
  0xf3ade2c5; (* 0x5c0: vmlal.u32 q7, d29, d5[0] *)
  0xf3f0a0ba; (* 0x5c4: vshr.u64 d26, d26, #16 *)
  0xf3ed02e5; (* 0x5c8: vmlal.u32 q8, d29, d5[1] *)
  0xf3ed22c6; (* 0x5cc: vmlal.u32 q9, d29, d6[0] *)
  0xf27aa8ab; (* 0x5d0: vadd.i64 d26, d26, d27 *)
  0xf3ed42e6; (* 0x5d4: vmlal.u32 q10, d29, d6[1] *)
  0xf3f0a0ba; (* 0x5d8: vshr.u64 d26, d26, #16 *)
  0xf3ed62c7; (* 0x5dc: vmlal.u32 q11, d29, d7[0] *)
  0xf3ed82e7; (* 0x5e0: vmlal.u32 q12, d29, d7[1] *)
  0xf23cc82a; (* 0x5e4: vadd.i64 d12, d12, d26 *)
  0xf44ad79f; (* 0x5e8: vst1.32 {d29}, [r10:64] *)
  0xe28da008; (* 0x5ec: add r10, sp, #8 *)
  0xe2458008; (* 0x5f0: sub r8, r5, #8 *)
  0xea000001; (* 0x5f4: b 0x600 *)

  0xe320f000; (* 0x5f8: nop *)
  0xe320f000; (* 0x5fc: nop *)

  0xe2588008; (* 0x600: subs r8, r8, #8 *)
  0xf3acc2c0; (* 0x604: vmlal.u32 q6, d28, d0[0] *)
  0xf466aaef; (* 0x608: vld1.64 {d26, d27}, [r6:128] *)
  0xf3ace2e0; (* 0x60c: vmlal.u32 q7, d28, d0[1] *)
  0xf46ad79d; (* 0x610: vld1.32 {d29}, [r10:64]! *)
  0xf3ec02c1; (* 0x614: vmlal.u32 q8, d28, d1[0] *)
  0xf423428d; (* 0x618: vld1.32 {d4, d5, d6, d7}, [r3]! *)
  0xf3ec22e1; (* 0x61c: vmlal.u32 q9, d28, d1[1] *)
  0x12866010; (* 0x620: addne r6, r6, #16 *)
  0xf3ec42c2; (* 0x624: vmlal.u32 q10, d28, d2[0] *)
  0xf3ec62e2; (* 0x628: vmlal.u32 q11, d28, d2[1] *)
  0xf3ec82c3; (* 0x62c: vmlal.u32 q12, d28, d3[0] *)
  0xf3eca2e3; (* 0x630: vmlal.u32 q13, d28, d3[1] *)
  0xf46ac79d; (* 0x634: vld1.32 {d28}, [r10:64]! *)
  0xf3adc2c4; (* 0x638: vmlal.u32 q6, d29, d4[0] *)
  0xf3ade2e4; (* 0x63c: vmlal.u32 q7, d29, d4[1] *)
  0xf3ed02c5; (* 0x640: vmlal.u32 q8, d29, d5[0] *)
  0xf3ed22e5; (* 0x644: vmlal.u32 q9, d29, d5[1] *)
  0xf3ed42c6; (* 0x648: vmlal.u32 q10, d29, d6[0] *)
  0xf3ed62e6; (* 0x64c: vmlal.u32 q11, d29, d6[1] *)
  0xf3ed82c7; (* 0x650: vmlal.u32 q12, d29, d7[0] *)
  0xf3eda2e7; (* 0x654: vmlal.u32 q13, d29, d7[1] *)
  0xf407caed; (* 0x658: vst1.64 {d12, d13}, [r7:128]! *)
  0xf3ace2c0; (* 0x65c: vmlal.u32 q7, d28, d0[0] *)
  0xf426caef; (* 0x660: vld1.64 {d12, d13}, [r6:128] *)
  0xf3ec02e0; (* 0x664: vmlal.u32 q8, d28, d0[1] *)
  0xf46ad79d; (* 0x668: vld1.32 {d29}, [r10:64]! *)
  0xf3ec22c1; (* 0x66c: vmlal.u32 q9, d28, d1[0] *)
  0x12866010; (* 0x670: addne r6, r6, #16 *)
  0xf3ec42e1; (* 0x674: vmlal.u32 q10, d28, d1[1] *)
  0xf3ec62c2; (* 0x678: vmlal.u32 q11, d28, d2[0] *)
  0xf3ec82e2; (* 0x67c: vmlal.u32 q12, d28, d2[1] *)
  0xf3eca2c3; (* 0x680: vmlal.u32 q13, d28, d3[0] *)
  0xf3acc2e3; (* 0x684: vmlal.u32 q6, d28, d3[1] *)
  0xf46ac79d; (* 0x688: vld1.32 {d28}, [r10:64]! *)
  0xf3ade2c4; (* 0x68c: vmlal.u32 q7, d29, d4[0] *)
  0xf3ed02e4; (* 0x690: vmlal.u32 q8, d29, d4[1] *)
  0xf3ed22c5; (* 0x694: vmlal.u32 q9, d29, d5[0] *)
  0xf3ed42e5; (* 0x698: vmlal.u32 q10, d29, d5[1] *)
  0xf3ed62c6; (* 0x69c: vmlal.u32 q11, d29, d6[0] *)
  0xf3ed82e6; (* 0x6a0: vmlal.u32 q12, d29, d6[1] *)
  0xf3eda2c7; (* 0x6a4: vmlal.u32 q13, d29, d7[0] *)
  0xf3adc2e7; (* 0x6a8: vmlal.u32 q6, d29, d7[1] *)
  0xf407eaed; (* 0x6ac: vst1.64 {d14, d15}, [r7:128]! *)
  0xf3ec02c0; (* 0x6b0: vmlal.u32 q8, d28, d0[0] *)
  0xf426eaef; (* 0x6b4: vld1.64 {d14, d15}, [r6:128] *)
  0xf3ec22e0; (* 0x6b8: vmlal.u32 q9, d28, d0[1] *)
  0xf46ad79d; (* 0x6bc: vld1.32 {d29}, [r10:64]! *)
  0xf3ec42c1; (* 0x6c0: vmlal.u32 q10, d28, d1[0] *)
  0x12866010; (* 0x6c4: addne r6, r6, #16 *)
  0xf3ec62e1; (* 0x6c8: vmlal.u32 q11, d28, d1[1] *)
  0xf3ec82c2; (* 0x6cc: vmlal.u32 q12, d28, d2[0] *)
  0xf3eca2e2; (* 0x6d0: vmlal.u32 q13, d28, d2[1] *)
  0xf3acc2c3; (* 0x6d4: vmlal.u32 q6, d28, d3[0] *)
  0xf3ace2e3; (* 0x6d8: vmlal.u32 q7, d28, d3[1] *)
  0xf46ac79d; (* 0x6dc: vld1.32 {d28}, [r10:64]! *)
  0xf3ed02c4; (* 0x6e0: vmlal.u32 q8, d29, d4[0] *)
  0xf3ed22e4; (* 0x6e4: vmlal.u32 q9, d29, d4[1] *)
  0xf3ed42c5; (* 0x6e8: vmlal.u32 q10, d29, d5[0] *)
  0xf3ed62e5; (* 0x6ec: vmlal.u32 q11, d29, d5[1] *)
  0xf3ed82c6; (* 0x6f0: vmlal.u32 q12, d29, d6[0] *)
  0xf3eda2e6; (* 0x6f4: vmlal.u32 q13, d29, d6[1] *)
  0xf3adc2c7; (* 0x6f8: vmlal.u32 q6, d29, d7[0] *)
  0xf3ade2e7; (* 0x6fc: vmlal.u32 q7, d29, d7[1] *)
  0xf4470aed; (* 0x700: vst1.64 {d16, d17}, [r7:128]! *)
  0xf3ec22c0; (* 0x704: vmlal.u32 q9, d28, d0[0] *)
  0xf4660aef; (* 0x708: vld1.64 {d16, d17}, [r6:128] *)
  0xf3ec42e0; (* 0x70c: vmlal.u32 q10, d28, d0[1] *)
  0xf46ad79d; (* 0x710: vld1.32 {d29}, [r10:64]! *)
  0xf3ec62c1; (* 0x714: vmlal.u32 q11, d28, d1[0] *)
  0x12866010; (* 0x718: addne r6, r6, #16 *)
  0xf3ec82e1; (* 0x71c: vmlal.u32 q12, d28, d1[1] *)
  0xf3eca2c2; (* 0x720: vmlal.u32 q13, d28, d2[0] *)
  0xf3acc2e2; (* 0x724: vmlal.u32 q6, d28, d2[1] *)
  0xf3ace2c3; (* 0x728: vmlal.u32 q7, d28, d3[0] *)
  0xf3ec02e3; (* 0x72c: vmlal.u32 q8, d28, d3[1] *)
  0xf46ac79d; (* 0x730: vld1.32 {d28}, [r10:64]! *)
  0xf3ed22c4; (* 0x734: vmlal.u32 q9, d29, d4[0] *)
  0xf3ed42e4; (* 0x738: vmlal.u32 q10, d29, d4[1] *)
  0xf3ed62c5; (* 0x73c: vmlal.u32 q11, d29, d5[0] *)
  0xf3ed82e5; (* 0x740: vmlal.u32 q12, d29, d5[1] *)
  0xf3eda2c6; (* 0x744: vmlal.u32 q13, d29, d6[0] *)
  0xf3adc2e6; (* 0x748: vmlal.u32 q6, d29, d6[1] *)
  0xf3ade2c7; (* 0x74c: vmlal.u32 q7, d29, d7[0] *)
  0xf3ed02e7; (* 0x750: vmlal.u32 q8, d29, d7[1] *)
  0xf4472aed; (* 0x754: vst1.64 {d18, d19}, [r7:128]! *)
  0xf3ec42c0; (* 0x758: vmlal.u32 q10, d28, d0[0] *)
  0xf4662aef; (* 0x75c: vld1.64 {d18, d19}, [r6:128] *)
  0xf3ec62e0; (* 0x760: vmlal.u32 q11, d28, d0[1] *)
  0xf46ad79d; (* 0x764: vld1.32 {d29}, [r10:64]! *)
  0xf3ec82c1; (* 0x768: vmlal.u32 q12, d28, d1[0] *)
  0x12866010; (* 0x76c: addne r6, r6, #16 *)
  0xf3eca2e1; (* 0x770: vmlal.u32 q13, d28, d1[1] *)
  0xf3acc2c2; (* 0x774: vmlal.u32 q6, d28, d2[0] *)
  0xf3ace2e2; (* 0x778: vmlal.u32 q7, d28, d2[1] *)
  0xf3ec02c3; (* 0x77c: vmlal.u32 q8, d28, d3[0] *)
  0xf3ec22e3; (* 0x780: vmlal.u32 q9, d28, d3[1] *)
  0xf46ac79d; (* 0x784: vld1.32 {d28}, [r10:64]! *)
  0xf3ed42c4; (* 0x788: vmlal.u32 q10, d29, d4[0] *)
  0xf3ed62e4; (* 0x78c: vmlal.u32 q11, d29, d4[1] *)
  0xf3ed82c5; (* 0x790: vmlal.u32 q12, d29, d5[0] *)
  0xf3eda2e5; (* 0x794: vmlal.u32 q13, d29, d5[1] *)
  0xf3adc2c6; (* 0x798: vmlal.u32 q6, d29, d6[0] *)
  0xf3ade2e6; (* 0x79c: vmlal.u32 q7, d29, d6[1] *)
  0xf3ed02c7; (* 0x7a0: vmlal.u32 q8, d29, d7[0] *)
  0xf3ed22e7; (* 0x7a4: vmlal.u32 q9, d29, d7[1] *)
  0xf4474aed; (* 0x7a8: vst1.64 {d20, d21}, [r7:128]! *)
  0xf3ec62c0; (* 0x7ac: vmlal.u32 q11, d28, d0[0] *)
  0xf4664aef; (* 0x7b0: vld1.64 {d20, d21}, [r6:128] *)
  0xf3ec82e0; (* 0x7b4: vmlal.u32 q12, d28, d0[1] *)
  0xf46ad79d; (* 0x7b8: vld1.32 {d29}, [r10:64]! *)
  0xf3eca2c1; (* 0x7bc: vmlal.u32 q13, d28, d1[0] *)
  0x12866010; (* 0x7c0: addne r6, r6, #16 *)
  0xf3acc2e1; (* 0x7c4: vmlal.u32 q6, d28, d1[1] *)
  0xf3ace2c2; (* 0x7c8: vmlal.u32 q7, d28, d2[0] *)
  0xf3ec02e2; (* 0x7cc: vmlal.u32 q8, d28, d2[1] *)
  0xf3ec22c3; (* 0x7d0: vmlal.u32 q9, d28, d3[0] *)
  0xf3ec42e3; (* 0x7d4: vmlal.u32 q10, d28, d3[1] *)
  0xf46ac79d; (* 0x7d8: vld1.32 {d28}, [r10:64]! *)
  0xf3ed62c4; (* 0x7dc: vmlal.u32 q11, d29, d4[0] *)
  0xf3ed82e4; (* 0x7e0: vmlal.u32 q12, d29, d4[1] *)
  0xf3eda2c5; (* 0x7e4: vmlal.u32 q13, d29, d5[0] *)
  0xf3adc2e5; (* 0x7e8: vmlal.u32 q6, d29, d5[1] *)
  0xf3ade2c6; (* 0x7ec: vmlal.u32 q7, d29, d6[0] *)
  0xf3ed02e6; (* 0x7f0: vmlal.u32 q8, d29, d6[1] *)
  0xf3ed22c7; (* 0x7f4: vmlal.u32 q9, d29, d7[0] *)
  0xf3ed42e7; (* 0x7f8: vmlal.u32 q10, d29, d7[1] *)
  0xf4476aed; (* 0x7fc: vst1.64 {d22, d23}, [r7:128]! *)
  0xf3ec82c0; (* 0x800: vmlal.u32 q12, d28, d0[0] *)
  0xf4666aef; (* 0x804: vld1.64 {d22, d23}, [r6:128] *)
  0xf3eca2e0; (* 0x808: vmlal.u32 q13, d28, d0[1] *)
  0xf46ad79d; (* 0x80c: vld1.32 {d29}, [r10:64]! *)
  0xf3acc2c1; (* 0x810: vmlal.u32 q6, d28, d1[0] *)
  0x12866010; (* 0x814: addne r6, r6, #16 *)
  0xf3ace2e1; (* 0x818: vmlal.u32 q7, d28, d1[1] *)
  0xf3ec02c2; (* 0x81c: vmlal.u32 q8, d28, d2[0] *)
  0xf3ec22e2; (* 0x820: vmlal.u32 q9, d28, d2[1] *)
  0xf3ec42c3; (* 0x824: vmlal.u32 q10, d28, d3[0] *)
  0xf3ec62e3; (* 0x828: vmlal.u32 q11, d28, d3[1] *)
  0xf46ac79d; (* 0x82c: vld1.32 {d28}, [r10:64]! *)
  0xf3ed82c4; (* 0x830: vmlal.u32 q12, d29, d4[0] *)
  0xf3eda2e4; (* 0x834: vmlal.u32 q13, d29, d4[1] *)
  0xf3adc2c5; (* 0x838: vmlal.u32 q6, d29, d5[0] *)
  0xf3ade2e5; (* 0x83c: vmlal.u32 q7, d29, d5[1] *)
  0xf3ed02c6; (* 0x840: vmlal.u32 q8, d29, d6[0] *)
  0xf3ed22e6; (* 0x844: vmlal.u32 q9, d29, d6[1] *)
  0xf3ed42c7; (* 0x848: vmlal.u32 q10, d29, d7[0] *)
  0xf3ed62e7; (* 0x84c: vmlal.u32 q11, d29, d7[1] *)
  0xf4478aed; (* 0x850: vst1.64 {d24, d25}, [r7:128]! *)
  0xf3eca2c0; (* 0x854: vmlal.u32 q13, d28, d0[0] *)
  0xf4668aef; (* 0x858: vld1.64 {d24, d25}, [r6:128] *)
  0xf3acc2e0; (* 0x85c: vmlal.u32 q6, d28, d0[1] *)
  0xf46ad79d; (* 0x860: vld1.32 {d29}, [r10:64]! *)
  0xf3ace2c1; (* 0x864: vmlal.u32 q7, d28, d1[0] *)
  0x12866010; (* 0x868: addne r6, r6, #16 *)
  0xf3ec02e1; (* 0x86c: vmlal.u32 q8, d28, d1[1] *)
  0xf3ec22c2; (* 0x870: vmlal.u32 q9, d28, d2[0] *)
  0xf3ec42e2; (* 0x874: vmlal.u32 q10, d28, d2[1] *)
  0xf3ec62c3; (* 0x878: vmlal.u32 q11, d28, d3[0] *)
  0xf3ec82e3; (* 0x87c: vmlal.u32 q12, d28, d3[1] *)
  0x00411105; (* 0x880: subeq r1, r1, r5, lsl #2 *)
  0xf3eda2c4; (* 0x884: vmlal.u32 q13, d29, d4[0] *)
  0xf46dc79f; (* 0x888: vld1.32 {d28}, [sp:64] *)
  0xf3adc2e4; (* 0x88c: vmlal.u32 q6, d29, d4[1] *)
  0xf421028d; (* 0x890: vld1.32 {d0, d1, d2, d3}, [r1]! *)
  0xf3ade2c5; (* 0x894: vmlal.u32 q7, d29, d5[0] *)
  0xe28da008; (* 0x898: add r10, sp, #8 *)
  0xf3ed02e5; (* 0x89c: vmlal.u32 q8, d29, d5[1] *)
  0xf3ed22c6; (* 0x8a0: vmlal.u32 q9, d29, d6[0] *)
  0xf3ed42e6; (* 0x8a4: vmlal.u32 q10, d29, d6[1] *)
  0xf3ed62c7; (* 0x8a8: vmlal.u32 q11, d29, d7[0] *)
  0xf447aaed; (* 0x8ac: vst1.64 {d26, d27}, [r7:128]! *)
  0xf3ed82e7; (* 0x8b0: vmlal.u32 q12, d29, d7[1] *)
  0x1affff51; (* 0x8b4: bne 0x600 *)

  0xe28d6080; (* 0x8b8: add r6, sp, #128 *)
  0xf407c2fd; (* 0x8bc: vst1.64 {d12, d13, d14, d15}, [r7:256]! *)
  0xf3044154; (* 0x8c0: veor q2, q2, q2 *)
  0xf44702fd; (* 0x8c4: vst1.64 {d16, d17, d18, d19}, [r7:256]! *)
  0xf3066156; (* 0x8c8: veor q3, q3, q3 *)
  0xf44742fd; (* 0x8cc: vst1.64 {d20, d21, d22, d23}, [r7:256]! *)
  0xf4478aef; (* 0x8d0: vst1.64 {d24, d25}, [r7:128] *)
  0xe2599008; (* 0x8d4: subs r9, r9, #8 *)
  0xf426c2fd; (* 0x8d8: vld1.64 {d12, d13, d14, d15}, [r6:256]! *)
  0xf46602fd; (* 0x8dc: vld1.64 {d16, d17, d18, d19}, [r6:256]! *)
  0xf46642fd; (* 0x8e0: vld1.64 {d20, d21, d22, d23}, [r6:256]! *)
  0xf46682fd; (* 0x8e4: vld1.64 {d24, d25, d26, d27}, [r6:256]! *)
  0x10433105; (* 0x8e8: subne r3, r3, r5, lsl #2 *)
  0x1afffe43; (* 0x8ec: bne 0x200 *)

  0xe28d7080; (* 0x8f0: add r7, sp, #128 *)
  0xf40d42fd; (* 0x8f4: vst1.64 {d4, d5, d6, d7}, [sp:256]! *)
  0xf3b0a09c; (* 0x8f8: vshr.u64 d10, d12, #16 *)
  0xf40d42fd; (* 0x8fc: vst1.64 {d4, d5, d6, d7}, [sp:256]! *)
  0xf23dd80a; (* 0x900: vadd.i64 d13, d13, d10 *)
  0xf40d42fd; (* 0x904: vst1.64 {d4, d5, d6, d7}, [sp:256]! *)
  0xf3b0a09d; (* 0x908: vshr.u64 d10, d13, #16 *)
  0xf40d42fd; (* 0x90c: vst1.64 {d4, d5, d6, d7}, [sp:256]! *)
  0xf3b6c18d; (* 0x910: vzip.16 d12, d13 *)
  0xe1a08005; (* 0x914: mov r8, r5 *)
  0xea000008; (* 0x918: b 0x940 *)
  0xe320f000; (* 0x91c: nop *)

  0xf23cc80a; (* 0x920: vadd.i64 d12, d12, d10 *)
  0xf3b0a09c; (* 0x924: vshr.u64 d10, d12, #16 *)
  0xf46602fd; (* 0x928: vld1.64 {d16, d17, d18, d19}, [r6:256]! *)
  0xf23dd80a; (* 0x92c: vadd.i64 d13, d13, d10 *)
  0xf46642fd; (* 0x930: vld1.64 {d20, d21, d22, d23}, [r6:256]! *)
  0xf3b0a09d; (* 0x934: vshr.u64 d10, d13, #16 *)
  0xf46682fd; (* 0x938: vld1.64 {d24, d25, d26, d27}, [r6:256]! *)
  0xf3b6c18d; (* 0x93c: vzip.16 d12, d13 *)

  0xf23ee80a; (* 0x940: vadd.i64 d14, d14, d10 *)
  0xf487c83d; (* 0x944: vst1.32 {d12[0]}, [r7:32]! *)
  0xf3b0a09e; (* 0x948: vshr.u64 d10, d14, #16 *)
  0xf23ff80a; (* 0x94c: vadd.i64 d15, d15, d10 *)
  0xf3b0a09f; (* 0x950: vshr.u64 d10, d15, #16 *)
  0xf3b6e18f; (* 0x954: vzip.16 d14, d15 *)
  0xf270088a; (* 0x958: vadd.i64 d16, d16, d10 *)
  0xf487e83d; (* 0x95c: vst1.32 {d14[0]}, [r7:32]! *)
  0xf3b0a0b0; (* 0x960: vshr.u64 d10, d16, #16 *)
  0xf271188a; (* 0x964: vadd.i64 d17, d17, d10 *)
  0xf3b0a0b1; (* 0x968: vshr.u64 d10, d17, #16 *)
  0xf3f601a1; (* 0x96c: vzip.16 d16, d17 *)
  0xf272288a; (* 0x970: vadd.i64 d18, d18, d10 *)
  0xf4c7083d; (* 0x974: vst1.32 {d16[0]}, [r7:32]! *)
  0xf3b0a0b2; (* 0x978: vshr.u64 d10, d18, #16 *)
  0xf273388a; (* 0x97c: vadd.i64 d19, d19, d10 *)
  0xf3b0a0b3; (* 0x980: vshr.u64 d10, d19, #16 *)
  0xf3f621a3; (* 0x984: vzip.16 d18, d19 *)
  0xf274488a; (* 0x988: vadd.i64 d20, d20, d10 *)
  0xf4c7283d; (* 0x98c: vst1.32 {d18[0]}, [r7:32]! *)
  0xf3b0a0b4; (* 0x990: vshr.u64 d10, d20, #16 *)
  0xf275588a; (* 0x994: vadd.i64 d21, d21, d10 *)
  0xf3b0a0b5; (* 0x998: vshr.u64 d10, d21, #16 *)
  0xf3f641a5; (* 0x99c: vzip.16 d20, d21 *)
  0xf276688a; (* 0x9a0: vadd.i64 d22, d22, d10 *)
  0xf4c7483d; (* 0x9a4: vst1.32 {d20[0]}, [r7:32]! *)
  0xf3b0a0b6; (* 0x9a8: vshr.u64 d10, d22, #16 *)
  0xf277788a; (* 0x9ac: vadd.i64 d23, d23, d10 *)
  0xf3b0a0b7; (* 0x9b0: vshr.u64 d10, d23, #16 *)
  0xf3f661a7; (* 0x9b4: vzip.16 d22, d23 *)
  0xf278888a; (* 0x9b8: vadd.i64 d24, d24, d10 *)
  0xf4c7683d; (* 0x9bc: vst1.32 {d22[0]}, [r7:32]! *)
  0xf3b0a0b8; (* 0x9c0: vshr.u64 d10, d24, #16 *)
  0xf279988a; (* 0x9c4: vadd.i64 d25, d25, d10 *)
  0xf3b0a0b9; (* 0x9c8: vshr.u64 d10, d25, #16 *)
  0xf3f681a9; (* 0x9cc: vzip.16 d24, d25 *)
  0xf27aa88a; (* 0x9d0: vadd.i64 d26, d26, d10 *)
  0xf4c7883d; (* 0x9d4: vst1.32 {d24[0]}, [r7:32]! *)
  0xf3b0a0ba; (* 0x9d8: vshr.u64 d10, d26, #16 *)
  0xf27bb88a; (* 0x9dc: vadd.i64 d27, d27, d10 *)
  0xf3b0a0bb; (* 0x9e0: vshr.u64 d10, d27, #16 *)
  0xf3f6a1ab; (* 0x9e4: vzip.16 d26, d27 *)
  0xf426c2fd; (* 0x9e8: vld1.64 {d12, d13, d14, d15}, [r6:256]! *)
  0xe2588008; (* 0x9ec: subs r8, r8, #8 *)
  0xf4c7a83d; (* 0x9f0: vst1.32 {d26[0]}, [r7:32]! *)
  0x1affffc9; (* 0x9f4: bne 0x920 *)

  0xf487a83f; (* 0x9f8: vst1.32 {d10[0]}, [r7:32] *)
  0xe0433105; (* 0x9fc: sub r3, r3, r5, lsl #2 *)
  0xe25d1000; (* 0xa00: subs r1, sp, #0 *)
  0xe08d2105; (* 0xa04: add r2, sp, r5, lsl #2 *)

  0xe8b100f0; (* 0xa08: ldm r1!, {r4, r5, r6, r7} *)
  0xe8b30f00; (* 0xa0c: ldm r3!, {r8, r9, r10, r11} *)
  0xe0d48008; (* 0xa10: sbcs r8, r4, r8 *)
  0xe0d59009; (* 0xa14: sbcs r9, r5, r9 *)
  0xe0d6a00a; (* 0xa18: sbcs r10, r6, r10 *)
  0xe0d7b00b; (* 0xa1c: sbcs r11, r7, r11 *)
  0xe1310002; (* 0xa20: teq r1, r2 *)
  0xe8a00f00; (* 0xa24: stm r0!, {r8, r9, r10, r11} *)
  0x1afffff6; (* 0xa28: bne 0xa08 *)

  0xe591a000; (* 0xa2c: ldr r10, [r1] *)
  0xe1a0b00d; (* 0xa30: mov r11, sp *)
  0xf3000150; (* 0xa34: veor q0, q0, q0 *)
  0xe042b00b; (* 0xa38: sub r11, r2, r11 *)
  0xf3022152; (* 0xa3c: veor q1, q1, q1 *)
  0xe1a0100d; (* 0xa40: mov r1, sp *)
  0xe040000b; (* 0xa44: sub r0, r0, r11 *)
  0xe1a03002; (* 0xa48: mov r3, r2 *)
  0xe2daa000; (* 0xa4c: sbcs r10, r10, #0 *)

  0xe8b100f0; (* 0xa50: ldm r1!, {r4, r5, r6, r7} *)
  0xe8900f00; (* 0xa54: ldm r0, {r8, r9, r10, r11} *)
  0x31a08004; (* 0xa58: movlo r8, r4 *)
  0xf40302fd; (* 0xa5c: vst1.64 {d0, d1, d2, d3}, [r3:256]! *)
  0x31a09005; (* 0xa60: movlo r9, r5 *)
  0x31a0a006; (* 0xa64: movlo r10, r6 *)
  0xf40302fd; (* 0xa68: vst1.64 {d0, d1, d2, d3}, [r3:256]! *)
  0x31a0b007; (* 0xa6c: movlo r11, r7 *)
  0xe89100f0; (* 0xa70: ldm r1, {r4, r5, r6, r7} *)
  0xe8a00f00; (* 0xa74: stm r0!, {r8, r9, r10, r11} *)
  0xe2411010; (* 0xa78: sub r1, r1, #16 *)
  0xe8900f00; (* 0xa7c: ldm r0, {r8, r9, r10, r11} *)
  0x31a08004; (* 0xa80: movlo r8, r4 *)
  0xf40102fd; (* 0xa84: vst1.64 {d0, d1, d2, d3}, [r1:256]! *)
  0x31a09005; (* 0xa88: movlo r9, r5 *)
  0x31a0a006; (* 0xa8c: movlo r10, r6 *)
  0xf40302fd; (* 0xa90: vst1.64 {d0, d1, d2, d3}, [r3:256]! *)
  0x31a0b007; (* 0xa94: movlo r11, r7 *)
  0xe1310002; (* 0xa98: teq r1, r2 *)
  0xe8a00f00; (* 0xa9c: stm r0!, {r8, r9, r10, r11} *)
  0x1affffea; (* 0xaa0: bne 0xa50 *)

  0xe1a0d00c; (* 0xaa4: mov sp, ip *)
  0xecbd8b10; (* 0xaa8: vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd0ff0; (* 0xaac: pop {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xe12fff1e; (* 0xab0: bx lr *)
];;

let BN_MUL8X_MONT_NEON_EXEC = AARCH32_MK_EXEC_RULE bn_mul8x_mont_neon_mc;;

(* ------------------------------------------------------------------------- *)
(* Words of numbers in memory, four at a time.                               *)
(* ------------------------------------------------------------------------- *)

let NEON_ALIGNED_ADD = prove
 (`!n (x:int32) d. aligned n x /\ n divides d ==> aligned n (word_add x (word d))`,
  MESON_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; aligned]);;

(* Proves `aligned n (word_add x (word d))` from `aligned n x` and n | d. *)
let NEON_ALIGNED_TAC : tactic =
  MATCH_MP_TAC NEON_ALIGNED_ADD THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NUMBER_RULE];;

(* The 16 bytes at p, as four words. *)
let NEON_BYTES16 = prove
 (`!(p:int32) s.
     read (memory :> bytes(p,16)) s =
     val(read (memory :> bytes32 p) s) +
     2 EXP 32 * val(read (memory :> bytes32 (word_add p (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes32 (word_add p (word 8))) s) +
     2 EXP 96 * val(read (memory :> bytes32 (word_add p (word 12))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; NOHW_VAL_BYTES32] THEN
  REWRITE_TAC[ARITH_RULE `16 = 4 + 12 /\ 12 = 4 + 8 /\ 8 = 4 + 4`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* m + 4 words: the m words, then 16 bytes more. *)
let NEON_BYTES_SNOC4 = prove
 (`!(p:int32) m s.
     read (memory :> bytes(p,4 * (4 * (m + 1)))) s =
     read (memory :> bytes(p,4 * (4 * m))) s +
     2 EXP (32 * (4 * m)) * read (memory :> bytes(word_add p (word(16 * m)),16)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 * (4 * (m + 1)) = 4 * (4 * m) + 16`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `8 * 4 * 4 * m = 32 * (4 * m) /\ 4 * 4 * m = 16 * m`]);;

(* The four words at 16 j of a number of k words. *)
let NEON_LOAD4 = prove
 (`!(p:int32) k j s a.
     read (memory :> bytes(p,4 * k)) s = a /\ 4 * (j + 1) <= k
     ==> read (memory :> bytes32 (word_add p (word(16 * j)))) s =
           word(a DIV 2 EXP (32 * (4 * j))) /\
         read (memory :> bytes32 (word_add p (word(16 * j + 4)))) s =
           word(a DIV 2 EXP (32 * (4 * j + 1))) /\
         read (memory :> bytes32 (word_add p (word(16 * j + 8)))) s =
           word(a DIV 2 EXP (32 * (4 * j + 2))) /\
         read (memory :> bytes32 (word_add p (word(16 * j + 12)))) s =
           word(a DIV 2 EXP (32 * (4 * j + 3)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * j + 4 = 4 * (4 * j + 1) /\ 16 * j + 8 = 4 * (4 * j + 2) /\
                          16 * j + 12 = 4 * (4 * j + 3) /\ 16 * j = 4 * (4 * j)`] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MONT32_LOAD THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* An SBC's result, in the form the stepper leaves its borrow. *)
let NEON_SBC_REAL = prove
 (`!(x:int32) m c.
     &(val(word_sub x (word_add (word m) (word(bitval c))))):real =
     &(val x) + &2 pow 32 * &(bitval(val x < val(word m:int32) + bitval c)) -
     &(val(word m:int32)) - &(bitval c)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:int32`; `m:num`; `bitval c`] NOHW_SBC) THEN
  REWRITE_TAC[BITVAL_BOUND; NOT_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

(* Four more words of a number. *)
let NEON_MOD_STEP4 = prove
 (`!x i. x MOD 2 EXP (32 * (4 * (i + 1))) =
         x MOD 2 EXP (32 * (4 * i)) +
         2 EXP (32 * (4 * i)) *
         (val(word(x DIV 2 EXP (32 * (4 * i))):int32) +
          2 EXP 32 * val(word(x DIV 2 EXP (32 * (4 * i + 1))):int32) +
          2 EXP 64 * val(word(x DIV 2 EXP (32 * (4 * i + 2))):int32) +
          2 EXP 96 * val(word(x DIV 2 EXP (32 * (4 * i + 3))):int32))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 * (i + 1) = (((4 * i + 1) + 1) + 1) + 1`] THEN
  REWRITE_TAC[NOHW_MOD_STEP] THEN
  REWRITE_TAC[ARITH_RULE `(4 * i + 1) + 1 = 4 * i + 2 /\ (4 * i + 2) + 1 = 4 * i + 3`] THEN
  MAP_EVERY (fun j -> SPEC_TAC(mk_comb(`val:int32->num`,
      mk_comb(`word:num->int32`, mk_binop `DIV` `x:num`
        (mk_binop `EXP` `2` (mk_binop `( * )` `32` j)))), genvar `:num`))
   [`4 * i + 3`; `4 * i + 2`; `4 * i + 1`; `4 * i`] THEN
  REWRITE_TAC[ARITH_RULE `32 * (4 * i + 1) = 32 * (4 * i) + 32 /\
                          32 * (4 * i + 2) = 32 * (4 * i) + 64 /\
                          32 * (4 * i + 3) = 32 * (4 * i) + 96`; EXP_ADD] THEN
  REPEAT GEN_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final reduction, 0x9f8 to 0xaa4: subtracts n from the accumulator t   *)
(* four words at a time, then keeps t where that borrowed, eight words at a  *)
(* time, wiping the frame as it goes.                                        *)
(* ------------------------------------------------------------------------- *)

(* After i steps of the subtraction: z's low 4i words are t - n's, less the
   borrow out of them, which the carry flag holds inverted. *)
let neon_sub_inv = new_definition
 `neon_sub_inv (k:num) (np:int32) (rp:int32) (tp:int32) (n:num) (t:num) (i:num) s <=>
    read R0 s = word_add rp (word(16 * i)) /\
    read R1 s = word_add tp (word(16 * i)) /\
    read R2 s = word_add tp (word(4 * k)) /\
    read R3 s = word_add np (word(16 * i)) /\
    read SP s = tp /\
    read (memory :> bytes(np,4 * k)) s = n /\
    read (memory :> bytes(tp,4 * (k + 1))) s = t /\
    read (memory :> bytes(rp,4 * (4 * i))) s + n MOD 2 EXP (32 * (4 * i)) =
    t MOD 2 EXP (32 * (4 * i)) + 2 EXP (32 * (4 * i)) * bitval(~read CF s)`;;

(* Four words of the subtraction, ending at its head again or past its BNE. *)
let NEON_SUB_BODY = prove
 (`!k np rp tp n t i pc.
   4 * (i + 1) <= k /\ 16 * k <= 2 EXP 32 /\
   aligned 4 np /\ aligned 4 rp /\ aligned 4 tp /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (16 * k) /\
   ALL (nonoverlapping (tp,16 * k)) [word pc,0xab4; np,4 * k; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xa08) /\
         neon_sub_inv k np rp tp n t i s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(if 4 * (i + 1) < k then pc + 0xa08 else pc + 0xa2c) /\
         neon_sub_inv k np rp tp n t (i + 1) s)
    (MAYCHANGE [PC; R0; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; neon_sub_inv] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add (np:int32) (word(16 * i))) 16`;
    `aarch32_nowrap (word_add (rp:int32) (word(16 * i))) 16`;
    `aarch32_nowrap (word_add (tp:int32) (word(16 * i))) 16`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NEON_ALIGNED_TAC; ALL_TAC])
   [`aligned 4 (word_add (np:int32) (word(16 * i)))`;
    `aligned 4 (word_add (rp:int32) (word(16 * i)))`;
    `aligned 4 (word_add (tp:int32) (word(16 * i)))`] THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(rp,4 * (4 * i)))` THEN
  GHOST_INTRO_TAC `cf:bool` `read CF` THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`tp:int32`; `k + 1`; `i:num`; `s0:aarch32state`; `t:num`] NEON_LOAD4) THEN
  MP_TAC(SPECL [`np:int32`; `k:num`; `i:num`; `s0:aarch32state`; `n:num`] NEON_LOAD4) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC]) THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NOHW_SBC_CF])) (1--8) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NOHW_TEQ_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `16 * i + 16 = 4 * k <=> 4 * (i + 1) = k` SUBST1_TAC THENL
   [ARITH_TAC; DISCH_TAC] THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [9] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `4 * (i + 1) <= k ==> (4 * (i + 1) < k <=> ~(4 * (i + 1) = k))`] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NEON_BYTES_SNOC4; NEON_BYTES16; NOHW_WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_LE; NEON_MOD_STEP4] THEN
  REWRITE_TAC[ARITH_RULE `32 * 4 * (i + 1) = 32 * 4 * i + 128`; EXP_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `lo:num` (concl th) && free_in `cf:bool` (concl th))) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; NEON_SBC_REAL] THEN
  CONV_TAC REAL_RING);;

(* The 32 bytes at p, as eight words. *)
let NEON_BYTES32 = prove
 (`!(p:int32) s.
     read (memory :> bytes(p,32)) s =
     val(read (memory :> bytes32 p) s) +
     2 EXP 32 * val(read (memory :> bytes32 (word_add p (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes32 (word_add p (word 8))) s) +
     2 EXP 96 * val(read (memory :> bytes32 (word_add p (word 12))) s) +
     2 EXP 128 * val(read (memory :> bytes32 (word_add p (word 16))) s) +
     2 EXP 160 * val(read (memory :> bytes32 (word_add p (word 20))) s) +
     2 EXP 192 * val(read (memory :> bytes32 (word_add p (word 24))) s) +
     2 EXP 224 * val(read (memory :> bytes32 (word_add p (word 28))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; NOHW_VAL_BYTES32] THEN
  REWRITE_TAC[ARITH_RULE `32 = 4 + 28 /\ 28 = 4 + 24 /\ 24 = 4 + 20 /\ 20 = 4 + 16 /\
                          16 = 4 + 12 /\ 12 = 4 + 8 /\ 8 = 4 + 4`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* m + 8 words: the m words, then 32 bytes more. *)
let NEON_BYTES_SNOC8 = prove
 (`!(p:int32) m s.
     read (memory :> bytes(p,4 * (8 * (m + 1)))) s =
     read (memory :> bytes(p,4 * (8 * m))) s +
     2 EXP (32 * (8 * m)) * read (memory :> bytes(word_add p (word(32 * m)),32)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 * (8 * (m + 1)) = 4 * (8 * m) + 32`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `8 * 4 * 8 * m = 32 * (8 * m) /\ 4 * 8 * m = 32 * m`]);;

(* The first eight words of m >= 8, and the m - 8 after them. *)
let NEON_LOAD8 = prove
 (`!(p:int32) m v s.
     read (memory :> bytes(p,4 * m)) s = v /\ 8 <= m
     ==> read (memory :> bytes32 p) s = word v /\
         read (memory :> bytes32 (word_add p (word 4))) s = word(v DIV 2 EXP 32) /\
         read (memory :> bytes32 (word_add p (word 8))) s = word(v DIV 2 EXP 64) /\
         read (memory :> bytes32 (word_add p (word 12))) s = word(v DIV 2 EXP 96) /\
         read (memory :> bytes32 (word_add p (word 16))) s = word(v DIV 2 EXP 128) /\
         read (memory :> bytes32 (word_add p (word 20))) s = word(v DIV 2 EXP 160) /\
         read (memory :> bytes32 (word_add p (word 24))) s = word(v DIV 2 EXP 192) /\
         read (memory :> bytes32 (word_add p (word 28))) s = word(v DIV 2 EXP 224) /\
         read (memory :> bytes(word_add p (word 32),4 * (m - 8))) s = v DIV 2 EXP 256`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `j:num` (SPECL [`p:int32`; `m:num`; `j:num`; `s:aarch32state`; `v:num`]
    MONT32_LOAD)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   (map (fun j -> FIRST_X_ASSUM(MP_TAC o SPEC (mk_small_numeral j)) THEN
          CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; DIV_1] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC) (0--7) @
    [UNDISCH_TAC `read (memory :> bytes(p:int32,4 * m)) s = v` THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `2 EXP 256 = 2 EXP (8 * 32)`;
                 READ_BYTES_DIV] THEN
     REWRITE_TAC[ARITH_RULE `4 * (m - 8) = 4 * m - 32`]]));;

(* A number's low eight words. *)
let NEON_LOW8 = prove
 (`!v. v MOD 2 EXP 256 =
       val(word v:int32) +
       2 EXP 32 * val(word(v DIV 2 EXP 32):int32) +
       2 EXP 64 * val(word(v DIV 2 EXP 64):int32) +
       2 EXP 96 * val(word(v DIV 2 EXP 96):int32) +
       2 EXP 128 * val(word(v DIV 2 EXP 128):int32) +
       2 EXP 160 * val(word(v DIV 2 EXP 160):int32) +
       2 EXP 192 * val(word(v DIV 2 EXP 192):int32) +
       2 EXP 224 * val(word(v DIV 2 EXP 224):int32)`,
  GEN_TAC THEN
  MP_TAC(GEN `j:num` (SPECL [`v:num`; `j:num`] NOHW_MOD_STEP)) THEN DISCH_TAC THEN
  MAP_EVERY (fun j -> FIRST_ASSUM(MP_TAC o
      CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)) o
      SPEC (mk_small_numeral j))) (0--7) THEN
  REWRITE_TAC[EXP; DIV_1; MOD_1; MULT_CLAUSES; ADD_CLAUSES] THEN
  MAP_EVERY (fun j -> SPEC_TAC(mk_comb(`val:int32->num`,
      mk_comb(`word:num->int32`,
        if j = 0 then `v:num` else
        mk_binop `DIV` `v:num` (mk_binop `EXP` `2` (mk_small_numeral (32 * j))))),
      genvar `:num`)) (0--7) THEN
  REPEAT GEN_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let NEON_DIV32 = prove
 (`!k i. 8 divides k ==> 32 divides 4 * k + 96 * i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  EXISTS_TAC `m + 3 * i` THEN ARITH_TAC);;

(* Proves `d divides a1 + ... + an` term by term: each a numeral, a numeral
   times a variable, or an assumption. *)
let NEON_DIVIDES_TAC : tactic =
  REPEAT(MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC) THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV;
         CONV_TAC DIVIDES_CONV];;

(* Rewrites a TEQ of two offsets from one base, in the goal, to whether the
   offsets are equal. *)
let NEON_TEQ_TAC : tactic =
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NOHW_TEQ_EQ
     (find_term (can (term_match []
        `val(word_xor (word_add (x:int32) (word a)) (word_add x (word b))) = 0`)) w))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC];;

let NEON_MOD_STEP8 = prove
 (`!x i. x MOD 2 EXP (32 * 8 * (i + 1)) =
         x MOD 2 EXP (32 * 8 * i) +
         2 EXP (32 * 8 * i) * (x DIV 2 EXP (32 * 8 * i)) MOD 2 EXP 256`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `32 * 8 * (i + 1) = 32 * 8 * i + 256`; EXP_ADD; MOD_MULT_MOD] THEN
  ARITH_TAC);;

(* After i steps of the selection: z's low 8i words are kept, the difference
   d's where it did not borrow and t's low words tl where it did, the rest of
   d and tl are still to come, and Q0 and Q1 are the zeros it wipes with. *)
let neon_copy_inv = new_definition
 `neon_copy_inv (k:num) (rp:int32) (tp:int32) (tl:num) (d:num) (c:bool) (i:num) s <=>
    read R0 s = word_add rp (word(32 * i)) /\
    read R1 s = word_add tp (word(32 * i)) /\
    read R2 s = word_add tp (word(4 * k)) /\
    read R3 s = word_add tp (word(4 * k + 96 * i)) /\
    read SP s = tp /\ (read CF s <=> c) /\
    read Q0 s = word 0 /\ read Q1 s = word 0 /\
    read (memory :> bytes(rp,4 * (8 * i))) s = (if c then d else tl) MOD 2 EXP (32 * (8 * i)) /\
    read (memory :> bytes(word_add rp (word(32 * i)),4 * (k - 8 * i))) s =
      d DIV 2 EXP (32 * (8 * i)) /\
    read (memory :> bytes(word_add tp (word(32 * i)),4 * (k - 8 * i))) s =
      tl DIV 2 EXP (32 * (8 * i))`;;

(* Eight words of the selection, which also wipes 32 bytes of t and 96 of the
   frame above it. *)
let NEON_COPY_BODY = prove
 (`!k rp tp tl d c i pc.
   8 * (i + 1) <= k /\ 8 divides k /\ 16 * k <= 2 EXP 32 /\
   aligned 4 rp /\ aligned 32 tp /\
   aarch32_nowrap rp (4 * k) /\ aarch32_nowrap tp (16 * k) /\
   ALL (nonoverlapping (tp,16 * k)) [word pc,0xab4; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xa50) /\
         neon_copy_inv k rp tp tl d c i s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(if 8 * (i + 1) < k then pc + 0xa50 else pc + 0xaa4) /\
         neon_copy_inv k rp tp tl d c (i + 1) s)
    (MAYCHANGE [PC; R0; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,16 * k)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; neon_copy_inv] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add (rp:int32) (word(32 * i))) 32`;
    `aarch32_nowrap (word_add (rp:int32) (word(32 * i + 16))) 16`;
    `aarch32_nowrap (word_add (tp:int32) (word(32 * i + 16))) 16`;
    `aarch32_nowrap (word_add (tp:int32) (word(32 * i))) 32`;
    `aarch32_nowrap (word_add (tp:int32) (word(4 * k + 96 * i))) 32`;
    `aarch32_nowrap (word_add (tp:int32) (word((4 * k + 96 * i) + 32))) 32`;
    `aarch32_nowrap (word_add (tp:int32) (word((4 * k + 96 * i) + 64))) 32`] THEN
  SUBGOAL_THEN `aligned 4 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN NEON_DIVIDES_TAC; ALL_TAC])
   [`aligned 4 (word_add (rp:int32) (word(32 * i)))`;
    `aligned 4 (word_add (rp:int32) (word(32 * i + 16)))`;
    `aligned 4 (word_add (tp:int32) (word(32 * i + 16)))`;
    `aligned 32 (word_add (tp:int32) (word(32 * i)))`] THEN
  SUBGOAL_THEN `32 divides 4 * k` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `0`] NEON_DIV32) THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN
      NEON_DIVIDES_TAC; ALL_TAC])
   [`aligned 32 (word_add (tp:int32) (word(4 * k + 96 * i)))`;
    `aligned 32 (word_add (tp:int32) (word((4 * k + 96 * i) + 32)))`;
    `aligned 32 (word_add (tp:int32) (word((4 * k + 96 * i) + 64)))`] THEN
  SUBGOAL_THEN `k - 8 * i = (k - 8 * (i + 1)) + 8` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `c:bool` THEN ASM_REWRITE_TAC[] THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(rp,4 * (8 * i)))` THEN
  ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP NEON_LOAD8 o
    (fun th -> CONJ th (ARITH_RULE `8 <= (k - 8 * (i + 1)) + 8`)) o check (fun th ->
     can (term_match [] `read (memory :> bytes(word_add p (word(32 * i)),4 * (m + 8))) s = v`)
         (concl th)))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC; DIV_DIV; GSYM EXP_ADD] THEN REPEAT STRIP_TAC THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--21) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN NEON_TEQ_TAC THEN
  REWRITE_TAC[ARITH_RULE `32 * (i + 1) = 32 * i + 32 /\ 32 * 8 * (i + 1) = 32 * 8 * i + 256 /\
                          4 * k + 96 * (i + 1) = (4 * k + 96 * i) + 96`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `(x + 8) - 8 = x`]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `8 * (i + 1) <= k ==> (32 * i + 32 = 4 * k <=> ~(8 * (i + 1) < k))`] THEN
  REPEAT CONJ_TAC THEN TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[ARITH_RULE `32 * 8 * i + 256 = 32 * 8 * (i + 1)`] THEN
  REWRITE_TAC[NEON_BYTES_SNOC8; NEON_BYTES32; NOHW_WORD_ADD_ASSOC] THEN
  ASM_REWRITE_TAC[NEON_MOD_STEP8; NEON_LOW8; DIV_DIV; GSYM EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `32 * 8 * i + 32 = 32 * (8 * i) + 32`]);;

let NEON_SHL2 = prove
 (`!k. word_shl (word k:int32) 2 = word(4 * k)`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

(* The final reduction, 0x9f8 to 0xaa4: stores t's top word after its low k,
   subtracts n, and keeps t where that borrowed past the top word; with t
   below 2n, z = t mod n. *)
let NEON_FINAL = prove
 (`!k np rp tp n t pc.
   8 <= k /\ 8 divides k /\ 16 * k <= 2 EXP 32 /\ t < 2 EXP (32 * (k + 1)) /\
   aligned 4 np /\ aligned 4 rp /\ aligned 32 tp /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (16 * k) /\
   ALL (nonoverlapping (tp,16 * k)) [word pc,0xab4; np,4 * k; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x9f8) /\
         read R0 s = rp /\ read R3 s = word_add np (word(4 * k)) /\
         read R5 s = word k /\ read R7 s = word_add tp (word(4 * k)) /\
         read SP s = tp /\
         (word_subword (read Q5 s) (0,32):int32) = word(t DIV 2 EXP (32 * k)) /\
         read (memory :> bytes(np,4 * k)) s = n /\
         read (memory :> bytes(tp,4 * k)) s = t MOD 2 EXP (32 * k))
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xaa4) /\
         read SP s = tp /\
         (t < 2 * n ==> read (memory :> bytes(rp,4 * k)) s = t MOD n))
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE [Q0; Q1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,16 * k)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` (ASSUME_TAC o SYM) o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add (tp:int32) (word(4 * k))) 4` ASSUME_TAC THENL
   [NOHW_NOWRAP_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (word_add (tp:int32) (word(4 * k)))` ASSUME_TAC THENL
   [NEON_ALIGNED_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `2 * m` `pc + 0xa08` `pc + 0xa2c`
   `\i (s:aarch32state). neon_sub_inv k np rp tp n t i s` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[neon_sub_inv] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0; NOHW_BYTES_0; MOD_1; ADD_CLAUSES; MULT_CLAUSES] THEN
    GHOST_INTRO_TAC `q5:int128` `read Q5` THEN
    ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[NEON_SHL2; WORD_RULE `word_sub (x:int32) (word 0) = x`; INT_SUB_RZERO;
                    BITVAL_CLAUSES] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    REWRITE_TAC[NOHW_BYTES_SNOC] THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `t DIV 2 EXP (32 * k) < 2 EXP 32`
      (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
      ASM_REWRITE_TAC[ARITH_RULE `32 * k + 32 = 32 * (k + 1)`]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `n:num`; `t:num`;
                  `i:num`; `pc:num`] NEON_SUB_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[];
      SUBGOAL_THEN `4 * (i + 1) < k <=> i + 1 < 2 * m` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    ALL_TAC]) THEN
  (REWRITE_TAC[neon_sub_inv] THEN
  SUBGOAL_THEN `4 * 2 * m = k /\ 16 * 2 * m = 4 * k` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  GHOST_INTRO_TAC `d:num` `read (memory :> bytes(rp,4 * k))` THEN
  GHOST_INTRO_TAC `cf:bool` `read CF` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `d + n MOD 2 EXP (32 * k) = t MOD 2 EXP (32 * k) + 2 EXP (32 * k) * bitval(~cf) /\
              d < 2 EXP (32 * k) /\ n < 2 EXP (32 * k)` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ASM_MESON_TAC[NOHW_BYTES_BOUND];
    STRIP_TAC] THEN
  ENSURES_WHILE_UP2_TAC `m:num` `pc + 0xa50` `pc + 0xaa4`
   `\i (s:aarch32state). neon_copy_inv k rp tp (t MOD 2 EXP (32 * k)) d
       (bitval(~cf) <= val(word(t DIV 2 EXP (32 * k)):int32)) i s`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[neon_copy_inv] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0; NOHW_BYTES_0; MOD_1; DIV_1; SUB_0; ADD_CLAUSES; MULT_CLAUSES] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NOHW_BYTES_LOW o check (fun th ->
      can (term_match [] `read (memory :> bytes(tp,4 * (k + 1))) s = t`) (concl th))) THEN
    MP_TAC(SPECL [`tp:int32`; `k + 1`; `k:num`; `s0:aarch32state`; `t:num`] MONT32_LOAD) THEN
    ASM_REWRITE_TAC[ARITH_RULE `k < k + 1`] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOHW_SBC_CF0]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `rp:int32`; `tp:int32`; `t MOD 2 EXP (32 * k)`; `d:num`;
                  `bitval(~cf) <= val(word(t DIV 2 EXP (32 * k)):int32)`;
                  `i:num`; `pc:num`] NEON_COPY_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[];
      SUBGOAL_THEN `8 * (i + 1) < k <=> i + 1 < m` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    REWRITE_TAC[neon_copy_inv] THEN ASM_REWRITE_TAC[SUB_REFL; MULT_CLAUSES] THEN
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `t DIV 2 EXP (32 * k) < 2 EXP 32` ASSUME_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
      ASM_REWRITE_TAC[ARITH_RULE `32 * k + 32 = 32 * (k + 1)`]; ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32] THEN
    REWRITE_TAC[COND_RAND; COND_RATOR; MOD_MOD_REFL] THEN ASM_SIMP_TAC[MOD_LT] THEN
    MP_TAC(ISPECL [`2 EXP (32 * k)`; `n:num`; `t:num`; `d:num`; `~cf`]
      NOHW_FINAL_ARITH) THEN
    UNDISCH_TAC
     `d + n MOD 2 EXP (32 * k) = t MOD 2 EXP (32 * k) + 2 EXP (32 * k) * bitval(~cf)` THEN
    ASM_SIMP_TAC[MOD_LT] THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The carry-resolving tail, 0x920 to 0x9f8: each column is two 64-bit lanes *)
(* L and H worth L + 2^16 H; the tail adds the carry into L, carries L's     *)
(* bits above 16 into H, stores L's and H's low 16 bits as one word, and     *)
(* carries H's bits above 16 into the next column.                           *)
(* ------------------------------------------------------------------------- *)

(* A column's value, from its two lanes. *)
let neon_col = new_definition
 `neon_col (q:int128) =
  val(word_subword q (0,64):int64) + 2 EXP 16 * val(word_subword q (64,64):int64)`;;

(* A column whose lanes the tail can add a carry below 2^48 to without
   overflowing. *)
let neon_colb = new_definition
 `neon_colb (q:int128) <=>
  val(word_subword q (0,64):int64) < 2 EXP 63 /\ val(word_subword q (64,64):int64) < 2 EXP 63`;;

(* One column of the tail: its stored word and outgoing carry hold the
   incoming carry plus the column. *)
let NEON_COL = prove
 (`!(l:int64) (h:int64) (c:int64).
     val l < 2 EXP 63 /\ val h < 2 EXP 63 /\ val c < 2 EXP 48
     ==> val(word_join (word_subword (word_add h (word_ushr (word_add l c) 16)) (0,16):int16)
                       (word_subword (word_add l c) (0,16):int16) :int32) +
         2 EXP 32 * val(word_ushr (word_add h (word_ushr (word_add l c) 16)) 16) =
         (val l + val c) + 2 EXP 16 * val h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add l c:int64) = val l + val c` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add h (word_ushr (word_add l c) 16):int64) =
                val h + (val l + val c) DIV 2 EXP 16` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    SUBGOAL_THEN `(val(l:int64) + val(c:int64)) DIV 2 EXP 16 <= val l + val c` MP_TAC THENL
     [REWRITE_TAC[DIV_LE]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_JOIN; VAL_WORD_SUBWORD; VAL_WORD_USHR; DIMINDEX_16; DIMINDEX_32;
                  DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  SPEC_TAC(`val(l:int64) + val(c:int64)`,`a:num`) THEN GEN_TAC THEN
  SUBGOAL_THEN `(65536 * (val(h:int64) + a DIV 65536) MOD 65536 + a MOD 65536) MOD 4294967296 =
                65536 * (val h + a DIV 65536) MOD 65536 + a MOD 65536` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`val(h:int64) + a DIV 65536`; `65536`] MOD_LT_EQ) THEN
    MP_TAC(SPECL [`a:num`; `65536`] MOD_LT_EQ) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`val(h:int64) + a DIV 65536`; `65536`] DIVISION) THEN
  MP_TAC(SPECL [`a:num`; `65536`] DIVISION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`(val(h:int64) + a DIV 65536) DIV 65536`,`q2:num`) THEN
  SPEC_TAC(`(val(h:int64) + a DIV 65536) MOD 65536`,`r2:num`) THEN
  SPEC_TAC(`a DIV 65536`,`q1:num`) THEN SPEC_TAC(`a MOD 65536`,`r1:num`) THEN
  ARITH_TAC);;

let NEON_USHR16_BOUND = prove
 (`!x:int64. val(word_ushr x 16) < 2 EXP 48`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR] THEN
  SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

(* Each column step's NEON_COL fact, as antecedents of the goal. *)
let NEON_COL_TAC : tactic = fun (asl,w) ->
  let pat = `word_ushr (word_add (h:int64) (word_ushr (word_add (l:int64) c) 16)) 16` in
  let ts = find_terms (can (term_match [] pat)) w in
  MAP_EVERY (fun t ->
    let i = term_match [] pat t in
    let l = instantiate i `l:int64` and h = instantiate i `h:int64`
    and c = instantiate i `c:int64` in
    MP_TAC(SPECL [l; h; c] NEON_COL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE REWRITE_TAC[NEON_USHR16_BOUND]);
      ALL_TAC]) ts (asl,w);;

(* Generalizes the goal's `val` terms, so linear arithmetic treats them as
   atoms. *)
let NEON_GEN_VAL_TAC : tactic = fun (asl,w) ->
  let ts = find_terms (fun t -> is_comb t &&
     (try fst(dest_const(rator t)) = "val" with Failure _ -> false)) w in
  MAP_EVERY (fun t -> SPEC_TAC(t, genvar(type_of t))) ts (asl,w);;

(* Folds the offsets a post-incremented register has gathered. *)
let NEON_NORM_REG_TAC c =
  FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),_) when c' = c ->
        ASSUME_TAC(CONV_RULE(RAND_CONV(DEPTH_CONV NUM_ADD_CONV))
          (REWRITE_RULE[NOHW_WORD_ADD_ASSOC] th))
    | _ -> failwith "NEON_NORM_REG_TAC");;

(* Eight columns from 0x940, with the first already folded into w and the
   carry out of it in d10, ending at the loop head again or past its BNE. *)
let NEON_TAIL_BLOCK = prove
 (`!r6 r7 r (w:int32) (cin:int64) q1 q2 q3 q4 q5 q6 q7 n0 n1 pc.
   8 <= r /\ r < 2 EXP 32 /\
   aligned 32 r6 /\ aligned 4 r7 /\ aarch32_nowrap r6 32 /\ aarch32_nowrap r7 32 /\
   nonoverlapping (r6,32) (r7,32) /\ nonoverlapping (r7,32) (word pc,0xab4) /\
   val cin < 2 EXP 48 /\
   neon_colb q1 /\ neon_colb q2 /\ neon_colb q3 /\ neon_colb q4 /\
   neon_colb q5 /\ neon_colb q6 /\ neon_colb q7
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x940) /\
         read R6 s = r6 /\ read R7 s = r7 /\ read R8 s = word r /\
         word_subword (read Q6 s) (0,32) = w /\
         word_subword (read Q5 s) (0,64) = cin /\
         read Q7 s = q1 /\ read Q8 s = q2 /\ read Q9 s = q3 /\ read Q10 s = q4 /\
         read Q11 s = q5 /\ read Q12 s = q6 /\ read Q13 s = q7 /\
         read (memory :> bytes128 r6) s = n0 /\
         read (memory :> bytes128 (word_add r6 (word 16))) s = n1)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(if 8 < r then pc + 0x920 else pc + 0x9f8) /\
         read R6 s = word_add r6 (word 32) /\ read R7 s = word_add r7 (word 32) /\
         read R8 s = word(r - 8) /\
         read Q6 s = n0 /\ read Q7 s = n1 /\
         val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
         read (memory :> bytes(r7,32)) s +
         2 EXP 256 * val(word_subword (read Q5 s) (0,64):int64) =
         val w + 2 EXP 32 * (val cin + neon_col q1 + 2 EXP 32 * neon_col q2 +
           2 EXP 64 * neon_col q3 + 2 EXP 96 * neon_col q4 + 2 EXP 128 * neon_col q5 +
           2 EXP 160 * neon_col q6 + 2 EXP 192 * neon_col q7))
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(r7,32)])`,
  (REWRITE_TAC[neon_colb] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 4 (word_add (r7:int32) (word j))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (r7:int32) (word j)) 4`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  GHOST_INTRO_TAC `q0:int128` `read Q6` THEN GHOST_INTRO_TAC `qc:int128` `read Q5` THEN
  ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOHW_WORD_ADD_ASSOC] o MATCH_MP READ_BYTES128_HALVES o check (fun th ->
    can (term_match [] `read (memory :> bytes128 a) s = x`) (concl th)))) THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
     RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV))) (1--46)) THEN
  (ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN
   REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
   ASM_SIMP_TAC[ARITH_RULE `r < 2 EXP 32 ==> r - 8 < 2 EXP 32`; MOD_LT] THEN
   ASM_SIMP_TAC[ARITH_RULE `8 <= r ==> (r - 8 = 0 <=> ~(8 < r))`] THEN
   REWRITE_TAC[NEON_USHR16_BOUND] THEN
   CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
   CONJ_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
   CONJ_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
   REWRITE_TAC[NEON_BYTES32] THEN ASM_REWRITE_TAC[neon_col]) THEN
  (CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[NEON_USHR16_BOUND] THEN
   NEON_COL_TAC THEN NEON_GEN_VAL_TAC THEN REPEAT GEN_TAC THEN ARITH_TAC));;

(* Eight columns from the loop head 0x920. *)
let NEON_TAIL_STEP = prove
 (`!r6 r7 r (cin:int64) q0 q1 n2 n3 n4 n5 n6 n7 n8 n9 r0 l0 v0 v l pc.
   8 <= r /\ r < 2 EXP 32 /\
   aligned 32 r6 /\ aligned 4 r7 /\ aarch32_nowrap r6 128 /\ aarch32_nowrap r7 32 /\
   nonoverlapping (r6,128 + l) (r7,32) /\ nonoverlapping (r0,l0) (r7,32) /\
   nonoverlapping (r7,32) (word pc,0xab4) /\
   val cin < 2 EXP 48 /\
   neon_colb q0 /\ neon_colb q1 /\ neon_colb n2 /\ neon_colb n3 /\ neon_colb n4 /\
   neon_colb n5 /\ neon_colb n6 /\ neon_colb n7
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x920) /\
         read R6 s = r6 /\ read R7 s = r7 /\ read R8 s = word r /\
         word_subword (read Q5 s) (0,64) = cin /\ read Q6 s = q0 /\ read Q7 s = q1 /\
         read (memory :> bytes128 r6) s = n2 /\
         read (memory :> bytes128 (word_add r6 (word 16))) s = n3 /\
         read (memory :> bytes128 (word_add r6 (word 32))) s = n4 /\
         read (memory :> bytes128 (word_add r6 (word 48))) s = n5 /\
         read (memory :> bytes128 (word_add r6 (word 64))) s = n6 /\
         read (memory :> bytes128 (word_add r6 (word 80))) s = n7 /\
         read (memory :> bytes128 (word_add r6 (word 96))) s = n8 /\
         read (memory :> bytes128 (word_add r6 (word 112))) s = n9 /\
         read (memory :> bytes(word_add r6 (word 128),l)) s = v /\
         read (memory :> bytes(r0,l0)) s = v0)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(if 8 < r then pc + 0x920 else pc + 0x9f8) /\
         read R6 s = word_add r6 (word 128) /\ read R7 s = word_add r7 (word 32) /\
         read R8 s = word(r - 8) /\ read Q6 s = n8 /\ read Q7 s = n9 /\
         val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
         read (memory :> bytes(r7,32)) s +
         2 EXP 256 * val(word_subword (read Q5 s) (0,64):int64) =
         val cin + neon_col q0 + 2 EXP 32 * neon_col q1 + 2 EXP 64 * neon_col n2 +
         2 EXP 96 * neon_col n3 + 2 EXP 128 * neon_col n4 + 2 EXP 160 * neon_col n5 +
         2 EXP 192 * neon_col n6 + 2 EXP 224 * neon_col n7 /\
         read (memory :> bytes(word_add r6 (word 128),l)) s = v /\
         read (memory :> bytes(r0,l0)) s = v0)
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(r7,32)])`,
  (REWRITE_TAC[neon_colb] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 4 (word_add (r7:int32) (word j))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (r7:int32) (word j)) 4`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 32 (word_add (r6:int32) (word j))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC])
   [32; 64; 96] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (r6:int32) (word j)) 32`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [32; 64; 96] THEN
  GHOST_INTRO_TAC `qc:int128` `read Q5` THEN
  ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOHW_WORD_ADD_ASSOC] o MATCH_MP READ_BYTES128_HALVES o check (fun th ->
    can (term_match [] `read (memory :> bytes128 a) s = x`) (concl th)))) THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
     NEON_NORM_REG_TAC `R6` THEN
     RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV))) (1--54)) THEN
  (ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN
   REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
   ASM_SIMP_TAC[ARITH_RULE `r < 2 EXP 32 ==> r - 8 < 2 EXP 32`; MOD_LT] THEN
   ASM_SIMP_TAC[ARITH_RULE `8 <= r ==> (r - 8 = 0 <=> ~(8 < r))`] THEN
   CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
   CONJ_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
   CONJ_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
   REWRITE_TAC[NEON_BYTES32] THEN ASM_REWRITE_TAC[neon_col] THEN
   CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[NEON_USHR16_BOUND] THEN
   NEON_COL_TAC THEN NEON_GEN_VAL_TAC THEN REPEAT GEN_TAC THEN ARITH_TAC));;

(* The 128-bit column at 16i bytes into a region of n columns. *)
let NEON_LOAD128 = prove
 (`!(p:int32) n i s v.
     read (memory :> bytes(p,16 * n)) s = v /\ i < n
     ==> read (memory :> bytes128(word_add p (word(16 * i)))) s =
         word(v DIV 2 EXP (128 * i))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_THEN `read (memory :> bytes(p:int32,16 * n)) s = v` (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `128 * i = 8 * (16 * i)`; READ_BYTES_DIV] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_128; ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> MIN (16 * n - 16 * i) 16 = 16`] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read]);;

(* The columns from the m-th on. *)
let NEON_REST128 = prove
 (`!(p:int32) n m s v.
     read (memory :> bytes(p,16 * n)) s = v
     ==> read (memory :> bytes(word_add p (word(16 * m)),16 * (n - m))) s =
         v DIV 2 EXP (128 * m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `128 * m = 8 * (16 * m)`; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `16 * (n - m) = 16 * n - 16 * m`]);;

(* The value of the first j columns of cols. *)
let neon_cols = define
 `(neon_cols (cols:num) 0 = 0) /\
  (neon_cols cols (SUC j) =
   neon_cols cols j + 2 EXP (32 * j) * neon_col(word(cols DIV 2 EXP (128 * j)):int128))`;;

let NEON_COLS_STEP8 = prove
 (`!cols i.
     neon_cols cols (8 * i + 8) =
     neon_cols cols (8 * i) +
     2 EXP (32 * (8 * i)) *
     (neon_col(word(cols DIV 2 EXP (128 * (8 * i)))) +
      2 EXP 32 * neon_col(word(cols DIV 2 EXP (128 * (8 * i + 1)))) +
      2 EXP 64 * neon_col(word(cols DIV 2 EXP (128 * (8 * i + 2)))) +
      2 EXP 96 * neon_col(word(cols DIV 2 EXP (128 * (8 * i + 3)))) +
      2 EXP 128 * neon_col(word(cols DIV 2 EXP (128 * (8 * i + 4)))) +
      2 EXP 160 * neon_col(word(cols DIV 2 EXP (128 * (8 * i + 5)))) +
      2 EXP 192 * neon_col(word(cols DIV 2 EXP (128 * (8 * i + 6)))) +
      2 EXP 224 * neon_col(word(cols DIV 2 EXP (128 * (8 * i + 7)))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * i + 8 = SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(8 * i))))))))`] THEN
  REWRITE_TAC[neon_cols] THEN REWRITE_TAC[ADD1; GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  MAP_EVERY (fun j -> SPEC_TAC(mk_comb(`neon_col`, mk_comb(`word:num->int128`,
      mk_binop `DIV` `cols:num` (mk_binop `EXP` `2`
        (if j = 0 then `128 * 8 * i` else
         mk_binop `+` `128 * 8 * i` (mk_small_numeral (128 * j)))))), genvar `:num`))
   (0--7) THEN
  SPEC_TAC(`neon_cols cols (8 * i)`,`z:num`) THEN
  SPEC_TAC(`2 EXP (32 * 8 * i)`,`e:num`) THEN
  REPEAT GEN_TAC THEN CONV_TAC NUM_RING);;

(* After the i-th eight columns of the tail, at its loop head: z's low 8i
   words and the carry hold cin plus those columns, the next two columns are
   in q6 and q7, and the rest are still in the frame. *)
let neon_tail_inv = new_definition
 `neon_tail_inv (k:num) (tp:int32) (cols:num) (cin:num) (i:num) s <=>
    read R6 s = word_add tp (word(128 * i + 32)) /\
    read R7 s = word_add tp (word(32 * i)) /\
    read R8 s = word(k - 8 * i) /\
    read Q6 s = word(cols DIV 2 EXP (128 * (8 * i))) /\
    read Q7 s = word(cols DIV 2 EXP (128 * (8 * i + 1))) /\
    val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
    read (memory :> bytes(tp,4 * (8 * i))) s +
    2 EXP (32 * (8 * i)) * val(word_subword (read Q5 s) (0,64):int64) =
    cin + neon_cols cols (8 * i) /\
    read (memory :> bytes(word_add tp (word(128 * i + 32)),16 * (k - 8 * i))) s =
    cols DIV 2 EXP (128 * (8 * i + 2))`;;

(* Loads a column from the frame, in the form NEON_TAIL_STEP takes it. *)
let NEON_LOADCOL_TAC m : tactic =
  MP_TAC(SPECL [`word_add tp (word(128 * i + 32)):int32`; `k - 8 * i`; mk_small_numeral m;
                `s:aarch32state`; `cols DIV 2 EXP (128 * (8 * i + 2))`] NEON_LOAD128) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[WORD_ADD_0; DIV_DIV; GSYM EXP_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN REPEAT AP_TERM_TAC THEN ARITH_TAC;;

(* One pass of the tail loop. *)
let NEON_TAIL_BODY = prove
 (`!k tp cols cin i pc.
   8 * (i + 1) <= k /\ 16 * k + 32 <= 2 EXP 32 /\ aligned 32 tp /\
   aarch32_nowrap tp (16 * k + 32) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4) /\
   (!j. j < k ==> neon_colb(word(cols DIV 2 EXP (128 * j))))
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x920) /\
         neon_tail_inv k tp cols cin i s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(if 8 * (i + 1) < k then pc + 0x920 else pc + 0x9f8) /\
         neon_tail_inv k tp cols cin (i + 1) s)
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k)])`,
  (REWRITE_TAC[neon_tail_inv] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `q5:int128` `read Q5` THEN
  GHOST_INTRO_TAC `ov:num` `read (memory :> bytes(tp,4 * (8 * i)))` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `val(word_subword (q5:int128) (0,64):int64) < 2 EXP 48 /\
              ov + 2 EXP (32 * (8 * i)) * val(word_subword (q5:int128) (0,64):int64) =
              cin + neon_cols cols (8 * i)` THEN
  CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  (MP_TAC(SPECL [`word_add tp (word(128 * i + 32)):int32`; `word_add tp (word(32 * i)):int32`;
     `k - 8 * i`; `word_subword (q5:int128) (0,64):int64`;
     `word(cols DIV 2 EXP (128 * (8 * i))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * i + 1))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * i + 2))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * i + 3))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * i + 4))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * i + 5))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * i + 6))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * i + 7))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * (i + 1)))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * (i + 1) + 1))):int128`;
     `tp:int32`; `4 * (8 * i)`; `ov:num`;
     `cols DIV 2 EXP (128 * (8 * (i + 1) + 2))`; `16 * (k - 8 * (i + 1))`; `pc:num`]
    NEON_TAIL_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC NEON_ALIGNED_ADD THEN CONJ_TAC THENL
      [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
       CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
       ALL_TAC] THEN NEON_DIVIDES_TAC THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE THEN NO_TAC) THEN
    TRY(NOHW_NOWRAP_TAC THEN NO_TAC) THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC);
    ALL_TAC]) THEN
  (DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
   REPEAT CONJ_TAC THENL
   [(GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THEN TRY(FIRST (map (fun m -> NEON_LOADCOL_TAC m THEN NO_TAC) (0--7)))) THEN
    (MP_TAC(SPECL [`word_add tp (word(128 * i + 32)):int32`; `k - 8 * i`; `8`; `s:aarch32state`;
                 `cols DIV 2 EXP (128 * (8 * i + 2))`] NEON_REST128) THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
   REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; ARITH_RULE `k - 8 * i - 8 = k - 8 * (i + 1)`] THEN
   DISCH_THEN SUBST1_TAC THEN REPEAT AP_TERM_TAC THEN ARITH_TAC);
    (GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE[NOHW_WORD_ADD_ASSOC;
     ARITH_RULE `(128 * i + 32) + 128 = 128 * (i + 1) + 32 /\ 32 * i + 32 = 32 * (i + 1) /\
                 k - 8 * i - 8 = k - 8 * (i + 1)`]) THEN
   ASM_REWRITE_TAC[] THEN
   ASM_SIMP_TAC[ARITH_RULE `8 * (i + 1) <= k ==> (8 < k - 8 * i <=> 8 * (i + 1) < k)`] THEN
   REWRITE_TAC[NEON_BYTES_SNOC8; ARITH_RULE `8 * (i + 1) = 8 * i + 8`; NEON_COLS_STEP8] THEN
   ASM_REWRITE_TAC[]) THEN
    (REWRITE_TAC[ARITH_RULE `32 * (8 * i + 8) = 32 * 8 * i + 256`; EXP_ADD] THEN
   FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `neon_cols` (concl th))) THEN
   FIRST_X_ASSUM(MP_TAC o check (fun th ->
     can (term_match [] `read (memory :> bytes(a,32)) s + 2 EXP 256 * x = y`) (concl th))) THEN
   REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC REAL_RING);
    SUBSUMED_MAYCHANGE_TAC]));;

(* The tail loop, from its head after the first eight columns to its exit. *)
let NEON_TAIL_LOOP = prove
 (`!k m tp cols cin pc.
   k = 8 * m /\ 2 <= m /\ 16 * k + 32 <= 2 EXP 32 /\ aligned 32 tp /\
   aarch32_nowrap tp (16 * k + 32) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4) /\
   (!j. j < k ==> neon_colb(word(cols DIV 2 EXP (128 * j))))
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x920) /\ neon_tail_inv k tp cols cin 1 s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x9f8) /\ neon_tail_inv k tp cols cin m s)
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k)])`,
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_AUP2_TAC `1` `m:num` `pc + 0x920` `pc + 0x9f8`
   `\i (s:aarch32state). neon_tail_inv k tp cols cin i s` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `tp:int32`; `cols:num`; `cin:num`; `i:num`; `pc:num`]
      NEON_TAIL_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[];
      SUBGOAL_THEN `8 * (i + 1) < k <=> i + 1 < m` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      SUBSUMED_MAYCHANGE_TAC];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* A column the tail folds in without a carry, as its two lanes. *)
let NEON_COL0 = prove
 (`!(l:int64) (h:int64).
     val l < 2 EXP 63 /\ val h < 2 EXP 63
     ==> val(word_join (word_subword (word_add h (word_ushr l 16)) (0,16):int16)
                       (word_subword l (0,16):int16) :int32) +
         2 EXP 32 * val(word_ushr (word_add h (word_ushr l 16)) 16) =
         val l + 2 EXP 16 * val h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:int64`; `h:int64`; `word 0:int64`] NEON_COL) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; VAL_WORD_0; ADD_CLAUSES] THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[]]);;

(* The first column, which the tail folds in without a carry. *)
let NEON_COLQ0 = prove
 (`!q:int128.
     neon_colb q
     ==> val(word_join (word_subword (word_add (word_subword q (64,64):int64)
                          (word_ushr (word_subword q (0,64):int64) 16)) (0,16):int16)
                       (word_subword q (0,16):int16) :int32) +
         2 EXP 32 * val(word_ushr (word_add (word_subword q (64,64):int64)
                                   (word_ushr (word_subword q (0,64):int64) 16)) 16) =
         neon_col q`,
  GEN_TAC THEN REWRITE_TAC[neon_colb; neon_col] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_subword (q:int128) (0,64):int64`; `word_subword (q:int128) (64,64):int64`]
    NEON_COL0) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

(* Applies a lemma `ensures P' Q' R'` to the goal `ensures P Q R`, leaving P'
   from P's facts at s0 and Q from Q''s at s1, with the facts at s0 about
   what R' leaves alone carried over to s1. Each conjunct is simplified on
   its own, since one whose P' is P would otherwise vanish. *)
let NEON_SUBLEMMA_TAC : tactic =
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN CONJ_TAC THENL
   [REWRITE_TAC[] THEN X_GEN_TAC `s0:aarch32state` THEN STRIP_TAC;
    REWRITE_TAC[] THEN
    CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC THEN NO_TAC; ALL_TAC] THEN
    X_GEN_TAC `s0:aarch32state` THEN X_GEN_TAC `s1:aarch32state` THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
    PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ASSIGNS_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    ASSUMPTION_STATE_UPDATE_TAC THEN DISCH_THEN(K ALL_TAC)];;

(* The tail of the k = 8n path, 0x8f0 to 0x9f8: wipes the smashed b and m
   below tp, folds the first column in without a carry, then the remaining
   eight-column passes; z's low k words and the final carry hold the
   columns' value. *)
let NEON_TAIL_8N = prove
 (`!k m sp0 tp cols pc.
  8 * m = k /\ 2 <= m /\ 16 * k + 32 <= 2 EXP 32 /\
  word_add sp0 (word 128) = tp /\ aligned 32 sp0 /\ aligned 32 tp /\
  aarch32_nowrap sp0 128 /\ aarch32_nowrap tp (16 * k + 32) /\
  nonoverlapping (sp0,128) (tp,16 * k + 32) /\
  nonoverlapping (sp0,128) (word pc,0xab4) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4) /\
  (!j. j < k ==> neon_colb(word(cols DIV 2 EXP (128 * j))))
  ==> ensures aarch32
   (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
        read PC s = word(pc + 0x8f0) /\
        read SP s = sp0 /\ read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
        read Q6 s = word cols /\
        read Q7 s = word(cols DIV 2 EXP 128) /\ read Q8 s = word(cols DIV 2 EXP 256) /\
        read Q9 s = word(cols DIV 2 EXP 384) /\ read Q10 s = word(cols DIV 2 EXP 512) /\
        read Q11 s = word(cols DIV 2 EXP 640) /\ read Q12 s = word(cols DIV 2 EXP 768) /\
        read Q13 s = word(cols DIV 2 EXP 896) /\
        read (memory :> bytes(tp,16 * (k + 2))) s = cols)
   (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
        read PC s = word(pc + 0x9f8) /\
        read SP s = tp /\ read R7 s = word_add tp (word(4 * k)) /\
        val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
        read (memory :> bytes(tp,4 * k)) s +
        2 EXP (32 * k) * val(word_subword (read Q5 s) (0,64):int64) = neon_cols cols k)
   (MAYCHANGE [PC; R6; R7; R8; SP] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
    MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes(sp0,128); memory :> bytes(tp,4 * k)])`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x940`
   `\s. read SP s = tp /\ read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
        read R7 s = tp /\ read R8 s = word k /\
        val(word_subword (read Q6 s) (0,32):int32) +
        2 EXP 32 * val(word_subword (read Q5 s) (0,64):int64) = neon_col(word cols:int128) /\
        val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
        read Q7 s = word(cols DIV 2 EXP 128) /\ read Q8 s = word(cols DIV 2 EXP 256) /\
        read Q9 s = word(cols DIV 2 EXP 384) /\ read Q10 s = word(cols DIV 2 EXP 512) /\
        read Q11 s = word(cols DIV 2 EXP 640) /\ read Q12 s = word(cols DIV 2 EXP 768) /\
        read Q13 s = word(cols DIV 2 EXP 896) /\
        read (memory :> bytes128 (word_add tp (word 128))) s = word(cols DIV 2 EXP 1024) /\
        read (memory :> bytes128 (word_add tp (word 144))) s = word(cols DIV 2 EXP 1152) /\
        read (memory :> bytes(word_add tp (word 160),16 * (k - 8))) s = cols DIV 2 EXP 1280` THEN
  CONJ_TAC) THENL
  [MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 32 (word_add (sp0:int32) (word j))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC])
   [32; 64; 96] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (sp0:int32) (word j)) 32`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [32; 64; 96] THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1; neon_colb] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `qc:int128` `read Q5` THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (j,e) -> MP_TAC(SPECL [`tp:int32`; `k + 2`; mk_small_numeral j;
      `s0:aarch32state`; `cols:num`] NEON_LOAD128) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN DISCH_TAC) [8,1024; 9,1152] THEN
  MP_TAC(SPECL [`tp:int32`; `k + 2`; `10`; `s0:aarch32state`; `cols:num`] NEON_REST128) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[ARITH_RULE `(k + 2) - 10 = k - 8`] THEN DISCH_TAC THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
     RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV))) (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[NEON_USHR16_BOUND] THEN
  MATCH_MP_TAC NEON_COLQ0 THEN ASM_REWRITE_TAC[neon_colb];
   (ENSURES_SEQUENCE_TAC `pc + 0x920`
   `\s. read SP s = tp /\ neon_tail_inv k tp cols 0 1 s` THEN CONJ_TAC) THENL
    [(GHOST_INTRO_TAC `q6:int128` `read Q6` THEN GHOST_INTRO_TAC `q5:int128` `read Q5` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `val(word_subword (q6:int128) (0,32):int32) +
              2 EXP 32 * val(word_subword (q5:int128) (0,64):int64) = neon_col(word cols:int128) /\
              val(word_subword (q5:int128) (0,64):int64) < 2 EXP 48` THEN
  CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`word_add tp (word 128):int32`; `tp:int32`; `k:num`;
     `word_subword (q6:int128) (0,32):int32`; `word_subword (q5:int128) (0,64):int64`;
     `word(cols DIV 2 EXP 128):int128`; `word(cols DIV 2 EXP 256):int128`;
     `word(cols DIV 2 EXP 384):int128`; `word(cols DIV 2 EXP 512):int128`;
     `word(cols DIV 2 EXP 640):int128`; `word(cols DIV 2 EXP 768):int128`;
     `word(cols DIV 2 EXP 896):int128`;
     `word(cols DIV 2 EXP (128 * (8 * 1))):int128`;
     `word(cols DIV 2 EXP (128 * (8 * 1 + 1))):int128`; `pc:num`] NEON_TAIL_BLOCK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE THEN NO_TAC) THEN
    TRY(MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
        CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(NOHW_NOWRAP_TAC THEN NO_TAC) THEN
    TRY(MP_TAC(SPECL [`tp:int32`; `16 * k + 32`; `0`; `32`] AARCH32_NOWRAP_OFFSET) THEN
        REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    W(fun (asl,w) ->
      let e = rand(rand(rand(rand w))) in
      let j = mk_small_numeral(dest_small_numeral e / 128) in
      FIRST_ASSUM(MP_TAC o SPEC j o check (is_forall o concl)) THEN
      CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);
    ALL_TAC]) THEN
     (NEON_SUBLEMMA_TAC THENL
   [REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[neon_tail_inv; NOHW_WORD_ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `8 * m = k /\ 2 <= m ==> 8 < k`] THEN
    MP_TAC(SPECL [`cols:num`; `0`] NEON_COLS_STEP8) THEN
    CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
    REWRITE_TAC[neon_cols; EXP; DIV_1; MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `read (memory :> bytes(a,32)) s + 2 EXP 256 * x = y`) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `val(word_subword (q6:int128) (0,32):int32) + 2 EXP 32 * x = y`) (concl th))) THEN
    DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; POP_ASSUM MP_TAC THEN ARITH_TAC]]);
     MP_TAC(SPECL [`k:num`; `m:num`; `tp:int32`; `cols:num`; `0`; `pc:num`] NEON_TAIL_LOOP) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   NEON_SUBLEMMA_TAC THENL
    [ASM_REWRITE_TAC[];
     FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[neon_tail_inv] o
       check (fun th -> free_in `neon_tail_inv` (concl th))) THEN
     FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `8 * m = k`)) THEN
     ASM_REWRITE_TAC[ADD_CLAUSES] THEN
     AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The k = 8 path, 0x01c to 0x18c: all eight columns stay in q6-q13, one pass  *)
(* of b's words at a time.                                                     *)
(* ------------------------------------------------------------------------- *)

(* Both lanes of a column below b. *)
let neon_lt = new_definition
 `neon_lt b (q:int128) <=>
  val(word_subword q (0,64):int64) < b /\ val(word_subword q (64,64):int64) < b`;;

(* One VMLAL.U32 pair: q plus u's low and high halfwords times y, in its
   two lanes. *)
let neon_mla = new_definition
 `neon_mla (q:int128) (u:int32) (y:int32) =
  (word_join
   (word_add (word_subword q (64,64):int64)
     (word_mul (word_zx (word_join (word 0:int16) (word_subword u (16,16):int16):int32))
               (word_zx y)))
   (word_add (word_subword q (0,64):int64)
     (word_mul (word_zx (word_join (word 0:int16) (word_subword u (0,16):int16):int32))
               (word_zx y))):int128)`;;

(* The incoming carry added to a column's low lane. *)
let neon_addc = new_definition
 `neon_addc (q:int128) (c:int64) =
  (word_join (word_subword q (64,64):int64) (word_add (word_subword q (0,64):int64) c):int128)`;;

(* The quotient word: the column's low word times -1/n mod 2^32. *)
let neon_m = new_definition
 `neon_m (q:int128) (w:int32) =
  word_mul (word_subword (word_add (word_shl (word_subword q (64,64):int64) 16)
                                   (word_subword q (0,64):int64)) (0,32):int32) w`;;

(* The carry out of a column 2^32 divides: ((l >> 16) + h) >> 16. *)
let neon_carry = new_definition
 `neon_carry (q:int128) =
  word_ushr (word_add (word_ushr (word_subword q (0,64):int64) 16) (word_subword q (64,64))) 16`;;

(* A smashed multiplier's halfwords. *)
let NEON_HALF = prove
 (`!u:int32.
     val(word_join (word 0:int16) (word_subword u (0,16):int16):int32) = val u MOD 2 EXP 16 /\
     val(word_join (word 0:int16) (word_subword u (16,16):int16):int32) = val u DIV 2 EXP 16`,
  GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_JOIN; VAL_WORD_SUBWORD; VAL_WORD_0; DIMINDEX_16; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1; MULT_CLAUSES; ADD_CLAUSES; MOD_MOD_REFL] THEN
  MP_TAC(ISPEC `u:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(u:int32) DIV 65536 < 65536` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 65536 ==> x < 4294967296`] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(SPECL [`val(u:int32)`; `65536`] MOD_LT_EQ) THEN ARITH_TAC);;

(* One lane of a VMLAL.U32 by a halfword, without overflow. *)
let NEON_LANE = prove
 (`!(x:int64) (u:int32) (y:int32) b.
     val x < b /\ b + 2 EXP 48 <= 2 EXP 64 /\ val u < 2 EXP 16
     ==> val(word_add x (word_mul (word_zx u) (word_zx y))) = val x + val u * val y /\
         val x + val u * val y < b + 2 EXP 48`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(u:int32) * val(y:int32) < 2 EXP 48` ASSUME_TAC THENL
   [SUBGOAL_THEN `val(u:int32) * val(y:int32) < 2 EXP 16 * 2 EXP 32` MP_TAC THENL
     [MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32];
      REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(word_mul (word_zx (u:int32)) (word_zx (y:int32)):int64) = val u * val y`
  SUBST1_TAC THENL
   [SIMP_TAC[VAL_WORD_MUL; VAL_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN ASM_ARITH_TAC);;

let NEON_MLA = prove
 (`!b q u y. neon_lt b q /\ b + 2 EXP 48 <= 2 EXP 64
     ==> neon_lt (b + 2 EXP 48) (neon_mla q u y) /\
         neon_col(neon_mla q u y) = neon_col q + val u * val y`,
  REWRITE_TAC[neon_lt; neon_col; neon_mla] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  SUBGOAL_THEN `val(u:int32) MOD 2 EXP 16 < 2 EXP 16 /\ val u DIV 2 EXP 16 < 2 EXP 16`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(ISPEC `u:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`word_subword (q:int128) (0,64):int64`;
                `word_join (word 0:int16) (word_subword (u:int32) (0,16):int16):int32`;
                `y:int32`; `b:num`] NEON_LANE) THEN
  MP_TAC(SPECL [`word_subword (q:int128) (64,64):int64`;
                `word_join (word 0:int16) (word_subword (u:int32) (16,16):int16):int32`;
                `y:int32`; `b:num`] NEON_LANE) THEN
  ASM_REWRITE_TAC[NEON_HALF] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`val(u:int32)`; `2 EXP 16`] (CONJUNCT2 DIVISION_SIMP)) THEN
  SPEC_TAC(`val(u:int32) DIV 2 EXP 16`,`hh:num`) THEN
  SPEC_TAC(`val(u:int32) MOD 2 EXP 16`,`ll:num`) THEN
  SPEC_TAC(`val(u:int32)`,`uu:num`) THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUM_RING);;

let NEON_ADDC = prove
 (`!b q c. neon_lt b q /\ b + 2 EXP 48 <= 2 EXP 64 /\ val(c:int64) < 2 EXP 48
     ==> neon_lt (b + 2 EXP 48) (neon_addc q c) /\
         neon_col(neon_addc q c) = neon_col q + val c`,
  REWRITE_TAC[neon_lt; neon_col; neon_addc] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  SUBGOAL_THEN `val(word_add (word_subword (q:int128) (0,64):int64) c) =
                val(word_subword q (0,64):int64) + val c` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* The carry is exact: 2^32 divides the column. *)
let NEON_CARRY = prove
 (`!q. neon_lt (2 EXP 63) q /\ 2 EXP 32 divides neon_col q
       ==> val(neon_carry q) = neon_col q DIV 2 EXP 32`,
  REWRITE_TAC[neon_lt; neon_col; neon_carry] THEN GEN_TAC THEN
  SPEC_TAC(`word_subword (q:int128) (64,64):int64`,`h:int64`) THEN
  SPEC_TAC(`word_subword (q:int128) (0,64):int64`,`l:int64`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_TAC `d:num`)) THEN
  REWRITE_TAC[VAL_WORD_USHR] THEN
  SUBGOAL_THEN `val(word_add (word_ushr l 16) h:int64) = val l DIV 2 EXP 16 + val h`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`val(l:int64)`; `2 EXP 16`] DIV_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(h:int64) <= 2 EXP 16 * d` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(l:int64) = 2 EXP 16 * (2 EXP 16 * d - val(h:int64))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN ASM_SIMP_TAC[SUB_ADD] THEN
  REWRITE_TAC[LEFT_SUB_DISTRIB; MULT_ASSOC; GSYM EXP_ADD; ARITH_RULE `16 + 16 = 32`] THEN
  SUBGOAL_THEN `2 EXP 16 * val(h:int64) <= 2 EXP 32 * d` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP 16 * 2 EXP 16`; GSYM MULT_ASSOC] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_ADD] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let NEON_MOD64_32 = prove
 (`!x a b. x MOD 2 EXP 64 MOD 2 EXP 32 = x MOD 2 EXP 32 /\
           (a MOD 2 EXP 64 + b) MOD 2 EXP 32 = (a + b) MOD 2 EXP 32`,
  SUBGOAL_THEN `!x. x MOD 2 EXP 64 MOD 2 EXP 32 = x MOD 2 EXP 32` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`; MOD_MOD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN ASM_REWRITE_TAC[]);;

(* The quotient word cancels the column's low word. *)
let NEON_M = prove
 (`!q w n y. (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\ val(y:int32) = n MOD 2 EXP 32
     ==> 2 EXP 32 divides neon_col q + val(neon_m q w) * val y`,
  REWRITE_TAC[neon_col; neon_m] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`word_subword (q:int128) (64,64):int64`,`h:int64`) THEN
  SPEC_TAC(`word_subword (q:int128) (0,64):int64`,`l:int64`) THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `w:int32`;
    `word_subword (word_add (word_shl (h:int64) 16) l) (0,32):int32`] NOHW_CANCEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int32) = val(y:int32)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_subword (word_add (word_shl (h:int64) 16) l) (0,32):int32) =
                (val l + 2 EXP 16 * val h) MOD 2 EXP 32` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD_ADD; VAL_WORD_SHL; DIMINDEX_32; DIMINDEX_64] THEN
    REWRITE_TAC[EXP; DIV_1; ARITH_RULE `MIN 32 32 = 32`] THEN
    REWRITE_TAC[NEON_MOD64_32] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_RING);;

(* A Q register's four words. *)
let NEON_VAL128_WORDS = prove
 (`!q:int128.
     val q = val(word_subword q (0,32):int32) + 2 EXP 32 * val(word_subword q (32,32):int32) +
             2 EXP 64 * val(word_subword q (64,32):int32) +
             2 EXP 96 * val(word_subword q (96,32):int32)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!j. val(word_subword (q:int128) (32 * j,32):int32) =
                    val(word(val q DIV 2 EXP (32 * j)):int32)` MP_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; ARITH_RULE `MIN 32 32 = 32`];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(map (fun j -> CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
    (SPEC (mk_small_numeral j) th)) (0--3) |> end_itlist CONJ)) THEN
  REWRITE_TAC[MULT_CLAUSES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(GEN `j:num` (SPECL [`val(q:int128)`; `j:num`] NOHW_MOD_STEP)) THEN DISCH_TAC THEN
  MAP_EVERY (fun j -> FIRST_ASSUM(MP_TAC o
      CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)) o
      SPEC (mk_small_numeral j))) (0--3) THEN
  REWRITE_TAC[EXP; MOD_1; MULT_CLAUSES; ADD_CLAUSES] THEN
  SUBGOAL_THEN `val(q:int128) MOD 2 EXP 128 = val q` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[GSYM DIMINDEX_128; VAL_BOUND]; ALL_TAC] THEN
  REWRITE_TAC[GSYM EXP] THEN ARITH_TAC);;

let NEON_LT_MONO = prove
 (`!b b' q. neon_lt b q /\ b <= b' ==> neon_lt b' q`,
  REWRITE_TAC[neon_lt] THEN ARITH_TAC);;

let NEON_WORD0 = prove
 (`!q:int128 n. val q + 2 EXP 128 * n = m ==> val(word_subword q (0,32):int32) = m MOD 2 EXP 32`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [NEON_VAL128_WORDS] THEN
  REWRITE_TAC[ARITH_RULE
   `(a + 2 EXP 32 * b + 2 EXP 64 * c + 2 EXP 96 * d) + 2 EXP 128 * e =
    (b + 2 EXP 32 * c + 2 EXP 64 * d + 2 EXP 96 * e) * 2 EXP 32 + a`] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[GSYM DIMINDEX_32; VAL_BOUND]);;

(* The terms of one k = 8 iteration: a's and n's words as the lanes of
   qa0, qa1, qn0 and qn1, the old columns q0-q7, the carry c and b's word b. *)
let neon_k8_aw j = if j < 4 then
    subst [mk_small_numeral(32 * j),`p:num`] `word_subword (qa0:int128) (p,32):int32`
  else subst [mk_small_numeral(32 * (j - 4)),`p:num`] `word_subword (qa1:int128) (p,32):int32`;;
let neon_k8_nw j = if j < 4 then
    subst [mk_small_numeral(32 * j),`p:num`] `word_subword (qn0:int128) (p,32):int32`
  else subst [mk_small_numeral(32 * (j - 4)),`p:num`] `word_subword (qn1:int128) (p,32):int32`;;
let neon_k8_q j = mk_var("q" ^ string_of_int j, `:int128`);;
let neon_k8_x0 = subst [neon_k8_aw 0,`a0:int32`]
  `neon_mla (neon_addc (q0:int128) (c:int64)) (b:int32) a0`;;
let neon_k8_m = subst [neon_k8_x0,`x:int128`] `neon_m x (w:int32)`;;
let neon_k8_col j =
  if j = 0 then subst [neon_k8_x0,`x:int128`; neon_k8_m,`m:int32`; neon_k8_nw 0,`y:int32`]
                  `neon_mla x m y`
  else subst [neon_k8_q j,`q:int128`; neon_k8_aw j,`a:int32`; neon_k8_m,`m:int32`;
              neon_k8_nw j,`y:int32`] `neon_mla (neon_mla q (b:int32) a) m y`;;
let neon_k8_sum f = end_itlist (fun x y -> mk_binop `(+):num->num->num` x y)
  (map (fun j -> let t = f j in if j = 0 then t else
     mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` (mk_small_numeral(32 * j))) t) (0--7));;

let NEON_K8_ITER_GOAL =
  let lts = list_mk_conj(map (fun j -> mk_comb(`neon_lt B`, neon_k8_q j)) (0--7)) in
  let lts' = list_mk_conj(map (fun j -> mk_comb(`neon_lt (B + 2 EXP 50)`, neon_k8_col j)) (1--7)) in
  let newsum = mk_binop `(+):num->num->num`
     (subst [neon_k8_col 0,`x:int128`] `val(neon_carry x)`)
     (end_itlist (fun x y -> mk_binop `(+):num->num->num` x y)
       (map (fun j -> let t = mk_comb(`neon_col`, neon_k8_col (j + 1)) in if j = 0 then t else
          mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` (mk_small_numeral(32 * j))) t)
        (0--6))) in
  let oldsum = neon_k8_sum (fun j -> mk_comb(`neon_col`, neon_k8_q j)) in
  list_mk_forall([`B:num`; `c:int64`] @ map neon_k8_q (0--7) @
                 [`b:int32`; `qa0:int128`; `qa1:int128`; `qn0:int128`; `qn1:int128`; `w:int32`; `n:num`],
   mk_imp(list_mk_conj [lts; `val(c:int64) < 2 EXP 48`; `B + 2 EXP 50 <= 2 EXP 63`;
                        `(n * val(w:int32) + 1 == 0) (mod (2 EXP 32))`;
                        `val(qn0:int128) + 2 EXP 128 * val(qn1:int128) = n`],
          mk_conj(lts', mk_eq(mk_binop `( * ):num->num->num` `2 EXP 32` newsum,
            list_mk_binop `(+):num->num->num`
             [`val(c:int64)`; oldsum;
              `val(b:int32) * (val(qa0:int128) + 2 EXP 128 * val(qa1:int128))`;
              subst [neon_k8_m,`m:int32`] `val(m:int32) * n`]))));;

(* One iteration's arithmetic: the new carry and columns 1-7, shifted down a
   word, hold the old ones plus b a and m n, over 2^32. *)
let NEON_K8_ITER = prove
 (NEON_K8_ITER_GOAL,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_subword (qn0:int128) (0,32):int32) = n MOD 2 EXP 32` ASSUME_TAC THENL
   [MATCH_MP_TAC NEON_WORD0 THEN EXISTS_TAC `val(qn1:int128)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:num`; `q0:int128`; `c:int64`] NEON_ADDC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`B + 2 EXP 48`; `neon_addc q0 c`; `b:int32`; neon_k8_aw 0] NEON_MLA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC (mk_eq(`x0:int128`, neon_k8_x0)) THEN
  ABBREV_TAC `m = neon_m x0 w` THEN
  MP_TAC(SPECL [`(B + 2 EXP 48) + 2 EXP 48`; `x0:int128`; `m:int32`; neon_k8_nw 0] NEON_MLA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`x0:int128`; `w:int32`; `n:num`; neon_k8_nw 0] NEON_M) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC (subst [neon_k8_nw 0,`y:int32`] `neon_mla x0 m y`) NEON_CARRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NEON_LT_MONO THEN
    EXISTS_TAC `((B + 2 EXP 48) + 2 EXP 48) + 2 EXP 48` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun j ->
    MP_TAC(SPECL [`B:num`; neon_k8_q j; `b:int32`; neon_k8_aw j] NEON_MLA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`B + 2 EXP 48`; subst [neon_k8_q j,`q:int128`; neon_k8_aw j,`a:int32`]
                    `neon_mla q b a`; `m:int32`; neon_k8_nw j] NEON_MLA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC]) (1--7) THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NEON_LT_MONO THEN
    EXISTS_TAC `(B + 2 EXP 48) + 2 EXP 48` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `2 EXP 32 divides x`) (concl th))) THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` MP_TAC) THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN MP_TAC th) THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[GSYM(ASSUME `val(word_subword (qn0:int128) (0,32):int32) = n MOD 2 EXP 32`)] THEN
  UNDISCH_TAC `val(qn0:int128) + 2 EXP 128 * val(qn1:int128) = n` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY (fun q -> GEN_REWRITE_TAC (RAND_CONV o DEPTH_CONV) [SPEC q NEON_VAL128_WORDS])
    [`qa0:int128`; `qa1:int128`; `qn0:int128`; `qn1:int128`] THEN
  CONV_TAC NUM_RING);;

let NEON_COL_0 = prove
 (`neon_col(word 0) = 0 /\ !b. 0 < b ==> neon_lt b (word 0)`,
  REWRITE_TAC[neon_col; neon_lt; WORD_SUBWORD_0; VAL_WORD_0] THEN ARITH_TAC);;

let NEON_CARRY_BOUND = prove
 (`!q. val(neon_carry q) < 2 EXP 48`,
  REWRITE_TAC[neon_carry; NEON_USHR16_BOUND]);;

(* The Montgomery invariant's step from word i of b to word i + 1. *)
let NEON_K8_INV_STEP = prove
 (`!i b a n q t t' (bw:int32) (m:int32).
     q < 2 EXP (32 * i) /\ 2 EXP (32 * i) * t = b MOD 2 EXP (32 * i) * a + q * n /\
     2 EXP 32 * t' = t + val bw * a + val m * n /\ bw = word(b DIV 2 EXP (32 * i))
     ==> ?q'. q' < 2 EXP (32 * (i + 1)) /\
              2 EXP (32 * (i + 1)) * t' = b MOD 2 EXP (32 * (i + 1)) * a + q' * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `q + 2 EXP (32 * i) * val(m:int32)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `m:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 EXP (32 * i) * val(m:int32) <= 2 EXP (32 * i) * (2 EXP 32 - 1)` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; EXP_ADD; LEFT_SUB_DISTRIB] THEN
    UNDISCH_TAC `q < 2 EXP (32 * i)` THEN
    SPEC_TAC(`2 EXP (32 * i)`,`e:num`) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `e <= e * 2 EXP 32` MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `e <= e * x <=> e * 1 <= e * x`; LE_MULT_LCANCEL] THEN ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NOHW_MOD_STEP; LEFT_ADD_DISTRIB; MULT_CLAUSES; EXP_ADD] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `2 EXP 32 * t' = t + val(bw:int32) * a + val(m:int32) * n` THEN
  UNDISCH_TAC `2 EXP (32 * i) * t = b MOD 2 EXP (32 * i) * a + q * n` THEN
  CONV_TAC NUM_RING);;

(* After i words of b: R2 points at word i, R9 counts the rest, q0-q3 hold a
   and n, d30's low word -1/n mod 2^32, each column's lanes are below
   2^50 (i + 1), and the carry and columns hold t with
   2^(32i) t = (b mod 2^(32i)) a + q n for some q below 2^(32i). *)
let neon_k8_inv = new_definition
 `neon_k8_inv (bp:int32) (b:num) (qa0:int128) (qa1:int128) (qn0:int128) (qn1:int128)
              (w:int32) (a:num) (n:num) (i:num) s <=>
    read R2 s = word_add bp (word(4 * i)) /\ read R9 s = word(8 - i) /\
    read Q0 s = qa0 /\ read Q1 s = qa1 /\ read Q2 s = qn0 /\ read Q3 s = qn1 /\
    word_subword (read Q15 s) (0,32) = w /\
    read (memory :> bytes(bp,4 * 8)) s = b /\
    val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
    neon_lt (2 EXP 50 * (i + 1)) (read Q6 s) /\ neon_lt (2 EXP 50 * (i + 1)) (read Q7 s) /\
    neon_lt (2 EXP 50 * (i + 1)) (read Q8 s) /\ neon_lt (2 EXP 50 * (i + 1)) (read Q9 s) /\
    neon_lt (2 EXP 50 * (i + 1)) (read Q10 s) /\ neon_lt (2 EXP 50 * (i + 1)) (read Q11 s) /\
    neon_lt (2 EXP 50 * (i + 1)) (read Q12 s) /\ neon_lt (2 EXP 50 * (i + 1)) (read Q13 s) /\
    ?q. q < 2 EXP (32 * i) /\
        2 EXP (32 * i) *
        (val(word_subword (read Q5 s) (0,64):int64) +
         neon_col(read Q6 s) + 2 EXP 32 * neon_col(read Q7 s) +
         2 EXP 64 * neon_col(read Q8 s) + 2 EXP 96 * neon_col(read Q9 s) +
         2 EXP 128 * neon_col(read Q10 s) + 2 EXP 160 * neon_col(read Q11 s) +
         2 EXP 192 * neon_col(read Q12 s) + 2 EXP 224 * neon_col(read Q13 s)) =
        b MOD 2 EXP (32 * i) * a + q * n`;;

let NEON_K8_BODY_GOAL = `!bp b qa0 qa1 qn0 qn1 w a n i pc.
   1 <= i /\ i < 8 /\ aligned 4 bp /\
   val qa0 + 2 EXP 128 * val qa1 = a /\ val qn0 + 2 EXP 128 * val qn1 = n /\
   (n * val w + 1 == 0) (mod (2 EXP 32))
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x0d0) /\ neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n i s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(if i + 1 < 8 then pc + 0x0d0 else pc + 0x16c) /\
         neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n (i + 1) s)
    (MAYCHANGE [PC; R2; R9] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,, MAYCHANGE [events])`;;

(* The stepper's terms for the iteration's results, as the k = 8 iteration's
   terms. *)
let neon_k8_inst t = subst [`word_subword (qc:int128) (0,64):int64`,`c:int64`; `bw:int32`,`b:int32`] t;;
let NEON_K8_NEAT_TAC : tactic =
  ASM_REWRITE_TAC[neon_mla; neon_m; neon_addc; neon_carry] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[];;
let neon_k8_neat s =
  let st = mk_var(s,`:aarch32state`) in
  let qr j = mk_comb(mk_comb(`read:(aarch32state,int128)component->aarch32state->int128`,
                       mk_const("Q" ^ string_of_int j,[])), st) in
  (subst [qr 5,`x:int128`; neon_k8_inst (neon_k8_col 0),`y:int128`]
     `word_subword (x:int128) (0,64):int64 = neon_carry y`) ::
  map (fun j -> mk_eq(qr (5 + j), neon_k8_inst (neon_k8_col j))) (1--7) @
  [mk_eq(qr 13, `word 0:int128`)];;

let neon_k8_t = `val(word_subword (qc:int128) (0,64):int64) +
         neon_col q0 + 2 EXP 32 * neon_col q1 +
         2 EXP 64 * neon_col q2 + 2 EXP 96 * neon_col q3 +
         2 EXP 128 * neon_col q4 + 2 EXP 160 * neon_col q5 +
         2 EXP 192 * neon_col q6 + 2 EXP 224 * neon_col q7`;;

(* One word of b, 0x0d0 back to 0x0d0, or on to 0x16c after the last. *)
let NEON_K8_BODY = prove
 (NEON_K8_BODY_GOAL,
  REWRITE_TAC[neon_k8_inv] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (word_add bp (word(4 * i)):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN NEON_DIVIDES_TAC; ALL_TAC] THEN
  GHOST_INTRO_TAC `qz4:int128` `read Q4` THEN GHOST_INTRO_TAC `qz14:int128` `read Q14` THEN
  GHOST_INTRO_TAC `qz15:int128` `read Q15` THEN GHOST_INTRO_TAC `qc:int128` `read Q5` THEN
  MAP_EVERY (fun (r,v) -> GHOST_INTRO_TAC v r)
   (zip [`read Q6`; `read Q7`; `read Q8`; `read Q9`; `read Q10`; `read Q11`; `read Q12`;
         `read Q13`] (map neon_k8_q (0--7))) THEN
  ABBREV_TAC `bw:int32 = word(b DIV 2 EXP (32 * i))` THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`bp:int32`; `8`; `i:num`; `s0:aarch32state`; `b:num`] MONT32_LOAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
     RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV))) (1--39) THEN
  ENSURES_FINAL_STATE_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t SUBST1_TAC THENL [NEON_K8_NEAT_TAC; ALL_TAC])
    (neon_k8_neat "s39") THEN
  MP_TAC(SPECL ([`2 EXP 50 * (i + 1)`; `word_subword (qc:int128) (0,64):int64`] @
     map neon_k8_q (0--7) @
     [`bw:int32`; `qa0:int128`; `qa1:int128`; `qn0:int128`; `qn1:int128`; `w:int32`; `n:num`])
     NEON_K8_ITER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
  ASM_REWRITE_TAC[NEON_CARRY_BOUND; NEON_COL_0; MULT_CLAUSES; ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 50 * ((i + 1) + 1) = 2 EXP 50 * (i + 1) + 2 EXP 50`] THEN
  ASM_SIMP_TAC[NEON_COL_0; ARITH_RULE `0 < x + 2 EXP 50`] THEN
  SUBGOAL_THEN `word_sub (word (8 - i)) (word 1):int32 = word(8 - (i + 1))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB_WORD_LE; ARITH_RULE `i < 8 ==> 1 <= 8 - i`] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `8 - (i + 1) < 2 EXP 32`;
               ARITH_RULE `i < 8 ==> (8 - (i + 1) = 0 <=> ~(i + 1 < 8))`] THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NEON_K8_INV_STEP THEN
  MAP_EVERY EXISTS_TAC [`q:num`; neon_k8_t; `bw:int32`; neon_k8_inst neon_k8_m] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* The 64-bit halves of a Q register, joined. *)
let NEON_JOIN_HALVES = prove
 (`!q:int128. word_join (word_subword q (64,64):int64) (word_subword q (0,64):int64) = q`,
  CONV_TAC WORD_BLAST);;

(* The first pass's terms: the k = 8 iteration's with zero columns and carry. *)
let neon_k8_inst0 t = subst ([`word 0:int64`,`c:int64`; `bw:int32`,`b:int32`] @
  map (fun j -> `word 0:int128`, neon_k8_q j) (0--7)) t;;
let neon_k8_neat0 s =
  let st = mk_var(s,`:aarch32state`) in
  let qr j = mk_comb(mk_comb(`read:(aarch32state,int128)component->aarch32state->int128`,
                       mk_const("Q" ^ string_of_int j,[])), st) in
  (subst [qr 5,`x:int128`; neon_k8_inst0 (neon_k8_col 0),`y:int128`]
     `word_subword (x:int128) (0,64):int64 = neon_carry y`) ::
  map (fun j -> mk_eq(qr (5 + j), neon_k8_inst0 (neon_k8_col j))) (1--7);;

(* The first pass, 0x01c to 0x0d0: loads a, n, n0 and b's first word, carves
   out the frame, and multiplies by b's first word into zero columns. *)
let NEON_K8_FIRST = prove
 (`!ap bp np n0p sp b qa0 qa1 qn0 qn1 w a n pc.
   aligned 4 ap /\ aligned 4 bp /\ aligned 4 np /\ aligned 4 n0p /\
   aarch32_nowrap ap 32 /\ aarch32_nowrap np 32 /\
   val qa0 + 2 EXP 128 * val qa1 = a /\ val qn0 + 2 EXP 128 * val qn1 = n /\
   (n * val w + 1 == 0) (mod (2 EXP 32))
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x01c) /\
         read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\ read R4 s = n0p /\
         read R5 s = word 8 /\ read SP s = sp /\
         read (memory :> bytes128 ap) s = qa0 /\
         read (memory :> bytes128 (word_add ap (word 16))) s = qa1 /\
         read (memory :> bytes128 np) s = qn0 /\
         read (memory :> bytes128 (word_add np (word 16))) s = qn1 /\
         read (memory :> bytes32 n0p) s = w /\ read (memory :> bytes(bp,4 * 8)) s = b)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x0d0) /\
         read R1 s = word_add ap (word 32) /\ read R3 s = word_add np (word 32) /\
         read R5 s = word 8 /\
         read SP s = word_and (word_sub sp (word 128)) (word 4294967232) /\
         neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n 1 s)
    (MAYCHANGE [PC; R1; R2; R3; R7; R9; SP] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events])`,
  REWRITE_TAC[neon_k8_inv] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `qz4:int128` `read Q4` THEN GHOST_INTRO_TAC `qz14:int128` `read Q14` THEN
  GHOST_INTRO_TAC `qz15:int128` `read Q15` THEN
  ABBREV_TAC `bw:int32 = word b` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes32 bp) s0 = bw` ASSUME_TAC THENL
   [MP_TAC(SPECL [`bp:int32`; `8`; `0`; `s0:aarch32state`; `b:num`] MONT32_LOAD) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; EXP; DIV_1; ARITH_RULE `0 < 8`];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOHW_WORD_ADD_ASSOC] o MATCH_MP READ_BYTES128_HALVES o check (fun th ->
    can (term_match [] `read (memory :> bytes128 a) s = x`) (concl th)))) THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
     RULE_ASSUM_TAC(REWRITE_RULE[NEON_JOIN_HALVES] o
                    CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV))) (1--44) THEN
  ENSURES_FINAL_STATE_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t SUBST1_TAC THENL
     [ASM_REWRITE_TAC[neon_mla; neon_m; neon_addc; neon_carry] THEN
      CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
      REWRITE_TAC[WORD_SUBWORD_0; WORD_ADD_0]; ALL_TAC])
    (neon_k8_neat0 "s44") THEN
  MP_TAC(SPECL ([`2 EXP 50`; `word 0:int64`] @ map (K `word 0:int128`) (0--7) @
     [`bw:int32`; `qa0:int128`; `qa1:int128`; `qn0:int128`; `qn1:int128`; `w:int32`; `n:num`])
     NEON_K8_ITER) THEN
  ASM_SIMP_TAC[NEON_COL_0; VAL_WORD_0;
               ARITH_RULE `0 < 2 EXP 48 /\ 0 < 2 EXP 50 /\ 2 EXP 50 + 2 EXP 50 <= 2 EXP 63`;
               MULT_CLAUSES; ADD_CLAUSES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NEON_CARRY_BOUND; NEON_COL_0; MULT_CLAUSES; ADD_CLAUSES;
                  ARITH_RULE `2 EXP 50 * (1 + 1) = 2 EXP 50 + 2 EXP 50 /\ 8 - 1 = 7`] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[] THEN
  SIMP_TAC[NEON_COL_0; ARITH_RULE `0 < 2 EXP 50 + 2 EXP 50`] THEN
  EXISTS_TAC (mk_comb(`val:int32->num`, neon_k8_inst0 neon_k8_m)) THEN
  REWRITE_TAC[GSYM DIMINDEX_32; VAL_BOUND] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = `word b:int32 = bw`)) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32]);;

(* The rest of b's words, 0x0d0 to 0x16c. *)
let NEON_K8_LOOP = prove
 (`!bp b qa0 qa1 qn0 qn1 w a n pc.
   aligned 4 bp /\
   val qa0 + 2 EXP 128 * val qa1 = a /\ val qn0 + 2 EXP 128 * val qn1 = n /\
   (n * val w + 1 == 0) (mod (2 EXP 32))
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x0d0) /\ neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n 1 s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x16c) /\ neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n 8 s)
    (MAYCHANGE [PC; R2; R9] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_AUP2_TAC `1` `8` `pc + 0x0d0` `pc + 0x16c`
   `\i (s:aarch32state). neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n i s` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`bp:int32`; `b:num`; `qa0:int128`; `qa1:int128`; `qn0:int128`;
                  `qn1:int128`; `w:int32`; `a:num`; `n:num`; `i:num`; `pc:num`]
      NEON_K8_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL [REWRITE_TAC[]; REWRITE_TAC[]; SUBSUMED_MAYCHANGE_TAC];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The pure facts of the k = 8 invariant after all eight words, for the
   ghost columns q0-q7 and carry qc. *)
let neon_k8_pure = `val(word_subword (qc:int128) (0,64):int64) < 2 EXP 48 /\
   neon_lt (2 EXP 50 * (8 + 1)) q0 /\ neon_lt (2 EXP 50 * (8 + 1)) q1 /\
   neon_lt (2 EXP 50 * (8 + 1)) q2 /\ neon_lt (2 EXP 50 * (8 + 1)) q3 /\
   neon_lt (2 EXP 50 * (8 + 1)) q4 /\ neon_lt (2 EXP 50 * (8 + 1)) q5 /\
   neon_lt (2 EXP 50 * (8 + 1)) q6 /\ neon_lt (2 EXP 50 * (8 + 1)) q7 /\
   ?q. q < 2 EXP (32 * 8) /\
       2 EXP (32 * 8) *
       (val(word_subword qc (0,64):int64) +
        neon_col q0 + 2 EXP 32 * neon_col q1 + 2 EXP 64 * neon_col q2 +
        2 EXP 96 * neon_col q3 + 2 EXP 128 * neon_col q4 + 2 EXP 160 * neon_col q5 +
        2 EXP 192 * neon_col q6 + 2 EXP 224 * neon_col q7) =
       b MOD 2 EXP (32 * 8) * a + q * n`;;

(* A column below 2^53 is one the tail can take. *)
let NEON_COLB_K8 = prove
 (`!q. neon_lt (2 EXP 50 * (8 + 1)) q ==> neon_colb q`,
  REWRITE_TAC[neon_lt; neon_colb] THEN ARITH_TAC);;

(* The k = 8 tail, 0x16c to 0x9f8: folds the carry into column 0, then
   resolves the columns' carries into the frame's low 32 bytes and d10. *)
let NEON_K8_TAIL = prove
 (`!tp bp b qa0 qa1 qn0 qn1 w a n pc.
   aligned 32 tp /\ aarch32_nowrap tp 128 /\ nonoverlapping (tp,128) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x16c) /\ read SP s = tp /\ read R5 s = word 8 /\
         neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n 8 s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x9f8) /\ read SP s = tp /\ read R5 s = word 8 /\
         read R7 s = word_add tp (word 32) /\
         val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
         ?q. q < 2 EXP (32 * 8) /\
             2 EXP (32 * 8) *
             (read (memory :> bytes(tp,32)) s +
              2 EXP 256 * val(word_subword (read Q5 s) (0,64):int64)) =
             b MOD 2 EXP (32 * 8) * a + q * n)
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,32)])`,
  REWRITE_TAC[neon_k8_inv] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `qc:int128` `read Q5` THEN
  MAP_EVERY (fun (r,v) -> GHOST_INTRO_TAC v r)
   (zip [`read Q6`; `read Q7`; `read Q8`; `read Q9`; `read Q10`; `read Q11`; `read Q12`;
         `read Q13`] (map neon_k8_q (0--7))) THEN
  GHOST_INTRO_TAC `z0:int128` `read (memory :> bytes128 (word_add tp (word 96)))` THEN
  GHOST_INTRO_TAC `z1:int128` `read (memory :> bytes128 (word_add tp (word 112)))` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN EXISTS_TAC neon_k8_pure THEN CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ABBREV_TAC `l:int64 = word_add (word_subword (q0:int128) (0,64)) (word_subword (qc:int128) (0,64))` THEN
  ABBREV_TAC `h:int64 = word_add (word_subword (q0:int128) (64,64)) (word_ushr l 16)` THEN
  ENSURES_SEQUENCE_TAC `pc + 0x940`
   `\s. read SP s = tp /\ read R5 s = word 8 /\ read R6 s = word_add tp (word 96) /\
        read R7 s = tp /\ read R8 s = word 8 /\
        word_subword (read Q6 s) (0,32) =
          (word_join (word_subword (h:int64) (0,16):int16)
                     (word_subword (l:int64) (0,16):int16):int32) /\
        word_subword (read Q5 s) (0,64) = word_ushr h 16 /\
        read Q7 s = q1 /\ read Q8 s = q2 /\ read Q9 s = q3 /\ read Q10 s = q4 /\
        read Q11 s = q5 /\ read Q12 s = q6 /\ read Q13 s = q7 /\
        read (memory :> bytes128 (word_add tp (word 96))) s = z0 /\
        read (memory :> bytes128 (word_add tp (word 112))) s = z1` THEN
  CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
       RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV))) (1--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `aligned 32 (word_add tp (word 96):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`word_add tp (word 96):int32`; `tp:int32`; `8`;
     `word_join (word_subword (h:int64) (0,16):int16) (word_subword (l:int64) (0,16):int16):int32`;
     `word_ushr (h:int64) 16`; `q1:int128`; `q2:int128`; `q3:int128`; `q4:int128`;
     `q5:int128`; `q6:int128`; `q7:int128`; `z0:int128`; `z1:int128`; `pc:num`]
     NEON_TAIL_BLOCK) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NEON_COLB_K8; NEON_USHR16_BOUND; ARITH_RULE `8 <= 8 /\ 8 < 2 EXP 32`] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[];
      NOHW_NOWRAP_TAC;
      MP_TAC(SPECL [`tp:int32`; `128`; `0`; `32`] AARCH32_NOWRAP_OFFSET) THEN
      REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  NEON_SUBLEMMA_TAC THENL
   [REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ARITH_RULE `~(8 < 8) /\ 8 - 8 = 0`] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`word_subword (q0:int128) (0,64):int64`; `word_subword (q0:int128) (64,64):int64`;
                  `word_subword (qc:int128) (0,64):int64`] NEON_COL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `neon_lt (2 EXP 50 * (8 + 1)) q0`)) THEN
      REWRITE_TAC[neon_lt] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `read (memory :> bytes(a,32)) s + 2 EXP 256 * x = y`) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `2 EXP (32 * 8) * x = y`) (concl th))) THEN
    REWRITE_TAC[neon_col] THEN ARITH_TAC]);;

(* BIC r7, r7, #63 leaves the frame 64-byte aligned. *)
let NEON_ALIGNED_MASK = prove
 (`!x:int32. aligned 64 (word_and x (word 4294967232))`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_32] THEN CONJ_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `2 EXP 26` THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN
  MP_TAC(ISPECL [`word_and (x:int32) (word 4294967232)`; `6`] VAL_WORD_AND_MASK_WORD) THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 6 - 1 = 63 /\ 2 EXP 6 = 64`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_BLAST `word_and (word_and (x:int32) (word 4294967232)) (word 63) = word 0`;
              VAL_WORD_0]);;
(* 32 bytes, as their two Q-register halves. *)
let NEON_BYTES256 = prove
 (`!(p:int32) s a.
     read (memory :> bytes(p,4 * 8)) s = a
     ==> val(read (memory :> bytes128 p) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add p (word 16))) s) = a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NOHW_BYTES_BOUND) THEN
  MP_TAC(SPECL [`p:int32`; `2`; `0`; `s:aarch32state`; `a:num`] NEON_LOAD128) THEN
  MP_TAC(SPECL [`p:int32`; `2`; `1`; `s:aarch32state`; `a:num`] NEON_LOAD128) THEN
  ASM_REWRITE_TAC[ARITH_RULE `16 * 2 = 4 * 8`; MULT_CLAUSES; WORD_ADD_0; EXP; DIV_1;
                  ARITH_RULE `1 < 2 /\ 0 < 2`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_128; GSYM EXP] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(a DIV 2 EXP 128) MOD 2 EXP 128 = a DIV 2 EXP 128` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
    ASM_ARITH_TAC;
    MP_TAC(SPECL [`a:num`; `2 EXP 128`] (CONJUNCT2 DIVISION_SIMP)) THEN ARITH_TAC]);;

(* d10's low word, from its low 64 bits' value. *)
let NEON_SUBWORD32_64 = prove
 (`!q:int128. word_subword q (0,32):int32 = word(val(word_subword q (0,64):int64))`,
  GEN_TAC THEN REWRITE_TAC[GSYM word_zx] THEN CONV_TAC WORD_BLAST);;

(* The k = 8 path, 0x01c to 0xaa4: with a b at most 2^256 n, rp holds
   a b / 2^256 mod n. *)
let NEON_K8_CORE = prove
 (`!ap bp np rp n0p sp tp a b n w pc.
   (n * val w + 1 == 0) (mod (2 EXP 32)) /\
   word_and (word_sub sp (word 128)) (word 4294967232) = tp /\
   aligned 4 ap /\ aligned 4 bp /\ aligned 4 np /\ aligned 4 rp /\ aligned 4 n0p /\
   aarch32_nowrap ap 32 /\ aarch32_nowrap np 32 /\ aarch32_nowrap rp 32 /\
   aarch32_nowrap tp 128 /\
   ALL (nonoverlapping (tp,128)) [word pc,0xab4; np,32; rp,32] /\
   nonoverlapping (rp,32) (np,32) /\ nonoverlapping (rp,32) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x01c) /\
         read R0 s = rp /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read R4 s = n0p /\ read R5 s = word 8 /\ read SP s = sp /\
         read (memory :> bytes(ap,4 * 8)) s = a /\ read (memory :> bytes(bp,4 * 8)) s = b /\
         read (memory :> bytes(np,4 * 8)) s = n /\ read (memory :> bytes32 n0p) s = w)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xaa4) /\ read SP s = tp /\
         (a * b <= 2 EXP (32 * 8) * n
          ==> read (memory :> bytes(rp,4 * 8)) s =
              (inverse_mod n (2 EXP (32 * 8)) * a * b) MOD n))
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; SP] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * 8); memory :> bytes(tp,128)])`,
  (REWRITE_TAC[ALL; SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 32 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`32`; `64`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "tp" THEN REWRITE_TAC[NEON_ALIGNED_MASK];
    ALL_TAC] THEN
  GHOST_INTRO_TAC `qa0:int128` `read (memory :> bytes128 ap)` THEN
  GHOST_INTRO_TAC `qa1:int128` `read (memory :> bytes128 (word_add ap (word 16)))` THEN
  GHOST_INTRO_TAC `qn0:int128` `read (memory :> bytes128 np)` THEN
  GHOST_INTRO_TAC `qn1:int128` `read (memory :> bytes128 (word_add np (word 16)))` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `val(qa0:int128) + 2 EXP 128 * val(qa1:int128) = a /\
              val(qn0:int128) + 2 EXP 128 * val(qn1:int128) = n /\
              b < 2 EXP (32 * 8) /\ n < 2 EXP (32 * 8)` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC NOHW_BYTES_BOUND THEN ASM_MESON_TAC[]) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `read (memory :> bytes128 x) s = q`) (concl th)))) THEN
    MATCH_MP_TAC NEON_BYTES256 THEN ASM_REWRITE_TAC[];
    STRIP_TAC]) THEN
  (ENSURES_SEQUENCE_TAC `pc + 0x0d0`
   `\s. read R0 s = rp /\ read R3 s = word_add np (word 32) /\ read R5 s = word 8 /\
        read SP s = tp /\ read (memory :> bytes(np,4 * 8)) s = n /\
        neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n 1 s` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`ap:int32`; `bp:int32`; `np:int32`; `n0p:int32`; `sp:int32`; `b:num`;
                  `qa0:int128`; `qa1:int128`; `qn0:int128`; `qn1:int128`; `w:int32`;
                  `a:num`; `n:num`; `pc:num`] NEON_K8_FIRST) THEN
    ASM_REWRITE_TAC[] THEN NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x16c`
   `\s. read R0 s = rp /\ read R3 s = word_add np (word 32) /\ read R5 s = word 8 /\
        read SP s = tp /\ read (memory :> bytes(np,4 * 8)) s = n /\
        neon_k8_inv bp b qa0 qa1 qn0 qn1 w a n 8 s` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`bp:int32`; `b:num`; `qa0:int128`; `qa1:int128`; `qn0:int128`;
                  `qn1:int128`; `w:int32`; `a:num`; `n:num`; `pc:num`] NEON_K8_LOOP) THEN
    ASM_REWRITE_TAC[] THEN NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x9f8`
   `\s. read R0 s = rp /\ read R3 s = word_add np (word 32) /\ read R5 s = word 8 /\
        read R7 s = word_add tp (word 32) /\
        read SP s = tp /\ read (memory :> bytes(np,4 * 8)) s = n /\
        val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
        ?q. q < 2 EXP (32 * 8) /\
            2 EXP (32 * 8) *
            (read (memory :> bytes(tp,32)) s +
             2 EXP 256 * val(word_subword (read Q5 s) (0,64):int64)) =
            b MOD 2 EXP (32 * 8) * a + q * n` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`tp:int32`; `bp:int32`; `b:num`; `qa0:int128`; `qa1:int128`; `qn0:int128`;
                  `qn1:int128`; `w:int32`; `a:num`; `n:num`; `pc:num`] NEON_K8_TAIL) THEN
    ASM_REWRITE_TAC[] THEN NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (GHOST_INTRO_TAC `bt:num` `read (memory :> bytes(tp,32))` THEN
  GHOST_INTRO_TAC `qc:int128` `read Q5` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `bt < 2 EXP 256 /\ val(word_subword (qc:int128) (0,64):int64) < 2 EXP 48 /\
              ?q. q < 2 EXP (32 * 8) /\
                  2 EXP (32 * 8) * (bt + 2 EXP 256 * val(word_subword qc (0,64):int64)) =
                  b MOD 2 EXP (32 * 8) * a + q * n` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`tp:int32`; `8`; `s:aarch32state`; `bt:num`] NOHW_BYTES_BOUND) THEN
      ASM_REWRITE_TAC[ARITH_RULE `4 * 8 = 32 /\ 32 * 8 = 256`];
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)))] THEN
  ABBREV_TAC `t = bt + 2 EXP 256 * (val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32)` THEN
  MP_TAC(SPECL [`8`; `np:int32`; `rp:int32`; `tp:int32`; `n:num`; `t:num`; `pc:num`] NEON_FINAL) THEN
  REWRITE_TAC[ALL; SOME_FLAGS] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    EXPAND_TAC "t" THEN
    MP_TAC(SPECL [`val(word_subword (qc:int128) (0,64):int64)`; `2 EXP 32`] MOD_LT_EQ) THEN
    UNDISCH_TAC `bt < 2 EXP 256` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t DIV 2 EXP 256 = val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 /\
                t MOD 2 EXP 256 = bt` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[DIV_LT; MOD_LT; ADD_CLAUSES];
    ALL_TAC]) THEN
  NEON_SUBLEMMA_TAC THENL
   [ASM_REWRITE_TAC[NEON_SUBWORD32_64] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN REWRITE_TAC[DIMINDEX_32] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN REWRITE_TAC[GSYM DIMINDEX_32; WORD_MOD_SIZE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 EXP 256 * (bt + 2 EXP 256 * val(word_subword (qc:int128) (0,64):int64)) =
                a * b + q * n` ASSUME_TAC THENL
   [UNDISCH_TAC `2 EXP (32 * 8) * (bt + 2 EXP 256 * val(word_subword (qc:int128) (0,64):int64)) =
                 b MOD 2 EXP (32 * 8) * a + q * n` THEN
    SIMP_TAC[MOD_LT; ASSUME `b < 2 EXP (32 * 8)`] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV) (SPECL
    [`8`; `n:num`; `val(w:int32)`; `a:num`; `b:num`;
     `bt + 2 EXP 256 * val(word_subword (qc:int128) (0,64):int64)`; `q:num`] NOHW_MONT_ARITH)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY ARITH_TAC THEN
    UNDISCH_TAC `q < 2 EXP (32 * 8)` THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN SIMP_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 =
                val(word_subword qc (0,64):int64)` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    SUBGOAL_THEN `2 EXP 256 * val(word_subword (qc:int128) (0,64):int64) < 2 EXP 256 * 2`
      MP_TAC THENL [ALL_TAC; REWRITE_TAC[LT_MULT_LCANCEL] THEN ARITH_TAC] THEN
    UNDISCH_TAC `n < 2 EXP (32 * 8)` THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    UNDISCH_TAC `bt + 2 EXP 256 * val(word_subword (qc:int128) (0,64):int64) < 2 * n` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `t < 2 * n ==> x`) (concl th))) THEN
  UNDISCH_THEN `bt + 2 EXP 256 * val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 = t`
    (SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[ASSUME `val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 =
                      val(word_subword qc (0,64):int64)`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The k = 8n path's shared pieces.                                           *)
(* ------------------------------------------------------------------------- *)

(* A word's halfwords, as VZIP.16 with a zero register spreads them over two
   32-bit lanes. *)
let neon_smash = new_definition
 `neon_smash (u:int32) =
  (word_join (word_join (word 0:int16) (word_subword u (16,16):int16):int32)
             (word_join (word 0:int16) (word_subword u (0,16):int16):int32):int64)`;;

(* Folds what stepping a VMLAL.U32, a carry into a low lane, a quotient word
   and a carry out leaves into neon_mla, neon_addc, neon_m and neon_carry,
   so each column stays one small term; wth rewrites d30's low word to the
   inverse w. *)
let NEON_FOLD_RULE ths =
  REWRITE_RULE[GSYM neon_m] o
  REWRITE_RULE[GSYM neon_mla; GSYM neon_addc; GSYM neon_carry; NEON_JOIN_HALVES] o
  REWRITE_RULE ths o
  CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV);;

(* Abbreviates each new quotient word and carry out as a fresh variable, so
   later columns refer to it by name. *)
let neon_abbrev_count = ref 0;;

let NEON_ABBREV_TAC : tactic = fun (asl,w as gl) ->
  let isdef th = let c = concl th in is_eq c && is_var(rhs c) in
  let cands = mapfilter (fun (_,th) -> if isdef th then fail() else
      find_term (fun t -> match strip_comb t with
          Const(("neon_m"|"neon_carry"),_),_ -> true | _ -> false) (concl th)) asl in
  if cands = [] then ALL_TAC gl else
  let t = hd cands in
  let v = mk_var("nv" ^ string_of_int(incr neon_abbrev_count; !neon_abbrev_count), type_of t) in
  (ABBREV_TAC (mk_eq(v,t)) THEN
   FIRST_X_ASSUM(fun eq -> RULE_ASSUM_TAC(PURE_REWRITE_RULE[eq]) THEN ASSUME_TAC eq)) gl;;

let NEON_ABBREVS_TAC = REPEAT(CHANGED_TAC NEON_ABBREV_TAC);;

(* One VMLAL.U32 pair on a column whose lanes are below X + c. *)
let NEON_MLA_ACC = prove
 (`!X c q u y v. neon_lt (X + c) q /\ neon_col q = v /\ X + c + 2 EXP 48 <= 2 EXP 64
     ==> neon_lt (X + (c + 2 EXP 48)) (neon_mla q u y) /\
         neon_col(neon_mla q u y) = v + val u * val y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X + c`; `q:int128`; `u:int32`; `y:int32`] NEON_MLA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM ADD_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN ASM_SIMP_TAC[]);;

let NEON_ADDC_ACC = prove
 (`!X c q d v. neon_lt (X + c) q /\ neon_col q = v /\ X + c + 2 EXP 48 <= 2 EXP 64 /\
               val(d:int64) < 2 EXP 48
     ==> neon_lt (X + (c + 2 EXP 48)) (neon_addc q d) /\
         neon_col(neon_addc q d) = v + val d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X + c`; `q:int128`; `d:int64`] NEON_ADDC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM ADD_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN ASM_SIMP_TAC[]);;

(* For a column term built by neon_mla and neon_addc over leaves, proves
   neon_lt (X + c) t /\ neon_col t = v: leaf gives each leaf's fact in that
   form, carry each carry word's bound, and hyp is X + 2^53 <= 2^63. *)
let neon_acc_rule hyp (leaf:term->thm) (carry:term->thm) =
  let xv = lhand(lhand(concl hyp)) in
  let side c = MP (ARITH_RULE (mk_imp(concl hyp,
     subst [c,`c:num`; xv,`X:num`] `X + c + 2 EXP 48 <= 2 EXP 64`))) hyp in
  let norm = CONV_RULE(LAND_CONV(RATOR_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV)))) in
  let rec acc t =
    try leaf t with Failure _ ->
    match strip_comb t with
      Const("neon_mla",_),[q;u;y] ->
        let ltq,eqq = CONJ_PAIR(acc q) in
        let c = rand(rand(rator(concl ltq))) and v = rand(concl eqq) in
        norm(MP (SPECL [xv;c;q;u;y;v] NEON_MLA_ACC) (CONJ ltq (CONJ eqq (side c))))
    | Const("neon_addc",_),[q;d] ->
        let ltq,eqq = CONJ_PAIR(acc q) in
        let c = rand(rand(rator(concl ltq))) and v = rand(concl eqq) in
        norm(MP (SPECL [xv;c;q;d;v] NEON_ADDC_ACC)
                (CONJ ltq (CONJ eqq (CONJ (side c) (carry d)))))
    | _ -> failwith ("neon_acc_rule: " ^ string_of_term t) in
  acc;;

(* The bound on a column at window position u of a pass: u's column has had
   7 - u of the pass's eight multiplier words, and position 0's a carry. *)
let neon_wb = new_definition
 `neon_wb X u = X + 2 EXP 49 * (7 - u) + (if u = 0 then 2 EXP 48 else 0)`;;

let neon_v s i = mk_var(s ^ string_of_int i, `:int128`);;

let neon_w32 s i = mk_var(s ^ string_of_int i, `:int32`);;

(* t0 + 2^32 t1 + 2^64 t2 + ... *)
let neon_psum ts =
  end_itlist (fun x y -> mk_binop `(+):num->num->num` x y)
   (map (fun (j,t) -> if j = 0 then t else
      mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` (mk_small_numeral(32 * j))) t)
    (zip (0--(length ts - 1)) ts));;

let neon_colt t = mk_comb(`neon_col`, t);;

let neon_qread j = mk_comb(mk_comb(`read:(aarch32state,int128)component->aarch32state->int128`,
                       mk_const("Q" ^ string_of_int j,[])), `s:aarch32state`);;

let neon_mterms =
  map (fun t -> subst [neon_w32 "b" t,`b:int32`; neon_w32 "m" t,`m:int32`]
     `val(b:int32) * (val(qa0:int128) + 2 EXP 128 * val(qa1:int128)) +
      val(m:int32) * (val(qn0:int128) + 2 EXP 128 * val(qn1:int128))`) (0--7);;

let neon_word_at base off =
  if off = 0 then base else
  subst [base,`b:int32`; mk_small_numeral off,`n:num`] `word_add (b:int32) (word n)`;;

let neon_mem128 base off v =
  subst [neon_word_at base off,`a:int32`; v,`v:int128`]
    `read (memory :> bytes128 a) s = v`;;

let neon_smashmem t =
  [subst [neon_word_at `sp:int32` (16 * t),`a:int32`; neon_w32 "b" t,`u:int32`]
     `read (memory :> bytes64 a) s = neon_smash u`;
   subst [neon_word_at `sp:int32` (16 * t + 8),`a:int32`; neon_w32 "m" t,`u:int32`]
     `read (memory :> bytes64 a) s = neon_smash u`];;

let NEON_BYTES128_JOIN = prove
 (`!(a:int32) s l h.
     read (memory :> bytes64 a) s = l /\ read (memory :> bytes64 (word_add a (word 8))) s = h
     ==> read (memory :> bytes128 a) s = word_join h l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ASM_REWRITE_TAC[]);;

let NEON_LT_ADD0 = prove
 (`!X q. neon_lt X q ==> neon_lt (X + 0) q`,
  REWRITE_TAC[ADD_CLAUSES]);;

(* Steps instruction n, folding every assumption but the rewrites ths. *)
let NEON_FSTEP_TAC ths n =
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
  RULE_ASSUM_TAC(fun th -> if exists (fun t -> concl t = concl th) ths then th
                           else NEON_FOLD_RULE ths th);;

(* The lanes of a Q register whose low half the assumption th gives. *)
let NEON_LANES_RULE th =
  map (fun p -> CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)
         (BETA_RULE(AP_TERM (subst [p,`p:num`] `\x:int64. word_subword x (p,32):int32`) th)))
   [`0`; `32`];;

(* For each `neon_lt` fact on a leaf in the assumptions, in the form
   neon_acc_rule takes. *)
let NEON_LEAF asl t =
  let th = snd(find (fun (_,th) -> match concl th with
     Comb(Comb(Const("neon_lt",_),_),t') -> t' = t | _ -> false) asl) in
  let th' = CONV_RULE(RATOR_CONV(RAND_CONV(REWRITE_CONV[neon_wb] THENC NUM_REDUCE_CONV THENC
              REWRITE_CONV[COND_CLAUSES] THENC NUM_REDUCE_CONV))) th in
  let th'' = if is_var(rand(rator(concl th'))) then MATCH_MP NEON_LT_ADD0 th' else th' in
  CONJ th'' (REFL (mk_comb(`neon_col`, t)));;

(* Proves `neon_lt B t` for the goal's B from the accumulated bound. *)
let NEON_BOUND_TAC accf : tactic = fun (asl,w) ->
  let t = rand w in
  let lt = CONJUNCT1(accf asl t) in
  (MATCH_MP_TAC NEON_LT_MONO THEN EXISTS_TAC (rand(rator(concl lt))) THEN
   REWRITE_TAC[lt; neon_wb] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COND_CLAUSES] THEN
   CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC) (asl,w);;

(* Rewrites the goal's neon_col of each accumulated term to its value. *)
let NEON_COLS_TAC accf : tactic = fun (asl,w) ->
  let ts = setify(find_terms (fun t -> is_comb t && rator t = `neon_col` && not(is_var(rand t))) w) in
  let ths = mapfilter (fun t -> CONJUNCT2(accf asl (rand t))) ts in
  REWRITE_TAC ths (asl,w);;

(* Applies each tactic to the first open goal in turn, as interactive e
   does, and fails unless they close every goal. *)
let NEON_SEQ_TAC (tacs:tactic list) : tactic = fun g ->
  match rev_itlist by tacs (null_meta,[g],fun _ [th] -> th) with
    (_,[],_) as gs -> gs
  | _ -> failwith "NEON_SEQ_TAC: unsolved goals";;

let NEON_ACCF0 carry asl =
  let hyp = snd(find (fun (_,th) -> can (term_match [] `X + 2 EXP 53 <= 2 EXP 63`) (concl th)) asl) in
  neon_acc_rule hyp (NEON_LEAF asl) (carry asl);;

let NEON_ACCF = NEON_ACCF0 (fun _ _ -> failwith "no carry");;

let NEON_STORED_TERMS a n (asl,_) =
  map (fun j ->
    let addr = if j = 0 then a else subst [a,`a:int32`; mk_small_numeral(16 * j),`n:num`] `word_add (a:int32) (word n)` in
    rand(concl(snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Comb(_,Comb(Const("bytes128",_),a'))),_)),_) -> a' = addr
      | _ -> false) asl)))) (0--(n-1));;

let NEON_EXISTS_STORED_TAC a n : tactic = fun gl ->
  MAP_EVERY EXISTS_TAC (NEON_STORED_TERMS a n gl) gl;;

let NEON_EXPAND128_TAC qs =
  MAP_EVERY (fun q -> GEN_REWRITE_TAC (DEPTH_CONV) [SPEC q NEON_VAL128_WORDS]) qs;;

let NEON_BYTES128_JOIN_OFF = prove
 (`!(a:int32) d s l h.
     read (memory :> bytes64 (word_add a (word d))) s = l /\
     read (memory :> bytes64 (word_add a (word(d + 8)))) s = h
     ==> read (memory :> bytes128 (word_add a (word d))) s = word_join h l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NEON_BYTES128_JOIN THEN
  ASM_REWRITE_TAC[NOHW_WORD_ADD_ASSOC]);;

let NEON_JOIN_STORES_TAC a n : tactic =
  MAP_EVERY (fun j ->
    let lo = if j = 0 then a else subst [a,`a:int32`; mk_small_numeral(16 * j),`n:num`] `word_add (a:int32) (word n)`
    and hi = subst [a,`a:int32`; mk_small_numeral(16 * j + 8),`n:num`] `word_add (a:int32) (word n)` in
    let lem = if j = 0 then NEON_BYTES128_JOIN else
      CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV) (SPECL [a; mk_small_numeral(16 * j)] NEON_BYTES128_JOIN_OFF) in
    FIRST_ASSUM(fun l -> match concl l with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Comb(_,Comb(_,lo'))),s)),_) when lo' = lo ->
          FIRST_ASSUM(fun h -> match concl h with
              Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Comb(_,Comb(_,hi'))),_)),_) when hi' = hi ->
                ASSUME_TAC(REWRITE_RULE[GSYM neon_mla; NEON_JOIN_HALVES] (MATCH_MP lem (CONJ l h)))
            | _ -> failwith "")
      | _ -> failwith "")) (0--(n-1));;

(* One pass of the inner loop, 0x600 back to 0x600 with more columns to
   come, or, for the last, to 0x8b8 having loaded a's first eight words
   again; that pass reads every new column from r6. *)
let neon_8n_inner_goal last =
  let neon_8n_ws = map (neon_v "w") (0--6) in
  let ys = if last then replicate `y:int128` 8 else map (neon_v "y") (0--7) in
  let yvars = if last then [`y:int128`] else ys in
  let zs = map (neon_v "z") (0--7) in
  let ra = if last then `ra:int32` else `r1:int32` in
  let wbs = map (fun u -> subst [mk_small_numeral u,`u:num`; neon_v "w" u,`q:int128`]
                  `neon_lt (neon_wb X u) q`) (0--6) in
  let ybs = map (fun y -> subst [y,`q:int128`] `neon_lt X q`) yvars in
  let pre = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`;
     `read PC s = word(pc + 0x600)`;
     `read R1 s = r1`; `read R3 s = r3`; `read R6 s = r6`; `read R7 s = r7`;
     (if last then `read R8 s = word 8` else `read R8 s = word r`);
     `read R10 s = word_add sp (word 8)`; `read SP s = sp`;
     `read Q0 s = qa0`; `read Q1 s = qa1`;
     `word_subword (read Q14 s) (0,64) = neon_smash b0`] @
    (if last then [`read R5 s = word kk`] else []) @
    map (fun u -> mk_eq(neon_qread (6 + u), neon_v "w" u)) (0--6) @
    (if last then [neon_mem128 `r6:int32` 0 `y:int128`]
     else map (fun u -> neon_mem128 `r6:int32` (16 * u) (neon_v "y" u)) (0--7)) @
    [neon_mem128 ra 0 `na0:int128`; neon_mem128 ra 16 `na1:int128`;
     neon_mem128 `r3:int32` 0 `qn0:int128`; neon_mem128 `r3:int32` 16 `qn1:int128`] @
    flat (map neon_smashmem (0--7))) in
  let post = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`;
     (if last then `read PC s = word(pc + 0x8b8)` else `read PC s = word(pc + 0x600)`);
     subst [ra,`a:int32`] `read R1 s = word_add a (word 32)`; `read R3 s = word_add r3 (word 32)`;
     (if last then `read R6 s = r6` else `read R6 s = word_add r6 (word 128)`);
     `read R7 s = word_add r7 (word 128)`;
     (if last then `read R8 s = word 0` else `read R8 s = word(r - 8)`);
     `read R10 s = word_add sp (word 8)`;
     `read Q0 s = na0`; `read Q1 s = na1`;
     `word_subword (read Q14 s) (0,64) = neon_smash b0`] @
    map (fun u -> subst [mk_small_numeral u,`u:num`; neon_qread (6 + u),`q:int128`]
                    `neon_lt (neon_wb X u) q`) (0--6) @
    [list_mk_exists(zs, list_mk_conj(
       map (fun t -> neon_mem128 `r7:int32` (16 * t) (neon_v "z" t)) (0--7) @
       map (fun t -> subst [neon_v "z" t,`q:int128`] `neon_lt (X + 2 EXP 53) q`) (0--7) @
       [mk_eq(mk_binop `(+):num->num->num` (neon_psum (map neon_colt zs))
                (mk_binop `( * ):num->num->num` `2 EXP 256`
                   (neon_psum (map (fun u -> neon_colt(neon_qread(6 + u))) (0--6)))),
              list_mk_binop `(+):num->num->num`
               [neon_psum (map neon_colt (neon_8n_ws @ [hd ys]));
                mk_binop `( * ):num->num->num` `2 EXP 256` (neon_psum (map neon_colt (tl ys)));
                neon_psum neon_mterms])]))]) in
  let mk_lam p = mk_abs(`s:aarch32state`, p) in
  list_mk_forall(
   [`r1:int32`; `r3:int32`; `r6:int32`; `r7:int32`; `sp:int32`] @
    (if last then [`ra:int32`; `kk:num`] else [`r:num`]) @
   [`X:num`; `qa0:int128`; `qa1:int128`; `na0:int128`; `na1:int128`; `qn0:int128`; `qn1:int128`] @
    neon_8n_ws @ yvars @ map (neon_w32 "b") (0--7) @ map (neon_w32 "m") (0--7) @ [`pc:num`],
   mk_imp(list_mk_conj(
     (if last then [`word_sub (r1:int32) (word(4 * kk)) = ra`] else [`8 < r`; `r < 2 EXP 32`]) @
     [`X + 2 EXP 53 <= 2 EXP 63`;
      `aligned 16 (r6:int32)`; `aligned 16 (r7:int32)`; `aligned 64 (sp:int32)`;
      subst [ra,`a:int32`] `aarch32_nowrap (a:int32) 32`; `aarch32_nowrap (r3:int32) 32`;
      (if last then `aarch32_nowrap (r6:int32) 16` else `aarch32_nowrap (r6:int32) 128`);
      `aarch32_nowrap (r7:int32) 128`; `aarch32_nowrap (sp:int32) 128`;
      `nonoverlapping (r7:int32,128) (word pc,0xab4)`; `nonoverlapping (r7:int32,128) (sp,128)`;
      (if last then `nonoverlapping (r7:int32,128) (r6,16)` else `nonoverlapping (r7:int32,128) (r6,128)`);
      subst [ra,`a:int32`] `nonoverlapping (r7:int32,128) (a,32)`;
      `nonoverlapping (r7:int32,128) (r3,32)`] @ wbs @ ybs),
    list_mk_comb(`ensures aarch32`,
     [mk_lam pre; mk_lam post;
      `MAYCHANGE [PC; R1; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(r7,128)]`])));;

let NEON_8N_INNER_PRE last =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `qz14:int128` `read Q14` THEN GHOST_INTRO_TAC `qz13:int128` `read Q13` THEN
  GHOST_INTRO_TAC `qz2:int128` `read Q2` THEN GHOST_INTRO_TAC `qz3:int128` `read Q3` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[neon_smash]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOHW_WORD_ADD_ASSOC] o MATCH_MP READ_BYTES128_HALVES o check (fun th ->
    can (term_match [] `read (memory :> bytes128 a) s = x`) (concl th)))) THEN
  (if last then
     SUBGOAL_THEN `val(word 8:int32) = 8` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
   else
     SUBGOAL_THEN `val(word r:int32) = r /\ ~(r = 8) /\ 8 <= r` STRIP_ASSUME_TAC THENL
      [ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC]);;

let NEON_8N_INNER_STEPS last ns =
  FIRST_ASSUM(fun th14 -> if can (term_match [] `word_subword (qz14:int128) (0,64) = x`) (concl th14) then
    let ths = NEON_LANES_RULE th14 @
      (if last then [SPEC `kk:num` NEON_SHL2; ASSUME `word_sub (r1:int32) (word(4 * kk)) = ra`]
       else []) in
    MAP_EVERY (fun n ->
      NEON_FSTEP_TAC ths n THEN
      (if n = 1 then
         if last then AARCH32_CMP_FLAGS_TAC[ASSUME `val(word 8:int32) = 8`]
         else AARCH32_CMP_FLAGS_TAC[ASSUME `val(word r:int32) = r`; ASSUME `~(r = 8)`]
       else ALL_TAC)) ns else failwith "");;

(* The rewound a pointer, as ra. *)
let NEON_R1_TAC : tactic =
  FIRST_X_ASSUM(fun th -> match concl th with
     Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("R1",_)),_)),e) when e <> `ra:int32` ->
       let eq = prove(mk_eq(e, `ra:int32`),
         REWRITE_TAC[SYM(ASSUME `word_sub (r1:int32) (word(4 * kk)) = ra`)] THEN CONV_TAC WORD_RULE) in
       ASSUME_TAC(TRANS th eq)
   | _ -> failwith "NEON_R1_TAC");;

let NEON_8N_INNER_POST =
  ENSURES_FINAL_STATE_TAC THEN NEON_JOIN_STORES_TAC `r7:int32` 8 THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[WORD_SUB_WORD_LE; LE_REFL] THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC; SUB_REFL] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[neon_smash] THEN CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(NEON_BOUND_TAC NEON_ACCF THEN NO_TAC) THEN
  NEON_EXISTS_STORED_TAC `r7:int32` 8 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(NEON_BOUND_TAC NEON_ACCF THEN NO_TAC) THEN
  NEON_COLS_TAC NEON_ACCF THEN
  NEON_EXPAND128_TAC [`qa0:int128`; `qa1:int128`; `qn0:int128`; `qn1:int128`] THEN
  CONV_TAC NUM_RING;;

let NEON_8N_INNER_BLOCK = prove
 (neon_8n_inner_goal false,
  NEON_8N_INNER_PRE false THEN NEON_8N_INNER_STEPS false (1--174) THEN NEON_8N_INNER_POST);;

let NEON_8N_INNER_LAST = prove
 (neon_8n_inner_goal true,
  NEON_8N_INNER_PRE true THEN NEON_8N_INNER_STEPS true (1--174) THEN NEON_8N_INNER_POST);;

(* ------------------------------------------------------------------------- *)
(* The outer pass's first eight columns, 0x200 to 0x600.                      *)
(* ------------------------------------------------------------------------- *)

let NEON_RETIRE = prove
 (`!b q w y m. neon_lt b q /\ b + 2 EXP 48 <= 2 EXP 63 /\
     (val(y:int32) * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\ neon_m q w = m
     ==> 2 EXP 32 * val(neon_carry(neon_mla q m y)) = neon_col q + val m * val y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `q:int128`; `m:int32`; `y:int32`] NEON_MLA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`q:int128`; `w:int32`; `val(y:int32)`; `y:int32`] NEON_M) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[GSYM DIMINDEX_32; VAL_BOUND];
    DISCH_TAC] THEN
  MP_TAC(SPEC `neon_mla q m y` NEON_CARRY) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NEON_LT_MONO THEN EXISTS_TAC `b + 2 EXP 48` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `2 EXP 32 divides x`) (concl th))) THEN
  REWRITE_TAC[divides] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let neon_8n_outer_goal =
  let xs = map (neon_v "x") (0--7) and ys = map (neon_v "y") (0--6) in
  let pre = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`;
     `read PC s = word(pc + 0x200)`;
     `read R1 s = r1`; `read R2 s = r2`; `read R3 s = r3`; `read R5 s = word kk`;
     `read R6 s = r6`; `read R10 s = word_add sp (word 8)`; `read SP s = sp`;
     `read Q0 s = qa0`; `read Q1 s = qa1`;
     `word_subword (read Q15 s) (0,32):int32 = w`] @
    map (fun u -> mk_eq(neon_qread (6 + u), neon_v "x" u)) (0--7) @
    map (fun t -> subst [neon_word_at `r2:int32` (4 * t),`a:int32`; neon_w32 "b" t,`v:int32`]
                    `read (memory :> bytes32 a) s = v`) (0--7) @
    map (fun u -> neon_mem128 `r6:int32` (16 * u) (neon_v "y" u)) (0--6) @
    [neon_mem128 `r1:int32` 0 `na0:int128`; neon_mem128 `r1:int32` 16 `na1:int128`;
     neon_mem128 `r3:int32` 0 `qn0:int128`; neon_mem128 `r3:int32` 16 `qn1:int128`]) in
  let post = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`;
     `read PC s = word(pc + 0x600)`;
     `read R1 s = word_add r1 (word 32)`; `read R2 s = word_add r2 (word 32)`;
     `read R3 s = word_add r3 (word 32)`; `read R6 s = word_add r6 (word 112)`;
     `read R7 s = word_add sp (word 128)`; `read R8 s = word(kk - 8)`;
     `read R10 s = word_add sp (word 8)`;
     `read Q0 s = na0`; `read Q1 s = na1`;
     `word_subword (read Q14 s) (0,64) = neon_smash b0`] @
    map (fun u -> subst [mk_small_numeral u,`u:num`; neon_qread (6 + u),`q:int128`]
                    `neon_lt (neon_wb X u) q`) (0--6) @
    [list_mk_exists(map (neon_w32 "m") (0--7), list_mk_conj(
       flat (map neon_smashmem (0--7)) @
       [mk_eq(mk_binop `( * ):num->num->num` `2 EXP 256`
                (neon_psum (map (fun u -> neon_colt(neon_qread(6 + u))) (0--6))),
              list_mk_binop `(+):num->num->num`
               [neon_psum (map neon_colt xs);
                mk_binop `( * ):num->num->num` `2 EXP 256` (neon_psum (map neon_colt ys));
                neon_psum neon_mterms])]))]) in
  let mk_lam p = mk_abs(`s:aarch32state`, p) in
  list_mk_forall(
   [`r1:int32`; `r2:int32`; `r3:int32`; `r6:int32`; `sp:int32`; `kk:num`; `X:num`; `w:int32`;
    `qa0:int128`; `qa1:int128`; `na0:int128`; `na1:int128`; `qn0:int128`; `qn1:int128`] @
    xs @ ys @ map (neon_w32 "b") (0--7) @ [`pc:num`],
   mk_imp(list_mk_conj(
     [`8 <= kk`; `X + 2 EXP 53 <= 2 EXP 63`;
      `(val(word_subword (qn0:int128) (0,32):int32) * val(w:int32) + 1 == 0) (mod (2 EXP 32))`;
      `aligned 4 (r2:int32)`; `aligned 16 (r6:int32)`; `aligned 64 (sp:int32)`;
      `aarch32_nowrap (r1:int32) 32`; `aarch32_nowrap (r2:int32) 32`;
      `aarch32_nowrap (r3:int32) 32`; `aarch32_nowrap (r6:int32) 112`;
      `aarch32_nowrap (sp:int32) 128`;
      `nonoverlapping (sp:int32,128) (word pc,0xab4)`; `nonoverlapping (sp:int32,128) (r1,32)`;
      `nonoverlapping (sp:int32,128) (r2,32)`; `nonoverlapping (sp:int32,128) (r3,32)`;
      `nonoverlapping (sp:int32,128) (r6,112)`] @
     map (fun x -> subst [x,`q:int128`] `neon_lt X q`) (xs @ ys)),
    list_mk_comb(`ensures aarch32`,
     [mk_lam pre; mk_lam post;
      `MAYCHANGE [PC; R1; R2; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,128)]`])));;

let NEON_8N_OUTER_PRE =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (v,r) -> GHOST_INTRO_TAC v r)
   [`qz2:int128`,`read Q2`; `qz3:int128`,`read Q3`; `qz4:int128`,`read Q4`;
    `qz5:int128`,`read Q5`; `qz14:int128`,`read Q14`; `qz15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOHW_WORD_ADD_ASSOC] o MATCH_MP READ_BYTES128_HALVES o check (fun th ->
    can (term_match [] `read (memory :> bytes128 a) s = x`) (concl th))));;

let NEON_8N_OUTER_STEPS ns =
  FIRST_ASSUM(fun th15 -> if can (term_match [] `word_subword (qz15:int128) (0,32):int32 = x`) (concl th15)
    then MAP_EVERY (fun n -> NEON_FSTEP_TAC [th15] n THEN NEON_ABBREVS_TAC) ns
    else failwith "");;

(* A carry word's bound, from its abbreviation. *)
let NEON_CARRYF asl d =
  let def = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Const("neon_carry",_),_)),r) -> r = d | _ -> false) asl) in
  REWRITE_RULE[def] (SPEC (rand(lhs(concl def))) NEON_CARRY_BOUND);;

let NEON_ACCC = NEON_ACCF0 NEON_CARRYF;;

(* Each retired column: 2^32 times its carry word is the column. *)
let NEON_RETIRES_TAC : tactic = fun (asl,w as gl) ->
  let hyp = snd(find (fun (_,th) -> can (term_match [] `X + 2 EXP 53 <= 2 EXP 63`) (concl th)) asl) in
  let nfact = snd(find (fun (_,th) -> can (term_match [] `(a * val(w:int32) + 1 == 0) (mod (2 EXP 32))`) (concl th)) asl) in
  let defs = filter (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Const("neon_carry",_),_)),r) -> is_var r | _ -> false) asl in
  let mk (_,th) =
    let c = rand(lhs(concl th)) in
    let p,m = match strip_comb c with _,[p;m;_] -> p,m | _ -> failwith "NEON_RETIRES_TAC" in
    let mdef = snd(find (fun (_,th') -> match concl th' with
        Comb(Comb(Const("=",_),Comb(Comb(Const("neon_m",_),p'),_)),m') -> p' = p && m' = m
      | _ -> false) asl) in
    let ltp,eqp = CONJ_PAIR(NEON_ACCC asl p) in
    let b = rand(rator(concl ltp)) in
    let side = MP (ARITH_RULE (mk_imp(concl hyp, subst [b,`b:num`] `b + 2 EXP 48 <= 2 EXP 63`))) hyp in
    REWRITE_RULE[eqp; th] (MATCH_MP NEON_RETIRE (end_itlist CONJ [ltp; side; nfact; mdef])) in
  MAP_EVERY (MP_TAC o mk) defs gl;;

(* The quotient words, as their smashed stores at sp + 16 t + 8 give them. *)
let NEON_EXISTS_M_TAC : tactic = fun (asl,w as gl) ->
  let ms = map (fun t ->
    let addr = neon_word_at `sp:int32` (16 * t + 8) in
    let th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Comb(_,Comb(Const("bytes64",_),a'))),_)),_) -> a' = addr
      | _ -> false) asl) in
    find_term (fun v -> is_var v && type_of v = `:int32`) (rand(concl th))) (0--7) in
  MAP_EVERY EXISTS_TAC ms gl;;

let NEON_8N_PROLOGUE = prove
 (neon_8n_outer_goal,
  NEON_SEQ_TAC
   [NEON_8N_OUTER_PRE THEN NEON_8N_OUTER_STEPS (1--254);
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      REWRITE_TAC[neon_smash] THEN CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
      REWRITE_TAC[];
    REPEAT CONJ_TAC THEN TRY(NEON_BOUND_TAC NEON_ACCC THEN NO_TAC);
    NEON_EXISTS_M_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(REWRITE_TAC[] THEN NO_TAC);
    NEON_COLS_TAC NEON_ACCC THEN NEON_RETIRES_TAC THEN
      NEON_EXPAND128_TAC [`qa0:int128`; `qa1:int128`; `qn0:int128`; `qn1:int128`];
    CONV_TAC NUM_RING]);;

(* ------------------------------------------------------------------------- *)
(* Column sums, chunks and blocks for the k = 8n loops.                       *)
(* ------------------------------------------------------------------------- *)

(* The value of the columns c 0, ..., c (m - 1). *)
let neon_csum = define
 `(neon_csum (c:num->int128) 0 = 0) /\
  (neon_csum c (SUC m) = neon_csum c m + 2 EXP (32 * m) * neon_col(c m))`;;

let NEON_CSUM_EQ = prove
 (`!c d m. (!l. l < m ==> c l = d l) ==> neon_csum c m = neon_csum d m`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[neon_csum] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:num->int128) m = d m` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ARITH_TAC; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* Columns from m on that are zero add nothing. *)
let NEON_CSUM_ZERO = prove
 (`!c m n. m <= n /\ (!l. m <= l ==> c l = word 0) ==> neon_csum c n = neon_csum c m`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LE] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[neon_csum] THEN
    SUBGOAL_THEN `(c:num->int128) n = word 0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NEON_COL_0; MULT_CLAUSES; ADD_CLAUSES] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NEON_CSUM_ADD8 =
  let c t = if t = 0 then `(c:num->int128) m` else
    mk_comb(`c:num->int128`, mk_binop `(+):num->num->num` `m:num` (mk_small_numeral t)) in
  prove
   (mk_forall(`c:num->int128`, mk_forall(`m:num`,
     mk_eq(`neon_csum c (m + 8)`,
           mk_binop `(+):num->num->num` `neon_csum c m`
             (mk_binop `( * ):num->num->num` `2 EXP (32 * m)`
                (neon_psum (map (fun t -> neon_colt (c t)) (0--7))))))),
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `m + 8 = SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC m)))))))`] THEN
    REWRITE_TAC[neon_csum] THEN REWRITE_TAC[ADD1; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC NUM_RING);;

(* A 256-bit chunk of a number, as two Q registers. *)
let NEON_CHUNK_AT = prove
 (`!x e. val(word(x DIV 2 EXP e):int128) + 2 EXP 128 * val(word(x DIV 2 EXP (e + 128)):int128) =
         (x DIV 2 EXP e) MOD 2 EXP 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`x DIV 2 EXP e`,`y:num`) THEN GEN_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 256 = 2 EXP 128 * 2 EXP 128`; MOD_MULT_MOD] THEN ARITH_TAC);;

let NEON_MOD_CHUNK = prove
 (`!x j. x MOD 2 EXP (256 * (j + 1)) =
         x MOD 2 EXP (256 * j) + 2 EXP (256 * j) * (x DIV 2 EXP (256 * j)) MOD 2 EXP 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; EXP_ADD; MOD_MULT_MOD] THEN
  CONV_TAC NUM_RING);;

(* Chunk j of a number of 8 J words, as its two Q registers. *)
let NEON_LOAD_CHUNK = prove
 (`!(p:int32) J j s v.
     read (memory :> bytes(p,32 * J)) s = v /\ j < J
     ==> read (memory :> bytes128 (word_add p (word(32 * j)))) s = word(v DIV 2 EXP (256 * j)) /\
         read (memory :> bytes128 (word_add (word_add p (word(32 * j))) (word 16))) s =
         word(v DIV 2 EXP (256 * j + 128))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`p:int32`; `2 * J`; `2 * j`; `s:aarch32state`; `v:num`] NEON_LOAD128);
    MP_TAC(SPECL [`p:int32`; `2 * J`; `2 * j + 1`; `s:aarch32state`; `v:num`] NEON_LOAD128)] THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC; ARITH_RULE
   `16 * 2 * J = 32 * J /\ 16 * 2 * j = 32 * j /\ 128 * 2 * j = 256 * j /\
    16 * (2 * j + 1) = 32 * j + 16 /\ 128 * (2 * j + 1) = 256 * j + 128`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NEON_BLOCKS_EQ = prove
 (`!m (f:num->int128) g j. (!i. i < m ==> f(j + i) = g(j + i))
                          ==> blocks_num f j m = blocks_num g j m`,
  INDUCT_TAC THEN REWRITE_TAC[blocks_num] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:num->int128) j = g j` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ADD_CLAUSES; LT_0]; ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i + 1`) THEN
  REWRITE_TAC[ARITH_RULE `j + (i + 1) = (j + 1) + i`] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

(* The blocks after the first eight. *)
let NEON_BLOCKS_REST = prove
 (`!(a:int32) m (f:num->int128) j s.
     read (memory :> bytes(a,16 * m)) s = blocks_num f j m /\ 8 <= m
     ==> read (memory :> bytes(word_add a (word 128),16 * (m - 8))) s = blocks_num f (j + 8) (m - 8)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int32`; `8`; `m - 8`; `f:num->int128`; `j:num`; `s:aarch32state`] BLOCKS_APPEND) THEN
  ASM_SIMP_TAC[ARITH_RULE `8 <= m ==> 8 + m - 8 = m`] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  SIMP_TAC[]);;

let NEON_ENSURES_EXISTS_PRE = prove
 (`!P (Q:aarch32state->bool) C.
     (!d:A. ensures aarch32 (\s. P d s) Q C) ==> ensures aarch32 (\s. ?d. P d s) Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

(* Moves an existential in an ensures precondition out to a universal. *)
let NEON_EXISTS_PRE_TAC v =
  GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o RAND_CONV o ABS_CONV o TOP_DEPTH_CONV)
    [RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM] THEN
  MATCH_MP_TAC NEON_ENSURES_EXISTS_PRE THEN X_GEN_TAC v THEN BETA_TAC;;

(* ------------------------------------------------------------------------- *)
(* The inner loop of a pass, 0x600 to 0x8b8.                                  *)
(* ------------------------------------------------------------------------- *)

(* At the head of chunk j of a pass with old columns c and multiplier and
   quotient words bw and mw: the pointers into a and n, the next old column
   at tp + 16 (8 j + 7), the next store at tp + 128 (j - 1), the window of
   seven columns in q6-q12, and the new columns d below them, whose value
   with the window's is the old columns' and the products' so far. After the
   last chunk, r1 and q0-q1 are back at a's first chunk. *)
let neon_8n_iinv =
  let qr u = neon_qread (6 + u) in
  let wsum = neon_psum (map (fun u -> neon_colt (qr u)) (0--6)) in
  let wsumf f = neon_psum (map (fun t -> mk_comb(`val:int32->num`, mk_comb(f, mk_small_numeral t))) (0--7)) in
  let smash = flat (map (fun t ->
     [subst [neon_word_at `sp:int32` (16 * t),`a:int32`; mk_comb(`bw:num->int32`, mk_small_numeral t),`u:int32`]
        `read (memory :> bytes64 a) s = neon_smash u`;
      subst [neon_word_at `sp:int32` (16 * t + 8),`a:int32`; mk_comb(`mw:num->int32`, mk_small_numeral t),`u:int32`]
        `read (memory :> bytes64 a) s = neon_smash u`]) (0--7)) in
  let body = list_mk_conj(
    [`read R1 s = word_add ap (word(32 * (if 8 * j < k then j + 1 else 1)))`;
     `read R3 s = word_add np (word(32 * j))`; `read R5 s = word k`;
     `read R6 s = word_add tp (word(16 * MIN (8 * j + 7) (k - 1)))`;
     `read R7 s = word_add tp (word(128 * (j - 1)))`;
     `read R8 s = word(k - 8 * j)`;
     `read R10 s = word_add sp (word 8)`; `read SP s = sp`;
     `read Q0 s = word(a DIV 2 EXP (256 * (if 8 * j < k then j else 0)))`;
     `read Q1 s = word(a DIV 2 EXP (256 * (if 8 * j < k then j else 0) + 128))`;
     `word_subword (read Q14 s) (0,64) = neon_smash((bw:num->int32) 0)`] @ smash @
    [`read (memory :> bytes(ap,4 * k)) s = a`; `read (memory :> bytes(np,4 * k)) s = n`;
     `read (memory :> bytes(word_add tp (word(16 * (8 * j + 7))),16 * (k - (8 * j + 7)))) s =
      blocks_num c (8 * j + 7) (k - (8 * j + 7))`;
     `read (memory :> bytes128(word_add tp (word(16 * (k - 1))))) s = word 0`] @
    map (fun u -> subst [mk_small_numeral u,`u:num`; qr u,`q:int128`] `neon_lt (neon_wb X u) q`) (0--6) @
    [mk_exists(`d:num->int128`, list_mk_conj
      [`!l. l < 8 * (j - 1) ==> neon_lt (X + 2 EXP 53) ((d:num->int128) l)`;
       `read (memory :> bytes(tp,16 * (8 * (j - 1)))) s = blocks_num d 0 (8 * (j - 1))`;
       mk_eq(mk_binop `( * ):num->num->num` `2 EXP 256`
               (mk_binop `(+):num->num->num` `neon_csum d (8 * (j - 1))`
                  (mk_binop `( * ):num->num->num` `2 EXP (256 * (j - 1))` wsum)),
             list_mk_binop `(+):num->num->num`
              [`neon_csum c (8 * j + 7)`;
               mk_binop `( * ):num->num->num` (wsumf `bw:num->int32`) `a MOD 2 EXP (256 * j)`;
               mk_binop `( * ):num->num->num` (wsumf `mw:num->int32`) `n MOD 2 EXP (256 * j)`])])]) in
  let args = [`ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `k:num`; `a:num`; `n:num`;
              `c:num->int128`; `X:num`; `bw:num->int32`; `mw:num->int32`; `j:num`; `s:aarch32state`] in
  new_definition(mk_eq(list_mk_comb(mk_var("neon_8n_iinv",
    itlist (mk_fun_ty o type_of) args `:bool`), args), body));;

(* The frame and buffers a pass's lemmas share. *)
let neon_8n_hyps =
 `k = 8 * J /\ 2 <= J /\ 16 * k + 32 <= 2 EXP 32 /\ X + 2 EXP 53 <= 2 EXP 63 /\
  word_add sp (word 128) = tp /\ aligned 64 (sp:int32) /\ aligned 64 (tp:int32) /\
  aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
  aarch32_nowrap (ap:int32) (4 * k) /\ aarch32_nowrap (np:int32) (4 * k) /\
  nonoverlapping (sp,128) (tp,16 * k + 32) /\
  nonoverlapping (sp,128) (word pc,0xab4) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4) /\
  nonoverlapping (sp,128) (ap,4 * k) /\ nonoverlapping (sp,128) (np,4 * k) /\
  nonoverlapping (tp,16 * k + 32) (ap,4 * k) /\ nonoverlapping (tp,16 * k + 32) (np,4 * k) /\
  (!l. l < k ==> neon_lt X ((c:num->int128) l)) /\ (!l. k - 1 <= l ==> c l = word 0)`;;

let neon_8n_ibody_goal last =
  list_mk_forall([`ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `k:num`; `J:num`; `a:num`;
                  `n:num`; `c:num->int128`; `X:num`; `bw:num->int32`; `mw:num->int32`; `j:num`;
                  `pc:num`],
  subst [(if last then `j + 1 = J` else `j + 1 < J`),`cond:bool`;
         (if last then `word(pc + 0x8b8):int32` else `word(pc + 0x600):int32`),`npc:int32`]
   (mk_imp(mk_conj(neon_8n_hyps, `1 <= j /\ cond`),
   `ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x600) /\
          neon_8n_iinv ap np sp tp k a n c X bw mw j s)
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = npc /\
          neon_8n_iinv ap np sp tp k a n c X bw mw (j + 1) s)
     (MAYCHANGE [PC; R1; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(tp,16 * k)])`)));;

(* The side conditions of a block lemma instantiated in a pass. *)
let NEON_HYPS_TAC : tactic =
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
  TRY(NEON_ALIGNED_TAC THEN NO_TAC) THEN
  TRY(NOHW_NOWRAP_TAC THEN NO_TAC) THEN
  TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
  TRY(FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC THEN NO_TAC);;

(* Proves `word_add x (word d) = word_add x (word d')`, word(d) = word(d')
   and the like when d = d'. *)
let NEON_OFFSETS_TAC : tactic =
  TRY(AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC THEN NO_TAC) THEN
  TRY(AP_TERM_TAC THEN ASM_ARITH_TAC THEN NO_TAC);;

(* The window and chunk's identity over a pass's chunk, in the form NUM_RING
   takes it: exponents in 2^(256 jm) and numerals. *)
let NEON_EXP_TAC =
  REWRITE_TAC[ARITH_RULE `32 * 8 * jm = 256 * jm /\ 256 * (jm + 1) = 256 * jm + 256 /\
                          256 * ((jm + 1) + 1) = 256 * jm + 512 /\
                          32 * (8 * (jm + 1) + 7) = 256 * jm + 480`; EXP_ADD] THEN
  SPEC_TAC(`2 EXP (256 * jm)`,`E:num`) THEN GEN_TAC;;

(* The new columns after chunk j's eight stores z: d below 8 jm, then z. *)
let neon_dext =
  `\l. if l < 8 * jm then (d:num->int128) l else if l = 8 * jm then z0:int128
       else if l = 8 * jm + 1 then z1 else if l = 8 * jm + 2 then z2
       else if l = 8 * jm + 3 then z3 else if l = 8 * jm + 4 then z4
       else if l = 8 * jm + 5 then z5 else if l = 8 * jm + 6 then z6 else z7`;;

let NEON_DEXT_CONV =
  DEPTH_CONV BETA_CONV THENC
  REWRITE_CONV[ADD_CLAUSES; LT_REFL; ARITH_RULE `!x n. x + n < x <=> F`;
               ARITH_RULE `!x n. x = x + n <=> n = 0`; EQ_ADD_LCANCEL; EQ_ADD_LCANCEL_0] THENC
  DEPTH_CONV NUM_EQ_CONV THENC REWRITE_CONV[];;

(* ------------------------------------------------------------------------- *)
(* The end of a pass, 0x8b8 to 0x200 or, after the last, 0x8f0.               *)
(* ------------------------------------------------------------------------- *)

let neon_8n_epilogue_goal =
  let vs = map (neon_v "v") (0--7) and neon_8n_ws = map (neon_v "w") (0--6) in
  let pre = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`;
     `read PC s = word(pc + 0x8b8)`;
     `read R3 s = r3`; `read R5 s = word kk`; `read R7 s = r7`; `read R9 s = word r`;
     `read SP s = sp`] @
    map (fun u -> mk_eq(neon_qread (6 + u), neon_v "w" u)) (0--6) @
    map (fun u -> neon_mem128 `sp:int32` (128 + 16 * u) (neon_v "v" u)) (0--7)) in
  let post = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`;
     `read PC s = word(if r = 8 then pc + 0x8f0 else pc + 0x200)`;
     `read R3 s = (if r = 8 then r3 else word_sub r3 (word(4 * kk)))`;
     `read R6 s = word_add sp (word 256)`; `read R9 s = word(r - 8)`;
     `read Q2 s = word 0`; `read Q3 s = word 0`] @
    map (fun u -> mk_eq(neon_qread (6 + u), neon_v "v" u)) (0--7) @
    map (fun u -> neon_mem128 `r7:int32` (16 * u) (neon_v "w" u)) (0--6)) in
  let mk_lam p = mk_abs(`s:aarch32state`, p) in
  list_mk_forall([`r3:int32`; `r7:int32`; `sp:int32`; `kk:num`; `r:num`] @ vs @ neon_8n_ws @ [`pc:num`],
   mk_imp(`8 <= r /\ r < 2 EXP 32 /\ aligned 32 (r7:int32) /\ aligned 64 (sp:int32) /\
           aarch32_nowrap (r7:int32) 112 /\ aarch32_nowrap (word_add sp (word 128):int32) 128 /\
           nonoverlapping (r7:int32,112) (word pc,0xab4) /\
           nonoverlapping (r7:int32,112) (word_add sp (word 128),128)`,
    list_mk_comb(`ensures aarch32`,
     [mk_lam pre; mk_lam post;
      `MAYCHANGE [PC; R3; R6; R7; R9] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
       MAYCHANGE [Q2; Q3; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(r7,112)]`])));;

let NEON_8N_EPILOGUE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `qz2:int128` `read Q2` THEN GHOST_INTRO_TAC `qz3:int128` `read Q3` THEN
  GHOST_INTRO_TAC `qz13:int128` `read Q13` THEN
  ASM_CASES_TAC `r = 8` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `val(word 8:int32) = 8` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC];
    SUBGOAL_THEN `val(word r:int32) = r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32]; ALL_TAC]] THEN
  ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOHW_WORD_ADD_ASSOC] o MATCH_MP READ_BYTES128_HALVES o check (fun th ->
    can (term_match [] `read (memory :> bytes128 a) s = x`) (concl th)))) THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--8) THEN
  FIRST_ASSUM(fun th -> if can (term_match [] `val(word r:int32) = r`) (concl th) then
      AARCH32_CMP_FLAGS_TAC[th; ASSUME `~(r = 8)`] else
    if concl th = `val(word 8:int32) = 8` then AARCH32_CMP_FLAGS_TAC[th] else failwith "") THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (9--14) THEN
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NEON_JOIN_HALVES; WORD_XOR_REFL]) THEN
  NEON_JOIN_STORES_TAC `r7:int32` 7 THEN
  ASM_REWRITE_TAC[NEON_JOIN_HALVES; WORD_XOR_REFL; NEON_SHL2] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE; LE_REFL] THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[];;

let NEON_8N_EPILOGUE = prove
 (neon_8n_epilogue_goal, NEON_8N_EPILOGUE_TAC);;

let neon_8n_ws = map (neon_v "w") (0--6);;

let neon_8n_cterm t = let b = `8 * (jm + 1) + 7` in
  if t = 0 then mk_comb(`c:num->int128`, b)
  else mk_comb(`c:num->int128`, mk_binop `(+):num->num->num` b (mk_small_numeral t));;

let neon_8n_bws = map (fun t -> mk_comb(`bw:num->int32`, mk_small_numeral t)) (0--7);;

let neon_8n_mws = map (fun t -> mk_comb(`mw:num->int32`, mk_small_numeral t)) (0--7);;

(* Common start of both body cases. *)
let NEON_IBODY_START_TAC conds =
  REWRITE_TAC[neon_8n_iinv] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th = `k = 8 * J`)) THEN
  SUBGOAL_THEN `?jm. j = jm + 1` (X_CHOOSE_THEN `jm:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB] THEN
  SUBGOAL_THEN conds (fun th -> REWRITE_TAC(MIN :: CONJUNCTS th) THEN STRIP_ASSUME_TAC th) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  NEON_EXISTS_PRE_TAC `d:num->int128` THEN
  MAP_EVERY (fun u -> GHOST_INTRO_TAC (neon_v "w" u)
    (mk_comb(`read:(aarch32state,int128)component->aarch32state->int128`,
             mk_const("Q" ^ string_of_int (6 + u),[])))) (0--6) THEN
  SUBGOAL_THEN `4 * k = 32 * J` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`16`; `64`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GLOBALIZE_PRECONDITION_TAC;;

(* At s0: the a and n chunks and the next old columns, then the block's
   precondition. *)
let NEON_IBODY_S0_TAC aj nj ycount =
  SUBGOAL_THEN `read (memory :> bytes(ap,32 * J)) s0 = a /\ read (memory :> bytes(np,32 * J)) s0 = n`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `4 * k = 32 * J`)] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`ap:int32`; `J:num`; aj; `s0:aarch32state`; `a:num`] NEON_LOAD_CHUNK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`np:int32`; `J:num`; nj; `s0:aarch32state`; `n:num`] NEON_LOAD_CHUNK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  (if ycount = 0 then ALL_TAC else
   FIRST_ASSUM(fun th ->
     if can (term_match [] `read (memory :> bytes(word_add (tp:int32) (word e),l)) s =
                            blocks_num (c:num->int128) j m`) (concl th) then
       let th' = REWRITE_RULE[READ_BLOCKS] th in
       let m = rand(rand(concl th)) in
       SUBGOAL_THEN (mk_binop `(<=):num->num->bool` (mk_small_numeral ycount) m) ASSUME_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
       MAP_EVERY (fun u -> fun gl ->
         let ant = mk_binop `(<):num->num->bool` (mk_small_numeral u) m in
         let le = ASSUME(mk_binop `(<=):num->num->bool` (mk_small_numeral ycount) m) in
         let lt = MP (ARITH_RULE (mk_imp(concl le, ant))) le in
         ASSUME_TAC(REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES]
           (CONV_RULE(LAND_CONV(DEPTH_CONV NUM_MULT_CONV))
             (MP (SPEC (mk_small_numeral u) th') lt))) gl) (0--(ycount - 1))
     else failwith "")) THEN
  ASM_REWRITE_TAC[];;

let neon_8n_mid_args = [`word_add (ap:int32) (word(32 * ((jm + 1) + 1)))`; `word_add (np:int32) (word(32 * (jm + 1)))`;
  `word_add (tp:int32) (word(16 * (8 * (jm + 1) + 7)))`; `word_add (tp:int32) (word(128 * jm))`; `sp:int32`;
  `k - 8 * (jm + 1)`; `X:num`;
  `word(a DIV 2 EXP (256 * (jm + 1))):int128`; `word(a DIV 2 EXP (256 * (jm + 1) + 128)):int128`;
  `word(a DIV 2 EXP (256 * ((jm + 1) + 1))):int128`;
  `word(a DIV 2 EXP (256 * ((jm + 1) + 1) + 128)):int128`;
  `word(n DIV 2 EXP (256 * (jm + 1))):int128`; `word(n DIV 2 EXP (256 * (jm + 1) + 128)):int128`] @
  neon_8n_ws @ map neon_8n_cterm (0--7) @ neon_8n_bws @ neon_8n_mws @ [`pc:num`];;

(* The chunk's identity: the new columns' and old columns' sums one chunk on,
   a's and n's residues one chunk on, then NUM_RING over the block's and the
   invariant's identities. *)
let NEON_IDENT_TAC extra =
  let zs = map (neon_v "z") (0--7) in
  let dsum = mk_eq(list_mk_comb(`neon_csum`, [neon_dext; `8 * (jm + 1)`]),
    mk_binop `(+):num->num->num` `neon_csum d (8 * jm)`
      (mk_binop `( * ):num->num->num` `2 EXP (256 * jm)` (neon_psum (map neon_colt zs)))) in
  let csum = mk_eq(`neon_csum c (8 * ((jm + 1) + 1) + 7)`,
    mk_binop `(+):num->num->num` `neon_csum c (8 * (jm + 1) + 7)`
      (mk_binop `( * ):num->num->num` `2 EXP (32 * (8 * (jm + 1) + 7))`
         (neon_psum (map (fun t -> neon_colt (neon_8n_cterm t)) (0--7))))) in
  SUBGOAL_THEN dsum SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `8 * (jm + 1) = 8 * jm + 8`; NEON_CSUM_ADD8;
                ARITH_RULE `32 * 8 * jm = 256 * jm`] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC NEON_CSUM_EQ THEN BETA_TAC THEN SIMP_TAC[];
      CONV_TAC NEON_DEXT_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN csum SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `8 * ((jm + 1) + 1) + 7 = (8 * (jm + 1) + 7) + 8`; NEON_CSUM_ADD8];
    ALL_TAC] THEN
  REWRITE_TAC[SPECL [`a:num`; `jm + 1`] NEON_MOD_CHUNK; SPECL [`n:num`; `jm + 1`] NEON_MOD_CHUNK] THEN
  extra THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `neon_csum d (8 * jm)` (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `neon_col(z0:int128)` (concl th) && is_eq(concl th))) THEN
  REWRITE_TAC[NEON_CHUNK_AT; NEON_COL_0] THEN
  NEON_EXP_TAC;;

let NEON_8N_IBODY_MID = prove
 (neon_8n_ibody_goal false,
  NEON_SEQ_TAC
   [NEON_IBODY_START_TAC
      `8 * (jm + 1) < k /\ 8 * ((jm + 1) + 1) < k /\
       8 * (jm + 1) + 7 <= k - 1 /\ 8 * ((jm + 1) + 1) + 7 <= k - 1`;
    MP_TAC(SPECL neon_8n_mid_args NEON_8N_INNER_BLOCK) THEN ANTS_TAC THENL [NEON_HYPS_TAC; ALL_TAC];
    NEON_SUBLEMMA_TAC;
    NEON_IBODY_S0_TAC `(jm + 1) + 1` `jm + 1` 8;
    RULE_ASSUM_TAC(REWRITE_RULE[NOHW_WORD_ADD_ASSOC]) THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN NEON_OFFSETS_TAC;
    SUBGOAL_THEN `16 * (8 * ((jm + 1) + 1) + 7) = 16 * (8 * (jm + 1) + 7) + 128 /\
                  k - (8 * ((jm + 1) + 1) + 7) = k - (8 * (jm + 1) + 7) - 8 /\
                  8 * ((jm + 1) + 1) + 7 = (8 * (jm + 1) + 7) + 8`
      (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC];
    REWRITE_TAC[GSYM NOHW_WORD_ADD_ASSOC] THEN MATCH_MP_TAC NEON_BLOCKS_REST;
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `8 * ((jm + 1) + 1) + 7 <= k - 1` THEN ARITH_TAC];
    EXISTS_TAC neon_dext THEN REPEAT CONJ_TAC;
    GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ARITH_RULE `8 * (jm + 1) = 8 * jm + 8`; BLOCKS_APPEND] THEN CONJ_TAC;
    SUBGOAL_THEN (mk_eq(list_mk_comb(`blocks_num:(num->int128)->num->num->num`, [neon_dext; `0`; `8 * jm`]),
                         `blocks_num d 0 (8 * jm)`)) SUBST1_TAC THENL
      [MATCH_MP_TAC NEON_BLOCKS_EQ THEN REWRITE_TAC[ADD_CLAUSES] THEN BETA_TAC THEN SIMP_TAC[];
       ASM_REWRITE_TAC[]];
    REWRITE_TAC[READ_BLOCKS] THEN CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NEON_DEXT_CONV THEN
      CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[WORD_ADD_0];
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC; ARITH_RULE `16 * 8 * jm = 128 * jm`] THEN ASM_REWRITE_TAC[];
    NEON_IDENT_TAC ALL_TAC;
    CONV_TAC NUM_RING]);;

let neon_8n_last_args = [`word_add (ap:int32) (word(32 * ((jm + 1) + 1)))`; `word_add (np:int32) (word(32 * (jm + 1)))`;
  `word_add (tp:int32) (word(16 * (8 * (jm + 1) + 7)))`; `word_add (tp:int32) (word(128 * jm))`; `sp:int32`;
  `ap:int32`; `k:num`; `X:num`;
  `word(a DIV 2 EXP (256 * (jm + 1))):int128`; `word(a DIV 2 EXP (256 * (jm + 1) + 128)):int128`;
  `word(a DIV 2 EXP 0):int128`; `word(a DIV 2 EXP 128):int128`;
  `word(n DIV 2 EXP (256 * (jm + 1))):int128`; `word(n DIV 2 EXP (256 * (jm + 1) + 128)):int128`] @
  neon_8n_ws @ [`word 0:int128`] @ neon_8n_bws @ neon_8n_mws @ [`pc:num`];;

let NEON_8N_IBODY_LAST = prove
 (neon_8n_ibody_goal true,
  NEON_SEQ_TAC
   [NEON_IBODY_START_TAC
      `8 * (jm + 1) < k /\ ~(8 * ((jm + 1) + 1) < k) /\
       8 * (jm + 1) + 7 <= k - 1 /\ ~(8 * ((jm + 1) + 1) + 7 <= k - 1) /\
       ~(8 * ((jm + 1) + 1) + 7 <= 8 * (jm + 1) + 7) /\
       k - 1 = 8 * (jm + 1) + 7 /\ k - (8 * ((jm + 1) + 1) + 7) = 0 /\
       k - 8 * (jm + 1) = 8` THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; NOHW_BYTES_0; blocks_num];
    SUBGOAL_THEN `word_sub (word_add ap (word(32 * ((jm + 1) + 1)))) (word(4 * k)):int32 = ap`
        ASSUME_TAC THENL
       [SUBGOAL_THEN `32 * ((jm + 1) + 1) = 4 * k` SUBST1_TAC THENL
         [ASM_ARITH_TAC; CONV_TAC WORD_RULE]; ALL_TAC] THEN
      SUBGOAL_THEN `aarch32_nowrap (ap:int32) 32` ASSUME_TAC THENL
       [MP_TAC(SPECL [`ap:int32`; `4 * k`; `0`; `32`] AARCH32_NOWRAP_OFFSET) THEN
        REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `neon_lt X (word 0:int128)` ASSUME_TAC THENL
       [MATCH_MP_TAC(MESON[] `!y. neon_lt X y /\ y = word 0 ==> neon_lt X (word 0:int128)`) THEN
        EXISTS_TAC `(c:num->int128)(k - 1)` THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_ARITH_TAC; ALL_TAC];
    MP_TAC(SPECL neon_8n_last_args NEON_8N_INNER_LAST) THEN ANTS_TAC THENL [NEON_HYPS_TAC; ALL_TAC];
    NEON_SUBLEMMA_TAC;
    SUBGOAL_THEN `read (memory :> bytes(ap,32 * J)) s0 = a /\ read (memory :> bytes(np,32 * J)) s0 = n`
        STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(ASSUME `4 * k = 32 * J`)] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`ap:int32`; `J:num`; `0`; `s0:aarch32state`; `a:num`] NEON_LOAD_CHUNK) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`np:int32`; `J:num`; `jm + 1`; `s0:aarch32state`; `n:num`] NEON_LOAD_CHUNK) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[NOHW_WORD_ADD_ASSOC]) THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN NEON_OFFSETS_TAC;
    EXISTS_TAC neon_dext THEN REPEAT CONJ_TAC;
    GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ARITH_RULE `8 * (jm + 1) = 8 * jm + 8`; BLOCKS_APPEND] THEN CONJ_TAC THENL
      [SUBGOAL_THEN (mk_eq(list_mk_comb(`blocks_num:(num->int128)->num->num->num`, [neon_dext; `0`; `8 * jm`]),
                           `blocks_num d 0 (8 * jm)`)) SUBST1_TAC THENL
        [MATCH_MP_TAC NEON_BLOCKS_EQ THEN REWRITE_TAC[ADD_CLAUSES] THEN BETA_TAC THEN SIMP_TAC[];
         ASM_REWRITE_TAC[]];
       REWRITE_TAC[READ_BLOCKS] THEN CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NEON_DEXT_CONV THEN
       CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
       REWRITE_TAC[NOHW_WORD_ADD_ASSOC; ARITH_RULE `16 * 8 * jm = 128 * jm`] THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `k + 7 = 8 * ((jm + 1) + 1) + 7 /\ 256 * J = 256 * ((jm + 1) + 1)`
      (fun th -> REWRITE_TAC[th]) THENL
      [UNDISCH_TAC `k - 8 * (jm + 1) = 8` THEN UNDISCH_TAC `4 * k = 32 * J` THEN ARITH_TAC; ALL_TAC];
    NEON_IDENT_TAC
      (SUBGOAL_THEN (list_mk_conj (map (fun t -> mk_eq(neon_8n_cterm t, `word 0:int128`)) (0--7)))
         (fun th -> REWRITE_TAC[th; NEON_COL_0]) THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `k - 1 = 8 * (jm + 1) + 7` THEN ARITH_TAC; ALL_TAC]);
    CONV_TAC NUM_RING]);;

(* The inner loop. *)
let neon_8n_iloop_goal =
  list_mk_forall([`ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `k:num`; `J:num`; `a:num`;
                  `n:num`; `c:num->int128`; `X:num`; `bw:num->int32`; `mw:num->int32`; `pc:num`],
   mk_imp(neon_8n_hyps,
   `ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x600) /\
          neon_8n_iinv ap np sp tp k a n c X bw mw 1 s)
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x8b8) /\
          neon_8n_iinv ap np sp tp k a n c X bw mw J s)
     (MAYCHANGE [PC; R1; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(tp,16 * k)])`));;

let NEON_8N_ILOOP = prove
 (neon_8n_iloop_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_AUP2_TAC `1` `J:num` `pc + 0x600` `pc + 0x8b8`
   `\j (s:aarch32state). neon_8n_iinv ap np sp tp k a n c X bw mw j s` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `j + 1 < J` THENL
     [MP_TAC(SPECL [`ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `k:num`; `J:num`; `a:num`;
                    `n:num`; `c:num->int128`; `X:num`; `bw:num->int32`; `mw:num->int32`; `j:num`;
                    `pc:num`] NEON_8N_IBODY_MID);
      MP_TAC(SPECL [`ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `k:num`; `J:num`; `a:num`;
                    `n:num`; `c:num->int128`; `X:num`; `bw:num->int32`; `mw:num->int32`; `j:num`;
                    `pc:num`] NEON_8N_IBODY_LAST)] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
     DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
     REPEAT CONJ_TAC THENL [REWRITE_TAC[]; ASM_REWRITE_TAC[]; SUBSUMED_MAYCHANGE_TAC]);
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A pass of the k = 8n path, 0x200 back to 0x200 or on to 0x8f0.            *)
(* ------------------------------------------------------------------------- *)

(* a's first chunk as q0 and q1. *)
let NEON_CHUNK_0 = prove
 (`!x. val(word x:int128) + 2 EXP 128 * val(word(x DIV 2 EXP 128):int128) = x MOD 2 EXP 256`,
  GEN_TAC THEN MP_TAC(SPECL [`x:num`; `0`] NEON_CHUNK_AT) THEN
  REWRITE_TAC[EXP; DIV_1; ADD_CLAUSES]);;

(* n's low word in q2 cancels with n0's. *)
let NEON_N0 = prove
 (`!n w. (n * val(w:int32) + 1 == 0) (mod (2 EXP 32))
         ==> (val(word_subword (word n:int128) (0,32):int32) * val w + 1 == 0) (mod (2 EXP 32))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `val(word_subword (word n:int128) (0,32):int32) = n MOD 2 EXP 32` SUBST1_TAC THENL
   [MP_TAC(INST [`n MOD 2 EXP 256`,`m:num`]
      (SPECL [`word n:int128`; `val(word(n DIV 2 EXP 128):int128)`] NEON_WORD0)) THEN
    REWRITE_TAC[NEON_CHUNK_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MOD_MOD_EXP_MIN; MIN] THEN CONV_TAC(DEPTH_CONV NUM_LE_CONV) THEN REWRITE_TAC[];
    REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[]]);;

(* Eight words of b from word 8 i on, as a chunk. *)
let NEON_BWORDS =
  let bt t = if t = 0 then `word(b DIV 2 EXP (32 * 8 * i)):int32` else
    subst [mk_small_numeral t,`t:num`] `word(b DIV 2 EXP (32 * (8 * i + t))):int32` in
  let splits = map (fun e ->
    let th = ARITH_RULE(subst [mk_small_numeral e,`e:num`; mk_small_numeral(e + 32),`f:num`]
               `2 EXP f = 2 EXP e * 2 EXP 32`) in
    prove(subst [mk_small_numeral e,`e:num`; mk_small_numeral(e + 32),`f:num`]
            `x MOD 2 EXP f = x MOD 2 EXP e + 2 EXP e * (x DIV 2 EXP e) MOD 2 EXP 32`,
          REWRITE_TAC[th; MOD_MULT_MOD] THEN ARITH_TAC)) [224; 192; 160; 128; 96; 64; 32] in
  prove
   (mk_forall(`b:num`, mk_forall(`i:num`,
      mk_eq(neon_psum (map (fun t -> mk_comb(`val:int32->num`, bt t)) (0--7)),
            `(b DIV 2 EXP (256 * i)) MOD 2 EXP 256`))),
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `32 * 8 * i = 256 * i`;
                ARITH_RULE `32 * (8 * i + t) = 256 * i + 32 * t`] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
    SPEC_TAC(`b DIV 2 EXP (256 * i)`,`x:num`) THEN GEN_TAC THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN REWRITE_TAC splits THEN ARITH_TAC);;

(* The quotient words fit in a chunk. *)
let NEON_MWORDS_BOUND = prove
 (`!mw:num->int32.
     val(mw 0) + 2 EXP 32 * val(mw 1) + 2 EXP 64 * val(mw 2) + 2 EXP 96 * val(mw 3) +
     2 EXP 128 * val(mw 4) + 2 EXP 160 * val(mw 5) + 2 EXP 192 * val(mw 6) +
     2 EXP 224 * val(mw 7) < 2 EXP 256`,
  GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC (mk_comb(`mw:num->int32`, mk_small_numeral t)) VAL_BOUND)) (0--7) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let NEON_LT_0 = prove
 (`!b. 0 < b ==> neon_lt b (word 0)`,
  REWRITE_TAC[neon_lt] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_0] THEN
  SIMP_TAC[]);;

let NEON_BLOCKS_ZERO = prove
 (`!m j. blocks_num (\l. word 0:int128) j m = 0`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[blocks_num; VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES]);;

let NEON_Q_BOUND = prove
 (`!q e m. q < e /\ m < 2 EXP 256 ==> q + e * m < e * 2 EXP 256`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `e * (m + 1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

(* The state at the head of pass i, 0x200: r2 at b's chunk i, r9 the columns
   left, r3 back at n (or past it after the last pass), q0-q1 a's first
   chunk, and the columns c in q6-q13 and above tp + 128, whose value with
   some q < 2^(256 i) is b's low i chunks times a plus q n. *)
let neon_8n_oinv = new_definition
 `neon_8n_oinv ap bp np rp sp tp k a b n w i s <=>
  read R0 s = rp /\ read R1 s = word_add ap (word 32) /\
  read R2 s = word_add bp (word(32 * i)) /\
  read R3 s = word_add np (word(if 8 * i < k then 0 else 4 * k)) /\
  read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
  read R9 s = word(k - 8 * i) /\ read R10 s = word_add sp (word 8) /\ read SP s = sp /\
  read Q0 s = word a /\ read Q1 s = word(a DIV 2 EXP 128) /\
  word_subword (read Q15 s) (0,32):int32 = w /\
  read (memory :> bytes(ap,4 * k)) s = a /\ read (memory :> bytes(bp,4 * k)) s = b /\
  read (memory :> bytes(np,4 * k)) s = n /\
  ?c:num->int128.
    (!l. l < k ==> neon_lt (2 EXP 53 * (i + 1)) (c l)) /\ (!l. k - 1 <= l ==> c l = word 0) /\
    read Q6 s = c 0 /\ read Q7 s = c 1 /\ read Q8 s = c 2 /\ read Q9 s = c 3 /\
    read Q10 s = c 4 /\ read Q11 s = c 5 /\ read Q12 s = c 6 /\ read Q13 s = c 7 /\
    read (memory :> bytes(word_add tp (word 128),16 * (k - 8))) s = blocks_num c 8 (k - 8) /\
    (0 < i ==> read (memory :> bytes(tp,128)) s = blocks_num c 0 8) /\
    ?q. q < 2 EXP (256 * i) /\
        2 EXP (256 * i) * neon_csum c k = b MOD 2 EXP (256 * i) * a + q * n`;;

let neon_8n_ohyps =
 `k = 8 * J /\ 2 <= J /\ J <= 1023 /\
  (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
  word_add sp (word 128) = tp /\ aligned 64 (sp:int32) /\ aligned 64 (tp:int32) /\
  aligned 4 (bp:int32) /\
  aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
  aarch32_nowrap (ap:int32) (4 * k) /\ aarch32_nowrap (bp:int32) (4 * k) /\
  aarch32_nowrap (np:int32) (4 * k) /\
  nonoverlapping (sp,128) (tp,16 * k + 32) /\
  nonoverlapping (sp,128) (word pc,0xab4) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4) /\
  nonoverlapping (sp,128) (ap,4 * k) /\ nonoverlapping (sp,128) (bp,4 * k) /\
  nonoverlapping (sp,128) (np,4 * k) /\
  nonoverlapping (tp,16 * k + 32) (ap,4 * k) /\ nonoverlapping (tp,16 * k + 32) (bp,4 * k) /\
  nonoverlapping (tp,16 * k + 32) (np,4 * k)`;;

(* b's words for pass i. *)
let neon_bw = `\t. word(b DIV 2 EXP (32 * (8 * i + t))):int32`;;

(* Evaluates bw and a nested-COND word list at numerals. *)
let NEON_LAMBDA_CONV =
  DEPTH_CONV BETA_CONV THENC REWRITE_CONV[ADD_CLAUSES] THENC
  DEPTH_CONV NUM_EQ_CONV THENC REWRITE_CONV[];;

(* Linear arithmetic over the assumptions that are plain linear facts, so
   that big DIV, MOD and EXP terms elsewhere don't reach ARITH. *)
let NEON_ARITH_TAC : tactic = fun (asl,w) ->
  let okc = ["=";"<";"<=";">";">=";"+";"*";"-";"SUC";"NUMERAL";"BIT0";"BIT1";"_0";
             "~";"/\\";"\\/";"==>";"T";"F"] in
  let rec simple t = match t with
      Var(_,ty) -> ty = `:num` || ty = bool_ty
    | Const(c,_) -> mem c okc
    | Comb(f,x) -> simple f && simple x
    | Abs(_,_) -> false in
  (MAP_EVERY (fun (_,th) -> if simple(concl th) then MP_TAC th else ALL_TAC) asl THEN
   ARITH_TAC) (asl,w);;

let NEON_NOWRAP_TAC : tactic = fun (asl,w) ->
  let b0 = rand(rator w) in
  let isadd = try fst(dest_const(rator(rator b0))) = "word_add" with _ -> false in
  let b = if isadd then lhand b0 else b0 in
  let th = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("aarch32_nowrap",_),b'),_) -> b' = b | _ -> false) asl) in
  if not isadd then
    (MP_TAC(SPECL [b; rand(concl th); `0`; rand w] AARCH32_NOWRAP_OFFSET) THEN
     REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
     NEON_ARITH_TAC) (asl,w)
  else
    (MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC (rand(concl th)) THEN
     ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC) (asl,w);;

let NEON_HYPS2_TAC : tactic =
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  TRY(NEON_ARITH_TAC THEN NO_TAC) THEN
  TRY(NEON_ALIGNED_TAC THEN NO_TAC) THEN
  TRY(NEON_NOWRAP_TAC THEN NO_TAC) THEN
  TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
  TRY(FIRST_ASSUM MATCH_MP_TAC THEN NEON_ARITH_TAC THEN NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Head of a pass: 0x200 to 0x600.                                           *)
(* ------------------------------------------------------------------------- *)
let neon_8n_head_goal =
  let cs = map (fun t -> mk_comb(`c:num->int128`, mk_small_numeral t)) (0--7) in
  let pre = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`; `read PC s = word(pc + 0x200)`;
     `read R0 s = rp`; `read R1 s = word_add ap (word 32)`; `read R2 s = word_add bp (word(32 * i))`;
     `read R3 s = np`; `read R5 s = word k`; `read R6 s = word_add tp (word 128)`;
     `read R9 s = word(k - 8 * i)`; `read R10 s = word_add sp (word 8)`; `read SP s = sp`;
     `read Q0 s = word a`; `read Q1 s = word(a DIV 2 EXP 128)`;
     `word_subword (read Q15 s) (0,32):int32 = w`;
     `read (memory :> bytes(ap,4 * k)) s = a`; `read (memory :> bytes(bp,4 * k)) s = b`;
     `read (memory :> bytes(np,4 * k)) s = n`] @
    map (fun u -> mk_eq(neon_qread (6 + u), el u cs)) (0--7) @
    [`read (memory :> bytes(word_add tp (word 128),16 * (k - 8))) s = blocks_num c 8 (k - 8)`]) in
  let post = list_mk_conj(
    [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`; `read PC s = word(pc + 0x600)`;
     `read R0 s = rp`; `read R2 s = word_add bp (word(32 * (i + 1)))`;
     `read R9 s = word(k - 8 * i)`; `word_subword (read Q15 s) (0,32):int32 = w`;
     `read (memory :> bytes(bp,4 * k)) s = b`;
     mk_exists(`mw:num->int32`, list_mk_comb(`neon_8n_iinv`,
       [`ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `k:num`; `a:num`; `n:num`; `c:num->int128`;
        `2 EXP 53 * (i + 1)`; neon_bw; `mw:num->int32`; `1`; `s:aarch32state`]))]) in
  let mk_lam p = mk_abs(`s:aarch32state`, p) in
  list_mk_forall([`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                  `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`;
                  `c:num->int128`; `pc:num`],
   mk_imp(list_mk_conj [neon_8n_ohyps; `i < J`;
            `!l. l < k ==> neon_lt (2 EXP 53 * (i + 1)) ((c:num->int128) l)`;
            `!l. k - 1 <= l ==> (c:num->int128) l = word 0`],
    list_mk_comb(`ensures aarch32`,
     [mk_lam pre; mk_lam post;
      `MAYCHANGE [PC; R1; R2; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,128)]`])));;

let neon_8n_head_bt t = if t = 0 then `word(b DIV 2 EXP (32 * 8 * i)):int32` else
  subst [mk_small_numeral t,`t:num`] `word(b DIV 2 EXP (32 * (8 * i + t))):int32`;;

let neon_8n_head_args =
  [`word_add ap (word 32):int32`; `word_add bp (word(32 * i)):int32`; `np:int32`;
   `word_add tp (word 128):int32`; `sp:int32`; `k:num`; `2 EXP 53 * (i + 1)`; `w:int32`;
   `word a:int128`; `word(a DIV 2 EXP 128):int128`; `word(a DIV 2 EXP 256):int128`;
   `word(a DIV 2 EXP 384):int128`; `word n:int128`; `word(n DIV 2 EXP 128):int128`] @
  map (fun t -> mk_comb(`c:num->int128`, mk_small_numeral t)) (0--14) @
  map neon_8n_head_bt (0--7) @ [`pc:num`];;

let NEON_CSUM_NUM_CONV =
  let c0,cs = CONJ_PAIR neon_csum in
  let rec conv tm =
    match tm with
      Comb(Comb(Const("neon_csum",_),_),n) when is_numeral n ->
        if dest_small_numeral n = 0 then REWR_CONV c0 tm
        else (RAND_CONV num_CONV THENC REWR_CONV cs THENC LAND_CONV conv) tm
    | _ -> failwith "NEON_CSUM_NUM_CONV" in
  conv;;

let NEON_HEAD_OLD_TAC =
  MP_TAC(SPECL [`word_add tp (word 128):int32`; `7`; `k - 15`; `c:num->int128`; `8`;
                `s1:aarch32state`] BLOCKS_APPEND) THEN
  SUBGOAL_THEN `7 + (k - 15) = k - 8` SUBST1_TAC THENL [UNDISCH_TAC `16 <= k` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[];;

let NEON_HEAD_SLOT_TAC =
  FIRST_ASSUM(MP_TAC o SPEC `k - 9` o REWRITE_RULE[READ_BLOCKS] o check (fun th ->
    can (term_match [] `read (memory :> bytes(word_add tp (word 128),l)) s1 = blocks_num c j m`)
      (concl th))) THEN
  ANTS_TAC THENL [UNDISCH_TAC `16 <= k` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 + (k - 9) = k - 1 /\ 128 + 16 * (k - 9) = 16 * (k - 1)`
    (fun th -> REWRITE_TAC[NOHW_WORD_ADD_ASSOC; th]) THENL
   [UNDISCH_TAC `16 <= k` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->int128)(k - 1) = word 0` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; SIMP_TAC[]];;

let NEON_HEAD_IDENT_TAC =
  CONV_TAC(ONCE_DEPTH_CONV NEON_CSUM_NUM_CONV) THEN
  CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    free_in `neon_col((c:num->int128) 0)` (concl th))) THEN
  REWRITE_TAC[NEON_CHUNK_0; EXP; MULT_CLAUSES; ADD_CLAUSES] THEN CONV_TAC NUM_RING;;

let NEON_8N_HEAD = prove
 (neon_8n_head_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th = `k = 8 * J`)) THEN
      SUBGOAL_THEN `4 * k = 32 * J /\ 16 <= k /\ 8 < k` STRIP_ASSUME_TAC THENL [NEON_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 16 (tp:int32)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`16`; `64`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
        CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `MIN 15 (k - 1) = 15` ASSUME_TAC THENL
       [REWRITE_TAC[MIN] THEN UNDISCH_TAC `16 <= k` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `aarch32_nowrap (np:int32) 32` ASSUME_TAC THENL [NEON_NOWRAP_TAC; ALL_TAC];
    MP_TAC(SPECL neon_8n_head_args NEON_8N_PROLOGUE) THEN ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
       TRY(MATCH_MP_TAC NEON_N0 THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       TRY(MATCH_MP_TAC(ARITH_RULE `i + 2 <= 1024 ==> 2 EXP 53 * (i + 1) + 2 EXP 53 <= 2 EXP 63`) THEN
           NEON_ARITH_TAC THEN NO_TAC) THEN
       NEON_HYPS2_TAC; ALL_TAC];
    NEON_SUBLEMMA_TAC;
    (* s0: the b words, the old columns above tp + 128, a's next chunk, n's first. *)
    MAP_EVERY (fun t ->
        let idx = if t = 0 then `8 * i` else mk_binop `(+):num->num->num` `8 * i` (mk_small_numeral t) in
        MP_TAC(SPECL [`bp:int32`; `k:num`; idx; `s0:aarch32state`; `b:num`] MONT32_LOAD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[ARITH_RULE `4 * 8 * i = 32 * i`; ARITH_RULE `4 * (8 * i + t) = 32 * i + 4 * t`] THEN
        CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
        DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM NOHW_WORD_ADD_ASSOC])) (0--7) THEN
      FIRST_ASSUM(fun th ->
        if can (term_match [] `read (memory :> bytes(word_add tp (word 128),l)) s = blocks_num c j m`) (concl th)
        then let th' = REWRITE_RULE[READ_BLOCKS] th in
          MAP_EVERY (fun u -> MP_TAC(SPEC (mk_small_numeral u) th') THEN
            ANTS_TAC THENL [UNDISCH_TAC `16 <= k` THEN ARITH_TAC; ALL_TAC] THEN
            CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN REWRITE_TAC[WORD_ADD_0] THEN
            DISCH_TAC) (0--6)
        else failwith "") THEN
      SUBGOAL_THEN `read (memory :> bytes(ap,32 * J)) s0 = a /\ read (memory :> bytes(np,32 * J)) s0 = n`
        STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(ASSUME `4 * k = 32 * J`)] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`ap:int32`; `J:num`; `1`; `s0:aarch32state`; `a:num`] NEON_LOAD_CHUNK) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN STRIP_TAC THEN
      MP_TAC(SPECL [`np:int32`; `J:num`; `0`; `s0:aarch32state`; `n:num`] NEON_LOAD_CHUNK) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
      REWRITE_TAC[EXP; DIV_1; WORD_ADD_0] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
    (* s1: the inner loop's invariant at chunk 1. *)
    RULE_ASSUM_TAC(REWRITE_RULE[NOHW_WORD_ADD_ASSOC]) THEN
      CONV_TAC(DEPTH_CONV(NUM_ADD_CONV)) THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `32 * i + 32 = 32 * (i + 1)`] THEN
      EXISTS_TAC `\t. if t = 0 then m0 else if t = 1 then m1 else if t = 2 then m2 else
                      if t = 3 then m3 else if t = 4 then m4 else if t = 5 then m5 else
                      if t = 6 then m6 else m7:int32` THEN
      REWRITE_TAC[neon_8n_iinv] THEN CONV_TAC NEON_LAMBDA_CONV THEN
      CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV ORELSEC NUM_SUB_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; NOHW_BYTES_0; blocks_num; neon_csum;
                  CONJUNCT1 LT];
    REPEAT CONJ_TAC THEN
      TRY(ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
          REWRITE_TAC[] THEN NO_TAC) THEN
      TRY(NEON_HEAD_OLD_TAC THEN NO_TAC) THEN
      TRY(NEON_HEAD_SLOT_TAC THEN NO_TAC) THEN TRY(NEON_HEAD_IDENT_TAC THEN NO_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* End of a pass: 0x8b8 to 0x200 or 0x8f0.                                   *)
(* ------------------------------------------------------------------------- *)
let NEON_LT_WB = prove
 (`!X u q. neon_lt (neon_wb X u) q ==> neon_lt (X + 2 EXP 53) q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NEON_LT_MONO THEN
  EXISTS_TAC `neon_wb X u` THEN ASM_REWRITE_TAC[neon_wb] THEN COND_CASES_TAC THEN ARITH_TAC);;

let neon_8n_end_goal =
  let pre = subst [neon_bw,`BW:num->int32`]
   `\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x8b8) /\
        read R0 s = rp /\ read R2 s = word_add bp (word(32 * (i + 1))) /\
        read R9 s = word(k - 8 * i) /\ word_subword (read Q15 s) (0,32):int32 = w /\
        read (memory :> bytes(bp,4 * k)) s = b /\
        neon_8n_iinv ap np sp tp k a n c (2 EXP 53 * (i + 1)) BW mw J s` in
  list_mk_forall([`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                  `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`;
                  `c:num->int128`; `q:num`; `mw:num->int32`; `pc:num`],
   mk_imp(list_mk_conj [neon_8n_ohyps; `i < J`; `a < 2 EXP (32 * k)`; `n < 2 EXP (32 * k)`;
            `!l. l < k ==> neon_lt (2 EXP 53 * (i + 1)) ((c:num->int128) l)`;
            `!l. k - 1 <= l ==> (c:num->int128) l = word 0`;
            `q < 2 EXP (256 * i)`;
            `2 EXP (256 * i) * neon_csum c k = b MOD 2 EXP (256 * i) * a + q * n`],
    list_mk_comb(`ensures aarch32`,
     [pre;
      `\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
           read PC s = word(if i + 1 < J then pc + 0x200 else pc + 0x8f0) /\
           neon_8n_oinv ap bp np rp sp tp k a b n w (i + 1) s`;
      `MAYCHANGE [PC; R3; R6; R7; R9] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
       MAYCHANGE [Q2; Q3; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(tp,16 * k)]`])));;

let neon_cnext =
  `\l. if l < 8 * Jm then (d:num->int128) l else if l = 8 * Jm then w0:int128
       else if l = 8 * Jm + 1 then w1 else if l = 8 * Jm + 2 then w2
       else if l = 8 * Jm + 3 then w3 else if l = 8 * Jm + 4 then w4
       else if l = 8 * Jm + 5 then w5 else if l = 8 * Jm + 6 then w6 else word 0`;;

let NEON_CNEXT_CONV =
  REWRITE_CONV[GSYM(ASSUME (mk_eq(neon_cnext, `c':num->int128`)))];;

let neon_8n_end_args = [`word_add np (word(32 * (Jm + 1))):int32`; `word_add tp (word(128 * Jm)):int32`;
  `sp:int32`; `k:num`; `k - 8 * i`] @
  map (fun u -> mk_comb(`d:num->int128`, mk_small_numeral u)) (0--7) @
  map (neon_v "w") (0--6) @ [`pc:num`];;

let NEON_8N_END = prove
 (neon_8n_end_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `?Jm. J = Jm + 1` (X_CHOOSE_THEN `Jm:num` SUBST_ALL_TAC) THENL
       [EXISTS_TAC `J - 1` THEN NEON_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `4 * k = 32 * (Jm + 1) /\ 1 <= Jm /\ 8 * Jm + 8 = k /\ 32 * k = 256 * (Jm + 1) /\
                    8 * i + 8 <= k /\ 16 <= k`
        STRIP_ASSUME_TAC THENL [NEON_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th = `k = 8 * (Jm + 1)`)) THEN
      SUBGOAL_THEN `~(8 * (Jm + 1) < k) /\ k - 8 * (Jm + 1) = 0 /\
                    MIN (8 * (Jm + 1) + 7) (k - 1) = k - 1 /\ k - (8 * (Jm + 1) + 7) = 0`
        (fun th -> REWRITE_TAC[neon_8n_iinv; ADD_SUB] THEN REWRITE_TAC(CONJUNCTS th))
      THENL [REWRITE_TAC[MIN] THEN NEON_ARITH_TAC; ALL_TAC];
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[EXP; DIV_1; ADD_CLAUSES; MULT_CLAUSES;
      NOHW_BYTES_0; blocks_num];
    NEON_EXISTS_PRE_TAC `d:num->int128` THEN
      MAP_EVERY (fun u -> GHOST_INTRO_TAC (neon_v "w" u)
        (mk_comb(`read:(aarch32state,int128)component->aarch32state->int128`,
                 mk_const("Q" ^ string_of_int (6 + u),[])))) (0--6) THEN
      GLOBALIZE_PRECONDITION_TAC;
    (* Pure facts about the next columns c'. *)
    ABBREV_TAC (mk_eq(`c':num->int128`, neon_cnext)) THEN
      RULE_ASSUM_TAC(CONV_RULE NEON_LAMBDA_CONV) THEN
      SUBGOAL_THEN `!l. l < 8 * Jm ==> (c':num->int128) l = d l` ASSUME_TAC THENL
       [EXPAND_TAC "c'" THEN SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!l. k - 1 <= l ==> (c':num->int128) l = word 0` ASSUME_TAC THENL
       [X_GEN_TAC `l:num` THEN DISCH_TAC THEN EXPAND_TAC "c'" THEN
        REPEAT(COND_CASES_TAC THENL
         [MATCH_MP_TAC(TAUT `F ==> p`) THEN
          POP_ASSUM MP_TAC THEN UNDISCH_TAC `k - 1 <= l` THEN UNDISCH_TAC `8 * Jm + 8 = k` THEN
          ARITH_TAC; ALL_TAC]) THEN REFL_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `!l. l < k ==> neon_lt (2 EXP 53 * ((i + 1) + 1)) ((c':num->int128) l)` ASSUME_TAC THENL
       [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
        REWRITE_TAC[ARITH_RULE `2 EXP 53 * ((i + 1) + 1) = 2 EXP 53 * (i + 1) + 2 EXP 53`] THEN
        EXPAND_TAC "c'" THEN
        REPEAT COND_CASES_TAC THEN
        TRY(FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
              can (term_match [] `!l. l < m ==> neon_lt x ((d:num->int128) l)`) (concl th))) THEN
            FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
        TRY(FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NEON_LT_WB) THEN NO_TAC) THEN
        MATCH_MP_TAC NEON_LT_0 THEN ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY (fun u -> SUBGOAL_THEN (mk_eq(mk_comb(`c':num->int128`, mk_small_numeral u),
                                              mk_comb(`d:num->int128`, mk_small_numeral u))) ASSUME_TAC
        THENL [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN UNDISCH_TAC `1 <= Jm` THEN ARITH_TAC); ALL_TAC])
       (0--7);
    (* The Montgomery step. *)
    SUBGOAL_THEN `?q'. q' < 2 EXP (256 * (i + 1)) /\
                        2 EXP (256 * (i + 1)) * neon_csum c' k = b MOD 2 EXP (256 * (i + 1)) * a + q' * n`
       STRIP_ASSUME_TAC THENL
      [EXISTS_TAC (mk_binop `(+):num->num->num` `q:num`
         (mk_binop `( * ):num->num->num` `2 EXP (256 * i)`
           (neon_psum (map (fun t -> mk_comb(`val:int32->num`, mk_comb(`mw:num->int32`, mk_small_numeral t))) (0--7))))) THEN
       CONJ_TAC THENL
        [REWRITE_TAC[ARITH_RULE `256 * (i + 1) = 256 * i + 256`; EXP_ADD] THEN
         MATCH_MP_TAC NEON_Q_BOUND THEN ASM_REWRITE_TAC[NEON_MWORDS_BOUND];
         ALL_TAC] THEN
       SUBGOAL_THEN (mk_eq(`neon_csum c' k`,
         mk_binop `(+):num->num->num` `neon_csum d (8 * Jm)`
           (mk_binop `( * ):num->num->num` `2 EXP (256 * Jm)`
              (neon_psum (map (fun u -> neon_colt (neon_v "w" u)) (0--6)))))) SUBST1_TAC THENL
        [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = `8 * Jm + 8 = k`)) THEN
         REWRITE_TAC[NEON_CSUM_ADD8; ARITH_RULE `32 * 8 * Jm = 256 * Jm`] THEN
         BINOP_TAC THENL
          [MATCH_MP_TAC NEON_CSUM_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         AP_TERM_TAC THEN EXPAND_TAC "c'" THEN CONV_TAC NEON_DEXT_CONV THEN REWRITE_TAC[NEON_COL_0; ADD_CLAUSES; MULT_CLAUSES];
         ALL_TAC] THEN
       SUBGOAL_THEN `neon_csum c (8 * (Jm + 1) + 7) = neon_csum c k` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
        [MATCH_MP_TAC NEON_CSUM_ZERO THEN CONJ_TAC THENL
          [UNDISCH_TAC `8 * Jm + 8 = k` THEN ARITH_TAC;
           X_GEN_TAC `l:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
           UNDISCH_TAC `k <= l` THEN ARITH_TAC];
         ALL_TAC] THEN
       SUBGOAL_THEN `a MOD 2 EXP (256 * (Jm + 1)) = a /\ n MOD 2 EXP (256 * (Jm + 1)) = n`
         (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
        [REWRITE_TAC[GSYM(ASSUME `32 * k = 256 * (Jm + 1)`)] THEN CONJ_TAC THEN
         MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       REWRITE_TAC[SPECL [`b:num`; `i:num`] NEON_MOD_CHUNK] THEN
       RULE_ASSUM_TAC(REWRITE_RULE[NEON_BWORDS]) THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `neon_csum d (8 * Jm)` (concl th))) THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `b MOD 2 EXP (256 * i)` (concl th) && is_eq(concl th))) THEN
       REWRITE_TAC[ARITH_RULE `256 * (i + 1) = 256 * i + 256`; EXP_ADD] THEN
       SPEC_TAC(`2 EXP (256 * i)`,`E:num`) THEN GEN_TAC THEN CONV_TAC NUM_RING;
       ALL_TAC];
    SUBGOAL_THEN `aligned 32 (tp:int32)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`32`; `64`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
        CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `aarch32_nowrap (word_add sp (word 128):int32) 128` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`tp:int32`; `16 * k + 32`; `0`; `128`] AARCH32_NOWRAP_OFFSET) THEN
        REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL neon_8n_end_args NEON_8N_EPILOGUE) THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
        TRY(NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(NEON_ALIGNED_TAC THEN NO_TAC) THEN
        TRY(NEON_NOWRAP_TAC THEN NO_TAC) THEN
        TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
        ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC];
    NEON_SUBLEMMA_TAC;
    FIRST_ASSUM(fun th ->
        if can (term_match [] `read (memory :> bytes(tp,l)) s0 = blocks_num d 0 m`) (concl th) then
          let th' = REWRITE_RULE[READ_BLOCKS] th in
          MAP_EVERY (fun u -> MP_TAC(SPEC (mk_small_numeral u) th') THEN
            ANTS_TAC THENL [UNDISCH_TAC `1 <= Jm` THEN ARITH_TAC; ALL_TAC] THEN
            DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
              REWRITE_RULE[GSYM(ASSUME `word_add sp (word 128):int32 = tp`); NOHW_WORD_ADD_ASSOC] o
              REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES] o CONV_RULE(DEPTH_CONV NUM_MULT_CONV))) (0--7)
        else failwith "") THEN
      ASM_REWRITE_TAC[];
    (* s1: the next pass's invariant. *)
    RULE_ASSUM_TAC(REWRITE_RULE[NOHW_WORD_ADD_ASSOC]) THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
      SUBGOAL_THEN `16 * (k - 1) = 128 * Jm + 112 /\ 8 + (k - 8) = k /\ k - 8 * i - 8 = k - 8 * (i + 1)`
        STRIP_ASSUME_TAC THENL [UNDISCH_TAC `8 * Jm + 8 = k` THEN ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if can (term_match [] `read (memory :> bytes128 (word_add tp (word(16 * (k - 1))))) s1 = x`) (concl th)
        then ASSUME_TAC(REWRITE_RULE[ASSUME `16 * (k - 1) = 128 * Jm + 112`] th) else failwith "") THEN
      SUBGOAL_THEN `read (memory :> bytes(tp,16 * k)) s1 = blocks_num c' 0 k` ASSUME_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = `8 * Jm + 8 = k`)) THEN
        REWRITE_TAC[BLOCKS_APPEND] THEN CONJ_TAC THENL
         [SUBGOAL_THEN `blocks_num c' 0 (8 * Jm) = blocks_num d 0 (8 * Jm)` SUBST1_TAC THENL
           [MATCH_MP_TAC NEON_BLOCKS_EQ THEN REWRITE_TAC[ADD_CLAUSES] THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          REWRITE_TAC[READ_BLOCKS] THEN CONV_TAC EXPAND_CASES_CONV THEN EXPAND_TAC "c'" THEN
          CONV_TAC NEON_DEXT_CONV THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
          REWRITE_TAC[WORD_ADD_0; NOHW_WORD_ADD_ASSOC; ARITH_RULE `16 * 8 * Jm = 128 * Jm`] THEN
          REWRITE_TAC[ADD_0] THEN
          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      MP_TAC(SPECL [`tp:int32`; `8`; `k - 8`; `c':num->int128`; `0`; `s1:aarch32state`] BLOCKS_APPEND) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
      STRIP_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `4 * k = 32 * (Jm + 1)`)) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `32 * k = 256 * (Jm + 1)`)) THEN
      SUBGOAL_THEN `32 * (Jm + 1) = 4 * k /\ word_add sp (word 256):int32 = word_add tp (word 128) /\
                    word_sub (word_add np (word(4 * k))) (word(4 * k)):int32 = word_add np (word 0) /\
                    0 < i + 1`
        STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL [UNDISCH_TAC `8 * Jm + 8 = k` THEN ARITH_TAC;
          REWRITE_TAC[GSYM(ASSUME `word_add sp (word 128):int32 = tp`); NOHW_WORD_ADD_ASSOC] THEN
          CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC;
          CONV_TAC WORD_RULE; ARITH_TAC]; ALL_TAC] THEN
      REWRITE_TAC[neon_8n_oinv] THEN
      ASM_CASES_TAC `i + 1 < Jm + 1` THENL
       [SUBGOAL_THEN `~(k - 8 * i = 8) /\ 8 * (i + 1) < k` STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `i + 1 < Jm + 1` THEN UNDISCH_TAC `8 * Jm + 8 = k` THEN ARITH_TAC; ALL_TAC];
        SUBGOAL_THEN `k - 8 * i = 8 /\ ~(8 * (i + 1) < k)` STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `~(i + 1 < Jm + 1)` THEN UNDISCH_TAC `i < Jm + 1` THEN
          UNDISCH_TAC `8 * Jm + 8 = k` THEN ARITH_TAC; ALL_TAC]] THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `c':num->int128` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `q':num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Frame setup and zeroing, 0x190 to 0x200.                                  *)
(* ------------------------------------------------------------------------- *)
let neon_8n_qzeros = map (fun u -> mk_eq(neon_qread (6 + u), `word 0:int128`)) (0--7);;

let NEON_8N_FRAME = prove
 (`!(sp0:int32) k. k < 2 EXP 28
     ==> word_sub (word_sub sp0 (word 128)) (word_shl (word k) 4) = word_sub sp0 (word(128 + 16 * k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_shl (word k:int32) 4 = word(16 * k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `k < 2 EXP 28` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]];
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let neon_8n_inita_goal =
  let sp = `word_and (word_sub sp0 (word(128 + 16 * k))) (word 4294967232):int32` in
  list_mk_forall([`sp0:int32`; `k:num`; `pc:num`],
   mk_imp(`16 <= k /\ k < 2 EXP 28`,
    list_mk_comb(`ensures aarch32`,
     [`\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x190) /\
           read R5 s = word k /\ read SP s = sp0`;
      mk_abs(`s:aarch32state`, list_mk_conj(
       [`aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc`; `read PC s = word(pc + 0x1c8)`;
        `read R5 s = word k`; subst [sp,`x:int32`] `read SP s = x`;
        subst [sp,`x:int32`] `read R7 s = word_add x (word 256)`; `read R8 s = word(k - 8)`] @
       neon_8n_qzeros));
      `MAYCHANGE [PC; R7; R8; SP] ,, MAYCHANGE [Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,,
       MAYCHANGE [events]`])));;

let NEON_8N_INITA = prove
 (neon_8n_inita_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MAP_EVERY (fun u -> GHOST_INTRO_TAC (mk_var("qz" ^ string_of_int u,`:int128`)) (rator(lhs(el u neon_8n_qzeros))))
        (0--7) THEN
      ENSURES_INIT_TAC "s0" THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--14) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_XOR_REFL; NEON_JOIN_HALVES]);
    ASM_REWRITE_TAC[WORD_XOR_REFL; NEON_JOIN_HALVES; MATCH_MP NEON_8N_FRAME (ASSUME `k < 2 EXP 28`)] THEN
      ASM_SIMP_TAC[WORD_SUB_WORD_LE; ARITH_RULE `16 <= k ==> 8 <= k`] THEN
      TRY(CONV_TAC WORD_REDUCE_CONV)]);;

let neon_8n_initb_goal =
 `!ap n0p sp k qa0 qa1 w pc.
    aligned 4 (n0p:int32) /\ aarch32_nowrap (ap:int32) 32
    ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x1e0) /\
          read R1 s = ap /\ read R4 s = n0p /\ read R5 s = word k /\ read SP s = sp /\
          read (memory :> bytes128 ap) s = qa0 /\
          read (memory :> bytes128 (word_add ap (word 16))) s = qa1 /\
          read (memory :> bytes32 n0p) s = w)
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x200) /\
          read R1 s = word_add ap (word 32) /\ read R5 s = word k /\
          read R6 s = word_add sp (word 256) /\ read R9 s = word k /\
          read R10 s = word_add sp (word 8) /\ read SP s = sp /\
          read Q0 s = qa0 /\ read Q1 s = qa1 /\ word_subword (read Q15 s) (0,32):int32 = w)
     (MAYCHANGE [PC; R1; R6; R9; R10] ,, MAYCHANGE [Q0; Q1; Q15] ,, MAYCHANGE [events])`;;

let NEON_8N_INITB = prove
 (neon_8n_initb_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      GHOST_INTRO_TAC `qz15:int128` `read Q15` THEN
      ENSURES_INIT_TAC "s0" THEN
      REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
        REWRITE_RULE[NOHW_WORD_ADD_ASSOC] o MATCH_MP READ_BYTES128_HALVES o check (fun th ->
        can (term_match [] `read (memory :> bytes128 a) s = x`) (concl th)))) THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--6) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NEON_JOIN_HALVES] o CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV));
    ASM_REWRITE_TAC[NEON_JOIN_HALVES] THEN CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
      REWRITE_TAC[] THEN TRY(CONV_TAC WORD_BLAST)]);;

let neon_8n_zblock_goal =
 `!r7 r pc.
    8 <= r /\ r < 2 EXP 32 /\ aligned 32 (r7:int32) /\ aarch32_nowrap r7 128 /\
    nonoverlapping (r7,128) (word pc,0xab4)
    ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x1c8) /\
          read R7 s = r7 /\ read R8 s = word r /\
          read Q6 s = word 0 /\ read Q7 s = word 0 /\ read Q8 s = word 0 /\ read Q9 s = word 0 /\
          read Q10 s = word 0 /\ read Q11 s = word 0 /\ read Q12 s = word 0 /\ read Q13 s = word 0)
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
          read PC s = word(if r = 8 then pc + 0x1e0 else pc + 0x1c8) /\
          read R7 s = word_add r7 (word 128) /\ read R8 s = word(r - 8) /\
          read (memory :> bytes(r7,16 * 8)) s = blocks_num (\l. word 0:int128) 0 8)
     (MAYCHANGE [PC; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(r7,128)])`;;

let NEON_8N_ZBLOCK = prove
 (neon_8n_zblock_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_CASES_TAC `r = 8` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `val(word 8:int32) = 8` ASSUME_TAC THENL
         [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC];
        SUBGOAL_THEN `val(word r:int32) = r` ASSUME_TAC THENL
         [ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32]; ALL_TAC]] THEN
      REWRITE_TAC[READ_BLOCKS] THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
      CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN REWRITE_TAC[WORD_ADD_0] THEN
      ENSURES_INIT_TAC "s0" THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--2) THEN
      FIRST_ASSUM(fun th -> if can (term_match [] `val(word r:int32) = r`) (concl th) then
          AARCH32_CMP_FLAGS_TAC[th; ASSUME `~(r = 8)`] else
        if concl th = `val(word 8:int32) = 8` then AARCH32_CMP_FLAGS_TAC[th] else failwith "") THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (3--6) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NEON_JOIN_HALVES] o CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
      NEON_JOIN_STORES_TAC `r7:int32` 8 THEN
      RULE_ASSUM_TAC(CONV_RULE(TRY_CONV WORD_REDUCE_CONV)) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[WORD_SUB_WORD_LE; LE_REFL] THEN
      REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV)]);;

let neon_8n_zero_goal =
 `!p k J pc.
    k = 8 * J /\ 2 <= J /\ J <= 1023 /\ aligned 32 (p:int32) /\ aarch32_nowrap p (16 * (k - 8)) /\
    nonoverlapping (p,16 * (k - 8)) (word pc,0xab4)
    ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x1c8) /\
          read R7 s = p /\ read R8 s = word(k - 8) /\
          read Q6 s = word 0 /\ read Q7 s = word 0 /\ read Q8 s = word 0 /\ read Q9 s = word 0 /\
          read Q10 s = word 0 /\ read Q11 s = word 0 /\ read Q12 s = word 0 /\ read Q13 s = word 0)
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x1e0) /\
          read (memory :> bytes(p,16 * (k - 8))) s = blocks_num (\l. word 0:int128) 0 (k - 8))
     (MAYCHANGE [PC; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(p,16 * (k - 8))])`;;

let NEON_8N_ZERO = prove
 (neon_8n_zero_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `k - 8 = 8 * (J - 1)` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `k = 8 * J` THEN UNDISCH_TAC `2 <= J` THEN ARITH_TAC; ALL_TAC] THEN
      ENSURES_WHILE_AUP2_TAC `0` `J - 1` `pc + 0x1c8` `pc + 0x1e0`
       (list_mk_abs([`t:num`; `s:aarch32state`], list_mk_conj(
         [`read R7 s = word_add p (word(128 * t))`; `read R8 s = word(8 * (J - 1) - 8 * t)`] @ neon_8n_qzeros @
         [`read (memory :> bytes(p,16 * (8 * t))) s = blocks_num (\l. word 0:int128) 0 (8 * t)`]))) THEN
      REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `2 <= J` THEN ARITH_TAC;
        ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[MULT_CLAUSES; SUB_0; WORD_ADD_0; NOHW_BYTES_0; blocks_num];
        X_GEN_TAC `t:num` THEN STRIP_TAC THEN
        MP_TAC(SPECL [`word_add p (word(128 * t)):int32`; `8 * (J - 1) - 8 * t`; `pc:num`] NEON_8N_ZBLOCK) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [UNDISCH_TAC `t < J - 1` THEN ARITH_TAC;
            UNDISCH_TAC `J <= 1023` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
            MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV;
            MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * (8 * (J - 1))` THEN
            ASM_REWRITE_TAC[] THEN UNDISCH_TAC `t < J - 1` THEN ARITH_TAC;
            NONOVERLAPPING_TAC];
          ALL_TAC] THEN
        NEON_SUBLEMMA_TAC THENL
         [ASM_REWRITE_TAC[];
          SUBGOAL_THEN `(8 * (J - 1) - 8 * t = 8 <=> ~(t + 1 < J - 1))`
            (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; COND_SWAP])) THENL
           [UNDISCH_TAC `t < J - 1` THEN ARITH_TAC; ALL_TAC] THEN
          RULE_ASSUM_TAC(REWRITE_RULE[NOHW_WORD_ADD_ASSOC; NEON_BLOCKS_ZERO]) THEN
          REWRITE_TAC[ARITH_RULE `128 * (t + 1) = 128 * t + 128 /\
                                  8 * (J - 1) - 8 * (t + 1) = (8 * (J - 1) - 8 * t) - 8 /\
                                  8 * (t + 1) = 8 * t + 8`] THEN
          REWRITE_TAC[BLOCKS_APPEND] THEN
          REWRITE_TAC[NEON_BLOCKS_ZERO; ARITH_RULE `16 * 8 * t = 128 * t`] THEN
          RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `16 * 8 * t = 128 * t`]) THEN
          ASM_REWRITE_TAC[]];
        ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]]);;

let neon_8n_init_goal =
 `!ap bp np rp n0p sp0 sp tp k J a b n w pc.
    k = 8 * J /\ 2 <= J /\ J <= 1023 /\
    word_and (word_sub sp0 (word(128 + 16 * k))) (word 4294967232) = sp /\
    word_add sp (word 128) = tp /\ aligned 4 (n0p:int32) /\
    aarch32_nowrap tp (16 * k + 32) /\ aarch32_nowrap (ap:int32) (4 * k) /\
    nonoverlapping (tp,16 * k + 32) (word pc,0xab4) /\
    nonoverlapping (tp,16 * k + 32) (ap,4 * k) /\ nonoverlapping (tp,16 * k + 32) (bp:int32,4 * k) /\
    nonoverlapping (tp,16 * k + 32) (np:int32,4 * k) /\ nonoverlapping (tp,16 * k + 32) (n0p,4)
    ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x190) /\
          read R0 s = rp /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\ read R4 s = n0p /\
          read R5 s = word k /\ read SP s = sp0 /\
          read (memory :> bytes(ap,4 * k)) s = a /\ read (memory :> bytes(bp,4 * k)) s = b /\
          read (memory :> bytes(np,4 * k)) s = n /\ read (memory :> bytes32 n0p) s = w)
     (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x200) /\
          neon_8n_oinv ap bp np rp sp tp k a b n w 0 s)
     (MAYCHANGE [PC; R1; R6; R7; R8; R9; R10; SP] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
      MAYCHANGE [Q0; Q1; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q15] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(tp,16 * k)])`;;

let neon_8n_init_common = [`read R0 s = rp`; `read R1 s = ap`; `read R2 s = bp`; `read R3 s = np`;
  `read R4 s = n0p`; `read R5 s = word k`; `read SP s = sp`;
  `read (memory :> bytes(ap,4 * k)) s = a`; `read (memory :> bytes(bp,4 * k)) s = b`;
  `read (memory :> bytes(np,4 * k)) s = n`; `read (memory :> bytes32 n0p) s = w`];;

let NEON_8N_INIT = prove
 (neon_8n_init_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th = `k = 8 * J`)) THEN
      SUBGOAL_THEN `16 <= k /\ k < 2 EXP 28 /\ 0 < k /\ 4 * k = 32 * J` STRIP_ASSUME_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN NEON_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 64 (sp:int32)` ASSUME_TAC THENL
       [EXPAND_TAC "sp" THEN REWRITE_TAC[NEON_ALIGNED_MASK]; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 64 (tp:int32)` ASSUME_TAC THENL [EXPAND_TAC "tp" THEN NEON_ALIGNED_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 32 (tp:int32)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`32`; `64`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
        CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 32 (word_add tp (word 128):int32)` ASSUME_TAC THENL [NEON_ALIGNED_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `word_add sp (word 256):int32 = word_add tp (word 128)` ASSUME_TAC THENL
       [EXPAND_TAC "tp" THEN REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC;
        ALL_TAC];
    ENSURES_SEQUENCE_TAC `pc + 0x1c8` (mk_abs(`s:aarch32state`, list_mk_conj(neon_8n_init_common @
        [`read R7 s = word_add tp (word 128)`; `read R8 s = word(k - 8)`] @ neon_8n_qzeros))) THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`sp0:int32`; `k:num`; `pc:num`] NEON_8N_INITA) THEN ASM_REWRITE_TAC[] THEN
        NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC];
    ENSURES_SEQUENCE_TAC `pc + 0x1e0` (mk_abs(`s:aarch32state`, list_mk_conj(neon_8n_init_common @ neon_8n_qzeros @
        [`read (memory :> bytes(word_add tp (word 128),16 * (k - 8))) s =
          blocks_num (\l. word 0:int128) 0 (k - 8)`]))) THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`word_add tp (word 128):int32`; `k:num`; `J:num`; `pc:num`] NEON_8N_ZERO) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
          TRY(NEON_ARITH_TAC THEN NO_TAC) THEN
          TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * k + 32` THEN
              ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
          NONOVERLAPPING_TAC;
          ALL_TAC] THEN
        NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC];
    MP_TAC(SPECL [`ap:int32`; `n0p:int32`; `sp:int32`; `k:num`; `word a:int128`;
      `word(a DIV 2 EXP 128):int128`; `w:int32`; `pc:num`] NEON_8N_INITB);
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]; ALL_TAC];
    NEON_NOWRAP_TAC;
    ASM_REWRITE_TAC[];
    NEON_SUBLEMMA_TAC;
    MP_TAC(SPECL [`ap:int32`; `J:num`; `0`; `s0:aarch32state`; `a:num`] NEON_LOAD_CHUNK) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [REWRITE_TAC[GSYM(ASSUME `4 * k = 32 * J`)] THEN ASM_REWRITE_TAC[]; NEON_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; EXP; DIV_1] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[neon_8n_oinv; MULT_CLAUSES; ADD_CLAUSES; SUB_0; WORD_ADD_0; EXP; LT_REFL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NEON_BLOCKS_ZERO]) THEN
      EXISTS_TAC `\l:num. word 0:int128` THEN BETA_TAC THEN
      ASM_REWRITE_TAC[NEON_BLOCKS_ZERO] THEN
      REPEAT CONJ_TAC THEN
      TRY(GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NEON_LT_0 THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
      EXISTS_TAC `0` THEN REWRITE_TAC[MOD_1; MULT_CLAUSES; ADD_CLAUSES; ARITH] THEN
      MP_TAC(ISPECL [`\l:num. word 0:int128`; `0`; `k:num`] NEON_CSUM_ZERO) THEN
      BETA_TAC THEN REWRITE_TAC[LE_0; neon_csum]]);;

let neon_8n_pass_frame =
 `MAYCHANGE [PC; R1; R2; R3; R6; R7; R8; R9; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
  MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
  MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,128); memory :> bytes(tp,16 * k)]`;;

let neon_8n_pass_goal =
  list_mk_forall([`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                  `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`; `pc:num`],
   mk_imp(list_mk_conj [neon_8n_ohyps; `i < J`; `a < 2 EXP (32 * k)`; `n < 2 EXP (32 * k)`],
    list_mk_comb(`ensures aarch32`,
     [`\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x200) /\
           neon_8n_oinv ap bp np rp sp tp k a b n w i s`;
      `\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
           read PC s = word(if i + 1 < J then pc + 0x200 else pc + 0x8f0) /\
           neon_8n_oinv ap bp np rp sp tp k a b n w (i + 1) s`;
      neon_8n_pass_frame])));;

let NEON_IINV_EXISTS_TAC : tactic = fun (asl,w) ->
  let th = snd(find (fun (_,th) ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "neon_8n_iinv" with _ -> false) asl) in
  (EXISTS_TAC (el 10 (snd(strip_comb(concl th)))) THEN ACCEPT_TAC th) (asl,w);;

let neon_8n_pass_mid last =
  subst [neon_bw,`BW:num->int32`]
   (if last then
    `\s. read R0 s = rp /\ read R2 s = word_add bp (word(32 * (i + 1))) /\
         read R9 s = word(k - 8 * i) /\ word_subword (read Q15 s) (0,32):int32 = w /\
         read (memory :> bytes(bp,4 * k)) s = b /\
         neon_8n_iinv ap np sp tp k a n c (2 EXP 53 * (i + 1)) BW mw J s`
   else
    `\s. read R0 s = rp /\ read R2 s = word_add bp (word(32 * (i + 1))) /\
         read R9 s = word(k - 8 * i) /\ word_subword (read Q15 s) (0,32):int32 = w /\
         read (memory :> bytes(bp,4 * k)) s = b /\
         ?mw. neon_8n_iinv ap np sp tp k a n c (2 EXP 53 * (i + 1)) BW mw 1 s`);;

let NEON_8N_PASS = prove
 (neon_8n_pass_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th = `k = 8 * J`)) THEN
      CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV(REWRITE_CONV[neon_8n_oinv])))) THEN
      SUBGOAL_THEN `8 * i < k` (fun th -> REWRITE_TAC[th; WORD_ADD_0]) THENL [NEON_ARITH_TAC; ALL_TAC] THEN
      NEON_EXISTS_PRE_TAC `c:num->int128` THEN
      NEON_EXISTS_PRE_TAC `q:num` THEN
      GLOBALIZE_PRECONDITION_TAC;
    ENSURES_SEQUENCE_TAC `pc + 0x600` (neon_8n_pass_mid false) THEN CONJ_TAC THENL
      [MP_TAC(SPECL [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                     `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`;
                     `c:num->int128`; `pc:num`] NEON_8N_HEAD) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
       NEON_SUBLEMMA_TAC THENL
        [ASM_REWRITE_TAC[];
         ASM_REWRITE_TAC[] THEN NEON_IINV_EXISTS_TAC];
       ALL_TAC];
    NEON_EXISTS_PRE_TAC `mw:num->int32` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x8b8` (neon_8n_pass_mid true) THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `k:num`; `J:num`; `a:num`;
                      `n:num`; `c:num->int128`; `2 EXP 53 * (i + 1)`; neon_bw; `mw:num->int32`; `pc:num`]
                     NEON_8N_ILOOP) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
          TRY(NEON_ARITH_TAC THEN NO_TAC) THEN
          TRY(CONV_TAC NUM_REDUCE_CONV THEN NEON_ARITH_TAC THEN NO_TAC) THEN
          MATCH_MP_TAC(ARITH_RULE `i + 2 <= 1024 ==> 2 EXP 53 * (i + 1) + 2 EXP 53 <= 2 EXP 63`) THEN
          NEON_ARITH_TAC;
          ALL_TAC] THEN
        NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC];
    MP_TAC(SPECL [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                    `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`;
                    `c:num->int128`; `q:num`; `mw:num->int32`; `pc:num`] NEON_8N_END) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[]]);;

let neon_8n_oloop_goal =
  list_mk_forall([`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                  `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `pc:num`],
   mk_imp(list_mk_conj [neon_8n_ohyps; `a < 2 EXP (32 * k)`; `n < 2 EXP (32 * k)`],
    list_mk_comb(`ensures aarch32`,
     [`\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x200) /\
           neon_8n_oinv ap bp np rp sp tp k a b n w 0 s`;
      `\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x8f0) /\
           neon_8n_oinv ap bp np rp sp tp k a b n w J s`;
      neon_8n_pass_frame])));;

let NEON_8N_OLOOP = prove
 (neon_8n_oloop_goal,
  NEON_SEQ_TAC
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ENSURES_WHILE_AUP2_TAC `0` `J:num` `pc + 0x200` `pc + 0x8f0`
       `\i (s:aarch32state). neon_8n_oinv ap bp np rp sp tp k a b n w i s` THEN
      REPEAT CONJ_TAC THENL
       [NEON_ARITH_TAC;
        ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        MP_TAC(SPECL [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                      `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`; `pc:num`]
                     NEON_8N_PASS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
        REPEAT CONJ_TAC THENL [REWRITE_TAC[]; REWRITE_TAC[]; SUBSUMED_MAYCHANGE_TAC];
        ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The k = 8n path, 0x190 to 0xaa4.                                          *)
(* ------------------------------------------------------------------------- *)
let NEON_COLS_CSUM = prove
 (`!cols c m. (!j. j < m ==> word(cols DIV 2 EXP (128 * j)):int128 = c j)
              ==> neon_cols cols m = neon_csum c m`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[neon_cols; neon_csum] THEN
  DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `j < m` THEN ARITH_TAC;
    AP_TERM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let neon_8n_core_goal =
 `!ap bp np rp n0p sp0 sp tp k J a b n w pc.
   k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   (n * val w + 1 == 0) (mod (2 EXP 32)) /\
   word_and (word_sub sp0 (word(128 + 16 * k))) (word 4294967232) = sp /\
   word_add sp (word 128) = tp /\
   aligned 4 (bp:int32) /\ aligned 4 (np:int32) /\ aligned 4 (rp:int32) /\ aligned 4 (n0p:int32) /\
   aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   aarch32_nowrap (ap:int32) (4 * k) /\ aarch32_nowrap bp (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap rp (4 * k) /\
   nonoverlapping (sp,128) (tp,16 * k + 32) /\
   ALL (nonoverlapping (sp,128)) [word pc,0xab4; ap,4 * k; bp,4 * k; np,4 * k] /\
   ALL (nonoverlapping (tp,16 * k + 32)) [word pc,0xab4; ap,4 * k; bp,4 * k; np,4 * k; n0p,4; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\ read PC s = word(pc + 0x190) /\
         read R0 s = rp /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read R4 s = n0p /\ read R5 s = word k /\ read SP s = sp0 /\
         read (memory :> bytes(ap,4 * k)) s = a /\ read (memory :> bytes(bp,4 * k)) s = b /\
         read (memory :> bytes(np,4 * k)) s = n /\ read (memory :> bytes32 n0p) s = w)
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xaa4) /\ read SP s = tp /\
         (a * b <= 2 EXP (32 * k) * n
          ==> read (memory :> bytes(rp,4 * k)) s = (inverse_mod n (2 EXP (32 * k)) * a * b) MOD n))
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; SP] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(sp,128); memory :> bytes(tp,16 * k)])`;;

let NEON_8N_CORE = prove
 (neon_8n_core_goal,
  NEON_SEQ_TAC
   [REWRITE_TAC[ALL; SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th = `k = 8 * J`)) THEN
      SUBGOAL_THEN `16 <= k /\ 0 < J /\ ~(8 * J < k) /\ 256 * J = 32 * k` STRIP_ASSUME_TAC THENL
       [NEON_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 64 (sp:int32)` ASSUME_TAC THENL
       [EXPAND_TAC "sp" THEN REWRITE_TAC[NEON_ALIGNED_MASK]; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 64 (tp:int32)` ASSUME_TAC THENL [EXPAND_TAC "tp" THEN NEON_ALIGNED_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `aligned 32 (tp:int32) /\ aligned 32 (sp:int32)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`32`; `64`; `tp:int32`] ALIGNED_WORD_WEAKEN);
          MP_TAC(ISPECL [`32`; `64`; `sp:int32`] ALIGNED_WORD_WEAKEN)] THEN
        CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC NOHW_PURE_PRE THEN
      EXISTS_TAC `a < 2 EXP (32 * k) /\ b < 2 EXP (32 * k) /\ n < 2 EXP (32 * k)` THEN
      CONJ_TAC THENL
       [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
        FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NOHW_BYTES_BOUND);
        STRIP_TAC];
    ENSURES_SEQUENCE_TAC `pc + 0x200` `\s. neon_8n_oinv ap bp np rp sp tp k a b n w 0 s` THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `n0p:int32`; `sp0:int32`;
                      `sp:int32`; `tp:int32`; `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`;
                      `pc:num`] NEON_8N_INIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC];
    ENSURES_SEQUENCE_TAC `pc + 0x8f0` `\s. neon_8n_oinv ap bp np rp sp tp k a b n w J s` THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `sp:int32`; `tp:int32`;
                      `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `pc:num`] NEON_8N_OLOOP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC];
    CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV(REWRITE_CONV[neon_8n_oinv])))) THEN
      ASM_REWRITE_TAC[] THEN
      NEON_EXISTS_PRE_TAC `c:num->int128` THEN NEON_EXISTS_PRE_TAC `q:num` THEN
      GHOST_INTRO_TAC `cols:num` `read (memory :> bytes(tp,16 * (k + 2)))` THEN
      GLOBALIZE_PRECONDITION_TAC THEN
      MATCH_MP_TAC NOHW_PURE_PRE THEN
      EXISTS_TAC `!j. j < k ==> word(cols DIV 2 EXP (128 * j)):int128 = c j` THEN
      CONJ_TAC THENL
       [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`tp:int32`; `k + 2`; `j:num`; `s:aarch32state`; `cols:num`] NEON_LOAD128) THEN
        ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; UNDISCH_TAC `j < k` THEN ARITH_TAC]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(SPECL [`tp:int32`; `8`; `k - 8`; `c:num->int128`; `0`; `s:aarch32state`] BLOCKS_APPEND) THEN
        CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
        SUBGOAL_THEN `8 + (k - 8) = k` SUBST1_TAC THENL [NEON_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[READ_BLOCKS] THEN
        DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[ADD_CLAUSES];
        DISCH_TAC];
    MAP_EVERY (fun j ->
        FIRST_ASSUM(MP_TAC o SPEC (mk_small_numeral j) o check (fun th ->
          is_forall(concl th) && free_in `cols:num` (concl th))) THEN
        ANTS_TAC THENL [NEON_ARITH_TAC; ALL_TAC] THEN
        CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[EXP; DIV_1] THEN DISCH_TAC) (0--7) THEN
      SUBGOAL_THEN `!j. j < k ==> neon_colb(word(cols DIV 2 EXP (128 * j)):int128)` ASSUME_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_ASSUM(fun th -> if is_forall(concl th) && free_in `cols:num` (concl th)
          then REWRITE_TAC[MP (SPEC `j:num` th) (ASSUME `j < k`)] else failwith "") THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `j < k`) o SPEC `j:num` o check (fun th ->
          can (term_match [] `!l. l < k ==> neon_lt X ((c:num->int128) l)`) (concl th))) THEN
        REWRITE_TAC[neon_lt; neon_colb] THEN CONV_TAC NUM_REDUCE_CONV THEN
        UNDISCH_TAC `J <= 1023` THEN ARITH_TAC;
        ALL_TAC];
    ENSURES_SEQUENCE_TAC `pc + 0x9f8`
       `\s. read R0 s = rp /\ read R3 s = word_add np (word(4 * k)) /\ read R5 s = word k /\
            read SP s = tp /\ read R7 s = word_add tp (word(4 * k)) /\
            read (memory :> bytes(np,4 * k)) s = n /\
            val(word_subword (read Q5 s) (0,64):int64) < 2 EXP 48 /\
            read (memory :> bytes(tp,4 * k)) s +
            2 EXP (32 * k) * val(word_subword (read Q5 s) (0,64):int64) = neon_cols cols k` THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`k:num`; `J:num`; `sp:int32`; `tp:int32`; `cols:num`; `pc:num`] NEON_TAIL_8N) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
          CONV_TAC NUM_REDUCE_CONV THEN NEON_ARITH_TAC;
          ALL_TAC] THEN
        NEON_SUBLEMMA_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC];
    GHOST_INTRO_TAC `bt:num` `read (memory :> bytes(tp,4 * k))` THEN
      GHOST_INTRO_TAC `qc:int128` `read Q5` THEN
      MATCH_MP_TAC NOHW_PURE_PRE THEN
      EXISTS_TAC `bt < 2 EXP (32 * k) /\ val(word_subword (qc:int128) (0,64):int64) < 2 EXP 48 /\
                  bt + 2 EXP (32 * k) * val(word_subword qc (0,64):int64) = neon_cols cols k` THEN
      CONJ_TAC THENL
       [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`tp:int32`; `k:num`; `s:aarch32state`; `bt:num`] NOHW_BYTES_BOUND) THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
      SUBGOAL_THEN `2 EXP (32 * k) * (bt + 2 EXP (32 * k) * val(word_subword (qc:int128) (0,64):int64)) =
                    a * b + q * n /\ q < 2 EXP (32 * k)` STRIP_ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `neon_cols cols k`
          then REWRITE_TAC[th] else failwith "") THEN
        FIRST_ASSUM(fun th -> if is_forall(concl th) && free_in `cols:num` (concl th)
          then REWRITE_TAC[MATCH_MP NEON_COLS_CSUM th] else failwith "") THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `256 * J = 32 * k`]) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP MOD_LT (ASSUME `b < 2 EXP (32 * k)`)]) THEN
        CONJ_TAC THENL
         [FIRST_ASSUM(fun th -> if is_eq(concl th) && free_in `neon_csum c k` (lhand(concl th))
            then REWRITE_TAC[th] else failwith "") THEN CONV_TAC NUM_RING;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC];
    ABBREV_TAC `t = bt + 2 EXP (32 * k) * (val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32)` THEN
      MP_TAC(SPECL [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `n:num`; `t:num`; `pc:num`] NEON_FINAL) THEN
      REWRITE_TAC[ALL; SOME_FLAGS] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
        TRY(NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(CONV_TAC NUM_REDUCE_CONV THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(REWRITE_TAC[divides] THEN EXISTS_TAC `J:num` THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(NEON_NOWRAP_TAC THEN NO_TAC) THEN
        TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
        EXPAND_TAC "t" THEN REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; EXP_ADD] THEN
        MATCH_MP_TAC NOHW_DIGIT_BOUND THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN `t DIV 2 EXP (32 * k) = val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 /\
                    t MOD 2 EXP (32 * k) = bt` STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `t = val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 * 2 EXP (32 * k) + bt`
          SUBST1_TAC THENL [EXPAND_TAC "t" THEN REWRITE_TAC[ADD_AC; MULT_AC]; ALL_TAC] THEN
        SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
        ASM_SIMP_TAC[DIV_LT; MOD_LT; ADD_CLAUSES];
        ALL_TAC];
    NEON_SUBLEMMA_TAC THENL
       [ASM_REWRITE_TAC[NEON_SUBWORD32_64] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN REWRITE_TAC[DIMINDEX_32] THEN
        REWRITE_TAC[MOD_MOD_REFL] THEN REWRITE_TAC[GSYM DIMINDEX_32; WORD_MOD_SIZE];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`k:num`; `n:num`; `val(w:int32)`; `a:num`; `b:num`;
         `bt + 2 EXP (32 * k) * val(word_subword (qc:int128) (0,64):int64)`; `q:num`] NOHW_MONT_ARITH) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN NEON_ARITH_TAC;
        STRIP_TAC] THEN
      SUBGOAL_THEN `val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 =
                    val(word_subword qc (0,64):int64)` ASSUME_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN
        SUBGOAL_THEN `2 EXP (32 * k) * val(word_subword (qc:int128) (0,64):int64) < 2 EXP (32 * k) * 2`
          MP_TAC THENL [ALL_TAC; REWRITE_TAC[LT_MULT_LCANCEL] THEN ARITH_TAC] THEN
        UNDISCH_TAC `n < 2 EXP (32 * k)` THEN
        UNDISCH_TAC `bt + 2 EXP (32 * k) * val(word_subword (qc:int128) (0,64):int64) < 2 * n` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `t < 2 * n ==> x`) (concl th))) THEN
      UNDISCH_THEN `bt + 2 EXP (32 * k) * val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 = t`
        (SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[ASSUME `val(word_subword (qc:int128) (0,64):int64) MOD 2 EXP 32 =
                          val(word_subword qc (0,64):int64)`] THEN
      ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The subroutine.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The frame's 64-byte alignment rounds down by less than 64. *)
let NEON_MASK_SUB = prove
 (`!x:int32. ?r. r < 64 /\ word_and x (word 4294967232) = word_sub x (word r)`,
  GEN_TAC THEN EXISTS_TAC `val(word_and (x:int32) (word 63))` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`x:int32`; `6`] VAL_WORD_AND_MASK_WORD) THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 6 - 1 = 63 /\ 2 EXP 6 = 64`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    REWRITE_TAC[WORD_VAL] THEN CONV_TAC WORD_BLAST]);;

(* A part of a region another misses misses it too. *)
let NEON_FRAME_NONOVERLAPPING = prove
 (`!(f:int32) len d l y ylen.
     nonoverlapping (f,len) (y,ylen) /\ d + l <= len
     ==> nonoverlapping (word_add f (word d),l) (y,ylen)`,
  REWRITE_TAC[nonoverlapping; DIMINDEX_32] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`val(f:int32)`; `len:num`; `val(y:int32)`; `ylen:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL] THEN
  REWRITE_TAC[contained_modulo] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `d + i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONG; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[ADD_ASSOC]);;

(* Two parts of one region, the first below the second. *)
let NEON_FRAME_DISJOINT = prove
 (`!(f:int32) d1 l1 d2 l2.
     d1 + l1 <= d2 /\ d2 + l2 <= d1 + 2 EXP 32
     ==> nonoverlapping (word_add f (word d1),l1) (word_add f (word d2),l2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_BOTH THEN
  ASM_REWRITE_TAC[DIMINDEX_32]);;

let neon_subroutine_goal =
 `!rp ap bp np n0p k a b n w pc stackpointer returnaddress.
     8 divides k /\ 8 <= k /\ k < 8192 /\
     (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
     aligned 4 ap /\ aligned 4 bp /\ aligned 4 np /\ aligned 4 rp /\ aligned 4 n0p /\
     aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
     aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
     aarch32_nowrap (word_sub stackpointer (word(16 * k + 288))) (16 * k + 296) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word(16 * k + 288)),16 * k + 296))
         [word pc,0xab4; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4] /\
     nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0xab4)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
               read PC s = word pc /\ read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [rp; ap; bp; np] s /\
               read (memory :> bytes32 stackpointer) s = n0p /\
               read (memory :> bytes32 (word_add stackpointer (word 4))) s = word k /\
               read (memory :> bytes(ap,4 * k)) s = a /\
               read (memory :> bytes(bp,4 * k)) s = b /\
               read (memory :> bytes(np,4 * k)) s = n /\
               read (memory :> bytes32 n0p) s = w)
          (\s. read PC s = returnaddress /\
               (a * b <= 2 EXP (32 * k) * n
                ==> read (memory :> bytes(rp,4 * k)) s =
                    (inverse_mod n (2 EXP (32 * k)) * a * b) MOD n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(rp,4 * k);
                      memory :> bytes(word_sub stackpointer (word(16 * k + 288)),16 * k + 192);
                      memory :> bytes(word_sub stackpointer (word 96),96)])`;;

(* Both proofs' start: stk is SP after the pushes, and fr the frame below
   it, which the prologue's and core's accesses stay within. *)
let neon_sub_setup : tactic list =
  [REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
     REPEAT GEN_TAC THEN SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
     WORD_FORALL_OFFSET_TAC 96 THEN X_GEN_TAC `stk:int32` THEN
     REWRITE_TAC[WORD_RULE `word_sub (word_add stk (word 96)) (word 96):int32 = stk`;
                 NOHW_WORD_ADD_ASSOC] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REWRITE_TAC[WORD_RULE `word_sub (word_add stk (word 96)) (word(16 * k + 288)):int32 =
                            word_sub stk (word(16 * k + 192))`];
   ABBREV_TAC `fr = word_sub stk (word(16 * k + 192)):int32` THEN
     STRIP_TAC THEN
     RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV)) THEN
     SUBGOAL_THEN `stk:int32 = word_add fr (word(16 * k + 192))` ASSUME_TAC THENL
      [EXPAND_TAC "fr" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
     SUBGOAL_THEN `aarch32_nowrap (stk:int32) 104 /\
                   ALL (nonoverlapping (stk:int32,104))
                       [word pc,0xab4; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4] /\
                   nonoverlapping (fr:int32,16 * k + 192) (stk,104)`
     MP_TAC THENL
      [FIRST_ASSUM SUBST1_TAC THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
        [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * k + 296` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         MP_TAC(SPECL [`fr:int32`; `0`; `16 * k + 192`; `16 * k + 192`; `104`] NEON_FRAME_DISJOINT) THEN
         REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
         UNDISCH_TAC `k < 8192` THEN ARITH_TAC];
       REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
     FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `stk:int32 = word_add fr (word(16 * k + 192))`)) THEN
     SUBGOAL_THEN `val(word k:int32) = k` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
       UNDISCH_TAC `k < 8192` THEN ARITH_TAC; ALL_TAC]];;

(* k = 8. *)
let NEON_K8_CORE_N = CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) NEON_K8_CORE;;

let BN_MUL8X_MONT_NEON_SUBROUTINE_CORRECT = prove
 (neon_subroutine_goal,
  NEON_SEQ_TAC
   (neon_sub_setup @
   [ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
      MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
        [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
      ENSURES_INIT_TAC "s0" THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--6) THEN
      AARCH32_CMP_FLAGS_TAC[ASSUME `val(word k:int32) = k`; ASSUME `8 <= k`];
    ASM_CASES_TAC `k = 8`;
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `k = 8`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[] o
        CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV ORELSEC NUM_EQ_CONV))) THEN
      CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [7] THEN
      X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mask"))
        (SPEC `word_sub stk (word 128):int32` NEON_MASK_SUB) THEN
      MP_TAC(MATCH_MP NOHW_ENSURES_POST_DROP (SPECL
        [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `n0p:int32`; `stk:int32`;
         `word_add fr (word(192 - r)):int32`; `a:num`; `b:num`; `n:num`; `w:int32`; `pc:num`]
        NEON_K8_CORE_N)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `424` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `424` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        USE_THEN "mask" (fun th -> REWRITE_TAC[th]) THEN EXPAND_TAC "fr" THEN
        SIMP_TAC[WORD_SUB; MATCH_MP (ARITH_RULE `r < 64 ==> r <= 192`) (ASSUME `r < 64`)] THEN
        CONV_TAC WORD_RULE;
        ALL_TAC];
    PURE_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s8";
    AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (9--12) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES];
    (* k = 8 J. *)
    SUBGOAL_THEN `?J. 8 * J = k /\ 2 <= J /\ J <= 1023` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `8 divides k` THEN REWRITE_TAC[divides] THEN
        DISCH_THEN(X_CHOOSE_TAC `J:num`) THEN EXISTS_TAC `J:num` THEN NEON_ARITH_TAC;
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(k = 8)`]) THEN
      SUBGOAL_THEN `&k - &8:int = &(val(word_sub (word k:int32) (word 8)))`
        (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) THENL
       [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SUBGOAL_THEN `k MOD 4294967296 = k` SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN NEON_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[INT_OF_NUM_SUB];
        ALL_TAC] THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [7] THEN
      X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mask"))
        (SPEC `word_sub stk (word(128 + 16 * k)):int32` NEON_MASK_SUB) THEN
      MP_TAC(MATCH_MP NOHW_ENSURES_POST_DROP (SPECL
        [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `n0p:int32`; `stk:int32`;
         `word_add fr (word(64 - r)):int32`; `word_add fr (word(192 - r)):int32`;
         `k:num`; `J:num`; `a:num`; `b:num`; `n:num`; `w:int32`; `pc:num`] NEON_8N_CORE)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
        TRY(FIRST_ASSUM(ACCEPT_TAC o SYM) THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * k + 296` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC NEON_FRAME_DISJOINT THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
            NEON_ARITH_TAC THEN NO_TAC) THEN
        USE_THEN "mask" (fun th -> REWRITE_TAC[th]) THEN EXPAND_TAC "fr" THEN
        SIMP_TAC[WORD_SUB; MATCH_MP (ARITH_RULE `r < 64 ==> r <= 64`) (ASSUME `r < 64`)] THEN
        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
        ALL_TAC];
    PURE_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s8";
    AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (9--12) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES]]));;

(* ------------------------------------------------------------------------- *)
(* The public trace: the branches and addresses depend only on the pointers, *)
(* k, SP and the code and return addresses, and stay within the operands    *)
(* and the frame.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Four words of the final subtraction, 0xa08 back to 0xa08 or on to 0xa2c. *)
let NEON_SUB_BODY_SAFE = prove
 (`exists f_events. !e k np rp tp i pc.
   4 * (i + 1) <= k /\ 16 * k <= 2 EXP 32 /\
   aligned 4 np /\ aligned 4 rp /\ aligned 4 tp /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (16 * k) /\
   nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xa08) /\
         read R0 s = word_add rp (word(16 * i)) /\
         read R1 s = word_add tp (word(16 * i)) /\
         read R2 s = word_add tp (word(4 * k)) /\
         read R3 s = word_add np (word(16 * i)) /\
         read events s = e)
    (\s. read PC s = word(if 4 * (i + 1) < k then pc + 0xa08 else pc + 0xa2c) /\
         read R0 s = word_add rp (word(16 * (i + 1))) /\
         read R1 s = word_add tp (word(16 * (i + 1))) /\
         read R2 s = word_add tp (word(4 * k)) /\
         read R3 s = word_add np (word(16 * (i + 1))) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k np rp tp i pc /\
           memaccess_inbounds e2 [np,4 * k; rp,4 * k; tp,16 * k] [rp,4 * k])
    (MAYCHANGE [PC; R0; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k)])`,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add (np:int32) (word(16 * i))) 16`;
    `aarch32_nowrap (word_add (rp:int32) (word(16 * i))) 16`;
    `aarch32_nowrap (word_add (tp:int32) (word(16 * i))) 16`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NEON_ALIGNED_TAC; ALL_TAC])
   [`aligned 4 (word_add (np:int32) (word(16 * i)))`;
    `aligned 4 (word_add (rp:int32) (word(16 * i)))`;
    `aligned 4 (word_add (tp:int32) (word(16 * i)))`] THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--8) THEN
  NOHW_ZF_TAC NOHW_TEQ_EQ `16 * i + 16 = 4 * k <=> 4 * (i + 1) = k` THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [9] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `4 * (i + 1) <= k ==> (4 * (i + 1) < k <=> ~(4 * (i + 1) = k))`] THEN
  NOHW_BODY_POST_TAC);;

(* Eight words of the final selection, which also wipes the frame above t,
   0xa50 back to 0xa50 or on to 0xaa4. *)
let NEON_COPY_BODY_SAFE = prove
 (`exists f_events. !e k rp tp i pc.
   8 * (i + 1) <= k /\ 8 divides k /\ 16 * k <= 2 EXP 32 /\
   aligned 4 rp /\ aligned 32 tp /\
   aarch32_nowrap rp (4 * k) /\ aarch32_nowrap tp (16 * k) /\
   ALL (nonoverlapping (tp,16 * k)) [word pc,0xab4; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xa50) /\
         read R0 s = word_add rp (word(32 * i)) /\
         read R1 s = word_add tp (word(32 * i)) /\
         read R2 s = word_add tp (word(4 * k)) /\
         read R3 s = word_add tp (word(4 * k + 96 * i)) /\
         read events s = e)
    (\s. read PC s = word(if 8 * (i + 1) < k then pc + 0xa50 else pc + 0xaa4) /\
         read R0 s = word_add rp (word(32 * (i + 1))) /\
         read R1 s = word_add tp (word(32 * (i + 1))) /\
         read R2 s = word_add tp (word(4 * k)) /\
         read R3 s = word_add tp (word(4 * k + 96 * (i + 1))) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k rp tp i pc /\
           memaccess_inbounds e2 [rp,4 * k; tp,16 * k] [rp,4 * k; tp,16 * k])
    (MAYCHANGE [PC; R0; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,16 * k)])`,
  META_EXISTS_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add (rp:int32) (word(32 * i))) 32`;
    `aarch32_nowrap (word_add (rp:int32) (word(32 * i + 16))) 16`;
    `aarch32_nowrap (word_add (tp:int32) (word(32 * i + 16))) 16`;
    `aarch32_nowrap (word_add (tp:int32) (word(32 * i))) 32`;
    `aarch32_nowrap (word_add (tp:int32) (word(4 * k + 96 * i))) 32`;
    `aarch32_nowrap (word_add (tp:int32) (word((4 * k + 96 * i) + 32))) 32`;
    `aarch32_nowrap (word_add (tp:int32) (word((4 * k + 96 * i) + 64))) 32`] THEN
  SUBGOAL_THEN `aligned 4 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN NEON_DIVIDES_TAC; ALL_TAC])
   [`aligned 4 (word_add (rp:int32) (word(32 * i)))`;
    `aligned 4 (word_add (rp:int32) (word(32 * i + 16)))`;
    `aligned 4 (word_add (tp:int32) (word(32 * i + 16)))`;
    `aligned 32 (word_add (tp:int32) (word(32 * i)))`] THEN
  SUBGOAL_THEN `32 divides 4 * k` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `0`] NEON_DIV32) THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN
      NEON_DIVIDES_TAC; ALL_TAC])
   [`aligned 32 (word_add (tp:int32) (word(4 * k + 96 * i)))`;
    `aligned 32 (word_add (tp:int32) (word((4 * k + 96 * i) + 32)))`;
    `aligned 32 (word_add (tp:int32) (word((4 * k + 96 * i) + 64)))`] THEN
  ENSURES_INIT_TAC "s0" THEN
  ASM_CASES_TAC `read CF s0` THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--20) THEN
  NOHW_ZF_TAC NOHW_TEQ_EQ `32 * i + 32 = 4 * k <=> 8 * (i + 1) = k` THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [21] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `8 * (i + 1) <= k ==> (8 * (i + 1) < k <=> ~(8 * (i + 1) = k))`] THEN
  NOHW_BODY_POST_TAC);;

(* One iteration of a loop from the body lemma labelled lbl, whose exit
   tests cnds state in the loop's count. *)
let NEON_LOOP_STEP_TAC (lbl:string) (args:term list) (cnds:term list) : tactic =
  ENSURES_INIT_TAC "s0" THEN
  USE_THEN lbl (MP_TAC o SPECL (`read events s0` :: args)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun cnd ->
    SUBGOAL_THEN cnd (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC]) cnds THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s1" THEN
  NOHW_SUBST_TRACE_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ENUMERATEL_ADD1; APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND];;

(* A loop's exit: its registers at the last count, in the lemma's form. *)
let NEON_LOOP_EXIT_TAC =
  ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;;

(* The final subtraction, 0xa08 to 0xa2c. *)
let NEON_SUB_LOOP_SAFE = prove
 (`!k m np rp tp pc.
   8 * m = k /\ 1 <= m /\ 16 * k <= 2 EXP 32 /\
   aligned 4 np /\ aligned 4 rp /\ aligned 4 tp /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (16 * k) /\
   nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xa08) /\
         read R0 s = rp /\ read R1 s = tp /\ read R2 s = word_add tp (word(4 * k)) /\
         read R3 s = np /\ read events s = e)
    (\s. read PC s = word(pc + 0xa2c) /\
         read R0 s = word_add rp (word(4 * k)) /\
         read R1 s = word_add tp (word(4 * k)) /\
         read R2 s = word_add tp (word(4 * k)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [np,4 * k; rp,4 * k; tp,16 * k] [rp,4 * k])
    (MAYCHANGE [PC; R0; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:num->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NEON_SUB_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL (2 * m) (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k np rp tp i pc)` THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP2_TAC `2 * m` `pc + 0xa08` `pc + 0xa2c`
   `\i s. read R0 s = word_add rp (word(16 * i)) /\
          read R1 s = word_add tp (word(16 * i)) /\
          read R2 s = word_add tp (word(4 * k)) /\
          read R3 s = word_add np (word(16 * i)) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k np rp tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k np rp tp i pc))
            [np,4 * k; rp,4 * k; tp,16 * k] [rp,4 * k]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    NOHW_LOOP_START_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NEON_LOOP_STEP_TAC "body" [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `i:num`; `pc:num`]
      [`4 * (i + 1) < k <=> i + 1 < 2 * m`];
    NEON_LOOP_EXIT_TAC]);;

(* The final selection, 0xa50 to 0xaa4. *)
let NEON_COPY_LOOP_SAFE = prove
 (`!k m rp tp pc.
   8 * m = k /\ 1 <= m /\ 16 * k <= 2 EXP 32 /\
   aligned 4 rp /\ aligned 32 tp /\
   aarch32_nowrap rp (4 * k) /\ aarch32_nowrap tp (16 * k) /\
   ALL (nonoverlapping (tp,16 * k)) [word pc,0xab4; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xa50) /\
         read R0 s = rp /\ read R1 s = tp /\ read R2 s = word_add tp (word(4 * k)) /\
         read R3 s = word_add tp (word(4 * k)) /\ read events s = e)
    (\s. read PC s = word(pc + 0xaa4) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [rp,4 * k; tp,16 * k] [rp,4 * k; tp,16 * k])
    (MAYCHANGE [PC; R0; R1; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,16 * k)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 divides k` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `m:num` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_CHOOSE_THEN `f:num->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NEON_COPY_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL m (\i. (f:num->int32->int32->num->num->aarch32_uarch_event list) k rp tp i pc)` THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP2_TAC `m:num` `pc + 0xa50` `pc + 0xaa4`
   `\i s. read R0 s = word_add rp (word(32 * i)) /\
          read R1 s = word_add tp (word(32 * i)) /\
          read R2 s = word_add tp (word(4 * k)) /\
          read R3 s = word_add tp (word(4 * k + 96 * i)) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->int32->num->num->aarch32_uarch_event list) k rp tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k rp tp i pc))
            [rp,4 * k; tp,16 * k] [rp,4 * k; tp,16 * k]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    NOHW_LOOP_START_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NEON_LOOP_STEP_TAC "body" [`k:num`; `rp:int32`; `tp:int32`; `i:num`; `pc:num`]
      [`8 * (i + 1) < k <=> i + 1 < m`];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* Restates `read c s = x` as tm, proved by rewriting with the assumptions
   and ths and then tac, dropping the old form. *)
let NEON_FIX_TAC (tm:term) (ths:thm list) (tac:tactic) : tactic =
  SUBGOAL_THEN tm MP_TAC THENL
   [ASM_REWRITE_TAC(NOHW_WORD_ADD_ASSOC :: NEON_SHL2 :: ths) THEN tac; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try lhs(concl th) = lhs tm with Failure _ -> false)) THEN
  DISCH_TAC;;

let NEON_FIX_WORD_TAC (tm:term) : tactic = NEON_FIX_TAC tm [] (CONV_TAC WORD_RULE);;

(* The final reduction, 0x9f8 to 0xaa4. *)
let NEON_FINAL_SAFE = prove
 (`!k np rp tp pc.
   8 <= k /\ 8 divides k /\ 16 * k <= 2 EXP 32 /\
   aligned 4 np /\ aligned 4 rp /\ aligned 32 tp /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (16 * k) /\
   ALL (nonoverlapping (tp,16 * k)) [word pc,0xab4; np,4 * k; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x9f8) /\
         read R0 s = rp /\ read R3 s = word_add np (word(4 * k)) /\
         read R5 s = word k /\ read R7 s = word_add tp (word(4 * k)) /\
         read SP s = tp /\ read events s = e)
    (\s. read PC s = word(pc + 0xaa4) /\ read SP s = tp /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [np,4 * k; rp,4 * k; tp,16 * k] [rp,4 * k; tp,16 * k])
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11] ,,
     MAYCHANGE [Q0; Q1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,16 * k)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` (ASSUME_TAC o SYM) o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `m:num`; `np:int32`; `rp:int32`; `tp:int32`; `pc:num`]
    NEON_SUB_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `sub:aarch32_uarch_event list` (LABEL_TAC "sub"))] THEN
  MP_TAC(SPECL [`k:num`; `m:num`; `rp:int32`; `tp:int32`; `pc:num`] NEON_COPY_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; DISCH_THEN(X_CHOOSE_THEN
    `copy:aarch32_uarch_event list` (LABEL_TAC "copy"))] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add (tp:int32) (word(4 * k))) 4` ASSUME_TAC THENL
   [NOHW_NOWRAP_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (word_add (tp:int32) (word(4 * k)))` ASSUME_TAC THENL
   [NEON_ALIGNED_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--4) THEN
  NEON_FIX_WORD_TAC `read R3 s4 = np` THEN
  NEON_FIX_WORD_TAC `read R1 s4 = tp` THEN
  NEON_FIX_WORD_TAC `read R2 s4 = word_add tp (word(4 * k))` THEN
  REMOVE_THEN "sub" (MP_TAC o SPEC `read events s4`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s5" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (6--14) THEN
  NEON_FIX_WORD_TAC `read R0 s14 = rp` THEN
  REMOVE_THEN "copy" (MP_TAC o SPEC `read events s14`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s15" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]);;

(* SUBS #n on a count of at least n leaves zero exactly when the count was n. *)
let NEON_SUBN_EQ = prove
 (`!r n. n <= r /\ r < 2 EXP 32 ==> (val(word_sub (word r:int32) (word n)) = 0 <=> r = n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_SUB_WORD_LE; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `r < 2 EXP 32 ==> r - n < 2 EXP 32`] THEN ASM_ARITH_TAC);;

(* Rewrites a SUBS #n's zero flag, as an assumption, to eq. *)
let NEON_ZFN_TAC (eq:term) : tactic =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NEON_SUBN_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN eq SUBST1_TAC THENL [ASM_ARITH_TAC; DISCH_TAC];;

(* Folds the offsets a post-incremented register has gathered, as base plus
   one sum. *)
let NEON_NORM2_TAC c =
  FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),_) when c' = c ->
        ASSUME_TAC(CONV_RULE(RAND_CONV(DEPTH_CONV NUM_ADD_CONV))
          (REWRITE_RULE[NOHW_WORD_ADD_ASSOC; GSYM ADD_ASSOC] th))
    | _ -> failwith "NEON_NORM2_TAC");;

(* NOHW_BODY_POST_TAC, also closing `word a = word b` by arithmetic. *)
let NEON_BODY_POST_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
         AP_TERM_TAC THEN ARITH_TAC;
         DISCHARGE_SAFETY_PROPERTY_TAC;
         HINT_EXISTS_REFL_TAC THEN REPEAT CONJ_TAC THEN
         FIRST [REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN NO_TAC; BETA_TAC THEN REFL_TAC;
                DISCHARGE_MEMACCESS_INBOUNDS_TAC]];;

(* The tail's first eight columns, 0x940 to the loop head or past its BNE;
   the eighth column's load is from tp + d, which the k = 8 and 8n entries
   set differently. *)
let NEON_TAIL_FIRST_SAFE = prove
 (`exists f_events. !e k tp d pc.
   8 <= k /\ d <= 16 * k /\ 32 divides d /\ 16 * k + 32 <= 2 EXP 32 /\ aligned 32 tp /\
   aarch32_nowrap tp (16 * k + 32) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x940) /\
         read R6 s = word_add tp (word d) /\ read R7 s = tp /\ read R8 s = word k /\
         read events s = e)
    (\s. read PC s = word(if 8 < k then pc + 0x920 else pc + 0x9f8) /\
         read R6 s = word_add tp (word(d + 32)) /\
         read R7 s = word_add tp (word 32) /\
         read R8 s = word(k - 8) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k tp d pc /\
           memaccess_inbounds e2 [tp,16 * k + 32] [tp,4 * k])
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k)])`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 32 (word_add (tp:int32) (word d))` ASSUME_TAC THENL
   [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add (tp:int32) (word d)) 32` ASSUME_TAC THENL
   [NOHW_NOWRAP_TAC; ALL_TAC] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 4 (word_add (tp:int32) (word j))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (tp:int32) (word j)) 4`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
     NEON_NORM2_TAC `R6` THEN NEON_NORM2_TAC `R7`) (1--44) THEN
  NEON_ZFN_TAC `k = 8 <=> ~(8 < k)` THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (45--46) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN NEON_BODY_POST_TAC);;

(* Eight more columns from the loop head 0x920, after i passes. *)
let NEON_TAIL_BODY_SAFE = prove
 (`exists f_events. !e k tp i pc.
   8 * (i + 1) <= k /\ 16 * k + 32 <= 2 EXP 32 /\ aligned 32 tp /\
   aarch32_nowrap tp (16 * k + 32) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x920) /\
         read R6 s = word_add tp (word(128 * i + 32)) /\
         read R7 s = word_add tp (word(32 * i)) /\
         read R8 s = word(k - 8 * i) /\
         read events s = e)
    (\s. read PC s = word(if 8 * (i + 1) < k then pc + 0x920 else pc + 0x9f8) /\
         read R6 s = word_add tp (word(128 * (i + 1) + 32)) /\
         read R7 s = word_add tp (word(32 * (i + 1))) /\
         read R8 s = word(k - 8 * (i + 1)) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k tp i pc /\
           memaccess_inbounds e2 [tp,16 * k + 32] [tp,4 * k])
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k)])`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 32 (word_add (tp:int32) (word(128 * i + j)))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN NEON_DIVIDES_TAC; ALL_TAC])
   [32; 64; 96; 128] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (tp:int32) (word(128 * i + j))) 32`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [32; 64; 96; 128] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 4 (word_add (tp:int32) (word(32 * i + j)))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN NEON_DIVIDES_TAC; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  SUBGOAL_THEN `aligned 4 (word_add (tp:int32) (word(32 * i)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN NEON_DIVIDES_TAC; ALL_TAC] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (tp:int32) (word(32 * i + j))) 4`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [4; 8; 12; 16; 20; 24; 28] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add (tp:int32) (word(32 * i))) 4` ASSUME_TAC THENL
   [NOHW_NOWRAP_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN
     NEON_NORM2_TAC `R6` THEN NEON_NORM2_TAC `R7`) (1--52) THEN
  NEON_ZFN_TAC `k - 8 * i = 8 <=> 8 * (i + 1) = k` THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (53--54) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE; ARITH_RULE `8 * (i + 1) <= k ==> 8 <= k - 8 * i`] THEN
  ASM_SIMP_TAC[ARITH_RULE `8 * (i + 1) <= k ==> (8 * (i + 1) < k <=> ~(8 * (i + 1) = k))`] THEN
  NEON_BODY_POST_TAC);;

(* The tail loop's passes after the first, from its head to its exit. *)
let NEON_TAIL_LOOP_SAFE = prove
 (`!k m tp pc.
   8 * m = k /\ 2 <= m /\ 16 * k + 32 <= 2 EXP 32 /\ aligned 32 tp /\
   aarch32_nowrap tp (16 * k + 32) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x920) /\
         read R6 s = word_add tp (word 160) /\ read R7 s = word_add tp (word 32) /\
         read R8 s = word(k - 8) /\ read events s = e)
    (\s. read PC s = word(pc + 0x9f8) /\
         read R7 s = word_add tp (word(4 * k)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [tp,16 * k + 32] [tp,4 * k])
    (MAYCHANGE [PC; R6; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:num->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NEON_TAIL_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL (m - 1) (\i. (f:num->int32->num->num->aarch32_uarch_event list) k tp (i + 1) pc)` THEN
  GEN_TAC THEN
  ENSURES_WHILE_UP2_TAC `m - 1` `pc + 0x920` `pc + 0x9f8`
   `\i s. read R6 s = word_add tp (word(128 * (i + 1) + 32)) /\
          read R7 s = word_add tp (word(32 * (i + 1))) /\
          read R8 s = word(k - 8 * (i + 1)) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->num->num->aarch32_uarch_event list) k tp (i + 1) pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k tp (i + 1) pc)) [tp,16 * k + 32] [tp,4 * k]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[CONJUNCT1 ENUMERATEL; APPEND; memaccess_inbounds_def; ALL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NEON_LOOP_STEP_TAC "body" [`k:num`; `tp:int32`; `i + 1`; `pc:num`]
      [`8 * ((i + 1) + 1) < k <=> i + 1 < m - 1`];
    NEON_LOOP_EXIT_TAC]);;

(* The k = 8n tail, 0x8f0 to 0x9f8: wipes the smashed words at sp0, then
   the first pass and the loop. *)
let NEON_TAIL_8N_SAFE = prove
 (`!k m sp0 tp pc.
   8 * m = k /\ 2 <= m /\ 16 * k + 32 <= 2 EXP 32 /\
   word_add sp0 (word 128) = tp /\ aligned 32 sp0 /\ aligned 32 tp /\
   aarch32_nowrap sp0 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   nonoverlapping (sp0,128) (word pc,0xab4) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x8f0) /\
         read SP s = sp0 /\ read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
         read events s = e)
    (\s. read PC s = word(pc + 0x9f8) /\
         read SP s = tp /\ read R7 s = word_add tp (word(4 * k)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [sp0,128; tp,16 * k + 32] [sp0,128; tp,4 * k])
    (MAYCHANGE [PC; R6; R7; R8; SP] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(sp0,128); memory :> bytes(tp,4 * k)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `first:num->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "first") NEON_TAIL_FIRST_SAFE THEN
  MP_TAC(SPECL [`k:num`; `m:num`; `tp:int32`; `pc:num`] NEON_TAIL_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `loop:aarch32_uarch_event list` (LABEL_TAC "loop"))] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aligned 32 (word_add (sp0:int32) (word j))`) ASSUME_TAC THENL
     [MATCH_MP_TAC NEON_ALIGNED_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC])
   [32; 64; 96] THEN
  MAP_EVERY (fun j -> SUBGOAL_THEN (subst [mk_small_numeral j,`j:num`]
      `aarch32_nowrap (word_add (sp0:int32) (word j)) 32`) ASSUME_TAC THENL
     [NOHW_NOWRAP_TAC; ALL_TAC])
   [32; 64; 96] THEN
  SUBGOAL_THEN `8 < k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--11) THEN
  NEON_FIX_WORD_TAC `read R7 s11 = tp` THEN
  NEON_FIX_WORD_TAC `read SP s11 = tp` THEN
  REMOVE_THEN "first" (MP_TAC o SPECL [`read events s11`; `k:num`; `tp:int32`; `128`; `pc:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s12" THEN
  NOHW_SUBST_TRACE_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REMOVE_THEN "loop" (MP_TAC o SPEC `read events s12`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s13" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]);;

(* One more word of b on the k = 8 path, 0x0d0 back to 0x0d0 or on to 0x16c. *)
let NEON_K8_BODY_SAFE = prove
 (`exists f_events. !e bp i pc.
   i < 7 /\ aligned 4 bp /\ aarch32_nowrap bp 32
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xd0) /\
         read R2 s = word_add bp (word(4 * (i + 1))) /\
         read R9 s = word(7 - i) /\ read events s = e)
    (\s. read PC s = word(if i + 1 < 7 then pc + 0xd0 else pc + 0x16c) /\
         read R2 s = word_add bp (word(4 * (i + 1) + 4)) /\
         read R9 s = word(7 - (i + 1)) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events bp i pc /\
           memaccess_inbounds e2 [bp,32] [])
    (MAYCHANGE [PC; R2; R9] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events])`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (word_add (bp:int32) (word(4 * (i + 1))))` ASSUME_TAC THENL
   [NEON_ALIGNED_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add (bp:int32) (word(4 * (i + 1)))) 4` ASSUME_TAC THENL
   [NOHW_NOWRAP_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--12) THEN
  NEON_ZFN_TAC `7 - i = 1 <=> i + 1 = 7` THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (13--39) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE; ARITH_RULE `i < 7 ==> 1 <= 7 - i`] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 7 ==> (i + 1 < 7 <=> ~(i + 1 = 7))`] THEN
  NEON_BODY_POST_TAC);;

(* The rest of b's words on the k = 8 path, 0x0d0 to 0x16c. *)
let NEON_K8_LOOP_SAFE = prove
 (`!bp pc.
   aligned 4 bp /\ aarch32_nowrap bp 32
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0xd0) /\
         read R2 s = word_add bp (word 4) /\ read R9 s = word 7 /\ read events s = e)
    (\s. read PC s = word(pc + 0x16c) /\
         read events s = APPEND delta e /\ memaccess_inbounds delta [bp,32] [])
    (MAYCHANGE [PC; R2; R9] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NEON_K8_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL 7 (\i. (f:int32->num->num->aarch32_uarch_event list) bp i pc)` THEN
  GEN_TAC THEN
  ENSURES_WHILE_UP2_TAC `7` `pc + 0xd0` `pc + 0x16c`
   `\i s. read R2 s = word_add bp (word(4 * (i + 1))) /\ read R9 s = word(7 - i) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:int32->num->num->aarch32_uarch_event list) bp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f bp i pc)) [bp,32] []` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[CONJUNCT1 ENUMERATEL; APPEND; memaccess_inbounds_def; ALL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NEON_LOOP_STEP_TAC "body" [`bp:int32`; `i:num`; `pc:num`] [] THEN
    REPEAT CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The k = 8 path, 0x01c to 0xaa4. *)
let NEON_K8_CORE_SAFE = prove
 (`!ap bp np rp n0p sp tp pc.
   word_and (word_sub sp (word 128)) (word 4294967232) = tp /\
   aligned 4 ap /\ aligned 4 bp /\ aligned 4 np /\ aligned 4 rp /\ aligned 4 n0p /\
   aarch32_nowrap ap 32 /\ aarch32_nowrap bp 32 /\ aarch32_nowrap np 32 /\
   aarch32_nowrap rp 32 /\ aarch32_nowrap tp 160 /\
   ALL (nonoverlapping (tp,160)) [word pc,0xab4; np,32; rp,32] /\
   nonoverlapping (rp,32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x1c) /\
         read R0 s = rp /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read R4 s = n0p /\ read R5 s = word 8 /\ read SP s = sp /\ read events s = e)
    (\s. read PC s = word(pc + 0xaa4) /\ read SP s = tp /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,32; bp,32; np,32; rp,32; n0p,4; tp,160]
                                  [rp,32; tp,128])
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; SP] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,32); memory :> bytes(tp,128)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 32 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`32`; `64`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "tp" THEN REWRITE_TAC[NEON_ALIGNED_MASK];
    ALL_TAC] THEN
  MP_TAC(SPECL [`bp:int32`; `pc:num`] NEON_K8_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `loop:aarch32_uarch_event list` (LABEL_TAC "loop"))] THEN
  X_CHOOSE_THEN `first:num->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "first") NEON_TAIL_FIRST_SAFE THEN
  MP_TAC(REWRITE_RULE[] (CONV_RULE(ONCE_DEPTH_CONV DIVIDES_CONV THENC NUM_REDUCE_CONV)
    (SPECL [`8`; `np:int32`; `rp:int32`; `tp:int32`; `pc:num`] NEON_FINAL_SAFE))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC(REWRITE_RULE[WORD_ADD_0]
          (SPECL [`tp:int32`; `160`; `0`; `128`] NEON_FRAME_NONOVERLAPPING)) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC THEN NO_TAC) THEN
    MATCH_MP_TAC(REWRITE_RULE[WORD_ADD_0]
      (SPECL [`tp:int32`; `160`; `0`; `128`] AARCH32_NOWRAP_OFFSET)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `final:aarch32_uarch_event list` (LABEL_TAC "final"))] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  SUBGOAL_THEN `aligned 4 (tp:int32)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`4`; `32`; `tp:int32`] ALIGNED_WORD_WEAKEN) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--44) THEN
  NEON_FIX_WORD_TAC `read SP s44 = tp` THEN
  NEON_FIX_WORD_TAC `read R9 s44 = word 7` THEN
  NEON_FIX_WORD_TAC `read R2 s44 = word_add bp (word 4)` THEN
  REMOVE_THEN "loop" (MP_TAC o SPEC `read events s44`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s45" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (46--54) THEN
  NEON_FIX_WORD_TAC `read R6 s54 = word_add tp (word 96)` THEN
  REMOVE_THEN "first" (MP_TAC o SPECL [`read events s54`; `8`; `tp:int32`; `96`; `pc:num`]) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s55" THEN
  NOHW_SUBST_TRACE_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REMOVE_THEN "final" (MP_TAC o SPEC `read events s55`) THEN
  ASM_REWRITE_TAC[] THEN PURE_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s56" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The k = 8n path's trace.                                                  *)
(* ------------------------------------------------------------------------- *)

(* Forgets the vector registers' and memory's values, which no address or
   branch on this path depends on, so stepped terms stay small. *)
let NEON_FORGET_TAC : tactic =
  DISCARD_ASSUMPTIONS_TAC (fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),_) ->
        (match c with
           Const(n,_) -> String.length n >= 2 && (n.[0] = 'Q' || n.[0] = 'D') &&
                         n.[1] >= '0' && n.[1] <= '9'
         | Comb(Comb(Const(":>",_),Const("memory",_)),_) -> true
         | _ -> false)
    | _ -> false);;

(* Closes `f a = f b` when a and b are equal numbers, through any number of
   function applications and conditionals on the assumptions. *)
let NEON_OFFSET_TAC : tactic =
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN REPEAT AP_TERM_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;;

(* NEON_BODY_POST_TAC with offsets that need the assumptions. *)
let NEON_BODY_POST2_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         NEON_OFFSET_TAC THEN NO_TAC;
         DISCHARGE_SAFETY_PROPERTY_TAC;
         HINT_EXISTS_REFL_TAC THEN REPEAT CONJ_TAC THEN
         FIRST [REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN NO_TAC; BETA_TAC THEN REFL_TAC;
                DISCHARGE_MEMACCESS_INBOUNDS_TAC]];;

(* Proves `aligned n x` from an assumption, or from `aligned 64 x`. *)
let NEON_ALIGNED_BASE_TAC : tactic =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  (MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ALIGNED_WORD_WEAKEN) THEN EXISTS_TAC `64` THEN
   CONV_TAC(LAND_CONV DIVIDES_CONV) THEN ASM_REWRITE_TAC[]);;

(* Turns the hypothesis k = 8 J around, so rewriting with the assumptions
   leaves k alone. *)
let NEON_FLIPK_TAC : tactic =
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th = `k = 8 * J`));;

(* NEON_NOWRAP_TAC, from whichever aarch32_nowrap assumption on the base
   gives it. *)
let NEON_NOWRAP_ANY_TAC : tactic = fun (asl,w) ->
  let b0 = rand(rator w) in
  let isadd = try fst(dest_const(rator(rator b0))) = "word_add" with _ -> false in
  let b = if isadd then lhand b0 else b0 in
  let ths = mapfilter (fun (_,th) -> match concl th with
      Comb(Comb(Const("aarch32_nowrap",_),b'),_) when b' = b -> th | _ -> fail()) asl in
  FIRST (map (fun th ->
    if not isadd then
      MP_TAC(SPECL [b; rand(concl th); `0`; rand w] AARCH32_NOWRAP_OFFSET) THEN
      REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ACCEPT_TAC th; NEON_ARITH_TAC]
    else
      MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC (rand(concl th)) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; NEON_ARITH_TAC]) ths) (asl,w);;

(* Assumes aligned n and aarch32_nowrap len for base + off, for each term
   off. *)
let NEON_ADDRS_TAC (n:int) (len:int) (base:term) (offs:term list) : tactic =
  MAP_EVERY (fun off ->
    let a = if off = `0` then base
            else mk_comb(mk_comb(`word_add:int32->int32->int32`, base), mk_comb(`word:num->int32`, off)) in
    SUBGOAL_THEN (mk_comb(mk_comb(`aligned:num->int32->bool`, mk_small_numeral n), a)) ASSUME_TAC THENL
     [if off = `0` then
        NEON_ALIGNED_BASE_TAC
      else
        (MATCH_MP_TAC NEON_ALIGNED_ADD THEN CONJ_TAC THENL
          [NEON_ALIGNED_BASE_TAC; NEON_DIVIDES_TAC]);
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb(`aarch32_nowrap:int32->num->bool`, a), mk_small_numeral len)) ASSUME_TAC THENL
     [NEON_NOWRAP_ANY_TAC; ALL_TAC]) offs;;

let neon_nums = map mk_small_numeral;;

(* One block of the frame's zeroing, 0x1c8 back to 0x1c8 or on to 0x1e0. *)
let NEON_8N_ZBODY_SAFE = prove
 (`exists f_events. !e k tp t pc.
   8 * (t + 2) <= k /\ k < 2 EXP 28 /\ aligned 64 tp /\ aarch32_nowrap tp (16 * k + 32) /\
   nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x1c8) /\
         read R7 s = word_add tp (word(128 * (t + 1))) /\ read R8 s = word(k - 8 * (t + 1)) /\
         read events s = e)
    (\s. read PC s = word(if 8 * (t + 2) < k then pc + 0x1c8 else pc + 0x1e0) /\
         read R7 s = word_add tp (word(128 * (t + 2))) /\ read R8 s = word(k - 8 * (t + 2)) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k tp t pc /\
           memaccess_inbounds e2 [] [tp,16 * k])
    (MAYCHANGE [PC; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,16 * k)])`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  NEON_ADDRS_TAC 32 32 `tp:int32` [`128 * (t + 1)`; `128 * (t + 1) + 32`; `128 * (t + 1) + 64`; `128 * (t + 1) + 96`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN NEON_NORM2_TAC `R7`) (1--5) THEN
  NEON_ZFN_TAC `k - 8 * (t + 1) = 8 <=> ~(8 * (t + 2) < k)` THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [6] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE; ARITH_RULE `8 * (t + 2) <= k ==> 8 <= k - 8 * (t + 1)`] THEN
  NEON_BODY_POST2_TAC);;

(* The zeroing of the columns above the first eight, 0x1c8 to 0x1e0. *)
let NEON_8N_ZERO_SAFE = prove
 (`!k J tp pc.
   k = 8 * J /\ 2 <= J /\ J <= 1023 /\ aligned 64 tp /\ aarch32_nowrap tp (16 * k + 32) /\
   nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x1c8) /\
         read R7 s = word_add tp (word 128) /\ read R8 s = word(k - 8) /\ read events s = e)
    (\s. read PC s = word(pc + 0x1e0) /\
         read events s = APPEND delta e /\ memaccess_inbounds delta [] [tp,16 * k])
    (MAYCHANGE [PC; R7; R8] ,, MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,16 * k)])`,
  REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  X_CHOOSE_THEN `f:num->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NEON_8N_ZBODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL (J - 1) (\t. (f:num->int32->num->num->aarch32_uarch_event list) k tp t pc)` THEN
  GEN_TAC THEN
  SUBGOAL_THEN `k < 2 EXP 28` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `J - 1` `pc + 0x1c8` `pc + 0x1e0`
   `\t s. read R7 s = word_add tp (word(128 * (t + 1))) /\ read R8 s = word(k - 8 * (t + 1)) /\
          read events s = APPEND (ENUMERATEL t (\t. (f:num->int32->num->num->aarch32_uarch_event list) k tp t pc)) e /\
          memaccess_inbounds (ENUMERATEL t (\t. f k tp t pc)) [] [tp,16 * k]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[CONJUNCT1 ENUMERATEL; APPEND; memaccess_inbounds_def; ALL];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    NEON_LOOP_STEP_TAC "body" [`k:num`; `tp:int32`; `t:num`; `pc:num`]
      [`8 * (t + 2) < k <=> t + 1 < J - 1`] THEN
    REPEAT CONJ_TAC THEN NEON_OFFSET_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The k = 8n path's frame and its zeroing, 0x190 to the first pass. *)
let NEON_8N_INIT_SAFE = prove
 (`!k J ap n0p sp0 sp tp pc.
   k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   word_and (word_sub sp0 (word(128 + 16 * k))) (word 4294967232) = sp /\
   word_add sp (word 128) = tp /\ aligned 4 n0p /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap tp (16 * k + 32) /\
   nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x190) /\
         read R1 s = ap /\ read R4 s = n0p /\ read R5 s = word k /\ read SP s = sp0 /\
         read events s = e)
    (\s. read PC s = word(pc + 0x200) /\
         read R1 s = word_add ap (word 32) /\
         read R6 s = word_add tp (word 128) /\ read R9 s = word k /\
         read R10 s = word_add sp (word 8) /\ read SP s = sp /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,4 * k; n0p,4] [tp,16 * k])
    (MAYCHANGE [PC; R1; R6; R7; R8; R9; R10; SP] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q15] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,16 * k)])`,
  REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  SUBGOAL_THEN `k < 2 EXP 28 /\ 16 <= k` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 64 (sp:int32)` ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN REWRITE_TAC[NEON_ALIGNED_MASK]; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 64 (tp:int32)` ASSUME_TAC THENL [EXPAND_TAC "tp" THEN NEON_ALIGNED_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (ap:int32) 32` ASSUME_TAC THENL [NEON_NOWRAP_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `J:num`; `tp:int32`; `pc:num`] NEON_8N_ZERO_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `zero:aarch32_uarch_event list` (LABEL_TAC "zero"))] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--14) THEN
  NEON_FIX_TAC `read SP s14 = sp` [MATCH_MP NEON_8N_FRAME (ASSUME `k < 2 EXP 28`)]
    ALL_TAC THEN
  NEON_FIX_TAC `read R7 s14 = word_add tp (word 128)` [MATCH_MP NEON_8N_FRAME (ASSUME `k < 2 EXP 28`)]
    (EXPAND_TAC "tp" THEN CONV_TAC WORD_RULE) THEN
  NEON_FIX_TAC `read R8 s14 = word(k - 8)` []
    (ASM_SIMP_TAC[WORD_SUB_WORD_LE; ARITH_RULE `16 <= k ==> 8 <= k`]) THEN
  REMOVE_THEN "zero" (MP_TAC o SPEC `read events s14`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s15" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (16--21) THEN
  NEON_FIX_TAC `read R6 s21 = word_add tp (word 128)` [] (EXPAND_TAC "tp" THEN CONV_TAC WORD_RULE) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]);;

(* The end of pass i, 0x8b8 to the next pass or, after the last, 0x8f0. Its
   SUBNE needs the exit test decided, so the two cases step apart. *)
let NEON_8N_END_SAFE = prove
 (`!k J np sp tp i pc.
   i < J /\ k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   word_add sp (word 128) = tp /\ aligned 64 tp /\ aarch32_nowrap tp (16 * k + 32) /\
   nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x8b8) /\
         read R3 s = word_add np (word(4 * k)) /\ read R5 s = word k /\
         read R7 s = word_add tp (word(128 * (J - 1))) /\ read R9 s = word(k - 8 * i) /\
         read SP s = sp /\ read events s = e)
    (\s. read PC s = word(if i + 1 < J then pc + 0x200 else pc + 0x8f0) /\
         read R3 s = word_add np (word(if i + 1 < J then 0 else 4 * k)) /\
         read R6 s = word_add tp (word 128) /\ read R9 s = word(k - 8 * (i + 1)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [tp,16 * k + 32] [tp,16 * k])
    (MAYCHANGE [PC; R3; R6; R7; R9] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(tp,16 * k)])`,
  REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  NEON_ADDRS_TAC 32 32 `tp:int32` [`0`; `32`; `64`; `96`] THEN
  NEON_ADDRS_TAC 32 32 `tp:int32` [`128 * (J - 1)`; `128 * (J - 1) + 32`; `128 * (J - 1) + 64`] THEN
  NEON_ADDRS_TAC 16 16 `tp:int32` [`128 * (J - 1) + 96`] THEN
  SUBGOAL_THEN `val(word(k - 8 * i):int32) = k - 8 * i /\ 8 <= k - 8 * i /\
                (k - 8 * i = 8 <=> ~(i + 1 < J))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN NEON_ARITH_TAC;
      NEON_ARITH_TAC; NEON_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `i + 1 < J` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; CONV_TAC(GEN_ALPHA_CONV `delta2:aarch32_uarch_event list`)] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [1] THEN
  NEON_FIX_TAC `read R6 s1 = tp` [] ALL_TAC THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN NEON_FORGET_TAC THEN
     NEON_NORM2_TAC `R6` THEN NEON_NORM2_TAC `R7` THEN
     (if n = 8 then
        FIRST_ASSUM(fun c -> if concl c = `i + 1 < J` || concl c = `~(i + 1 < J)` then
          AARCH32_CMP_FLAGS_TAC [ASSUME `val(word(k - 8 * i):int32) = k - 8 * i`;
                                 ASSUME `k - 8 * i = 8 <=> ~(i + 1 < J)`; c]
          else failwith "case")
      else ALL_TAC)) (2--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN
  REPEAT CONJ_TAC THEN
  TRY(REWRITE_TAC[NEON_SHL2; WORD_ADD_0] THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(NEON_OFFSET_TAC THEN NO_TAC) THEN
  TRY(CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
      EXISTS_E2_TAC allowed_vars_e THEN NO_TAC) THEN
  NOHW_INBOUNDS_TAC);;

let neon_offs base ds =
  map (fun d -> if d = 0 then base else mk_binop `(+):num->num->num` base (mk_small_numeral d)) ds;;

(* A pass's first eight columns, 0x200 to the inner loop. *)
let NEON_8N_HEAD_SAFE = prove
 (`exists f_events. !e k J ap bp np sp tp i pc.
   i < J /\ k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   word_add sp (word 128) = tp /\ aligned 64 sp /\ aligned 64 tp /\ aligned 4 bp /\
   aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\ aarch32_nowrap np (4 * k) /\
   nonoverlapping (sp,128) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x200) /\
         read R1 s = word_add ap (word 32) /\ read R2 s = word_add bp (word(32 * i)) /\
         read R3 s = np /\ read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
         read R10 s = word_add sp (word 8) /\ read SP s = sp /\ read events s = e)
    (\s. read PC s = word(pc + 0x600) /\
         read R1 s = word_add ap (word 64) /\ read R2 s = word_add bp (word(32 * (i + 1))) /\
         read R3 s = word_add np (word 32) /\ read R6 s = word_add tp (word 240) /\
         read R7 s = tp /\ read R8 s = word(k - 8) /\ read R10 s = word_add sp (word 8) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k ap bp np sp tp i pc /\
           memaccess_inbounds e2 [ap,4 * k; bp,4 * k; np,4 * k; sp,128; tp,16 * k + 32] [sp,128])
    (MAYCHANGE [PC; R1; R2; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,128)])`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  SUBGOAL_THEN `16 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  NEON_ADDRS_TAC 4 4 `bp:int32` (neon_offs `32 * i` [0; 4; 8; 12; 16; 20; 24; 28]) THEN
  NEON_ADDRS_TAC 16 16 `tp:int32` (neon_nums [128; 144; 160; 176; 192; 208; 224]) THEN
  NEON_ADDRS_TAC 8 8 `sp:int32` (`0` :: neon_nums (map (fun v -> 8 + 8 * v) (0--14))) THEN
  SUBGOAL_THEN `aarch32_nowrap (np:int32) 32 /\ aarch32_nowrap (word_add ap (word 32)) 32`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NEON_NOWRAP_ANY_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN NEON_FORGET_TAC THEN
     NEON_NORM2_TAC `R2` THEN NEON_NORM2_TAC `R6` THEN NEON_NORM2_TAC `R10`) (1--254) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE; ARITH_RULE `16 <= k ==> 8 <= k`] THEN
  NEON_BODY_POST2_TAC);;

(* Block i + 1 of a pass's inner loop, before its last: 0x600 back to 0x600. *)
let NEON_8N_IBODY_MID_SAFE = prove
 (`exists f_events. !e k J ap np sp tp i pc.
   i + 2 < J /\ k = 8 * J /\ J <= 1023 /\
   word_add sp (word 128) = tp /\ aligned 64 sp /\ aligned 64 tp /\
   aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x600) /\
         read R1 s = word_add ap (word(32 * (i + 2))) /\
         read R3 s = word_add np (word(32 * (i + 1))) /\ read R5 s = word k /\
         read R6 s = word_add tp (word(16 * (8 * (i + 1) + 7))) /\
         read R7 s = word_add tp (word(128 * i)) /\ read R8 s = word(k - 8 * (i + 1)) /\
         read R10 s = word_add sp (word 8) /\ read SP s = sp /\ read events s = e)
    (\s. read PC s = word(pc + 0x600) /\
         read R1 s = word_add ap (word(32 * (i + 3))) /\
         read R3 s = word_add np (word(32 * (i + 2))) /\
         read R6 s = word_add tp (word(16 * (8 * (i + 2) + 7))) /\
         read R7 s = word_add tp (word(128 * (i + 1))) /\ read R8 s = word(k - 8 * (i + 2)) /\
         read R10 s = word_add sp (word 8) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k ap np sp tp i pc /\
           memaccess_inbounds e2 [ap,4 * k; np,4 * k; sp,128; tp,16 * k + 32] [tp,16 * k])
    (MAYCHANGE [PC; R1; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(tp,16 * k)])`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  SUBGOAL_THEN `val(word(k - 8 * (i + 1)):int32) = k - 8 * (i + 1) /\
                ~(k - 8 * (i + 1) = 8) /\ 8 <= k - 8 * (i + 1)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN NEON_ARITH_TAC;
      NEON_ARITH_TAC; NEON_ARITH_TAC];
    ALL_TAC] THEN
  NEON_ADDRS_TAC 16 16 `tp:int32` (neon_offs `16 * (8 * (i + 1) + 7)` [0; 16; 32; 48; 64; 80; 96; 112]) THEN
  NEON_ADDRS_TAC 16 16 `tp:int32` (neon_offs `128 * i` [0; 16; 32; 48; 64; 80; 96; 112]) THEN
  NEON_ADDRS_TAC 8 8 `sp:int32` (`0` :: neon_nums (map (fun v -> 8 + 8 * v) (0--14))) THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add np (word(32 * (i + 1)))) 32 /\
                aarch32_nowrap (word_add ap (word(32 * (i + 2)))) 32`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NEON_NOWRAP_ANY_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [1] THEN
  AARCH32_CMP_FLAGS_TAC [ASSUME `val(word(k - 8 * (i + 1)):int32) = k - 8 * (i + 1)`;
                         ASSUME `~(k - 8 * (i + 1) = 8)`] THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN NEON_FORGET_TAC THEN
     NEON_NORM2_TAC `R6` THEN NEON_NORM2_TAC `R7` THEN NEON_NORM2_TAC `R10`) (2--174) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN
  NEON_BODY_POST2_TAC);;

(* A pass's last inner block, i + 1 = J - 1: 0x600 to 0x8b8, rewinding a. *)
let NEON_8N_IBODY_LAST_SAFE = prove
 (`exists f_events. !e k J ap np sp tp i pc.
   i + 2 = J /\ k = 8 * J /\ J <= 1023 /\
   word_add sp (word 128) = tp /\ aligned 64 sp /\ aligned 64 tp /\
   aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x600) /\
         read R1 s = word_add ap (word(32 * (i + 2))) /\
         read R3 s = word_add np (word(32 * (i + 1))) /\ read R5 s = word k /\
         read R6 s = word_add tp (word(16 * (8 * (i + 1) + 7))) /\
         read R7 s = word_add tp (word(128 * i)) /\ read R8 s = word(k - 8 * (i + 1)) /\
         read R10 s = word_add sp (word 8) /\ read SP s = sp /\ read events s = e)
    (\s. read PC s = word(pc + 0x8b8) /\
         read R1 s = word_add ap (word 32) /\
         read R3 s = word_add np (word(32 * (i + 2))) /\
         read R6 s = word_add tp (word(16 * (8 * (i + 1) + 7))) /\
         read R7 s = word_add tp (word(128 * (i + 1))) /\ read R8 s = word(k - 8 * (i + 2)) /\
         read R10 s = word_add sp (word 8) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k ap np sp tp i pc /\
           memaccess_inbounds e2 [ap,4 * k; np,4 * k; sp,128; tp,16 * k + 32] [tp,16 * k])
    (MAYCHANGE [PC; R1; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(tp,16 * k)])`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  SUBGOAL_THEN `val(word(k - 8 * (i + 1)):int32) = 8 /\ 8 <= k - 8 * (i + 1) /\
                32 * (i + 2) = 4 * k` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `k - 8 * (i + 1) = 8` SUBST1_TAC THENL [NEON_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
      NEON_ARITH_TAC; NEON_ARITH_TAC];
    ALL_TAC] THEN
  NEON_ADDRS_TAC 16 16 `tp:int32` [`16 * (8 * (i + 1) + 7)`] THEN
  NEON_ADDRS_TAC 16 16 `tp:int32` (neon_offs `128 * i` [0; 16; 32; 48; 64; 80; 96; 112]) THEN
  NEON_ADDRS_TAC 8 8 `sp:int32` (`0` :: neon_nums (map (fun v -> 8 + 8 * v) (0--14))) THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add np (word(32 * (i + 1)))) 32 /\
                aarch32_nowrap (ap:int32) 32`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NEON_NOWRAP_ANY_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [1] THEN
  AARCH32_CMP_FLAGS_TAC [ASSUME `val(word(k - 8 * (i + 1)):int32) = 8`] THEN
  MAP_EVERY (fun n -> AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [n] THEN NEON_FORGET_TAC THEN
     NEON_NORM2_TAC `R6` THEN NEON_NORM2_TAC `R7` THEN NEON_NORM2_TAC `R10` THEN
     (if n = 161 then
        NEON_FIX_TAC (subst [mk_var("s" ^ string_of_int n,`:aarch32state`),`s:aarch32state`]
                        `read R1 s = ap`) [] (CONV_TAC WORD_RULE)
      else ALL_TAC)) (2--174) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB_WORD_LE] THEN
  NEON_BODY_POST2_TAC);;

(* A pass's inner loop over blocks 1 to J - 1, 0x600 to 0x8b8. *)
let NEON_8N_ILOOP_SAFE = prove
 (`!k J ap np sp tp pc.
   k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   word_add sp (word 128) = tp /\ aligned 64 sp /\ aligned 64 tp /\
   aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x600) /\
         read R1 s = word_add ap (word 64) /\ read R3 s = word_add np (word 32) /\
         read R5 s = word k /\ read R6 s = word_add tp (word 240) /\ read R7 s = tp /\
         read R8 s = word(k - 8) /\ read R10 s = word_add sp (word 8) /\ read SP s = sp /\
         read events s = e)
    (\s. read PC s = word(pc + 0x8b8) /\
         read R1 s = word_add ap (word 32) /\ read R3 s = word_add np (word(4 * k)) /\
         read R7 s = word_add tp (word(128 * (J - 1))) /\ read R10 s = word_add sp (word 8) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,4 * k; np,4 * k; sp,128; tp,16 * k + 32] [tp,16 * k])
    (MAYCHANGE [PC; R1; R3; R6; R7; R8; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(tp,16 * k)])`,
  REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  X_CHOOSE_THEN `fm:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "mid") NEON_8N_IBODY_MID_SAFE THEN
  X_CHOOSE_THEN `fl:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "last") NEON_8N_IBODY_LAST_SAFE THEN
  EXISTS_TAC `ENUMERATEL (J - 1) (\i. if i + 2 < J
      then (fm:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np sp tp i pc
      else (fl:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np sp tp i pc)` THEN
  GEN_TAC THEN
  ENSURES_WHILE_UP2_TAC `J - 1` `pc + 0x600` `pc + 0x8b8`
   `\i s. read R1 s = word_add ap (word(32 * (if i + 1 < J then i + 2 else 1))) /\
          read R3 s = word_add np (word(32 * (i + 1))) /\ read R5 s = word k /\
          read R6 s = word_add tp (word(16 * (8 * (if i + 1 < J then i + 1 else i) + 7))) /\
          read R7 s = word_add tp (word(128 * i)) /\ read R8 s = word(k - 8 * (i + 1)) /\
          read R10 s = word_add sp (word 8) /\ read SP s = sp /\
          read events s = APPEND (ENUMERATEL i (\i. if i + 2 < J
            then (fm:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np sp tp i pc
            else (fl:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np sp tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. if i + 2 < J then fm k ap np sp tp i pc
                                                else fl k ap np sp tp i pc))
            [ap,4 * k; np,4 * k; sp,128; tp,16 * k + 32] [tp,16 * k]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `0 + 1 < J` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[CONJUNCT1 ENUMERATEL; APPEND; memaccess_inbounds_def; ALL; WORD_ADD_0];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i + 1 < J` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `i + 2 < J` THENL
     [NEON_LOOP_STEP_TAC "mid" [`k:num`; `J:num`; `ap:int32`; `np:int32`; `sp:int32`;
                                 `tp:int32`; `i:num`; `pc:num`] [`i + 1 < J - 1`];
      NEON_LOOP_STEP_TAC "last" [`k:num`; `J:num`; `ap:int32`; `np:int32`; `sp:int32`;
                                  `tp:int32`; `i:num`; `pc:num`] [`~(i + 1 < J - 1)`]] THEN
    REPEAT CONJ_TAC THEN NEON_OFFSET_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NEON_OFFSET_TAC]);;

(* Pass i of the k = 8n path, 0x200 back to 0x200 or, after the last, on to
   0x8f0. *)
let NEON_8N_PASS_SAFE = prove
 (`!k J ap bp np sp tp i pc.
   i < J /\ k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   word_add sp (word 128) = tp /\ aligned 64 sp /\ aligned 64 tp /\ aligned 4 bp /\
   aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\ aarch32_nowrap np (4 * k) /\
   nonoverlapping (sp,128) (word pc,0xab4) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x200) /\
         read R1 s = word_add ap (word 32) /\ read R2 s = word_add bp (word(32 * i)) /\
         read R3 s = np /\ read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
         read R9 s = word(k - 8 * i) /\ read R10 s = word_add sp (word 8) /\ read SP s = sp /\
         read events s = e)
    (\s. read PC s = word(if i + 1 < J then pc + 0x200 else pc + 0x8f0) /\
         read R1 s = word_add ap (word 32) /\ read R2 s = word_add bp (word(32 * (i + 1))) /\
         read R3 s = word_add np (word(if i + 1 < J then 0 else 4 * k)) /\
         read R6 s = word_add tp (word 128) /\ read R9 s = word(k - 8 * (i + 1)) /\
         read R10 s = word_add sp (word 8) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,4 * k; bp,4 * k; np,4 * k; sp,128; tp,16 * k + 32]
                                  [sp,128; tp,16 * k])
    (MAYCHANGE [PC; R1; R2; R3; R6; R7; R8; R9; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,128); memory :> bytes(tp,16 * k)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f_events_callee_head:num->int32->int32->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "head") NEON_8N_HEAD_SAFE THEN
  MP_TAC(SPECL [`k:num`; `J:num`; `ap:int32`; `np:int32`; `sp:int32`; `tp:int32`; `pc:num`]
    NEON_8N_ILOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `iloop:aarch32_uarch_event list` (LABEL_TAC "iloop"))] THEN
  MP_TAC(SPECL [`k:num`; `J:num`; `np:int32`; `sp:int32`; `tp:int32`; `i:num`; `pc:num`]
    NEON_8N_END_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `endd:aarch32_uarch_event list` (LABEL_TAC "end"))] THEN
  NEON_FLIPK_TAC THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "head" (MP_TAC o SPECL [`read events s0`; `k:num`; `J:num`; `ap:int32`; `bp:int32`;
    `np:int32`; `sp:int32`; `tp:int32`; `i:num`; `pc:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s1" THEN
  NOHW_SUBST_TRACE_TAC THEN
  REMOVE_THEN "iloop" (MP_TAC o SPEC `read events s1`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s2" THEN
  REMOVE_THEN "end" (MP_TAC o SPEC `read events s2`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s3" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]);;

(* The k = 8n path's J passes, 0x200 to 0x8f0. *)
let NEON_8N_OLOOP_SAFE = prove
 (`!k J ap bp np sp tp pc.
   k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   word_add sp (word 128) = tp /\ aligned 64 sp /\ aligned 64 tp /\ aligned 4 bp /\
   aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\ aarch32_nowrap np (4 * k) /\
   nonoverlapping (sp,128) (word pc,0xab4) /\ nonoverlapping (tp,16 * k + 32) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x200) /\
         read R1 s = word_add ap (word 32) /\ read R2 s = bp /\
         read R3 s = np /\ read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
         read R9 s = word k /\ read R10 s = word_add sp (word 8) /\ read SP s = sp /\
         read events s = e)
    (\s. read PC s = word(pc + 0x8f0) /\
         read R3 s = word_add np (word(4 * k)) /\ read R6 s = word_add tp (word 128) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,4 * k; bp,4 * k; np,4 * k; sp,128; tp,16 * k + 32]
                                  [sp,128; tp,16 * k])
    (MAYCHANGE [PC; R1; R2; R3; R6; R7; R8; R9; R10] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,128); memory :> bytes(tp,16 * k)])`,
  REPEAT STRIP_TAC THEN NEON_FLIPK_TAC THEN
  X_CHOOSE_THEN `f:num->num->int32->int32->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "pass") (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] NEON_8N_PASS_SAFE) THEN
  EXISTS_TAC `ENUMERATEL J (\i. (f:num->num->int32->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k J ap bp np sp tp i pc)` THEN
  GEN_TAC THEN
  ENSURES_WHILE_UP2_TAC `J:num` `pc + 0x200` `pc + 0x8f0`
   `\i s. read R1 s = word_add ap (word 32) /\ read R2 s = word_add bp (word(32 * i)) /\
          read R3 s = word_add np (word(if i < J then 0 else 4 * k)) /\
          read R5 s = word k /\ read R6 s = word_add tp (word 128) /\
          read R9 s = word(k - 8 * i) /\ read R10 s = word_add sp (word 8) /\ read SP s = sp /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->num->int32->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k J ap bp np sp tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k J ap bp np sp tp i pc))
            [ap,4 * k; bp,4 * k; np,4 * k; sp,128; tp,16 * k + 32] [sp,128; tp,16 * k]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `0 < J` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[CONJUNCT1 ENUMERATEL; APPEND; memaccess_inbounds_def; ALL; WORD_ADD_0; SUB_0];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    NEON_FIX_TAC `read R3 s0 = np` [] (CONV_TAC WORD_RULE) THEN
    USE_THEN "pass" (MP_TAC o SPECL [`k:num`; `J:num`; `ap:int32`; `bp:int32`; `np:int32`;
      `sp:int32`; `tp:int32`; `i:num`; `pc:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `read events s0`)] THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s1" THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1; APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LT_REFL]]);;

(* The k = 8n path, 0x190 to 0xaa4. *)
let NEON_8N_CORE_SAFE = prove
 (`!k J ap bp np rp n0p sp0 sp tp pc.
   k = 8 * J /\ 2 <= J /\ J <= 1023 /\
   word_and (word_sub sp0 (word(128 + 16 * k))) (word 4294967232) = sp /\
   word_add sp (word 128) = tp /\
   aligned 4 bp /\ aligned 4 np /\ aligned 4 rp /\ aligned 4 n0p /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap rp (4 * k) /\ aarch32_nowrap sp 128 /\ aarch32_nowrap tp (16 * k + 32) /\
   ALL (nonoverlapping (tp,16 * k + 32)) [word pc,0xab4; np,4 * k; rp,4 * k] /\
   nonoverlapping (sp,128) (word pc,0xab4) /\ nonoverlapping (rp,4 * k) (word pc,0xab4)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
         read PC s = word(pc + 0x190) /\
         read R0 s = rp /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read R4 s = n0p /\ read R5 s = word k /\ read SP s = sp0 /\ read events s = e)
    (\s. read PC s = word(pc + 0xaa4) /\ read SP s = tp /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta
           [ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4; sp,128; tp,16 * k + 32]
           [rp,4 * k; sp,128; tp,16 * k])
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; SP] ,,
     MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(sp,128); memory :> bytes(tp,16 * k)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN NEON_FLIPK_TAC THEN
  SUBGOAL_THEN `aligned 64 (sp:int32)` ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN REWRITE_TAC[NEON_ALIGNED_MASK]; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 64 (tp:int32)` ASSUME_TAC THENL [EXPAND_TAC "tp" THEN NEON_ALIGNED_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 32 (sp:int32) /\ aligned 32 (tp:int32)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN NEON_ALIGNED_BASE_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `J:num`; `ap:int32`; `n0p:int32`; `sp0:int32`; `sp:int32`; `tp:int32`;
                `pc:num`] NEON_8N_INIT_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `init:aarch32_uarch_event list` (LABEL_TAC "init"))] THEN
  MP_TAC(SPECL [`k:num`; `J:num`; `ap:int32`; `bp:int32`; `np:int32`; `sp:int32`; `tp:int32`;
                `pc:num`] NEON_8N_OLOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `oloop:aarch32_uarch_event list` (LABEL_TAC "oloop"))] THEN
  MP_TAC(SPECL [`k:num`; `J:num`; `sp:int32`; `tp:int32`; `pc:num`] NEON_TAIL_8N_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN
    `tail:aarch32_uarch_event list` (LABEL_TAC "tail"))] THEN
  MP_TAC(SPECL [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `pc:num`] NEON_FINAL_SAFE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(REWRITE_TAC[DIVIDES_MOD] THEN ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(EXPAND_TAC "k" THEN MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC(REWRITE_RULE[WORD_ADD_0]
          (SPECL [`tp:int32`; `16 * k + 32`; `0`; `16 * k`] NEON_FRAME_NONOVERLAPPING)) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC THEN NO_TAC) THEN
    MATCH_MP_TAC(REWRITE_RULE[WORD_ADD_0]
      (SPECL [`tp:int32`; `16 * k + 32`; `0`; `16 * k`] AARCH32_NOWRAP_OFFSET)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `final:aarch32_uarch_event list` (LABEL_TAC "final"))] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "init" (MP_TAC o SPEC `read events s0`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s1" THEN
  REMOVE_THEN "oloop" (MP_TAC o SPEC `read events s1`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s2" THEN
  REMOVE_THEN "tail" (MP_TAC o SPEC `read events s2`) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s3" THEN
  REMOVE_THEN "final" (MP_TAC o SPEC `read events s3`) THEN
  ASM_REWRITE_TAC[] THEN PURE_REWRITE_TAC[SOME_FLAGS] THEN
  AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s4" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The subroutine's trace.                                                   *)
(* ------------------------------------------------------------------------- *)

(* A stack access, a fixed offset above stk, within the frame below stk. *)
let NEON_CONTAINED_TOP = prove
 (`!(stk:int32) f m d l len.
     word_sub stk (word m) = f /\ m + d + l <= len
     ==> contained_modulo (2 EXP 32) (val(word_add stk (word d)),l) (val f,len)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  MATCH_MP_TAC NOHW_CONTAINED_TOP THEN ASM_REWRITE_TAC[]);;

let NEON_CONTAINED_TOP0 = prove
 (`!(stk:int32) f m l len.
     word_sub stk (word m) = f /\ m + l <= len
     ==> contained_modulo (2 EXP 32) (val stk,l) (val f,len)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  MATCH_MP_TAC NOHW_CONTAINED_TOP0 THEN ASM_REWRITE_TAC[]);;

(* The subroutine's accesses: the core's from its lemma, and the prologue's
   and epilogue's within the frame f = stk - m, at fixed offsets from stk. *)
let NEON_INBOUNDS_TAC (m:term) =
  let top = FIRST [MATCH_MP_TAC NEON_CONTAINED_TOP; MATCH_MP_TAC NEON_CONTAINED_TOP0] THEN
            EXISTS_TAC m THEN ASM_REWRITE_TAC[] THEN ARITH_TAC in
  let contained = FIRST [CONTAINED_TAC; top] in
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
  (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE
   (REWRITE_TAC[memaccess_inbounds_def; ALL; EX; CONTAINED_MODULO_TRIVIAL; DIMINDEX_32] THEN
    REPEAT CONJ_TAC THEN
    REPEAT ((DISJ1_TAC THEN contained) ORELSE DISJ2_TAC ORELSE contained)));;

(* The whole subroutine's trace: its branches and addresses depend only on
   the pointers, k, SP and the return address, and it reads only the
   operands, n0p and the frame, which reaches the two stack arguments, and
   writes only z and the frame. Each path proves its own trace, so the proof
   splits on k = 8 before choosing it. *)
let neon_subroutine_safe_goal =
 `!rp ap bp np n0p k pc stackpointer returnaddress.
     8 divides k /\ 8 <= k /\ k < 8192 /\
     aligned 4 ap /\ aligned 4 bp /\ aligned 4 np /\ aligned 4 rp /\ aligned 4 n0p /\
     aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
     aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
     aarch32_nowrap (word_sub stackpointer (word(16 * k + 288))) (16 * k + 296) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word(16 * k + 288)),16 * k + 296))
         [word pc,0xab4; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4] /\
     nonoverlapping (rp,4 * k) (word pc,0xab4)
     ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) bn_mul8x_mont_neon_mc /\
               read PC s = word pc /\ read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [rp; ap; bp; np] s /\
               read (memory :> bytes32 stackpointer) s = n0p /\
               read (memory :> bytes32 (word_add stackpointer (word 4))) s = word k /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta
                 [ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4;
                  word_sub stackpointer (word(16 * k + 288)),16 * k + 296]
                 [rp,4 * k; word_sub stackpointer (word(16 * k + 288)),16 * k + 288])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(rp,4 * k);
                      memory :> bytes(word_sub stackpointer (word(16 * k + 288)),16 * k + 192);
                      memory :> bytes(word_sub stackpointer (word 96),96)])`;;

(* The prologue, 0x000 to the BHI that picks the path. *)
let NEON_SUB_PRE_TAC : tactic =
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (1--6);;

(* The path's core, from its lemma, then the epilogue, 0xaa4 to the return. *)
let neon_sub_post (m:term) : tactic list =
  [REMOVE_THEN "core" (MP_TAC o SPEC `read events s7`) THEN
     ASM_REWRITE_TAC[] THEN PURE_REWRITE_TAC[SOME_FLAGS] THEN
     AARCH32_BIGSTEP_TAC BN_MUL8X_MONT_NEON_EXEC "s8";
   AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC (9--12);
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN CONJ_TAC;
   CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
     EXISTS_E2_TAC allowed_vars_e;
   NEON_INBOUNDS_TAC m];;

let BN_MUL8X_MONT_NEON_SUBROUTINE_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (neon_subroutine_safe_goal,
  NEON_SEQ_TAC
   (neon_sub_setup @
   [ASM_CASES_TAC `k = 8`;
    (* k = 8. *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `k = 8`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[] o
        CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV ORELSEC NUM_EQ_CONV))) THEN
      CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
      X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mask"))
        (SPEC `word_sub stk (word 128):int32` NEON_MASK_SUB) THEN
      MP_TAC(SPECL
        [`ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `n0p:int32`; `stk:int32`;
         `word_add fr (word(192 - r)):int32`; `pc:num`] NEON_K8_CORE_SAFE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `424` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `424` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        USE_THEN "mask" (fun th -> REWRITE_TAC[th]) THEN EXPAND_TAC "fr" THEN
        SIMP_TAC[WORD_SUB; MATCH_MP (ARITH_RULE `r < 64 ==> r <= 192`) (ASSUME `r < 64`)] THEN
        CONV_TAC WORD_RULE;
        DISCH_THEN(X_CHOOSE_THEN `core:aarch32_uarch_event list` (LABEL_TAC "core"))];
    NEON_SUB_PRE_TAC THEN
      AARCH32_CMP_FLAGS_TAC[ASSUME `val(word 8:int32) = 8`; LE_REFL] THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [7]] @
    neon_sub_post `320` @
   [(* k = 8 J. *)
    SUBGOAL_THEN `?J. 8 * J = k /\ 2 <= J /\ J <= 1023` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `8 divides k` THEN REWRITE_TAC[divides] THEN
        DISCH_THEN(X_CHOOSE_TAC `J:num`) THEN EXISTS_TAC `J:num` THEN NEON_ARITH_TAC;
        ALL_TAC] THEN
      X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mask"))
        (SPEC `word_sub stk (word(128 + 16 * k)):int32` NEON_MASK_SUB) THEN
      MP_TAC(SPECL
        [`k:num`; `J:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `n0p:int32`;
         `stk:int32`; `word_add fr (word(64 - r)):int32`; `word_add fr (word(192 - r)):int32`;
         `pc:num`] NEON_8N_CORE_SAFE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
        TRY(FIRST_ASSUM(ACCEPT_TAC o SYM) THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * k + 296` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC NEON_FRAME_NONOVERLAPPING THEN EXISTS_TAC `16 * k + 296` THEN
            ASM_REWRITE_TAC[] THEN NEON_ARITH_TAC THEN NO_TAC) THEN
        TRY(REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
            NEON_ARITH_TAC THEN NO_TAC) THEN
        USE_THEN "mask" (fun th -> REWRITE_TAC[th]) THEN EXPAND_TAC "fr" THEN
        SIMP_TAC[WORD_SUB; MATCH_MP (ARITH_RULE `r < 64 ==> r <= 64`) (ASSUME `r < 64`)] THEN
        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
        DISCH_THEN(X_CHOOSE_THEN `core:aarch32_uarch_event list` (LABEL_TAC "core"))];
    CONV_TAC(GEN_ALPHA_CONV `delta2:aarch32_uarch_event list`) THEN NEON_SUB_PRE_TAC THEN
      AARCH32_CMP_FLAGS_TAC[ASSUME `val(word k:int32) = k`; ASSUME `8 <= k`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(k = 8)`]) THEN
      SUBGOAL_THEN `&k - &8:int = &(val(word_sub (word k:int32) (word 8)))`
        (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) THENL
       [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SUBGOAL_THEN `k MOD 4294967296 = k` SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN NEON_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[INT_OF_NUM_SUB];
        ALL_TAC] THEN
      AARCH32_STEPS_TAC BN_MUL8X_MONT_NEON_EXEC [7]] @
    neon_sub_post `16 * k + 192`)));;
