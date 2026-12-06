(* SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0 *)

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
   what R' leaves alone carried over to s1. *)
let NEON_SUBLEMMA_TAC : tactic =
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s0:aarch32state` THEN STRIP_TAC;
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

(* The frame's base: 128 bytes below SP, rounded down to 64. *)
let neon_k8_tp = `word_and (word_sub sp (word 128)) (word 4294967232):int32`;;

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
