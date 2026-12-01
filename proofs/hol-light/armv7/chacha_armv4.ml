(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* aws-lc's chacha-armv4, as rind's build emits it.                          *)
(* ========================================================================= *)

(* The A32 code rind's low::arm::chacha_armv4 assembles from aws-lc's
   chacha-armv4: the constants .Lchacha_sigma and .Lchacha_one, which only
   assembler-local labels name, and the routines ChaCha20_ctr32_nohw and
   ChaCha20_ctr32_neon, which reach the constants through an ADR. The NEON
   routine hands a remainder of 128 bytes or fewer to the integer routine's
   loop. So the code these theorems are about is the whole of it, from the
   constants at pc. Each theorem holds for a caller in A32 or T32, so it
   covers every armv7 target.

   CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT: the integer routine, called in
   place on a nonempty buffer, as rind's chacha20_ctr32 calls it, leaves
   the buffer s2n-bignum's RFC 8439 spec, chacha20_encrypt, under the key,
   the 32-bit block counter, which wraps, and the nonce. *)

needs "aarch32/proofs/base.ml";;
needs "common/chacha20poly1305.ml";;

(* admin/prove writes the code's bytes, from the 32 bytes of constants
   before ChaCha20_ctr32_nohw through the end of ChaCha20_ctr32_neon, as
   rind's release build for armv7-unknown-linux-gnueabihf emits them, to
   armv7/chacha_armv4.bin, and the definition fails unless they are these:
   the constants at 0, ChaCha20_ctr32_nohw at 0x20, and
   ChaCha20_ctr32_neon at 0x400. *)
let chacha_armv4_mc = define_assert_word_list "chacha_armv4_mc"
  (term_of_bytes (load_file "armv7/chacha_armv4.bin"))
[
  0x61707865; (* data *)
  0x3320646e; (* data *)
  0x79622d32; (* data *)
  0x6b206574; (* data *)
  0x00000001; (* data *)
  0x00000000; (* data *)
  0x00000000; (* data *)
  0x00000000; (* data *)
  0xe59dc000; (* ldr r12, [sp] *)
  0xe92d4ff7; (* push {r0, r1, r2, r4, r5, r6, r7, r8, r9, r10, r11, lr} *)
  0xe24fe030; (* sub lr, pc, #48 *)
  0xe89c00f0; (* ldm r12, {r4, r5, r6, r7} *)
  0xe24dd040; (* sub sp, sp, #64 *)
  0xe92d00f0; (* push {r4, r5, r6, r7} *)
  0xe8930ff0; (* ldm r3, {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xe89e000f; (* ldm lr, {r0, r1, r2, r3} *)
  0xe92d0ff0; (* push {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xe92d000f; (* push {r0, r1, r2, r3} *)
  0xe58da068; (* str r10, [sp, #0x68] *)
  0xe58db06c; (* str r11, [sp, #0x6c] *)
  0xea000006; (* b 0x70 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe89d03ff; (* ldm sp, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe58db088; (* str r11, [sp, #0x88] *)
  0xe58dc084; (* str r12, [sp, #0x84] *)
  0xe58de080; (* str lr, [sp, #0x80] *)
  0xe59db03c; (* ldr r11, [sp, #0x3c] *)
  0xe59dc030; (* ldr r12, [sp, #0x30] *)
  0xe59da034; (* ldr r10, [sp, #0x34] *)
  0xe59de038; (* ldr lr, [sp, #0x38] *)
  0xe58db07c; (* str r11, [sp, #0x7c] *)
  0xe3a0b00a; (* mov r11, #10 *)
  0xea000000; (* b 0x90 *)
  0xe320f000; (* nop *)
  0xe25bb001; (* subs r11, r11, #1 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe02cc860; (* eor r12, r12, r0, ror #16 *)
  0xe02aa861; (* eor r10, r10, r1, ror #16 *)
  0xe088800c; (* add r8, r8, r12 *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xe0244a68; (* eor r4, r4, r8, ror #20 *)
  0xe0255a69; (* eor r5, r5, r9, ror #20 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe02ccc60; (* eor r12, r12, r0, ror #24 *)
  0xe02aac61; (* eor r10, r10, r1, ror #24 *)
  0xe088800c; (* add r8, r8, r12 *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xe59da07c; (* ldr r10, [sp, #0x7c] *)
  0xe0244ce8; (* eor r4, r4, r8, ror #25 *)
  0xe0255ce9; (* eor r5, r5, r9, ror #25 *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xe59d8068; (* ldr r8, [sp, #0x68] *)
  0xe0822006; (* add r2, r2, r6 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xe59d906c; (* ldr r9, [sp, #0x6c] *)
  0xe0833007; (* add r3, r3, r7 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe02ee862; (* eor lr, lr, r2, ror #16 *)
  0xe02aa863; (* eor r10, r10, r3, ror #16 *)
  0xe088800e; (* add r8, r8, lr *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xe0266a68; (* eor r6, r6, r8, ror #20 *)
  0xe0277a69; (* eor r7, r7, r9, ror #20 *)
  0xe0822006; (* add r2, r2, r6 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xe0833007; (* add r3, r3, r7 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe02eec62; (* eor lr, lr, r2, ror #24 *)
  0xe02aac63; (* eor r10, r10, r3, ror #24 *)
  0xe088800e; (* add r8, r8, lr *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xe0266ce8; (* eor r6, r6, r8, ror #25 *)
  0xe0277ce9; (* eor r7, r7, r9, ror #25 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xe02aa860; (* eor r10, r10, r0, ror #16 *)
  0xe02cc861; (* eor r12, r12, r1, ror #16 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xe089900c; (* add r9, r9, r12 *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xe0255a68; (* eor r5, r5, r8, ror #20 *)
  0xe0266a69; (* eor r6, r6, r9, ror #20 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xe02aac60; (* eor r10, r10, r0, ror #24 *)
  0xe02ccc61; (* eor r12, r12, r1, ror #24 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xe58da07c; (* str r10, [sp, #0x7c] *)
  0xe59da074; (* ldr r10, [sp, #0x74] *)
  0xe089900c; (* add r9, r9, r12 *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xe0255ce8; (* eor r5, r5, r8, ror #25 *)
  0xe0266ce9; (* eor r6, r6, r9, ror #25 *)
  0xe58d8068; (* str r8, [sp, #0x68] *)
  0xe59d8060; (* ldr r8, [sp, #0x60] *)
  0xe0822007; (* add r2, r2, r7 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xe58d906c; (* str r9, [sp, #0x6c] *)
  0xe59d9064; (* ldr r9, [sp, #0x64] *)
  0xe0833004; (* add r3, r3, r4 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xe02aa862; (* eor r10, r10, r2, ror #16 *)
  0xe02ee863; (* eor lr, lr, r3, ror #16 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xe089900e; (* add r9, r9, lr *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xe0277a68; (* eor r7, r7, r8, ror #20 *)
  0xe0244a69; (* eor r4, r4, r9, ror #20 *)
  0xe0822007; (* add r2, r2, r7 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xe0833004; (* add r3, r3, r4 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xe02aac62; (* eor r10, r10, r2, ror #24 *)
  0xe02eec63; (* eor lr, lr, r3, ror #24 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xe089900e; (* add r9, r9, lr *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xe0277ce8; (* eor r7, r7, r8, ror #25 *)
  0xe0244ce9; (* eor r4, r4, r9, ror #25 *)
  0x1affff91; (* bne 0x90 *)
  0xe59db088; (* ldr r11, [sp, #0x88] *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xe58dc070; (* str r12, [sp, #0x70] *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xe58de078; (* str lr, [sp, #0x78] *)
  0xe35b0040; (* cmp r11, #64 *)
  0x328dc000; (* addlo r12, sp, #0 *)
  0x259dc084; (* ldrhs r12, [sp, #0x84] *)
  0x328de000; (* addlo lr, sp, #0 *)
  0x259de080; (* ldrhs lr, [sp, #0x80] *)
  0xe59d8000; (* ldr r8, [sp] *)
  0xe59d9004; (* ldr r9, [sp, #0x4] *)
  0xe59da008; (* ldr r10, [sp, #0x8] *)
  0xe59db00c; (* ldr r11, [sp, #0xc] *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe0811009; (* add r1, r1, r9 *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20200008; (* eorhs r0, r0, r8 *)
  0x20211009; (* eorhs r1, r1, r9 *)
  0xe28d8010; (* add r8, sp, #16 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0x2022200a; (* eorhs r2, r2, r10 *)
  0x2023300b; (* eorhs r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe0855009; (* add r5, r5, r9 *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20244008; (* eorhs r4, r4, r8 *)
  0x20255009; (* eorhs r5, r5, r9 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0x2026600a; (* eorhs r6, r6, r10 *)
  0x2027700b; (* eorhs r7, r7, r11 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe28d0060; (* add r0, sp, #96 *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0xe89000ff; (* ldm r0, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe0811009; (* add r1, r1, r9 *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0x858da068; (* strhi r10, [sp, #0x68] *)
  0x858db06c; (* strhi r11, [sp, #0x6c] *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20200008; (* eorhs r0, r0, r8 *)
  0x20211009; (* eorhs r1, r1, r9 *)
  0xe28d8030; (* add r8, sp, #48 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0x2022200a; (* eorhs r2, r2, r10 *)
  0x2023300b; (* eorhs r3, r3, r11 *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe0855009; (* add r5, r5, r9 *)
  0x82888001; (* addhi r8, r8, #1 *)
  0x858d8030; (* strhi r8, [sp, #0x30] *)
  0x249c8010; (* ldrhs r8, [r12], #16 *)
  0x251c900c; (* ldrhs r9, [r12, #-0xc] *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0x251ca008; (* ldrhs r10, [r12, #-0x8] *)
  0x251cb004; (* ldrhs r11, [r12, #-0x4] *)
  0x20244008; (* eorhs r4, r4, r8 *)
  0x20255009; (* eorhs r5, r5, r9 *)
  0x159d8088; (* ldrne r8, [sp, #0x88] *)
  0x2026600a; (* eorhs r6, r6, r10 *)
  0x2027700b; (* eorhs r7, r7, r11 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0x2248b040; (* subhs r11, r8, #64 *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0x8affff27; (* bhi 0x60 *)
  0x0a000008; (* beq 0x3e8 *)
  0xe59dc084; (* ldr r12, [sp, #0x84] *)
  0xe28d9000; (* add r9, sp, #0 *)
  0xe59de080; (* ldr lr, [sp, #0x80] *)
  0xe4d9a001; (* ldrb r10, [r9], #1 *)
  0xe4dcb001; (* ldrb r11, [r12], #1 *)
  0xe2588001; (* subs r8, r8, #1 *)
  0xe02bb00a; (* eor r11, r11, r10 *)
  0xe4ceb001; (* strb r11, [lr], #1 *)
  0x1afffff9; (* bne 0x3d0 *)
  0xe28dd08c; (* add sp, sp, #140 *)
  0xe8bd8ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, pc} *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe59dc000; (* ldr r12, [sp] *)
  0xe92d4ff7; (* push {r0, r1, r2, r4, r5, r6, r7, r8, r9, r10, r11, lr} *)
  0xe24fee41; (* sub lr, pc, #1040 *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe92d000f; (* push {r0, r1, r2, r3} *)
  0xf423228f; (* vld1.32 {d2, d3, d4, d5}, [r3] *)
  0xe8930ff0; (* ldm r3, {r4, r5, r6, r7, r8, r9, r10, r11} *)
  0xe24dd080; (* sub sp, sp, #128 *)
  0xf42c6a8f; (* vld1.32 {d6, d7}, [r12] *)
  0xe28dc020; (* add r12, sp, #32 *)
  0xe89e000f; (* ldm lr, {r0, r1, r2, r3} *)
  0xf42e0a8d; (* vld1.32 {d0, d1}, [lr]! *)
  0xf46e8a8f; (* vld1.32 {d24, d25}, [lr] *)
  0xf40c428f; (* vst1.32 {d4, d5, d6, d7}, [r12] *)
  0xf40d028f; (* vst1.32 {d0, d1, d2, d3}, [sp] *)
  0xe58da068; (* str r10, [sp, #0x68] *)
  0xe58db06c; (* str r11, [sp, #0x6c] *)
  0xf2e1a538; (* vshl.i32 d26, d24, #0x1 *)
  0xedcd8b10; (* vstr d24, [sp, #64] *)
  0xf2e2c538; (* vshl.i32 d28, d24, #0x2 *)
  0xedcdab12; (* vstr d26, [sp, #72] *)
  0xf2208150; (* vorr q4, q0, q0 *)
  0xedcdcb14; (* vstr d28, [sp, #80] *)
  0xf2600150; (* vorr q8, q0, q0 *)
  0xf222a152; (* vorr q5, q1, q1 *)
  0xf2622152; (* vorr q9, q1, q1 *)
  0xea00000a; (* b 0x498 *)
  0xe320f000; (* nop *)
  0xe89d03ff; (* ldm sp, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe35b0080; (* cmp r11, #128 *)
  0x9a00017c; (* bls 0xa70 *)
  0xf2208150; (* vorr q4, q0, q0 *)
  0xe58db088; (* str r11, [sp, #0x88] *)
  0xf2600150; (* vorr q8, q0, q0 *)
  0xe58dc084; (* str r12, [sp, #0x84] *)
  0xf222a152; (* vorr q5, q1, q1 *)
  0xe58de080; (* str lr, [sp, #0x80] *)
  0xf2622152; (* vorr q9, q1, q1 *)
  0xe59db03c; (* ldr r11, [sp, #0x3c] *)
  0xf226e868; (* vadd.i32 q7, q3, q12 *)
  0xe59dc030; (* ldr r12, [sp, #0x30] *)
  0xf224c154; (* vorr q6, q2, q2 *)
  0xe59da034; (* ldr r10, [sp, #0x34] *)
  0xf2644154; (* vorr q10, q2, q2 *)
  0xe59de038; (* ldr lr, [sp, #0x38] *)
  0xf26e6868; (* vadd.i32 q11, q7, q12 *)
  0xe58db07c; (* str r11, [sp, #0x7c] *)
  0xe3a0b00a; (* mov r11, #10 *)
  0xe28cc003; (* add r12, r12, #3 *)
  0xea000001; (* b 0x4d0 *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe25bb001; (* subs r11, r11, #1 *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf30ee158; (* veor q7, q7, q4 *)
  0xe02cc860; (* eor r12, r12, r0, ror #16 *)
  0xf34661f0; (* veor q11, q11, q8 *)
  0xe02aa861; (* eor r10, r10, r1, ror #16 *)
  0xf3b460c6; (* vrev32.16 q3, q3 *)
  0xe088800c; (* add r8, r8, r12 *)
  0xf3b4e0ce; (* vrev32.16 q7, q7 *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xf3f460e6; (* vrev32.16 q11, q11 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe0244a68; (* eor r4, r4, r8, ror #20 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe0255a69; (* eor r5, r5, r9, ror #20 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe0800004; (* add r0, r0, r4 *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe0811005; (* add r1, r1, r5 *)
  0xf3ac2078; (* vshr.u32 q1, q12, #0x14 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf3aca07a; (* vshr.u32 q5, q13, #0x14 *)
  0xe02ccc60; (* eor r12, r12, r0, ror #24 *)
  0xf3ec207c; (* vshr.u32 q9, q14, #0x14 *)
  0xe02aac61; (* eor r10, r10, r1, ror #24 *)
  0xf3ac2578; (* vsli.32 q1, q12, #0xc *)
  0xe088800c; (* add r8, r8, r12 *)
  0xf3aca57a; (* vsli.32 q5, q13, #0xc *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xf3ec257c; (* vsli.32 q9, q14, #0xc *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe59da07c; (* ldr r10, [sp, #0x7c] *)
  0xf3468150; (* veor q12, q3, q0 *)
  0xe0244ce8; (* eor r4, r4, r8, ror #25 *)
  0xf34ea158; (* veor q13, q7, q4 *)
  0xe0255ce9; (* eor r5, r5, r9, ror #25 *)
  0xf346c1f0; (* veor q14, q11, q8 *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xf3a86078; (* vshr.u32 q3, q12, #0x18 *)
  0xe59d8068; (* ldr r8, [sp, #0x68] *)
  0xf3a8e07a; (* vshr.u32 q7, q13, #0x18 *)
  0xe0822006; (* add r2, r2, r6 *)
  0xf3e8607c; (* vshr.u32 q11, q14, #0x18 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xf3a86578; (* vsli.32 q3, q12, #0x8 *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xf3a8e57a; (* vsli.32 q7, q13, #0x8 *)
  0xe59d906c; (* ldr r9, [sp, #0x6c] *)
  0xf3e8657c; (* vsli.32 q11, q14, #0x8 *)
  0xe0833007; (* add r3, r3, r7 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe02ee862; (* eor lr, lr, r2, ror #16 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe02aa863; (* eor r10, r10, r3, ror #16 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe088800e; (* add r8, r8, lr *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf3a72078; (* vshr.u32 q1, q12, #0x19 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xf3a7a07a; (* vshr.u32 q5, q13, #0x19 *)
  0xe0266a68; (* eor r6, r6, r8, ror #20 *)
  0xf3e7207c; (* vshr.u32 q9, q14, #0x19 *)
  0xe0277a69; (* eor r7, r7, r9, ror #20 *)
  0xf3a72578; (* vsli.32 q1, q12, #0x7 *)
  0xe0822006; (* add r2, r2, r6 *)
  0xf3a7a57a; (* vsli.32 q5, q13, #0x7 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xf3e7257c; (* vsli.32 q9, q14, #0x7 *)
  0xe0833007; (* add r3, r3, r7 *)
  0xf2b44844; (* vext.64 q2, q2, q2, #0x1 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf2bcc84c; (* vext.64 q6, q6, q6, #0x1 *)
  0xe02eec62; (* eor lr, lr, r2, ror #24 *)
  0xf2f448e4; (* vext.64 q10, q10, q10, #0x1 *)
  0xe02aac63; (* eor r10, r10, r3, ror #24 *)
  0xf2b22442; (* vext.32 q1, q1, q1, #0x1 *)
  0xe088800e; (* add r8, r8, lr *)
  0xf2baa44a; (* vext.32 q5, q5, q5, #0x1 *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xf2f224e2; (* vext.32 q9, q9, q9, #0x1 *)
  0xe089900a; (* add r9, r9, r10 *)
  0xf2b66c46; (* vext.32 q3, q3, q3, #0x3 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xf2beec4e; (* vext.32 q7, q7, q7, #0x3 *)
  0xe0266ce8; (* eor r6, r6, r8, ror #25 *)
  0xf2f66ce6; (* vext.32 q11, q11, q11, #0x3 *)
  0xe0277ce9; (* eor r7, r7, r9, ror #25 *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xf3066150; (* veor q3, q3, q0 *)
  0xe1a0c86c; (* ror r12, r12, #16 *)
  0xf30ee158; (* veor q7, q7, q4 *)
  0xe02aa860; (* eor r10, r10, r0, ror #16 *)
  0xf34661f0; (* veor q11, q11, q8 *)
  0xe02cc861; (* eor r12, r12, r1, ror #16 *)
  0xf3b460c6; (* vrev32.16 q3, q3 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf3b4e0ce; (* vrev32.16 q7, q7 *)
  0xe1a05a65; (* ror r5, r5, #20 *)
  0xf3f460e6; (* vrev32.16 q11, q11 *)
  0xe089900c; (* add r9, r9, r12 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a06a66; (* ror r6, r6, #20 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe0255a68; (* eor r5, r5, r8, ror #20 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe0266a69; (* eor r6, r6, r9, ror #20 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe0800005; (* add r0, r0, r5 *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe0811006; (* add r1, r1, r6 *)
  0xf3ac2078; (* vshr.u32 q1, q12, #0x14 *)
  0xe1a0cc6c; (* ror r12, r12, #24 *)
  0xf3aca07a; (* vshr.u32 q5, q13, #0x14 *)
  0xe02aac60; (* eor r10, r10, r0, ror #24 *)
  0xf3ec207c; (* vshr.u32 q9, q14, #0x14 *)
  0xe02ccc61; (* eor r12, r12, r1, ror #24 *)
  0xf3ac2578; (* vsli.32 q1, q12, #0xc *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf3aca57a; (* vsli.32 q5, q13, #0xc *)
  0xe1a05ce5; (* ror r5, r5, #25 *)
  0xf3ec257c; (* vsli.32 q9, q14, #0xc *)
  0xe58da07c; (* str r10, [sp, #0x7c] *)
  0xf2200842; (* vadd.i32 q0, q0, q1 *)
  0xe59da074; (* ldr r10, [sp, #0x74] *)
  0xf228884a; (* vadd.i32 q4, q4, q5 *)
  0xe089900c; (* add r9, r9, r12 *)
  0xf26008e2; (* vadd.i32 q8, q8, q9 *)
  0xe1a06ce6; (* ror r6, r6, #25 *)
  0xf3468150; (* veor q12, q3, q0 *)
  0xe0255ce8; (* eor r5, r5, r8, ror #25 *)
  0xf34ea158; (* veor q13, q7, q4 *)
  0xe0266ce9; (* eor r6, r6, r9, ror #25 *)
  0xf346c1f0; (* veor q14, q11, q8 *)
  0xe58d8068; (* str r8, [sp, #0x68] *)
  0xf3a86078; (* vshr.u32 q3, q12, #0x18 *)
  0xe59d8060; (* ldr r8, [sp, #0x60] *)
  0xf3a8e07a; (* vshr.u32 q7, q13, #0x18 *)
  0xe0822007; (* add r2, r2, r7 *)
  0xf3e8607c; (* vshr.u32 q11, q14, #0x18 *)
  0xe1a0a86a; (* ror r10, r10, #16 *)
  0xf3a86578; (* vsli.32 q3, q12, #0x8 *)
  0xe58d906c; (* str r9, [sp, #0x6c] *)
  0xf3a8e57a; (* vsli.32 q7, q13, #0x8 *)
  0xe59d9064; (* ldr r9, [sp, #0x64] *)
  0xf3e8657c; (* vsli.32 q11, q14, #0x8 *)
  0xe0833004; (* add r3, r3, r4 *)
  0xf2244846; (* vadd.i32 q2, q2, q3 *)
  0xe1a0e86e; (* ror lr, lr, #16 *)
  0xf22cc84e; (* vadd.i32 q6, q6, q7 *)
  0xe02aa862; (* eor r10, r10, r2, ror #16 *)
  0xf26448e6; (* vadd.i32 q10, q10, q11 *)
  0xe02ee863; (* eor lr, lr, r3, ror #16 *)
  0xf3428154; (* veor q12, q1, q2 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf34aa15c; (* veor q13, q5, q6 *)
  0xe1a07a67; (* ror r7, r7, #20 *)
  0xf342c1f4; (* veor q14, q9, q10 *)
  0xe089900e; (* add r9, r9, lr *)
  0xf3a72078; (* vshr.u32 q1, q12, #0x19 *)
  0xe1a04a64; (* ror r4, r4, #20 *)
  0xf3a7a07a; (* vshr.u32 q5, q13, #0x19 *)
  0xe0277a68; (* eor r7, r7, r8, ror #20 *)
  0xf3e7207c; (* vshr.u32 q9, q14, #0x19 *)
  0xe0244a69; (* eor r4, r4, r9, ror #20 *)
  0xf3a72578; (* vsli.32 q1, q12, #0x7 *)
  0xe0822007; (* add r2, r2, r7 *)
  0xf3a7a57a; (* vsli.32 q5, q13, #0x7 *)
  0xe1a0ac6a; (* ror r10, r10, #24 *)
  0xf3e7257c; (* vsli.32 q9, q14, #0x7 *)
  0xe0833004; (* add r3, r3, r4 *)
  0xf2b44844; (* vext.64 q2, q2, q2, #0x1 *)
  0xe1a0ec6e; (* ror lr, lr, #24 *)
  0xf2bcc84c; (* vext.64 q6, q6, q6, #0x1 *)
  0xe02aac62; (* eor r10, r10, r2, ror #24 *)
  0xf2f448e4; (* vext.64 q10, q10, q10, #0x1 *)
  0xe02eec63; (* eor lr, lr, r3, ror #24 *)
  0xf2b22c42; (* vext.32 q1, q1, q1, #0x3 *)
  0xe088800a; (* add r8, r8, r10 *)
  0xf2baac4a; (* vext.32 q5, q5, q5, #0x3 *)
  0xe1a07ce7; (* ror r7, r7, #25 *)
  0xf2f22ce2; (* vext.32 q9, q9, q9, #0x3 *)
  0xe089900e; (* add r9, r9, lr *)
  0xf2b66446; (* vext.32 q3, q3, q3, #0x1 *)
  0xe1a04ce4; (* ror r4, r4, #25 *)
  0xf2bee44e; (* vext.32 q7, q7, q7, #0x1 *)
  0xe0277ce8; (* eor r7, r7, r8, ror #25 *)
  0xf2f664e6; (* vext.32 q11, q11, q11, #0x1 *)
  0xe0244ce9; (* eor r4, r4, r9, ror #25 *)
  0x1affff25; (* bne 0x4d0 *)
  0xe28db020; (* add r11, sp, #32 *)
  0xf46d828f; (* vld1.32 {d24, d25, d26, d27}, [sp] *)
  0xf46bc28f; (* vld1.32 {d28, d29, d30, d31}, [r11] *)
  0xe59db088; (* ldr r11, [sp, #0x88] *)
  0xe58d8060; (* str r8, [sp, #0x60] *)
  0xe58d9064; (* str r9, [sp, #0x64] *)
  0xe58dc070; (* str r12, [sp, #0x70] *)
  0xe58da074; (* str r10, [sp, #0x74] *)
  0xe58de078; (* str lr, [sp, #0x78] *)
  0xe59dc084; (* ldr r12, [sp, #0x84] *)
  0xe59de080; (* ldr lr, [sp, #0x80] *)
  0xf2200868; (* vadd.i32 q0, q0, q12 *)
  0xf2288868; (* vadd.i32 q4, q4, q12 *)
  0xf26008e8; (* vadd.i32 q8, q8, q12 *)
  0xeddd8b10; (* vldr d24, [sp, #64] *)
  0xf222286a; (* vadd.i32 q1, q1, q13 *)
  0xf22aa86a; (* vadd.i32 q5, q5, q13 *)
  0xf26228ea; (* vadd.i32 q9, q9, q13 *)
  0xedddab12; (* vldr d26, [sp, #72] *)
  0xf224486c; (* vadd.i32 q2, q2, q14 *)
  0xf22cc86c; (* vadd.i32 q6, q6, q14 *)
  0xf26448ec; (* vadd.i32 q10, q10, q14 *)
  0xf22ee828; (* vadd.i32 d14, d14, d24 *)
  0xf26668aa; (* vadd.i32 d22, d22, d26 *)
  0xf226686e; (* vadd.i32 q3, q3, q15 *)
  0xf22ee86e; (* vadd.i32 q7, q7, q15 *)
  0xf26668ee; (* vadd.i32 q11, q11, q15 *)
  0xe35b0c01; (* cmp r11, #256 *)
  0x3a000084; (* blo 0xac0 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xe1a0b00d; (* mov r11, sp *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3088178; (* veor q4, q4, q12 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf42b028d; (* vld1.32 {d0, d1, d2, d3}, [r11]! *)
  0xf34991b9; (* veor d25, d25, d25 *)
  0xeddd8b14; (* vldr d24, [sp, #80] *)
  0xf34221fa; (* veor q9, q9, q13 *)
  0xf42b428f; (* vld1.32 {d4, d5, d6, d7}, [r11] *)
  0xf34441fc; (* veor q10, q10, q14 *)
  0xf40e820d; (* vst1.8 {d8, d9, d10, d11}, [lr]! *)
  0xf34661fe; (* veor q11, q11, q15 *)
  0xf40ec20d; (* vst1.8 {d12, d13, d14, d15}, [lr]! *)
  0xf2266828; (* vadd.i32 d6, d6, d24 *)
  0xeddd8b10; (* vldr d24, [sp, #64] *)
  0xe89d0f00; (* ldm sp, {r8, r9, r10, r11} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xf44e020d; (* vst1.8 {d16, d17, d18, d19}, [lr]! *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0xf44e420d; (* vst1.8 {d20, d21, d22, d23}, [lr]! *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0200008; (* eor r0, r0, r8 *)
  0xe28d8010; (* add r8, sp, #16 *)
  0xe0211009; (* eor r1, r1, r9 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0244008; (* eor r4, r4, r8 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe0255009; (* eor r5, r5, r9 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe28d0060; (* add r0, sp, #96 *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0xe89000ff; (* ldm r0, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0x858da068; (* strhi r10, [sp, #0x68] *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0x858db06c; (* strhi r11, [sp, #0x6c] *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0200008; (* eor r0, r0, r8 *)
  0xe28d8030; (* add r8, sp, #48 *)
  0xe0211009; (* eor r1, r1, r9 *)
  0xe48e0010; (* str r0, [lr], #16 *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe50e100c; (* str r1, [lr, #-0xc] *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe50e2008; (* str r2, [lr, #-0x8] *)
  0xe50e3004; (* str r3, [lr, #-0x4] *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe2888004; (* add r8, r8, #4 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe58d8030; (* str r8, [sp, #0x30] *)
  0xe49c8010; (* ldr r8, [r12], #16 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe2844003; (* add r4, r4, #3 *)
  0xe51c900c; (* ldr r9, [r12, #-0xc] *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe51ca008; (* ldr r10, [r12, #-0x8] *)
  0xe51cb004; (* ldr r11, [r12, #-0x4] *)
  0xe0244008; (* eor r4, r4, r8 *)
  0x859d8088; (* ldrhi r8, [sp, #0x88] *)
  0xe0255009; (* eor r5, r5, r9 *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe48e4010; (* str r4, [lr], #16 *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe50e500c; (* str r5, [lr, #-0xc] *)
  0xe248bc01; (* sub r11, r8, #256 *)
  0xe50e6008; (* str r6, [lr, #-0x8] *)
  0xe50e7004; (* str r7, [lr, #-0x4] *)
  0x8afffe80; (* bhi 0x470 *)
  0xea000086; (* b 0xc8c *)
  0xe58db0d8; (* str r11, [sp, #0xd8] *)
  0xe28db090; (* add r11, sp, #144 *)
  0xe58dc0d4; (* str r12, [sp, #0xd4] *)
  0xe58de0d0; (* str lr, [sp, #0xd0] *)
  0xe59dc068; (* ldr r12, [sp, #0x68] *)
  0xe59de06c; (* ldr lr, [sp, #0x6c] *)
  0xec9b8b10; (* vldmia r11, {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe58dc0b8; (* str r12, [sp, #0xb8] *)
  0xe58de0bc; (* str lr, [sp, #0xbc] *)
  0xe59db03c; (* ldr r11, [sp, #0x3c] *)
  0xe59dc030; (* ldr r12, [sp, #0x30] *)
  0xe59da034; (* ldr r10, [sp, #0x34] *)
  0xe59de038; (* ldr lr, [sp, #0x38] *)
  0xe58db0cc; (* str r11, [sp, #0xcc] *)
  0xe28db050; (* add r11, sp, #80 *)
  0xf40b028d; (* vst1.32 {d0, d1, d2, d3}, [r11]! *)
  0xe28dd050; (* add sp, sp, #80 *)
  0xf40b428f; (* vst1.32 {d4, d5, d6, d7}, [r11] *)
  0xe3a0b00a; (* mov r11, #10 *)
  0xeafffd73; (* b 0x90 *)
  0xe35b00c0; (* cmp r11, #192 *)
  0x2a000031; (* bhs 0xb90 *)
  0xe35b0080; (* cmp r11, #128 *)
  0x2a000017; (* bhs 0xb30 *)
  0xe35b0040; (* cmp r11, #64 *)
  0x2a000005; (* bhs 0xaf0 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xf40d020f; (* vst1.8 {d0, d1, d2, d3}, [sp] *)
  0xe28da000; (* add r10, sp, #0 *)
  0xf408420f; (* vst1.8 {d4, d5, d6, d7}, [r8] *)
  0xea000061; (* b 0xc74 *)
  0xe320f000; (* nop *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0x0a00005d; (* beq 0xc8c *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xf40d820f; (* vst1.8 {d8, d9, d10, d11}, [sp] *)
  0xe28da000; (* add r10, sp, #0 *)
  0xf408c20f; (* vst1.8 {d12, d13, d14, d15}, [r8] *)
  0xe24bb040; (* sub r11, r11, #64 *)
  0xea000051; (* b 0xc74 *)
  0xe320f000; (* nop *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3088178; (* veor q4, q4, q12 *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf40e820d; (* vst1.8 {d8, d9, d10, d11}, [lr]! *)
  0xf40ec20d; (* vst1.8 {d12, d13, d14, d15}, [lr]! *)
  0x0a000045; (* beq 0xc8c *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xf44d020f; (* vst1.8 {d16, d17, d18, d19}, [sp] *)
  0xe28da000; (* add r10, sp, #0 *)
  0xf448420f; (* vst1.8 {d20, d21, d22, d23}, [r8] *)
  0xe24bb080; (* sub r11, r11, #128 *)
  0xea000039; (* b 0xc74 *)
  0xe320f000; (* nop *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3000178; (* veor q0, q0, q12 *)
  0xf302217a; (* veor q1, q1, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf304417c; (* veor q2, q2, q14 *)
  0xf306617e; (* veor q3, q3, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf3088178; (* veor q4, q4, q12 *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf46c820d; (* vld1.8 {d24, d25, d26, d27}, [r12]! *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf40e020d; (* vst1.8 {d0, d1, d2, d3}, [lr]! *)
  0xf30ee17e; (* veor q7, q7, q15 *)
  0xf46cc20d; (* vld1.8 {d28, d29, d30, d31}, [r12]! *)
  0xf34001f8; (* veor q8, q8, q12 *)
  0xf40e420d; (* vst1.8 {d4, d5, d6, d7}, [lr]! *)
  0xf34221fa; (* veor q9, q9, q13 *)
  0xf40e820d; (* vst1.8 {d8, d9, d10, d11}, [lr]! *)
  0xf34441fc; (* veor q10, q10, q14 *)
  0xf40ec20d; (* vst1.8 {d12, d13, d14, d15}, [lr]! *)
  0xf34661fe; (* veor q11, q11, q15 *)
  0xf44e020d; (* vst1.8 {d16, d17, d18, d19}, [lr]! *)
  0xf44e420d; (* vst1.8 {d20, d21, d22, d23}, [lr]! *)
  0x0a000025; (* beq 0xc8c *)
  0xe89d0f00; (* ldm sp, {r8, r9, r10, r11} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe28d8010; (* add r8, sp, #16 *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe88d00ff; (* stm sp, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe28d0060; (* add r0, sp, #96 *)
  0xe89000ff; (* ldm r0, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe0800008; (* add r0, r0, r8 *)
  0xe28d8030; (* add r8, sp, #48 *)
  0xe0811009; (* add r1, r1, r9 *)
  0xe082200a; (* add r2, r2, r10 *)
  0xe083300b; (* add r3, r3, r11 *)
  0xe8980f00; (* ldm r8, {r8, r9, r10, r11} *)
  0xe0844008; (* add r4, r4, r8 *)
  0xe28d8020; (* add r8, sp, #32 *)
  0xe0855009; (* add r5, r5, r9 *)
  0xe2844003; (* add r4, r4, #3 *)
  0xe086600a; (* add r6, r6, r10 *)
  0xe087700b; (* add r7, r7, r11 *)
  0xe59db088; (* ldr r11, [sp, #0x88] *)
  0xe88800ff; (* stm r8, {r0, r1, r2, r3, r4, r5, r6, r7} *)
  0xe28da000; (* add r10, sp, #0 *)
  0xe24bb0c0; (* sub r11, r11, #192 *)
  0xe4da8001; (* ldrb r8, [r10], #1 *)
  0xe4dc9001; (* ldrb r9, [r12], #1 *)
  0xe25bb001; (* subs r11, r11, #1 *)
  0xe0288009; (* eor r8, r8, r9 *)
  0xe4ce8001; (* strb r8, [lr], #1 *)
  0x1afffff9; (* bne 0xc74 *)
  0xe28dd090; (* add sp, sp, #144 *)
  0xec9d8b10; (* vldmia sp, {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe28dd04c; (* add sp, sp, #76 *)
  0xe8bd8ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, pc} *)
];;

let CHACHA_EXEC = AARCH32_MK_EXEC_RULE chacha_armv4_mc;;

(* admin/prove writes ChaCha20_ctr32_neon's offset from the constants in
   rind's build to armv7/chacha_armv4.offset, and this fails unless it is
   0x400, the entry the NEON theorems take. *)
let () =
  let offset =
    int_of_string (String.trim (Bytes.to_string
                                 (load_file "armv7/chacha_armv4.offset"))) in
  if offset <> 0x400 then
    failwith ("chacha_armv4: ChaCha20_ctr32_neon is at " ^
              string_of_int offset ^ ", not 0x400");;

(* ------------------------------------------------------------------------- *)
(* One double round, the integer loop's body, 0x90 to 0x244.                 *)
(* ------------------------------------------------------------------------- *)

(* Where the integer loop keeps word k of the state: words 0 to 9 in R0 to
   R9, 12, 13, and 14 in R12, R10, and LR, and 10, 11, and 15 in the stack's
   words 26, 27, and 31. *)
let chacha_loc k =
  if k < 10 then Printf.sprintf "read R%d s" k
  else if k = 10 then "read (memory :> bytes32 (word_add stk (word 104))) s"
  else if k = 11 then "read (memory :> bytes32 (word_add stk (word 108))) s"
  else if k = 12 then "read R12 s" else if k = 13 then "read R10 s"
  else if k = 14 then "read LR s"
  else "read (memory :> bytes32 (word_add stk (word 124))) s";;

let chacha_rows f =
  String.concat " /\\ " (map (fun k -> chacha_loc k ^ " = " ^ f k) (0--15));;

let chacha_xs k = Printf.sprintf "(x%d:int32)" k;;

let chacha_xlist = "[" ^ String.concat "; " (map chacha_xs (0--15)) ^ "]";;

let chacha_els t k = Printf.sprintf "EL %d (%s)" k t;;

(* RFC 8439's rotations as the code computes them: each rotation of an XOR
   as the XOR of the rotations right. *)
let CHACHA_ROT_XOR = prove
 (`!x y:int32.
     word_rol (word_xor x y) 16 = word_xor (word_ror x 16) (word_ror y 16) /\
     word_rol (word_xor x y) 12 = word_xor (word_ror x 20) (word_ror y 20) /\
     word_rol (word_xor x y) 8 = word_xor (word_ror x 24) (word_ror y 24) /\
     word_rol (word_xor x y) 7 = word_xor (word_ror x 25) (word_ror y 25)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN BITBLAST_TAC);;

let CHACHA_DR_GOAL = parse_term (Printf.sprintf
 "!pc stk k %s.
   aligned 4 (stk:int32) /\\
   nonoverlapping (word_add stk (word 96):int32,32) (word pc:int32,0xc9c)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
         read PC s = word(pc + 0x90) /\\ read SP s = stk /\\ read R11 s = k /\\ %s)
    (\\s. read PC s = word(pc + 0x244) /\\ read SP s = stk /\\
         read R11 s = word_sub k (word 1) /\\
         (read ZF s <=> word_sub k (word 1) = word 0) /\\ %s)
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add stk (word 96),32)] ,,
     MAYCHANGE [events])"
  (String.concat " " (map (fun k -> "x" ^ string_of_int k) (0--15)))
  (chacha_rows chacha_xs)
  (chacha_rows (fun k -> chacha_els ("chacha20_double_round " ^ chacha_xlist) k)));;

(* RFC 8439's double round of the words, as the code computes it. *)
let CHACHA_DR_SPEC =
  (REWRITE_CONV[chacha20_double_round] THENC
   REWRITE_CONV[chacha20_quarter_round; CHACHA_ROT_XOR] THENC
   TOP_DEPTH_CONV let_CONV THENC DEPTH_CONV EL_CONV)
  (parse_term ("chacha20_double_round " ^ chacha_xlist));;

let CHACHA_DR = prove
 (CHACHA_DR_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC CHACHA_EXEC (1--109) THEN
  ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[CHACHA_DR_SPEC] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[VAL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The ten double rounds, from the loop's head with R11 = 10 to its exit.    *)
(* ------------------------------------------------------------------------- *)

let CHACHA_ROUNDS_FRAME =
  "MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12; LR] ,,
   MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add stk (word 96),32)] ,,
   MAYCHANGE [events]";;

let CHACHA_ROUNDS_GOAL = parse_term (Printf.sprintf
 "!pc stk (t:int32 list).
   aligned 4 (stk:int32) /\\
   nonoverlapping (word_add stk (word 96):int32,32) (word pc:int32,0xc9c)
   ==> ensures aarch32
    (\\s. aligned_bytes_loaded s (word pc) chacha_armv4_mc /\\
         read PC s = word(pc + 0x90) /\\ read SP s = stk /\\ read R11 s = word 10 /\\ %s)
    (\\s. read PC s = word(pc + 0x248) /\\ read SP s = stk /\\ %s)
    (%s)"
  (chacha_rows (chacha_els "t"))
  (chacha_rows (chacha_els "chacha20_rounds 10 t")) CHACHA_ROUNDS_FRAME);;

let CHACHA_ROUNDS_INV = parse_term (Printf.sprintf
  "\\i s. (read SP s = stk /\\ read R11 s = word (10 - i) /\\ %s) /\\
         (read ZF s <=> i = 10)"
  (chacha_rows (chacha_els "chacha20_rounds i t")));;

let CHACHA_DR_ELS = prove
 (`!l. chacha20_double_round
         [EL 0 l; EL 1 l; EL 2 l; EL 3 l; EL 4 l; EL 5 l; EL 6 l; EL 7 l;
          EL 8 l; EL 9 l; EL 10 l; EL 11 l; EL 12 l; EL 13 l; EL 14 l; EL 15 l] =
       chacha20_double_round (l:int32 list)`,
  GEN_TAC THEN REWRITE_TAC[chacha20_double_round] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let CHACHA_DR_AT i =
  INST (map (fun k -> parse_term (chacha_els ("chacha20_rounds " ^ i ^ " t") k),
                      parse_term (chacha_xs k)) (0--15))
       (SPEC_ALL CHACHA_DR);;

let CHACHA_ROUNDS = prove
 (CHACHA_ROUNDS_GOAL,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `10` `pc + 0x90` `pc + 0x244` CHACHA_ROUNDS_INV THEN
  REWRITE_TAC[ARITH] THEN REPEAT CONJ_TAC THENL
   [(* Into the loop. *)
    REWRITE_TAC[chacha20_rounds; SUB_0] THEN ENSURES_INIT_TAC "s0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* A double round, and the count. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[fst CHACHA_EXEC] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS]
      (SPEC `word (10 - i):int32` (GEN `k:int32` (CHACHA_DR_AT "i")))) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC CHACHA_EXEC "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CHACHA_DR_ELS; GSYM(CONJUNCT2 chacha20_rounds)]) THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[GSYM ADD1] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < 10` THEN SPEC_TAC(`i:num`,`i:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN REWRITE_TAC[];
    (* Back to the head. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];
    (* Out of the loop. *)
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC CHACHA_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* RFC 8439's keystream byte by byte.                                        *)
(* ------------------------------------------------------------------------- *)

let EL_MAP2_LE = prove
 (`!(f:A->B->C) l1 l2 p.
     p < LENGTH l1 /\ LENGTH l1 <= LENGTH l2
     ==> EL p (MAP2 f l1 l2) = f (EL p l1) (EL p l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  X_GEN_TAC `l2:B list` THEN STRUCT_CASES_TAC(ISPEC `l2:B list` list_CASES) THEN
  REWRITE_TAC[LENGTH; LE_SUC; ARITH_RULE `~(SUC n <= 0)`] THEN
  INDUCT_TAC THEN REWRITE_TAC[MAP2_DEF; EL; HD; TL; LT_SUC; LE_SUC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LENGTH_MAP2_LE = prove
 (`!(f:A->B->C) l1 l2. LENGTH (MAP2 f l1 l2) = LENGTH l1`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP2_DEF; LENGTH]);;

let EL_BYTELIST_OF_NUM = prove
 (`!k n r. r < k ==> EL r (bytelist_of_num k n) = word((n DIV 256 EXP r) MOD 256)`,
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT; bytelist_of_num] THEN
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; EXP; DIV_1; LT_SUC] THEN
  ASM_SIMP_TAC[DIV_DIV; MULT_SYM]);;

(* The words of a block before they are serialized. *)
let chacha20_block_words = new_definition
 `chacha20_block_words key counter nonce =
    let s = chacha20_state key counter nonce in
    MAP2 word_add (chacha20_rounds 10 s) s`;;

let EL_ITLIST_WORDS = prove
 (`!ws r. r < 4 * LENGTH ws
          ==> EL r (ITLIST (\w l. APPEND (bytelist_of_num 4 (val(w:int32))) l) ws []) =
              word_subword (EL (r DIV 4) ws) (8 * (r MOD 4),8):byte`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; MULT_CLAUSES; CONJUNCT1 LT; ITLIST] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  REWRITE_TAC[EL_APPEND; LENGTH_BYTELIST_OF_NUM] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EL_BYTELIST_OF_NUM; DIV_LT; MOD_LT; EL; HD] THEN
    REWRITE_TAC[word_subword; EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(MP_TAC o SPEC `r - 4`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `r DIV 4 = SUC((r - 4) DIV 4) /\ r MOD 4 = (r - 4) MOD 4`
     (fun th -> REWRITE_TAC[th; EL; TL]) THEN
    SUBGOAL_THEN `r = (r - 4) + 1 * 4`
     (fun th -> GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; ARITH_EQ] THEN ARITH_TAC]]);;

let LENGTH_CHACHA20_DOUBLE_ROUND = prove
 (`!s. LENGTH (chacha20_double_round s) = 16`,
  GEN_TAC THEN REWRITE_TAC[chacha20_double_round; chacha20_quarter_round] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_CHACHA20_STATE = prove
 (`!key counter nonce. LENGTH (chacha20_state key counter nonce) = 16`,
  REWRITE_TAC[chacha20_state; chacha20_words; LENGTH_APPEND; LENGTH; LENGTH_LIST_OF_SEQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_CHACHA20_BLOCK_WORDS = prove
 (`!key counter nonce. LENGTH (chacha20_block_words key counter nonce) = 16`,
  REWRITE_TAC[chacha20_block_words; LENGTH_MAP2_LE] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[LENGTH_MAP2_LE; ARITH_RULE `10 = SUC 9`; chacha20_rounds;
              LENGTH_CHACHA20_DOUBLE_ROUND]);;

let CHACHA20_BLOCK_WORDS = prove
 (`!key counter nonce.
     chacha20_block key counter nonce =
     ITLIST (\w l. APPEND (bytelist_of_num 4 (val(w:int32))) l)
            (chacha20_block_words key counter nonce) []`,
  REWRITE_TAC[chacha20_block; chacha20_block_words] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

let EL_CHACHA20_BLOCK = prove
 (`!key counter nonce r.
     r < 64 ==> EL r (chacha20_block key counter nonce) =
                word_subword (EL (r DIV 4) (chacha20_block_words key counter nonce))
                             (8 * (r MOD 4),8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CHACHA20_BLOCK_WORDS] THEN
  MATCH_MP_TAC EL_ITLIST_WORDS THEN
  ASM_REWRITE_TAC[LENGTH_CHACHA20_BLOCK_WORDS] THEN ASM_ARITH_TAC);;

let LENGTH_ITLIST_WORDS = prove
 (`!ws. LENGTH (ITLIST (\w l. APPEND (bytelist_of_num 4 (val(w:int32))) l) ws []) =
        4 * LENGTH ws`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; LENGTH; LENGTH_APPEND; LENGTH_BYTELIST_OF_NUM] THEN ARITH_TAC);;

let LENGTH_CHACHA20_BLOCK = prove
 (`!key counter nonce. LENGTH (chacha20_block key counter nonce) = 64`,
  REWRITE_TAC[CHACHA20_BLOCK_WORDS; LENGTH_ITLIST_WORDS; LENGTH_CHACHA20_BLOCK_WORDS] THEN
  ARITH_TAC);;

let LENGTH_CHACHA20_KEYSTREAM = prove
 (`!key counter nonce n. LENGTH (chacha20_keystream key counter nonce n) = 64 * n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[chacha20_keystream; LENGTH; LENGTH_APPEND; LENGTH_CHACHA20_BLOCK] THEN
  ARITH_TAC);;

let EL_CHACHA20_KEYSTREAM = prove
 (`!key counter nonce n p.
     p < 64 * n
     ==> EL p (chacha20_keystream key counter nonce n) =
         EL (p MOD 64) (chacha20_block key (word_add counter (word (p DIV 64))) nonce)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; CONJUNCT1 LT; chacha20_keystream] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  REWRITE_TAC[EL_APPEND; LENGTH_CHACHA20_KEYSTREAM] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `p DIV 64 = n /\ p MOD 64 = p - 64 * n` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_ARITH_TAC);;

(* Byte p of the keystream from block counter on. *)
let chacha20_kbyte = new_definition
 `chacha20_kbyte key counter nonce p =
    word_subword (EL ((p MOD 64) DIV 4)
                     (chacha20_block_words key (word_add counter (word (p DIV 64))) nonce))
                 (8 * (p MOD 4),8):byte`;;

let CHACHA20_ENCRYPT_BYTE = prove
 (`!key counter nonce msg p.
     p < LENGTH msg
     ==> EL p (chacha20_encrypt key counter nonce msg) =
         word_xor (EL p msg) (chacha20_kbyte key counter nonce p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[chacha20_encrypt] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EL_MAP2_LE o lhand o snd) THEN
  REWRITE_TAC[LENGTH_CHACHA20_KEYSTREAM] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[EL_CHACHA20_KEYSTREAM; ARITH_RULE `p < l ==> p < 64 * ((l + 63) DIV 64)`;
               EL_CHACHA20_BLOCK; MOD_LT_EQ; ARITH_EQ; chacha20_kbyte] THEN
  REWRITE_TAC[MOD_MOD; ARITH_RULE `64 = 4 * 16`; GSYM MOD_MOD_EXP_MIN] THEN
  MP_TAC(SPECL [`p:num`; `4`; `16`] MOD_MOD) THEN REWRITE_TAC[ARITH_RULE `4 * 16 = 64`] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Memory as bytes: chacha_bnum f p k is the k bytes f p, ..., f (p + k - 1)  *)
(* read little-endian.                                                       *)
(* ------------------------------------------------------------------------- *)

let chacha_bnum = define
 `(!f p. chacha_bnum (f:num->byte) p 0 = 0) /\
  (!f p k. chacha_bnum f p (SUC k) = val(f p) + 256 * chacha_bnum f (p + 1) k)`;;

let ADD_MULT_EXP_EQ = prove
 (`!e x y x' y'. x < e /\ x' < e
                 ==> (x + e * y = x' + e * y' <=> x = x' /\ y = y')`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x + e * y) MOD e = (x' + e * y') MOD e /\
                (x + e * y) DIV e = (x' + e * y') DIV e` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT; ADD_CLAUSES]);;

let FORALL_LT_SUC_SPLIT = prove
 (`!P m. (!i. i < SUC m ==> P i) <=> P 0 /\ (!i. i < m ==> P(SUC i))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[LT_SUC; LT_0]]);;

let CHACHA_BNUM_BOUND = prove
 (`!k f p. chacha_bnum f p k < 2 EXP (8 * k)`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `(f:num->byte) p` VAL_BOUND) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num->byte`; `p + 1`]) THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `8 * SUC k = 8 * k + 8`; EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `256 * (chacha_bnum (f:num->byte) (p + 1) k + 1) <= 2 EXP (8 * k) * 256`
   MP_TAC THENL [ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
                 ASM_ARITH_TAC]);;

let CHACHA_BNUM_ADD = prove
 (`!k l f p. chacha_bnum f p (k + l) =
             chacha_bnum f p k + 2 EXP (8 * k) * chacha_bnum f (p + k) l`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum; ADD_CLAUSES; MULT_CLAUSES; EXP] THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * SUC k = 8 + 8 * k`; EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(p + 1) + k = SUC(p + k)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING);;

let CHACHA_BNUM_EQ = prove
 (`!k f g p. (!i. i < k ==> f(p + i) = g(p + i))
             ==> chacha_bnum f p k = chacha_bnum g p k`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ADD_CLAUSES; LT_0] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
  ASM_REWRITE_TAC[LT_SUC; ARITH_RULE `(p + 1) + i = p + SUC i`]);;

(* Byte i of the sum. *)
let CHACHA_BNUM_BYTE = prove
 (`!k f p i. i < k
             ==> (chacha_bnum f p k DIV 2 EXP (8 * i)) MOD 256 = val(f(p + i):byte)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE `i < k ==> k = i + SUC(k - i - 1)`)) THEN
  REWRITE_TAC[CHACHA_BNUM_ADD; chacha_bnum] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; CHACHA_BNUM_BOUND; DIV_LT; ADD_CLAUSES] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; GSYM DIMINDEX_8; VAL_BOUND]);;

let CHACHA_BNUM_1 = prove
 (`!f p. chacha_bnum f p 1 = val(f p:byte)`,
  REWRITE_TAC[num_CONV `1`; chacha_bnum; MULT_CLAUSES; ADD_CLAUSES]);;

(* The bytes at a and on are f p and on. *)
let READ_CHACHA_BNUM = prove
 (`!k f p (a:int32) s.
        read (memory :> bytes(a,k)) s = chacha_bnum f p k <=>
        !i. i < k ==> read (memory :> bytes8(word_add a (word i))) s = f(p + i)`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum; CONJUNCT1 LT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC k = 1 + k`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; READ_MEMORY_BYTES_BYTES8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ADD_MULT_EXP_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `read (memory :> bytes8 a) s` VAL_BOUND) THEN
    MP_TAC(ISPEC `(f:num->byte) p` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VAL_EQ; GSYM ADD1; FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `1 + i = SUC i`; ARITH_RULE `(p + 1) + i = SUC(p + i)`] THEN
  REWRITE_TAC[FORALL_LT_SUC_SPLIT; ADD_CLAUSES; WORD_ADD_0]);;

let READ_CHACHA_BNUM_SPLIT = prove
 (`!k l f p (a:int32) s.
        read (memory :> bytes(a,k + l)) s = chacha_bnum f p (k + l) <=>
        read (memory :> bytes(a,k)) s = chacha_bnum f p k /\
        read (memory :> bytes(word_add a (word k),l)) s = chacha_bnum f (p + k) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE; CHACHA_BNUM_ADD] THEN
  MATCH_MP_TAC ADD_MULT_EXP_EQ THEN
  REWRITE_TAC[READ_BYTES_BOUND; CHACHA_BNUM_BOUND]);;

let READ_BYTES32_VAL = prove
 (`!(a:int32) s x. read (memory :> bytes32 a) s = x <=>
                   read (memory :> bytes(a,4)) s = val(x:int32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* A word. *)
let READ_CHACHA_BNUM_4 = prove
 (`!f p (a:int32) s.
        read (memory :> bytes(a,4)) s = chacha_bnum f p 4 <=>
        read (memory :> bytes32 a) s = word(chacha_bnum f p 4)`,
  REWRITE_TAC[READ_BYTES32_VAL] THEN REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT; CHACHA_BNUM_BOUND;
           ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`]);;

let READ_CHACHA_BNUM_WORDS = prove
 (`!m f p (a:int32) s.
        read (memory :> bytes(a,4 * m)) s = chacha_bnum f p (4 * m) <=>
        !q. q < m ==> read (memory :> bytes32(word_add a (word(4 * q)))) s =
                      word(chacha_bnum f (p + 4 * q) 4)`,
  INDUCT_TAC THEN REWRITE_TAC[chacha_bnum; CONJUNCT1 LT; MULT_CLAUSES] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 * m + 4 = 4 + 4 * m`; READ_CHACHA_BNUM_SPLIT] THEN
  ASM_REWRITE_TAC[READ_CHACHA_BNUM_4; FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(p + 4) + 4 * i = p + 4 * SUC i`;
              ARITH_RULE `4 + 4 * i = 4 * SUC i`]);;

(* A 32-bit word is its 4 bytes. *)
let WORD_EQ_BYTES_32 = prove
 (`!x y:int32. (!i. i < 4 ==> word_subword x (8 * i,8):byte = word_subword y (8 * i,8))
               ==> x = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_32] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b DIV 8`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `bit (b MOD 8):byte->bool`) THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `8 * b DIV 8 + b MOD 8 = b /\ b MOD 8 < MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `MIN 8 8 = 8`] THEN MP_TAC(SPECL [`b:num`; `8`] DIVISION) THEN
  ARITH_TAC);;

let WORD_SUBWORD_CHACHA_BNUM = prove
 (`!f p i. i < 4 ==> word_subword (word(chacha_bnum f p 4):int32) (8 * i,8):byte = f(p + i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; CHACHA_BNUM_BOUND; ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`] THEN ASM_SIMP_TAC[CHACHA_BNUM_BYTE; WORD_VAL]);;

let CHACHA_BNUM_XOR = prove
 (`!f g p. word_xor (word(chacha_bnum f p 4)) (word(chacha_bnum g p 4)):int32 =
           word(chacha_bnum (\i. word_xor (f i) (g i)) p 4)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC WORD_EQ_BYTES_32 THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[WORD_SUBWORD_XOR; WORD_SUBWORD_CHACHA_BNUM]);;

(* Keystream word k of block i, as memory holds it. *)
let CHACHA20_KWORD = prove
 (`!key counter nonce i k.
     k < 16
     ==> EL k (chacha20_block_words key (word_add counter (word i)) nonce) =
         word(chacha_bnum (chacha20_kbyte key counter nonce) (64 * i + 4 * k) 4)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WORD_EQ_BYTES_32 THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[WORD_SUBWORD_CHACHA_BNUM; chacha20_kbyte] THEN
  SUBGOAL_THEN `((64 * i + 4 * k) + j) MOD 64 = 4 * k + j` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((64 * i + 4 * k) + j) DIV 64 = i /\ (4 * k + j) DIV 4 = k /\
                ((64 * i + 4 * k) + j) MOD 4 = j` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `4 * k + j` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `j:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `16 * i + k` THEN ASM_ARITH_TAC];
    ASM_REWRITE_TAC[]]);;
