(*
 * Copyright 2017-2026 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
needs "armv7/lib.ml";;
needs "arm/proofs/utils/keccak_spec.ml";;

(* The span starts at the round constants and ends at the wrapper's
   return. Check the wrapper's symbol as well as the bytes. *)
let keccak_f1600_int_mc = define_assert_word_list "keccak_f1600_int_mc"
  (term_of_bytes (load_file "armv7/keccak_f1600_int.bin"))
[
  (* Round constants, little-endian words. *)
  0x00000001; 0x00000000;
  0x00000000; 0x00000089;
  0x00000000; 0x8000008b;
  0x00000000; 0x80008080;
  0x00000001; 0x0000008b;
  0x00000001; 0x00008000;
  0x00000001; 0x80008088;
  0x00000001; 0x80000082;
  0x00000000; 0x0000000b;
  0x00000000; 0x0000000a;
  0x00000001; 0x00008082;
  0x00000000; 0x00008003;
  0x00000001; 0x0000808b;
  0x00000001; 0x8000000b;
  0x00000001; 0x8000008a;
  0x00000001; 0x80000081;
  0x00000000; 0x80000081;
  0x00000000; 0x80000008;
  0x00000000; 0x00000083;
  0x00000000; 0x80008003;
  0x00000001; 0x80008088;
  0x00000000; 0x80000088;
  0x00000001; 0x00008000;
  0x00000000; 0x80008082;

  (* Permutation. *)
  0xe28d90b0; (* add r9, sp, #176 *)
  0xe28dc000; (* add r12, sp, #0 *)
  0xe28da028; (* add r10, sp, #40 *)
  0xe89903f0; (* ldm r9, {r4, r5, r6, r7, r8, r9} *)
  0xe58de1b8; (* str lr, [sp, #0x1b8] *)
  0xe02bb00b; (* eor r11, r11, r11 *)
  0xe58db1bc; (* str r11, [sp, #0x1bc] *)
  0xeaffffff; (* b 0xe0 *)
  0xe89c000f; (* ldm r12, {r0, r1, r2, r3} *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe28da038; (* add r10, sp, #56 *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe024400a; (* eor r4, r4, r10 *)
  0xe28da048; (* add r10, sp, #72 *)
  0xe025500b; (* eor r5, r5, r11 *)
  0xe026600c; (* eor r6, r6, r12 *)
  0xe027700e; (* eor r7, r7, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe028800a; (* eor r8, r8, r10 *)
  0xe28da058; (* add r10, sp, #88 *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe020000c; (* eor r0, r0, r12 *)
  0xe021100e; (* eor r1, r1, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe28da068; (* add r10, sp, #104 *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe024400c; (* eor r4, r4, r12 *)
  0xe025500e; (* eor r5, r5, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe28da078; (* add r10, sp, #120 *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe28da088; (* add r10, sp, #136 *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe024400a; (* eor r4, r4, r10 *)
  0xe28da098; (* add r10, sp, #152 *)
  0xe025500b; (* eor r5, r5, r11 *)
  0xe026600c; (* eor r6, r6, r12 *)
  0xe027700e; (* eor r7, r7, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe028800a; (* eor r8, r8, r10 *)
  0xe59da0a8; (* ldr r10, [sp, #0xa8] *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe59db0ac; (* ldr r11, [sp, #0xac] *)
  0xe020000c; (* eor r0, r0, r12 *)
  0xe59dc010; (* ldr r12, [sp, #0x10] *)
  0xe021100e; (* eor r1, r1, lr *)
  0xe59de014; (* ldr lr, [sp, #0x14] *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe28da018; (* add r10, sp, #24 *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe024400c; (* eor r4, r4, r12 *)
  0xe025500e; (* eor r5, r5, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe020afe5; (* eor r10, r0, r5, ror #31 *)
  0xe58da0d0; (* str r10, [sp, #0xd0] *)
  0xe021b004; (* eor r11, r1, r4 *)
  0xe58db0d4; (* str r11, [sp, #0xd4] *)
  0xe026cfe1; (* eor r12, r6, r1, ror #31 *)
  0xe027e000; (* eor lr, r7, r0 *)
  0xe58dc0e8; (* str r12, [sp, #0xe8] *)
  0xe0280fe3; (* eor r0, r8, r3, ror #31 *)
  0xe58de0ec; (* str lr, [sp, #0xec] *)
  0xe0291002; (* eor r1, r9, r2 *)
  0xe58d00c8; (* str r0, [sp, #0xc8] *)
  0xe0222fe7; (* eor r2, r2, r7, ror #31 *)
  0xe59d7090; (* ldr r7, [sp, #0x90] *)
  0xe0233006; (* eor r3, r3, r6 *)
  0xe58d10cc; (* str r1, [sp, #0xcc] *)
  0xe59d6094; (* ldr r6, [sp, #0x94] *)
  0xe58d20d8; (* str r2, [sp, #0xd8] *)
  0xe0244fe9; (* eor r4, r4, r9, ror #31 *)
  0xe58d30dc; (* str r3, [sp, #0xdc] *)
  0xe0255008; (* eor r5, r5, r8 *)
  0xe59d80c0; (* ldr r8, [sp, #0xc0] *)
  0xe59d90c4; (* ldr r9, [sp, #0xc4] *)
  0xe58d40e0; (* str r4, [sp, #0xe0] *)
  0xe0277004; (* eor r7, r7, r4 *)
  0xe58d50e4; (* str r5, [sp, #0xe4] *)
  0xe0266005; (* eor r6, r6, r5 *)
  0xe59d4000; (* ldr r4, [sp] *)
  0xe59d5004; (* ldr r5, [sp, #0x4] *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe59dc060; (* ldr r12, [sp, #0x60] *)
  0xe0200004; (* eor r0, r0, r4 *)
  0xe59de064; (* ldr lr, [sp, #0x64] *)
  0xe0211005; (* eor r1, r1, r5 *)
  0xe02cc002; (* eor r12, r12, r2 *)
  0xe59d2030; (* ldr r2, [sp, #0x30] *)
  0xe02ee003; (* eor lr, lr, r3 *)
  0xe59d3034; (* ldr r3, [sp, #0x34] *)
  0xe1a055ec; (* ror r5, r12, #11 *)
  0xe59dc1bc; (* ldr r12, [sp, #0x1bc] *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe24fafa1; (* sub r10, pc, #644 *)
  0xe1a0456e; (* ror r4, lr, #10 *)
  0xe08ae00c; (* add lr, r10, r12 *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe89e0c00; (* ldm lr, {r10, r11} *)
  0xe1c4c562; (* bic r12, r4, r2, ror #10 *)
  0xe1c5e563; (* bic lr, r5, r3, ror #10 *)
  0xe1a02562; (* ror r2, r2, #10 *)
  0xe1a03563; (* ror r3, r3, #10 *)
  0xe02cc000; (* eor r12, r12, r0 *)
  0xe02ee001; (* eor lr, lr, r1 *)
  0xe02aa00c; (* eor r10, r10, r12 *)
  0xe02bb00e; (* eor r11, r11, lr *)
  0xe58da0f0; (* str r10, [sp, #0xf0] *)
  0xe1c6c5e4; (* bic r12, r6, r4, ror #11 *)
  0xe58db0f4; (* str r11, [sp, #0xf4] *)
  0xe1c7e565; (* bic lr, r7, r5, ror #10 *)
  0xe1c8ae66; (* bic r10, r8, r6, ror #28 *)
  0xe1c9bee7; (* bic r11, r9, r7, ror #29 *)
  0xe022caec; (* eor r12, r2, r12, ror #21 *)
  0xe58dc0f8; (* str r12, [sp, #0xf8] *)
  0xe023eb6e; (* eor lr, r3, lr, ror #22 *)
  0xe58de0fc; (* str lr, [sp, #0xfc] *)
  0xe024acea; (* eor r10, r4, r10, ror #25 *)
  0xe025bceb; (* eor r11, r5, r11, ror #25 *)
  0xe58da100; (* str r10, [sp, #0x100] *)
  0xe1c0cce8; (* bic r12, r0, r8, ror #25 *)
  0xe58db104; (* str r11, [sp, #0x104] *)
  0xe1c1ece9; (* bic lr, r1, r9, ror #25 *)
  0xe02ccae6; (* eor r12, r12, r6, ror #21 *)
  0xe58dc108; (* str r12, [sp, #0x108] *)
  0xe02eeb67; (* eor lr, lr, r7, ror #22 *)
  0xe58de10c; (* str lr, [sp, #0x10c] *)
  0xe1c2a000; (* bic r10, r2, r0 *)
  0xe28de0e0; (* add lr, sp, #224 *)
  0xe59d0018; (* ldr r0, [sp, #0x18] *)
  0xe1c3b001; (* bic r11, r3, r1 *)
  0xe59d101c; (* ldr r1, [sp, #0x1c] *)
  0xe02aace8; (* eor r10, r10, r8, ror #25 *)
  0xe02bbce9; (* eor r11, r11, r9, ror #25 *)
  0xe58da110; (* str r10, [sp, #0x110] *)
  0xe28d90c8; (* add r9, sp, #200 *)
  0xe58db114; (* str r11, [sp, #0x114] *)
  0xe89e5c00; (* ldm lr, {r10, r11, r12, lr} *)
  0xe89903c0; (* ldm r9, {r6, r7, r8, r9} *)
  0xe59d2048; (* ldr r2, [sp, #0x48] *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe59d304c; (* ldr r3, [sp, #0x4c] *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe59da080; (* ldr r10, [sp, #0x80] *)
  0xe59db084; (* ldr r11, [sp, #0x84] *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe59d4050; (* ldr r4, [sp, #0x50] *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe59d5054; (* ldr r5, [sp, #0x54] *)
  0xe0266004; (* eor r6, r6, r4 *)
  0xe59dc0d8; (* ldr r12, [sp, #0xd8] *)
  0xe0277005; (* eor r7, r7, r5 *)
  0xe59de0dc; (* ldr lr, [sp, #0xdc] *)
  0xe1a05fe6; (* ror r5, r6, #31 *)
  0xe1a04f67; (* ror r4, r7, #30 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d80b0; (* ldr r8, [sp, #0xb0] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d90b4; (* ldr r9, [sp, #0xb4] *)
  0xe1a0756a; (* ror r7, r10, #10 *)
  0xe1a064eb; (* ror r6, r11, #9 *)
  0xe1c4ab62; (* bic r10, r4, r2, ror #22 *)
  0xe1c5bb63; (* bic r11, r5, r3, ror #22 *)
  0xe02cc008; (* eor r12, r12, r8 *)
  0xe02ee009; (* eor lr, lr, r9 *)
  0xe1a0916c; (* ror r9, r12, #2 *)
  0xe1a080ee; (* ror r8, lr, #1 *)
  0xe02aa960; (* eor r10, r10, r0, ror #18 *)
  0xe02bb961; (* eor r11, r11, r1, ror #18 *)
  0xe58da118; (* str r10, [sp, #0x118] *)
  0xe1c6c004; (* bic r12, r6, r4 *)
  0xe58db11c; (* str r11, [sp, #0x11c] *)
  0xe1c7e005; (* bic lr, r7, r5 *)
  0xe02ccb62; (* eor r12, r12, r2, ror #22 *)
  0xe58dc120; (* str r12, [sp, #0x120] *)
  0xe02eeb63; (* eor lr, lr, r3, ror #22 *)
  0xe58de124; (* str lr, [sp, #0x124] *)
  0xe1c8a006; (* bic r10, r8, r6 *)
  0xe1c9b007; (* bic r11, r9, r7 *)
  0xe1c0c768; (* bic r12, r0, r8, ror #14 *)
  0xe1c1e769; (* bic lr, r1, r9, ror #14 *)
  0xe02aa004; (* eor r10, r10, r4 *)
  0xe02bb005; (* eor r11, r11, r5 *)
  0xe58da128; (* str r10, [sp, #0x128] *)
  0xe1c22e60; (* bic r2, r2, r0, ror #28 *)
  0xe58db12c; (* str r11, [sp, #0x12c] *)
  0xe026c96c; (* eor r12, r6, r12, ror #18 *)
  0xe1c3be61; (* bic r11, r3, r1, ror #28 *)
  0xe58dc130; (* str r12, [sp, #0x130] *)
  0xe027e96e; (* eor lr, r7, lr, ror #18 *)
  0xe58de134; (* str lr, [sp, #0x134] *)
  0xe28dc0d0; (* add r12, sp, #208 *)
  0xe59d1008; (* ldr r1, [sp, #0x8] *)
  0xe028ab62; (* eor r10, r8, r2, ror #22 *)
  0xe59d000c; (* ldr r0, [sp, #0xc] *)
  0xe029bb6b; (* eor r11, r9, r11, ror #22 *)
  0xe58da138; (* str r10, [sp, #0x138] *)
  0xe58db13c; (* str r11, [sp, #0x13c] *)
  0xe28d90e0; (* add r9, sp, #224 *)
  0xe89c5c00; (* ldm r12, {r10, r11, r12, lr} *)
  0xe59d2038; (* ldr r2, [sp, #0x38] *)
  0xe59d303c; (* ldr r3, [sp, #0x3c] *)
  0xe89903c0; (* ldm r9, {r6, r7, r8, r9} *)
  0xe021100a; (* eor r1, r1, r10 *)
  0xe59d4068; (* ldr r4, [sp, #0x68] *)
  0xe020000b; (* eor r0, r0, r11 *)
  0xe59d506c; (* ldr r5, [sp, #0x6c] *)
  0xe1a00fe0; (* ror r0, r0, #31 *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe59da098; (* ldr r10, [sp, #0x98] *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe59db09c; (* ldr r11, [sp, #0x9c] *)
  0xe59dc0c8; (* ldr r12, [sp, #0xc8] *)
  0xe59de0cc; (* ldr lr, [sp, #0xcc] *)
  0xe0244006; (* eor r4, r4, r6 *)
  0xe0255007; (* eor r5, r5, r7 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d80a0; (* ldr r8, [sp, #0xa0] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d90a4; (* ldr r9, [sp, #0xa4] *)
  0xe1a06e6a; (* ror r6, r10, #28 *)
  0xe1a07e6b; (* ror r7, r11, #28 *)
  0xe02cc008; (* eor r12, r12, r8 *)
  0xe02ee009; (* eor lr, lr, r9 *)
  0xe1a08bec; (* ror r8, r12, #23 *)
  0xe1a09bee; (* ror r9, lr, #23 *)
  0xe1c5a562; (* bic r10, r5, r2, ror #10 *)
  0xe1c4b4e3; (* bic r11, r4, r3, ror #9 *)
  0xe1c6c9e5; (* bic r12, r6, r5, ror #19 *)
  0xe1c7ea64; (* bic lr, r7, r4, ror #20 *)
  0xe020a9ea; (* eor r10, r0, r10, ror #19 *)
  0xe021ba6b; (* eor r11, r1, r11, ror #20 *)
  0xe58da140; (* str r10, [sp, #0x140] *)
  0xe02ccee2; (* eor r12, r12, r2, ror #29 *)
  0xe58db144; (* str r11, [sp, #0x144] *)
  0xe02eeee3; (* eor lr, lr, r3, ror #29 *)
  0xe58dc148; (* str r12, [sp, #0x148] *)
  0xe1c8a006; (* bic r10, r8, r6 *)
  0xe1c9b007; (* bic r11, r9, r7 *)
  0xe58de14c; (* str lr, [sp, #0x14c] *)
  0xe02aa9e5; (* eor r10, r10, r5, ror #19 *)
  0xe02bba64; (* eor r11, r11, r4, ror #20 *)
  0xe58da150; (* str r10, [sp, #0x150] *)
  0xe1c0c008; (* bic r12, r0, r8 *)
  0xe58db154; (* str r11, [sp, #0x154] *)
  0xe1c1e009; (* bic lr, r1, r9 *)
  0xe02cc006; (* eor r12, r12, r6 *)
  0xe02ee007; (* eor lr, lr, r7 *)
  0xe58dc158; (* str r12, [sp, #0x158] *)
  0xe1c2a1e0; (* bic r10, r2, r0, ror #3 *)
  0xe58de15c; (* str lr, [sp, #0x15c] *)
  0xe1c3b1e1; (* bic r11, r3, r1, ror #3 *)
  0xe59d1020; (* ldr r1, [sp, #0x20] *)
  0xe028aeea; (* eor r10, r8, r10, ror #29 *)
  0xe59d0024; (* ldr r0, [sp, #0x24] *)
  0xe029beeb; (* eor r11, r9, r11, ror #29 *)
  0xe58da160; (* str r10, [sp, #0x160] *)
  0xe28d90d0; (* add r9, sp, #208 *)
  0xe58db164; (* str r11, [sp, #0x164] *)
  0xe59da0e8; (* ldr r10, [sp, #0xe8] *)
  0xe59db0ec; (* ldr r11, [sp, #0xec] *)
  0xe59dc0c8; (* ldr r12, [sp, #0xc8] *)
  0xe59de0cc; (* ldr lr, [sp, #0xcc] *)
  0xe89903c0; (* ldm r9, {r6, r7, r8, r9} *)
  0xe021100a; (* eor r1, r1, r10 *)
  0xe59d2028; (* ldr r2, [sp, #0x28] *)
  0xe020000b; (* eor r0, r0, r11 *)
  0xe59d302c; (* ldr r3, [sp, #0x2c] *)
  0xe59d4058; (* ldr r4, [sp, #0x58] *)
  0xe59d505c; (* ldr r5, [sp, #0x5c] *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe59da088; (* ldr r10, [sp, #0x88] *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe59db08c; (* ldr r11, [sp, #0x8c] *)
  0xe59dc0e0; (* ldr r12, [sp, #0xe0] *)
  0xe59de0e4; (* ldr lr, [sp, #0xe4] *)
  0xe0266004; (* eor r6, r6, r4 *)
  0xe0277005; (* eor r7, r7, r5 *)
  0xe1a04de6; (* ror r4, r6, #27 *)
  0xe1a05de7; (* ror r5, r7, #27 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d80b8; (* ldr r8, [sp, #0xb8] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d90bc; (* ldr r9, [sp, #0xbc] *)
  0xe1a07cea; (* ror r7, r10, #25 *)
  0xe1a06c6b; (* ror r6, r11, #24 *)
  0xe02cc008; (* eor r12, r12, r8 *)
  0xe02ee009; (* eor lr, lr, r9 *)
  0xe1a0826c; (* ror r8, r12, #4 *)
  0xe1a0926e; (* ror r9, lr, #4 *)
  0xe1c4a762; (* bic r10, r4, r2, ror #14 *)
  0xe1c5b763; (* bic r11, r5, r3, ror #14 *)
  0xe02aa960; (* eor r10, r10, r0, ror #18 *)
  0xe02bb9e1; (* eor r11, r11, r1, ror #19 *)
  0xe58da168; (* str r10, [sp, #0x168] *)
  0xe1c6c004; (* bic r12, r6, r4 *)
  0xe58db16c; (* str r11, [sp, #0x16c] *)
  0xe1c7e005; (* bic lr, r7, r5 *)
  0xe02cc762; (* eor r12, r12, r2, ror #14 *)
  0xe58dc170; (* str r12, [sp, #0x170] *)
  0xe02ee763; (* eor lr, lr, r3, ror #14 *)
  0xe58de174; (* str lr, [sp, #0x174] *)
  0xe1c8a006; (* bic r10, r8, r6 *)
  0xe1c9b007; (* bic r11, r9, r7 *)
  0xe1c0c768; (* bic r12, r0, r8, ror #14 *)
  0xe1c1e6e9; (* bic lr, r1, r9, ror #13 *)
  0xe02aa004; (* eor r10, r10, r4 *)
  0xe02bb005; (* eor r11, r11, r5 *)
  0xe58da178; (* str r10, [sp, #0x178] *)
  0xe1c22260; (* bic r2, r2, r0, ror #4 *)
  0xe58db17c; (* str r11, [sp, #0x17c] *)
  0xe026c96c; (* eor r12, r6, r12, ror #18 *)
  0xe1c3b2e1; (* bic r11, r3, r1, ror #5 *)
  0xe027e9ee; (* eor lr, r7, lr, ror #19 *)
  0xe58dc180; (* str r12, [sp, #0x180] *)
  0xe58de184; (* str lr, [sp, #0x184] *)
  0xe28de0d8; (* add lr, sp, #216 *)
  0xe59d0010; (* ldr r0, [sp, #0x10] *)
  0xe028a762; (* eor r10, r8, r2, ror #14 *)
  0xe59d1014; (* ldr r1, [sp, #0x14] *)
  0xe029b76b; (* eor r11, r9, r11, ror #14 *)
  0xe58da188; (* str r10, [sp, #0x188] *)
  0xe58db18c; (* str r11, [sp, #0x18c] *)
  0xe89e5c00; (* ldm lr, {r10, r11, r12, lr} *)
  0xe59d2040; (* ldr r2, [sp, #0x40] *)
  0xe59d3044; (* ldr r3, [sp, #0x44] *)
  0xe59d60e8; (* ldr r6, [sp, #0xe8] *)
  0xe59d70ec; (* ldr r7, [sp, #0xec] *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe59d4070; (* ldr r4, [sp, #0x70] *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe59d5074; (* ldr r5, [sp, #0x74] *)
  0xe59d80c8; (* ldr r8, [sp, #0xc8] *)
  0xe59d90cc; (* ldr r9, [sp, #0xcc] *)
  0xe02cc002; (* eor r12, r12, r2 *)
  0xe59da078; (* ldr r10, [sp, #0x78] *)
  0xe02ee003; (* eor lr, lr, r3 *)
  0xe59db07c; (* ldr r11, [sp, #0x7c] *)
  0xe1a032ec; (* ror r3, r12, #5 *)
  0xe59dc0d0; (* ldr r12, [sp, #0xd0] *)
  0xe1a0226e; (* ror r2, lr, #4 *)
  0xe59de0d4; (* ldr lr, [sp, #0xd4] *)
  0xe0266004; (* eor r6, r6, r4 *)
  0xe0277005; (* eor r7, r7, r5 *)
  0xe1a056e6; (* ror r5, r6, #13 *)
  0xe1a04667; (* ror r4, r7, #12 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d80a8; (* ldr r8, [sp, #0xa8] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d90ac; (* ldr r9, [sp, #0xac] *)
  0xe1a0766a; (* ror r7, r10, #12 *)
  0xe1a065eb; (* ror r6, r11, #11 *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe1c4a002; (* bic r10, r4, r2 *)
  0xe1c5b003; (* bic r11, r5, r3 *)
  0xe02aa0e0; (* eor r10, r10, r0, ror #1 *)
  0xe58da190; (* str r10, [sp, #0x190] *)
  0xe02bb0e1; (* eor r11, r11, r1, ror #1 *)
  0xe58db194; (* str r11, [sp, #0x194] *)
  0xe1c6c004; (* bic r12, r6, r4 *)
  0xe1c7e005; (* bic lr, r7, r5 *)
  0xe02cc002; (* eor r12, r12, r2 *)
  0xe02ee003; (* eor lr, lr, r3 *)
  0xe58dc198; (* str r12, [sp, #0x198] *)
  0xe1c8a0e6; (* bic r10, r8, r6, ror #1 *)
  0xe58de19c; (* str lr, [sp, #0x19c] *)
  0xe1c9b0e7; (* bic r11, r9, r7, ror #1 *)
  0xe1c0cf68; (* bic r12, r0, r8, ror #30 *)
  0xe1c1ef69; (* bic lr, r1, r9, ror #30 *)
  0xe0244fea; (* eor r4, r4, r10, ror #31 *)
  0xe58d41a0; (* str r4, [sp, #0x1a0] *)
  0xe0255feb; (* eor r5, r5, r11, ror #31 *)
  0xe58d51a4; (* str r5, [sp, #0x1a4] *)
  0xe02660ec; (* eor r6, r6, r12, ror #1 *)
  0xe02770ee; (* eor r7, r7, lr, ror #1 *)
  0xe58d61a8; (* str r6, [sp, #0x1a8] *)
  0xe1c2a0e0; (* bic r10, r2, r0, ror #1 *)
  0xe58d71ac; (* str r7, [sp, #0x1ac] *)
  0xe1c3b0e1; (* bic r11, r3, r1, ror #1 *)
  0xe28dc0f0; (* add r12, sp, #240 *)
  0xe02a8fe8; (* eor r8, r10, r8, ror #31 *)
  0xe28daf46; (* add r10, sp, #280 *)
  0xe02b9fe9; (* eor r9, r11, r9, ror #31 *)
  0xe58d81b0; (* str r8, [sp, #0x1b0] *)
  0xe58d91b4; (* str r9, [sp, #0x1b4] *)
  0xe89c000f; (* ldm r12, {r0, r1, r2, r3} *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe28daf4a; (* add r10, sp, #296 *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe024400a; (* eor r4, r4, r10 *)
  0xe28daf4e; (* add r10, sp, #312 *)
  0xe025500b; (* eor r5, r5, r11 *)
  0xe026600c; (* eor r6, r6, r12 *)
  0xe027700e; (* eor r7, r7, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe028800a; (* eor r8, r8, r10 *)
  0xe28daf52; (* add r10, sp, #328 *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe020000c; (* eor r0, r0, r12 *)
  0xe021100e; (* eor r1, r1, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe28daf56; (* add r10, sp, #344 *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe024400c; (* eor r4, r4, r12 *)
  0xe025500e; (* eor r5, r5, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe28daf5a; (* add r10, sp, #360 *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe28daf5e; (* add r10, sp, #376 *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe024400a; (* eor r4, r4, r10 *)
  0xe28daf62; (* add r10, sp, #392 *)
  0xe025500b; (* eor r5, r5, r11 *)
  0xe026600c; (* eor r6, r6, r12 *)
  0xe027700e; (* eor r7, r7, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe028800a; (* eor r8, r8, r10 *)
  0xe59da198; (* ldr r10, [sp, #0x198] *)
  0xe029900b; (* eor r9, r9, r11 *)
  0xe59db19c; (* ldr r11, [sp, #0x19c] *)
  0xe020000c; (* eor r0, r0, r12 *)
  0xe59dc100; (* ldr r12, [sp, #0x100] *)
  0xe021100e; (* eor r1, r1, lr *)
  0xe59de104; (* ldr lr, [sp, #0x104] *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe28daf42; (* add r10, sp, #264 *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe024400c; (* eor r4, r4, r12 *)
  0xe025500e; (* eor r5, r5, lr *)
  0xe89a5c00; (* ldm r10, {r10, r11, r12, lr} *)
  0xe026600a; (* eor r6, r6, r10 *)
  0xe027700b; (* eor r7, r7, r11 *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe020afe5; (* eor r10, r0, r5, ror #31 *)
  0xe58da0d0; (* str r10, [sp, #0xd0] *)
  0xe021b004; (* eor r11, r1, r4 *)
  0xe58db0d4; (* str r11, [sp, #0xd4] *)
  0xe026cfe1; (* eor r12, r6, r1, ror #31 *)
  0xe027e000; (* eor lr, r7, r0 *)
  0xe58dc0e8; (* str r12, [sp, #0xe8] *)
  0xe0280fe3; (* eor r0, r8, r3, ror #31 *)
  0xe58de0ec; (* str lr, [sp, #0xec] *)
  0xe0291002; (* eor r1, r9, r2 *)
  0xe58d00c8; (* str r0, [sp, #0xc8] *)
  0xe0222fe7; (* eor r2, r2, r7, ror #31 *)
  0xe59d7180; (* ldr r7, [sp, #0x180] *)
  0xe0233006; (* eor r3, r3, r6 *)
  0xe58d10cc; (* str r1, [sp, #0xcc] *)
  0xe59d6184; (* ldr r6, [sp, #0x184] *)
  0xe58d20d8; (* str r2, [sp, #0xd8] *)
  0xe0244fe9; (* eor r4, r4, r9, ror #31 *)
  0xe58d30dc; (* str r3, [sp, #0xdc] *)
  0xe0255008; (* eor r5, r5, r8 *)
  0xe59d81b0; (* ldr r8, [sp, #0x1b0] *)
  0xe59d91b4; (* ldr r9, [sp, #0x1b4] *)
  0xe58d40e0; (* str r4, [sp, #0xe0] *)
  0xe0277004; (* eor r7, r7, r4 *)
  0xe58d50e4; (* str r5, [sp, #0xe4] *)
  0xe0266005; (* eor r6, r6, r5 *)
  0xe59d40f0; (* ldr r4, [sp, #0xf0] *)
  0xe59d50f4; (* ldr r5, [sp, #0xf4] *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe59dc150; (* ldr r12, [sp, #0x150] *)
  0xe0200004; (* eor r0, r0, r4 *)
  0xe59de154; (* ldr lr, [sp, #0x154] *)
  0xe0211005; (* eor r1, r1, r5 *)
  0xe02cc002; (* eor r12, r12, r2 *)
  0xe59d2120; (* ldr r2, [sp, #0x120] *)
  0xe02ee003; (* eor lr, lr, r3 *)
  0xe59d3124; (* ldr r3, [sp, #0x124] *)
  0xe1a055ec; (* ror r5, r12, #11 *)
  0xe59dc1bc; (* ldr r12, [sp, #0x1bc] *)
  0xe022200a; (* eor r2, r2, r10 *)
  0xe24fae8b; (* sub r10, pc, #2224 *)
  0xe1a0456e; (* ror r4, lr, #10 *)
  0xe08ae00c; (* add lr, r10, r12 *)
  0xe023300b; (* eor r3, r3, r11 *)
  0xe59ea008; (* ldr r10, [lr, #0x8] *)
  0xe28cc010; (* add r12, r12, #16 *)
  0xe59eb00c; (* ldr r11, [lr, #0xc] *)
  0xe35c00c0; (* cmp r12, #192 *)
  0xe58dc1bc; (* str r12, [sp, #0x1bc] *)
  0xe1c4c562; (* bic r12, r4, r2, ror #10 *)
  0xe1c5e563; (* bic lr, r5, r3, ror #10 *)
  0xe1a02562; (* ror r2, r2, #10 *)
  0xe1a03563; (* ror r3, r3, #10 *)
  0xe02cc000; (* eor r12, r12, r0 *)
  0xe02ee001; (* eor lr, lr, r1 *)
  0xe02aa00c; (* eor r10, r10, r12 *)
  0xe02bb00e; (* eor r11, r11, lr *)
  0xe58da000; (* str r10, [sp] *)
  0xe1c6c5e4; (* bic r12, r6, r4, ror #11 *)
  0xe58db004; (* str r11, [sp, #0x4] *)
  0xe1c7e565; (* bic lr, r7, r5, ror #10 *)
  0xe1c8ae66; (* bic r10, r8, r6, ror #28 *)
  0xe1c9bee7; (* bic r11, r9, r7, ror #29 *)
  0xe022caec; (* eor r12, r2, r12, ror #21 *)
  0xe58dc008; (* str r12, [sp, #0x8] *)
  0xe023eb6e; (* eor lr, r3, lr, ror #22 *)
  0xe58de00c; (* str lr, [sp, #0xc] *)
  0xe024acea; (* eor r10, r4, r10, ror #25 *)
  0xe025bceb; (* eor r11, r5, r11, ror #25 *)
  0xe58da010; (* str r10, [sp, #0x10] *)
  0xe1c0cce8; (* bic r12, r0, r8, ror #25 *)
  0xe58db014; (* str r11, [sp, #0x14] *)
  0xe1c1ece9; (* bic lr, r1, r9, ror #25 *)
  0xe02ccae6; (* eor r12, r12, r6, ror #21 *)
  0xe58dc018; (* str r12, [sp, #0x18] *)
  0xe02eeb67; (* eor lr, lr, r7, ror #22 *)
  0xe58de01c; (* str lr, [sp, #0x1c] *)
  0xe1c2a000; (* bic r10, r2, r0 *)
  0xe28de0e0; (* add lr, sp, #224 *)
  0xe59d0108; (* ldr r0, [sp, #0x108] *)
  0xe1c3b001; (* bic r11, r3, r1 *)
  0xe59d110c; (* ldr r1, [sp, #0x10c] *)
  0xe02aace8; (* eor r10, r10, r8, ror #25 *)
  0xe02bbce9; (* eor r11, r11, r9, ror #25 *)
  0xe58da020; (* str r10, [sp, #0x20] *)
  0xe28d90c8; (* add r9, sp, #200 *)
  0xe58db024; (* str r11, [sp, #0x24] *)
  0xe89e5c00; (* ldm lr, {r10, r11, r12, lr} *)
  0xe89903c0; (* ldm r9, {r6, r7, r8, r9} *)
  0xe59d2138; (* ldr r2, [sp, #0x138] *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe59d313c; (* ldr r3, [sp, #0x13c] *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe59da170; (* ldr r10, [sp, #0x170] *)
  0xe59db174; (* ldr r11, [sp, #0x174] *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe59d4140; (* ldr r4, [sp, #0x140] *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe59d5144; (* ldr r5, [sp, #0x144] *)
  0xe0266004; (* eor r6, r6, r4 *)
  0xe59dc0d8; (* ldr r12, [sp, #0xd8] *)
  0xe0277005; (* eor r7, r7, r5 *)
  0xe59de0dc; (* ldr lr, [sp, #0xdc] *)
  0xe1a05fe6; (* ror r5, r6, #31 *)
  0xe1a04f67; (* ror r4, r7, #30 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d81a0; (* ldr r8, [sp, #0x1a0] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d91a4; (* ldr r9, [sp, #0x1a4] *)
  0xe1a0756a; (* ror r7, r10, #10 *)
  0xe1a064eb; (* ror r6, r11, #9 *)
  0xe1c4ab62; (* bic r10, r4, r2, ror #22 *)
  0xe1c5bb63; (* bic r11, r5, r3, ror #22 *)
  0xe02cc008; (* eor r12, r12, r8 *)
  0xe02ee009; (* eor lr, lr, r9 *)
  0xe1a0916c; (* ror r9, r12, #2 *)
  0xe1a080ee; (* ror r8, lr, #1 *)
  0xe02aa960; (* eor r10, r10, r0, ror #18 *)
  0xe02bb961; (* eor r11, r11, r1, ror #18 *)
  0xe58da028; (* str r10, [sp, #0x28] *)
  0xe1c6c004; (* bic r12, r6, r4 *)
  0xe58db02c; (* str r11, [sp, #0x2c] *)
  0xe1c7e005; (* bic lr, r7, r5 *)
  0xe02ccb62; (* eor r12, r12, r2, ror #22 *)
  0xe58dc030; (* str r12, [sp, #0x30] *)
  0xe02eeb63; (* eor lr, lr, r3, ror #22 *)
  0xe58de034; (* str lr, [sp, #0x34] *)
  0xe1c8a006; (* bic r10, r8, r6 *)
  0xe1c9b007; (* bic r11, r9, r7 *)
  0xe1c0c768; (* bic r12, r0, r8, ror #14 *)
  0xe1c1e769; (* bic lr, r1, r9, ror #14 *)
  0xe02aa004; (* eor r10, r10, r4 *)
  0xe02bb005; (* eor r11, r11, r5 *)
  0xe58da038; (* str r10, [sp, #0x38] *)
  0xe1c22e60; (* bic r2, r2, r0, ror #28 *)
  0xe58db03c; (* str r11, [sp, #0x3c] *)
  0xe026c96c; (* eor r12, r6, r12, ror #18 *)
  0xe1c3be61; (* bic r11, r3, r1, ror #28 *)
  0xe58dc040; (* str r12, [sp, #0x40] *)
  0xe027e96e; (* eor lr, r7, lr, ror #18 *)
  0xe58de044; (* str lr, [sp, #0x44] *)
  0xe28dc0d0; (* add r12, sp, #208 *)
  0xe59d10f8; (* ldr r1, [sp, #0xf8] *)
  0xe028ab62; (* eor r10, r8, r2, ror #22 *)
  0xe59d00fc; (* ldr r0, [sp, #0xfc] *)
  0xe029bb6b; (* eor r11, r9, r11, ror #22 *)
  0xe58da048; (* str r10, [sp, #0x48] *)
  0xe58db04c; (* str r11, [sp, #0x4c] *)
  0xe28d90e0; (* add r9, sp, #224 *)
  0xe89c5c00; (* ldm r12, {r10, r11, r12, lr} *)
  0xe59d2128; (* ldr r2, [sp, #0x128] *)
  0xe59d312c; (* ldr r3, [sp, #0x12c] *)
  0xe89903c0; (* ldm r9, {r6, r7, r8, r9} *)
  0xe021100a; (* eor r1, r1, r10 *)
  0xe59d4158; (* ldr r4, [sp, #0x158] *)
  0xe020000b; (* eor r0, r0, r11 *)
  0xe59d515c; (* ldr r5, [sp, #0x15c] *)
  0xe1a00fe0; (* ror r0, r0, #31 *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe59da188; (* ldr r10, [sp, #0x188] *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe59db18c; (* ldr r11, [sp, #0x18c] *)
  0xe59dc0c8; (* ldr r12, [sp, #0xc8] *)
  0xe59de0cc; (* ldr lr, [sp, #0xcc] *)
  0xe0244006; (* eor r4, r4, r6 *)
  0xe0255007; (* eor r5, r5, r7 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d8190; (* ldr r8, [sp, #0x190] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d9194; (* ldr r9, [sp, #0x194] *)
  0xe1a06e6a; (* ror r6, r10, #28 *)
  0xe1a07e6b; (* ror r7, r11, #28 *)
  0xe02cc008; (* eor r12, r12, r8 *)
  0xe02ee009; (* eor lr, lr, r9 *)
  0xe1a08bec; (* ror r8, r12, #23 *)
  0xe1a09bee; (* ror r9, lr, #23 *)
  0xe1c5a562; (* bic r10, r5, r2, ror #10 *)
  0xe1c4b4e3; (* bic r11, r4, r3, ror #9 *)
  0xe1c6c9e5; (* bic r12, r6, r5, ror #19 *)
  0xe1c7ea64; (* bic lr, r7, r4, ror #20 *)
  0xe020a9ea; (* eor r10, r0, r10, ror #19 *)
  0xe021ba6b; (* eor r11, r1, r11, ror #20 *)
  0xe58da050; (* str r10, [sp, #0x50] *)
  0xe02ccee2; (* eor r12, r12, r2, ror #29 *)
  0xe58db054; (* str r11, [sp, #0x54] *)
  0xe02eeee3; (* eor lr, lr, r3, ror #29 *)
  0xe58dc058; (* str r12, [sp, #0x58] *)
  0xe1c8a006; (* bic r10, r8, r6 *)
  0xe1c9b007; (* bic r11, r9, r7 *)
  0xe58de05c; (* str lr, [sp, #0x5c] *)
  0xe02aa9e5; (* eor r10, r10, r5, ror #19 *)
  0xe02bba64; (* eor r11, r11, r4, ror #20 *)
  0xe58da060; (* str r10, [sp, #0x60] *)
  0xe1c0c008; (* bic r12, r0, r8 *)
  0xe58db064; (* str r11, [sp, #0x64] *)
  0xe1c1e009; (* bic lr, r1, r9 *)
  0xe02cc006; (* eor r12, r12, r6 *)
  0xe02ee007; (* eor lr, lr, r7 *)
  0xe58dc068; (* str r12, [sp, #0x68] *)
  0xe1c2a1e0; (* bic r10, r2, r0, ror #3 *)
  0xe58de06c; (* str lr, [sp, #0x6c] *)
  0xe1c3b1e1; (* bic r11, r3, r1, ror #3 *)
  0xe59d1110; (* ldr r1, [sp, #0x110] *)
  0xe028aeea; (* eor r10, r8, r10, ror #29 *)
  0xe59d0114; (* ldr r0, [sp, #0x114] *)
  0xe029beeb; (* eor r11, r9, r11, ror #29 *)
  0xe58da070; (* str r10, [sp, #0x70] *)
  0xe28d90d0; (* add r9, sp, #208 *)
  0xe58db074; (* str r11, [sp, #0x74] *)
  0xe59da0e8; (* ldr r10, [sp, #0xe8] *)
  0xe59db0ec; (* ldr r11, [sp, #0xec] *)
  0xe59dc0c8; (* ldr r12, [sp, #0xc8] *)
  0xe59de0cc; (* ldr lr, [sp, #0xcc] *)
  0xe89903c0; (* ldm r9, {r6, r7, r8, r9} *)
  0xe021100a; (* eor r1, r1, r10 *)
  0xe59d2118; (* ldr r2, [sp, #0x118] *)
  0xe020000b; (* eor r0, r0, r11 *)
  0xe59d311c; (* ldr r3, [sp, #0x11c] *)
  0xe59d4148; (* ldr r4, [sp, #0x148] *)
  0xe59d514c; (* ldr r5, [sp, #0x14c] *)
  0xe022200c; (* eor r2, r2, r12 *)
  0xe59da178; (* ldr r10, [sp, #0x178] *)
  0xe023300e; (* eor r3, r3, lr *)
  0xe59db17c; (* ldr r11, [sp, #0x17c] *)
  0xe59dc0e0; (* ldr r12, [sp, #0xe0] *)
  0xe59de0e4; (* ldr lr, [sp, #0xe4] *)
  0xe0266004; (* eor r6, r6, r4 *)
  0xe0277005; (* eor r7, r7, r5 *)
  0xe1a04de6; (* ror r4, r6, #27 *)
  0xe1a05de7; (* ror r5, r7, #27 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d81a8; (* ldr r8, [sp, #0x1a8] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d91ac; (* ldr r9, [sp, #0x1ac] *)
  0xe1a07cea; (* ror r7, r10, #25 *)
  0xe1a06c6b; (* ror r6, r11, #24 *)
  0xe02cc008; (* eor r12, r12, r8 *)
  0xe02ee009; (* eor lr, lr, r9 *)
  0xe1a0826c; (* ror r8, r12, #4 *)
  0xe1a0926e; (* ror r9, lr, #4 *)
  0xe1c4a762; (* bic r10, r4, r2, ror #14 *)
  0xe1c5b763; (* bic r11, r5, r3, ror #14 *)
  0xe02aa960; (* eor r10, r10, r0, ror #18 *)
  0xe02bb9e1; (* eor r11, r11, r1, ror #19 *)
  0xe58da078; (* str r10, [sp, #0x78] *)
  0xe1c6c004; (* bic r12, r6, r4 *)
  0xe58db07c; (* str r11, [sp, #0x7c] *)
  0xe1c7e005; (* bic lr, r7, r5 *)
  0xe02cc762; (* eor r12, r12, r2, ror #14 *)
  0xe58dc080; (* str r12, [sp, #0x80] *)
  0xe02ee763; (* eor lr, lr, r3, ror #14 *)
  0xe58de084; (* str lr, [sp, #0x84] *)
  0xe1c8a006; (* bic r10, r8, r6 *)
  0xe1c9b007; (* bic r11, r9, r7 *)
  0xe1c0c768; (* bic r12, r0, r8, ror #14 *)
  0xe1c1e6e9; (* bic lr, r1, r9, ror #13 *)
  0xe02aa004; (* eor r10, r10, r4 *)
  0xe02bb005; (* eor r11, r11, r5 *)
  0xe58da088; (* str r10, [sp, #0x88] *)
  0xe1c22260; (* bic r2, r2, r0, ror #4 *)
  0xe58db08c; (* str r11, [sp, #0x8c] *)
  0xe026c96c; (* eor r12, r6, r12, ror #18 *)
  0xe1c3b2e1; (* bic r11, r3, r1, ror #5 *)
  0xe027e9ee; (* eor lr, r7, lr, ror #19 *)
  0xe58dc090; (* str r12, [sp, #0x90] *)
  0xe58de094; (* str lr, [sp, #0x94] *)
  0xe28de0d8; (* add lr, sp, #216 *)
  0xe59d0100; (* ldr r0, [sp, #0x100] *)
  0xe028a762; (* eor r10, r8, r2, ror #14 *)
  0xe59d1104; (* ldr r1, [sp, #0x104] *)
  0xe029b76b; (* eor r11, r9, r11, ror #14 *)
  0xe58da098; (* str r10, [sp, #0x98] *)
  0xe58db09c; (* str r11, [sp, #0x9c] *)
  0xe89e5c00; (* ldm lr, {r10, r11, r12, lr} *)
  0xe59d2130; (* ldr r2, [sp, #0x130] *)
  0xe59d3134; (* ldr r3, [sp, #0x134] *)
  0xe59d60e8; (* ldr r6, [sp, #0xe8] *)
  0xe59d70ec; (* ldr r7, [sp, #0xec] *)
  0xe020000a; (* eor r0, r0, r10 *)
  0xe59d4160; (* ldr r4, [sp, #0x160] *)
  0xe021100b; (* eor r1, r1, r11 *)
  0xe59d5164; (* ldr r5, [sp, #0x164] *)
  0xe59d80c8; (* ldr r8, [sp, #0xc8] *)
  0xe59d90cc; (* ldr r9, [sp, #0xcc] *)
  0xe02cc002; (* eor r12, r12, r2 *)
  0xe59da168; (* ldr r10, [sp, #0x168] *)
  0xe02ee003; (* eor lr, lr, r3 *)
  0xe59db16c; (* ldr r11, [sp, #0x16c] *)
  0xe1a032ec; (* ror r3, r12, #5 *)
  0xe59dc0d0; (* ldr r12, [sp, #0xd0] *)
  0xe1a0226e; (* ror r2, lr, #4 *)
  0xe59de0d4; (* ldr lr, [sp, #0xd4] *)
  0xe0266004; (* eor r6, r6, r4 *)
  0xe0277005; (* eor r7, r7, r5 *)
  0xe1a056e6; (* ror r5, r6, #13 *)
  0xe1a04667; (* ror r4, r7, #12 *)
  0xe02aa008; (* eor r10, r10, r8 *)
  0xe59d8198; (* ldr r8, [sp, #0x198] *)
  0xe02bb009; (* eor r11, r11, r9 *)
  0xe59d919c; (* ldr r9, [sp, #0x19c] *)
  0xe1a0766a; (* ror r7, r10, #12 *)
  0xe1a065eb; (* ror r6, r11, #11 *)
  0xe028800c; (* eor r8, r8, r12 *)
  0xe029900e; (* eor r9, r9, lr *)
  0xe1c4a002; (* bic r10, r4, r2 *)
  0xe1c5b003; (* bic r11, r5, r3 *)
  0xe02aa0e0; (* eor r10, r10, r0, ror #1 *)
  0xe58da0a0; (* str r10, [sp, #0xa0] *)
  0xe02bb0e1; (* eor r11, r11, r1, ror #1 *)
  0xe58db0a4; (* str r11, [sp, #0xa4] *)
  0xe1c6c004; (* bic r12, r6, r4 *)
  0xe1c7e005; (* bic lr, r7, r5 *)
  0xe02cc002; (* eor r12, r12, r2 *)
  0xe02ee003; (* eor lr, lr, r3 *)
  0xe58dc0a8; (* str r12, [sp, #0xa8] *)
  0xe1c8a0e6; (* bic r10, r8, r6, ror #1 *)
  0xe58de0ac; (* str lr, [sp, #0xac] *)
  0xe1c9b0e7; (* bic r11, r9, r7, ror #1 *)
  0xe1c0cf68; (* bic r12, r0, r8, ror #30 *)
  0xe1c1ef69; (* bic lr, r1, r9, ror #30 *)
  0xe0244fea; (* eor r4, r4, r10, ror #31 *)
  0xe58d40b0; (* str r4, [sp, #0xb0] *)
  0xe0255feb; (* eor r5, r5, r11, ror #31 *)
  0xe58d50b4; (* str r5, [sp, #0xb4] *)
  0xe02660ec; (* eor r6, r6, r12, ror #1 *)
  0xe02770ee; (* eor r7, r7, lr, ror #1 *)
  0xe58d60b8; (* str r6, [sp, #0xb8] *)
  0xe1c2a0e0; (* bic r10, r2, r0, ror #1 *)
  0xe58d70bc; (* str r7, [sp, #0xbc] *)
  0xe1c3b0e1; (* bic r11, r3, r1, ror #1 *)
  0xe28dc000; (* add r12, sp, #0 *)
  0xe02a8fe8; (* eor r8, r10, r8, ror #31 *)
  0xe28da028; (* add r10, sp, #40 *)
  0xe02b9fe9; (* eor r9, r11, r9, ror #31 *)
  0xe58d80c0; (* str r8, [sp, #0xc0] *)
  0xe58d90c4; (* str r9, [sp, #0xc4] *)
  0x3afffce4; (* blo 0xe0 *)
  0xe59df1b8; (* ldr pc, [sp, #0x1b8] *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)

  (* Rust-callable wrapper. *)
  0xe92d4ff1; (* push {r0, r4, r5, r6, r7, r8, r9, r10, r11, lr} *)
  0xe24ddf72; (* sub sp, sp, #456 *)
  0xe280a028; (* add r10, r0, #40 *)
  0xe28db028; (* add r11, sp, #40 *)
  0xe89003ff; (* ldm r0, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe88d03ff; (* stm sp, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ba03ff; (* ldm r10!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ab03ff; (* stm r11!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ba03ff; (* ldm r10!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ab03ff; (* stm r11!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ba03ff; (* ldm r10!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ab03ff; (* stm r11!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe89a03ff; (* ldm r10, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe28dc000; (* add r12, sp, #0 *)
  0xe28da028; (* add r10, sp, #40 *)
  0xe88b03ff; (* stm r11, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xebfffcca; (* bl 0xd0 *)
  0xe59db1c8; (* ldr r11, [sp, #0x1c8] *)
  0xe89d03ff; (* ldm sp, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ab03ff; (* stm r11!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ba03ff; (* ldm r10!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ab03ff; (* stm r11!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ba03ff; (* ldm r10!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ab03ff; (* stm r11!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ba03ff; (* ldm r10!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe8ab03ff; (* stm r11!, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe89a03ff; (* ldm r10, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe88b03ff; (* stm r11, {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9} *)
  0xe28ddf73; (* add sp, sp, #460 *)
  0xe8bd8ff0; (* pop {r4, r5, r6, r7, r8, r9, r10, r11, pc} *)
];;

let () =
  let offset = int_of_string (String.trim (Bytes.to_string
    (load_file "armv7/keccak_f1600_int.offset"))) in
  if offset <> 0xd60 then
    failwith "keccak_f1600_int: unexpected wrapper entry offset";;

let KECCAK_F1600_INT_EXEC = AARCH32_MK_EXEC_RULE keccak_f1600_int_mc;;

let keccak_even = define
 `keccak_even (x:int64) : int32 = word_subdeinterleave 2 1 x 0`;;

let keccak_odd = define
 `keccak_odd (x:int64) : int32 = word_subdeinterleave 2 1 x 1`;;

let KECCAK_BIT_EVEN_ODD = prove
 (`(!i x. bit i (keccak_even x) <=> i < 32 /\ bit (2 * i) x) /\
   (!i x. bit i (keccak_odd x) <=> i < 32 /\ bit (2 * i + 1) x)`,
  REWRITE_TAC[keccak_even; keccak_odd; word_subdeinterleave;
              BIT_WORD_OF_BITS; IN_ELIM_THM; DIMINDEX_32; DIV_1; MOD_1;
              MULT_CLAUSES; ADD_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[DIV_1; MOD_1; MULT_CLAUSES; ADD_CLAUSES] THEN
  ASM_ARITH_TAC);;

let KECCAK_SPLIT_LOGIC = prove
 (`(!a b. keccak_even (a ^^ b) = keccak_even a ^^ keccak_even b) /\
   (!a b. keccak_odd (a ^^ b) = keccak_odd a ^^ keccak_odd b) /\
   (!a b. keccak_even (a && b) = keccak_even a && keccak_even b) /\
   (!a b. keccak_odd (a && b) = keccak_odd a && keccak_odd b) /\
   (!x. keccak_even (~~x) = ~~(keccak_even x)) /\
   (!x. keccak_odd (~~x) = ~~(keccak_odd x))`,
  REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_32; DIMINDEX_64; KECCAK_BIT_EVEN_ODD;
              BIT_WORD_XOR; BIT_WORD_AND; BIT_WORD_NOT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY (SUBGOAL_THEN `2 * i + 1 < 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]) THEN
  TRY (SUBGOAL_THEN `2 * i < 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]));;

(* Only the rotation distances that occur in FIPS 202's round are needed.
   For an odd rotation, the destination even word gets the odd word and
   needs one extra bit of rotation. *)
let KECCAK_SPLIT_ROTATE =
  let prove_at k odd =
    let x = `x:int64`
    and m = mk_small_numeral k
    and r = mk_small_numeral ((k + (if odd then 0 else 1)) / 2) in
    let select is_odd = if is_odd then `keccak_odd` else `keccak_even` in
    let rol64 = `word_rol:int64->num->int64`
    and rol32 = `word_rol:int32->num->int32` in
    let lhs = mk_comb(select odd,list_mk_comb(rol64,[x;m]))
    and rhs = list_mk_comb(rol32,[mk_comb(select (odd <> (k mod 2 = 1)),x);r]) in
    prove(mk_forall(x,mk_eq(lhs,rhs)),
      GEN_TAC THEN GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN
      REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC EXPAND_CASES_CONV THEN
      REWRITE_TAC[KECCAK_BIT_EVEN_ODD; BIT_WORD_ROL; DIMINDEX_32; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[KECCAK_BIT_EVEN_ODD] THEN CONV_TAC NUM_REDUCE_CONV) in
  let distances = [0;1;2;3;6;8;10;14;15;18;20;21;25;27;28;36;39;41;43;44;45;55;56;61;62] in
  map (fun k -> CONJ (prove_at k false) (prove_at k true)) distances;;

(* The iota words are in the same layout as the interleaved state. *)
let KECCAK_INT_LITERAL = prove
 (`!i. i < 24 ==> !pc s.
        aligned_bytes_loaded s (word pc) keccak_f1600_int_mc
        ==> read (memory :> bytes32 (word(pc + 8 * i))) s =
              keccak_even (EL i round_constants) /\
            read (memory :> bytes32 (word(pc + 8 * i + 4))) s =
              keccak_odd (EL i round_constants)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; round_constants; keccak_even; keccak_odd; GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_SUBDEINTERLEAVE_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC(map (fun i -> CODE_READ32_RULE keccak_f1600_int_mc (4 * i))
    (0--47)));;

(* The first round writes the second stack buffer, the second round writes
   back to the first. Both keep the last three lanes in registers to seed
   the next round's column parities. *)
let keccak_int_state = define
 `keccak_int_state (p:int32) (A:int64 list) s <=>
    !j. j < 25 ==>
    read (memory :> bytes32 (word_add p (word(8 * j)))) s = keccak_even (EL j A) /\
    read (memory :> bytes32 (word_add p (word(8 * j + 4)))) s = keccak_odd (EL j A)`;;

let keccak_int_tail = define
 `keccak_int_tail (A:int64 list) s <=>
    read R4 s = keccak_even (EL 22 A) /\
    read R5 s = keccak_odd (EL 22 A) /\
    read R6 s = keccak_even (EL 23 A) /\
    read R7 s = keccak_odd (EL 23 A) /\
    read R8 s = keccak_even (EL 24 A) /\
    read R9 s = keccak_odd (EL 24 A)`;;

let KECCAK_INT_STATE_EXPAND =
  let t = SPEC_ALL keccak_int_state in
  CONV_RULE (RAND_CONV EXPAND_CASES_CONV THENC
             RAND_CONV NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0]) t;;

let KECCAK_INT_ROUND_RESULT_TAC =
  REWRITE_TAC[KECCAK_INT_STATE_EXPAND; keccak_int_tail; keccak_round] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC(KECCAK_SPLIT_LOGIC :: KECCAK_SPLIT_ROTATE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN KECCAK_BITBLAST_TAC;;

let KECCAK_INT_FIRST_ROUND_CORRECT = prove
 (`!sp A pc i rc returnaddress.
        i < 12 /\ aligned 4 sp /\ aarch32_nowrap sp 456 /\
        aarch32_nowrap (word_add (word pc) (word(16 * i))) 16 /\
        aligned 4 (word_add (word pc) (word(16 * i)):int32) /\
        nonoverlapping (word pc,0xdd8) (sp,456)
        ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
               read PC s = word(pc + 0xe0) /\ read SP s = sp /\
               read R12 s = sp /\ read R10 s = word_add sp (word 40) /\
               read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
               read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * i) /\
               read (memory :> bytes32 (word_add (word pc) (word(16 * i)))) s = keccak_even rc /\
               read (memory :> bytes32 (word_add (word pc) (word(16 * i + 4)))) s = keccak_odd rc /\
               keccak_int_state sp A s /\ keccak_int_tail A s)
          (\s. read PC s = word(pc + 0x70c) /\
               read R12 s = word_add sp (word 240) /\
               read R10 s = word_add sp (word 280) /\
               read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
               read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * i) /\
               keccak_int_state (word_add sp (word 240)) (keccak_round rc A) s /\
               keccak_int_tail (keccak_round rc A) s)
          (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
           MAYCHANGE [memory :> bytes(sp,456)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o TOP_DEPTH_CONV)
    [KECCAK_INT_STATE_EXPAND; keccak_int_tail] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (1--395) THEN
  ENSURES_FINAL_STATE_TAC THEN
  KECCAK_INT_ROUND_RESULT_TAC);;

(* The second body adds 16 to the table offset and tests it against 192.
   The model folds both into the 32-bit immediate 2^32 + 16 - 192. *)
let KECCAK_INT_PAIR_COUNTER = prove
 (`!i. i < 12
        ==> word_add (word(16 * i)) (word 16):int32 = word(16 * (i + 1)) /\
            ((&(val(word(16 * (i + 1)):int32)) - &192:int) =
             &(val(word_add (word(16 * i)) (word 4294967120):int32)) <=>
             i + 1 = 12)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let KECCAK_INT_SECOND_ROUND_CORRECT = prove
 (`!sp A pc i rc returnaddress.
        i < 12 /\ aligned 4 sp /\ aarch32_nowrap sp 456 /\
        aarch32_nowrap (word_add (word pc) (word(16 * i))) 16 /\
        aligned 4 (word_add (word pc) (word(16 * i)):int32) /\
        nonoverlapping (word pc,0xdd8) (sp,456)
        ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
               read PC s = word(pc + 0x70c) /\ read SP s = sp /\
               read R12 s = word_add sp (word 240) /\
               read R10 s = word_add sp (word 280) /\
               read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
               read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * i) /\
               read (memory :> bytes32 (word_add (word pc) (word(16 * i + 8)))) s = keccak_even rc /\
               read (memory :> bytes32 (word_add (word pc) (word(16 * i + 12)))) s = keccak_odd rc /\
               keccak_int_state (word_add sp (word 240)) A s /\ keccak_int_tail A s)
          (\s. read PC s = word(pc + 0xd48) /\
               read R12 s = sp /\ read R10 s = word_add sp (word 40) /\
               read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
               read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * (i + 1)) /\
               (read CF s <=> i + 1 = 12) /\
               keccak_int_state sp (keccak_round rc A) s /\
               keccak_int_tail (keccak_round rc A) s)
          (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
           MAYCHANGE [memory :> bytes(sp,456)] ,, MAYCHANGE [events] ,, MAYCHANGE SOME_FLAGS)`,
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun d ->
    let base = `word_add (word pc) (word(16 * i)):int32` in
    let offset = mk_small_numeral d in
    let nowrap = SPECL [base; `16`; offset; `4`] AARCH32_NOWRAP_OFFSET in
    MP_TAC nowrap THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN (ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)))
    [8;12] THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o TOP_DEPTH_CONV)
    [KECCAK_INT_STATE_EXPAND; keccak_int_tail] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (1--399) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `16 * i + 16 = 16 * (i + 1)`]) THEN
  MP_TAC(SPEC `i:num` KECCAK_INT_PAIR_COUNTER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ENSURES_FINAL_STATE_TAC THEN
  KECCAK_INT_ROUND_RESULT_TAC);;

(* A round pair starts and ends in the first stack buffer. *)
let KECCAK_INT_PAIR_CONSTANTS = prove
 (`!pc i.
        i < 12 /\ 32 divides pc /\ aarch32_nowrap (word pc) 0xdd8
        ==> aligned 4 (word(pc + 16 * i):int32) /\
            aarch32_nowrap (word(pc + 16 * i)) 16`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV];
    REWRITE_TAC[WORD_ADD] THEN
    MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
    EXISTS_TAC `0xdd8` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let KECCAK_INT_PAIR_CORRECT = prove
 (`!sp pc A i returnaddress.
        i < 12 /\ aligned 4 sp /\ aarch32_nowrap sp 456 /\
        32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
        nonoverlapping (word pc,0xdd8) (sp,456)
        ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
               read PC s = word(pc + 0xe0) /\ read SP s = sp /\
               read R12 s = sp /\ read R10 s = word_add sp (word 40) /\
               read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
               read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * i) /\
               keccak_int_state sp (keccak (2 * i) A) s /\
               keccak_int_tail (keccak (2 * i) A) s)
          (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
               read PC s = word(pc + 0xd48) /\ read SP s = sp /\
               read R12 s = sp /\ read R10 s = word_add sp (word 40) /\
               read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
               read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * (i + 1)) /\
               keccak_int_state sp (keccak (2 * (i + 1)) A) s /\
               keccak_int_tail (keccak (2 * (i + 1)) A) s /\
               (read CF s <=> i + 1 = 12))
          (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
           MAYCHANGE [memory :> bytes(sp,456)] ,, MAYCHANGE [events] ,, MAYCHANGE SOME_FLAGS)`,
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `i:num`] KECCAK_INT_PAIR_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 * i < 24 /\ 2 * i + 1 < 24` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[KECCAK_INT_STATE_EXPAND; keccak_int_tail] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPEC `2 * i` KECCAK_INT_LITERAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`pc:num`; `s0:aarch32state`]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * (2 * i) = 16 * i`; GSYM ADD_ASSOC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`sp:int32`; `keccak (2 * i) A`; `pc:num`; `i:num`;
                `EL (2 * i) round_constants`; `returnaddress:int32`]
               KECCAK_INT_FIRST_ROUND_CORRECT) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; KECCAK_INT_STATE_EXPAND; keccak_int_tail] THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT2 keccak)] THEN
  AARCH32_BIGSTEP_TAC KECCAK_F1600_INT_EXEC "s1" THEN
  MP_TAC(SPEC `2 * i + 1` KECCAK_INT_LITERAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`pc:num`; `s1:aarch32state`]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * (2 * i + 1) = 16 * i + 8`; GSYM ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  MP_TAC(SPECL [`sp:int32`; `keccak (2 * i + 1) A`; `pc:num`; `i:num`;
                `EL (2 * i + 1) round_constants`; `returnaddress:int32`]
               KECCAK_INT_SECOND_ROUND_CORRECT) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS; KECCAK_INT_STATE_EXPAND; keccak_int_tail] THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT2 keccak);
    ARITH_RULE `(2 * i + 1) + 1 = 2 * (i + 1)`] THEN
  AARCH32_BIGSTEP_TAC KECCAK_F1600_INT_EXEC "s2" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Run the 12 pairs using the public iota offset and carry flag. *)
let KECCAK_INT_REGS_CORRECT = prove
 (`!sp pc A returnaddress.
        aligned 4 sp /\ aarch32_nowrap sp 456 /\
        32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
        nonoverlapping (word pc,0xdd8) (sp,456) /\
        aarch32_bx_target returnaddress
        ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
               read PC s = word(pc + 0xd0) /\
               read SP s = sp /\ read LR s = returnaddress /\
               read R12 s = sp /\ read R10 s = word_add sp (word 40) /\
               keccak_int_state sp A s /\ keccak_int_tail A s)
          (\s. read PC s = returnaddress /\ read R10 s = word_add sp (word 40) /\
               keccak_int_state sp (keccak 24 A) s)
          (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
           MAYCHANGE [memory :> bytes(sp,456)] ,, MAYCHANGE [events] ,, MAYCHANGE SOME_FLAGS)`,
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; NONOVERLAPPING_CLAUSES;
              SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `12` `pc + 0xe0` `pc + 0xd48`
   `\i s. (read SP s = sp /\ read R12 s = sp /\
           read R10 s = word_add sp (word 40) /\
           read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
           read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * i) /\
           keccak_int_state sp (keccak (2 * i) A) s /\
           keccak_int_tail (keccak (2 * i) A) s) /\
          (read CF s <=> i = 12)` THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[KECCAK_INT_STATE_EXPAND; keccak_int_tail; keccak] THEN
    AARCH32_SIM_TAC KECCAK_F1600_INT_EXEC (1--4);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`sp:int32`; `pc:num`; `A:int64 list`; `i:num`;
                  `returnaddress:int32`] KECCAK_INT_PAIR_CORRECT) THEN
    ASM_REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; SOME_FLAGS;
                    NONOVERLAPPING_CLAUSES; CONJ_ASSOC];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[KECCAK_INT_STATE_EXPAND; keccak_int_tail] THEN
    ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read CF (s0:aarch32state) <=> i = 12` THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[KECCAK_INT_STATE_EXPAND; keccak_int_tail] THEN
    AARCH32_SIM_TAC KECCAK_F1600_INT_EXEC [1;2]]);;

let KECCAK_INT_WRAPPER_CORRECT = prove
 (`!a A pc sp.
        aligned 4 a /\ aarch32_nowrap a 200 /\
        aligned 4 sp /\ aarch32_nowrap sp 496 /\
        32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
        nonoverlapping (word pc,0xdd8) (a,200) /\
        nonoverlapping (word pc,0xdd8) (sp,496) /\
        nonoverlapping (a,200) (sp,496)
        ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
               read PC s = word(pc + 0xd68) /\ read SP s = sp /\ read R0 s = a /\
               read (memory :> bytes32 (word_add sp (word 456))) s = a /\
               keccak_int_state a A s)
          (\s. read PC s = word(pc + 0xdd0) /\ keccak_int_state a (keccak 24 A) s)
          (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes(sp,456); memory :> bytes(a,200)] ,,
           MAYCHANGE [events])`,
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
              KECCAK_INT_STATE_EXPAND] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aarch32_nowrap (sp:int32) 456` ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap (sp:int32) 496` THEN
    REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word pc:int32,0xdd8) (sp,456)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_bx_target (word(pc + 0xda4):int32)` ASSUME_TAC THENL
   [REWRITE_TAC[aarch32_bx_target] THEN DISJ1_TAC THEN
    REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
      CONV_TAC DIVIDES_CONV];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (1--15) THEN
  MP_TAC(SPECL [`sp:int32`; `pc:num`; `A:int64 list`; `word(pc + 0xda4):int32`]
    (REWRITE_RULE[fst KECCAK_F1600_INT_EXEC; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
                  KECCAK_INT_STATE_EXPAND; keccak_int_tail] KECCAK_INT_REGS_CORRECT)) THEN
  ASM_REWRITE_TAC[] THEN
  AARCH32_BIGSTEP_TAC KECCAK_F1600_INT_EXEC "s16" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (17--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let KECCAK_F1600_INT_SUBROUTINE_CORRECT = prove
 (`!a A pc stackpointer returnaddress.
        aligned 4 a /\ aarch32_nowrap a 200 /\
        32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
        nonoverlapping (word pc,0xdd8) (a,200) /\
        aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
        aarch32_nowrap (word_sub stackpointer (word 496)) 496 /\
        ALL (nonoverlapping (word_sub stackpointer (word 496),496))
            [word pc,0xdd8; a,200]
        ==> ensures aarch32
           (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
                read PC s = word(pc + 0xd60) /\
                read SP s = stackpointer /\ read LR s = returnaddress /\
                C_ARGUMENTS [a] s /\ keccak_int_state a A s)
           (\s. read PC s = returnaddress /\
                keccak_int_state a (keccak 24 A) s)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(a,200);
                       memory :> bytes(word_sub stackpointer (word 496),496)])`,
  REWRITE_TAC[KECCAK_INT_STATE_EXPAND] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2)
    KECCAK_F1600_INT_EXEC (REWRITE_RULE[KECCAK_INT_STATE_EXPAND] KECCAK_INT_WRAPPER_CORRECT)
    `[R4; R5; R6; R7; R8; R9; R10; R11]` 496);;

(* Export the actual word offsets and order to the Lean axiom generator. *)
let KECCAK_F1600_INT_WORDS_CORRECT =
  REWRITE_RULE[keccak_int_state] KECCAK_F1600_INT_SUBROUTINE_CORRECT;;

(* Every address used by the round pair is in the frame or iota table.
   The counter is public, including the carry tested by the back edge. *)
let KECCAK_INT_PAIR_SAFE = prove
 (`exists f_events.
       forall e sp pc i returnaddress.
           i < 12 /\ aligned 4 sp /\ aarch32_nowrap sp 456 /\
           32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
           nonoverlapping (word pc,0xdd8) (sp,456)
           ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
                  read PC s = word(pc + 0xe0) /\ read SP s = sp /\
                  read R12 s = sp /\ read R10 s = word_add sp (word 40) /\
                  read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * i) /\
                  read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
                  read events s = e)
             (\s. read PC s = word(pc + 0xd48) /\ read SP s = sp /\
                  read R12 s = sp /\ read R10 s = word_add sp (word 40) /\
                  read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * (i + 1)) /\
                  read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
                  (read CF s <=> i + 1 = 12) /\
                  exists e2. read events s = APPEND e2 e /\
                    e2 = f_events sp pc i /\
                    memaccess_inbounds e2 [sp,456; word pc,0xdd8] [sp,456])
             (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
              MAYCHANGE [memory :> bytes(sp,456)] ,, MAYCHANGE [events] ,, MAYCHANGE SOME_FLAGS)`,
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[WORD_ADD]
    (SPECL [`pc:num`; `i:num`] KECCAK_INT_PAIR_CONSTANTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun d ->
    let base = `word_add (word pc) (word(16 * i)):int32` in
    let offset = mk_small_numeral d in
    MP_TAC(SPECL [base; `16`; offset; `4`] AARCH32_NOWRAP_OFFSET) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN (ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)))
    [4;8;12] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (1--794) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `16 * i + 16 = 16 * (i + 1)`]) THEN
  MP_TAC(SPEC `i:num` KECCAK_INT_PAIR_COUNTER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The public counter determines the trace of every pair and back edge. *)
let KECCAK_INT_REGS_SAFE = prove
 (`exists f_events.
       forall e sp pc returnaddress.
           aligned 4 sp /\ aarch32_nowrap sp 456 /\
           32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
           nonoverlapping (word pc,0xdd8) (sp,456) /\
           aarch32_bx_target returnaddress
           ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
                  read PC s = word(pc + 0xd0) /\ read SP s = sp /\
                  read LR s = returnaddress /\ read R12 s = sp /\
                  read R10 s = word_add sp (word 40) /\ read events s = e)
             (\s. read PC s = returnaddress /\ read R10 s = word_add sp (word 40) /\
                  exists e2. read events s = APPEND e2 e /\
                    e2 = f_events sp pc returnaddress /\
                    memaccess_inbounds e2 [sp,456; word pc,0xdd8] [sp,456])
             (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
              MAYCHANGE [memory :> bytes(sp,456)] ,, MAYCHANGE [events] ,, MAYCHANGE SOME_FLAGS)`,
  ASSUME_CALLEE_SAFETY_TAC KECCAK_INT_PAIR_SAFE "rounds" THEN
  CONCRETIZE_F_EVENTS_TAC
   `\(sp:int32) (pc:num) (returnaddress:int32).
        APPEND (f_ev_post sp pc returnaddress)
          (APPEND (ENUMERATEL 12 (f_ev_loop sp pc returnaddress))
                  (f_ev_entry sp pc returnaddress)) : aarch32_uarch_event list` THEN
  REPEAT META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS; fst KECCAK_F1600_INT_EXEC] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `12` `pc + 0xe0` `pc + 0xd4c`
   `\i s. read SP s = sp /\ read R12 s = sp /\
          read R10 s = word_add sp (word 40) /\
          read (memory :> bytes32 (word_add sp (word 440))) s = returnaddress /\
          read (memory :> bytes32 (word_add sp (word 444))) s = word(16 * i)` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
    AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
    AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
  FIRST_ASSUM(fun th ->
    if not(can (term_match [] `read events s0 = e'`) (concl th)) then
      failwith "Keccak event input"
    else USE_THEN "rounds" (fun rounds ->
      MP_TAC(SPECL [rhs(concl th); `sp:int32`; `pc:num`; `i:num`; `returnaddress:int32`]
        (REWRITE_RULE[fst KECCAK_F1600_INT_EXEC; NONOVERLAPPING_CLAUSES; SOME_FLAGS]
          rounds)))) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC KECCAK_F1600_INT_EXEC "s1" THEN
  TRY STRIP_EXISTS_ASSUM_TAC THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 12 ==> (i + 1 < 12 <=> ~(i + 1 = 12))`] THEN
  TRY (CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Include both copies and the AAPCS save and restore. *)
let KECCAK_INT_WRAPPER_SAFE = prove
 (`exists f_events.
       forall e a pc sp.
           aligned 4 a /\ aarch32_nowrap a 200 /\
           aligned 4 sp /\ aarch32_nowrap sp 496 /\
           32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
           nonoverlapping (word pc,0xdd8) (a,200) /\
           nonoverlapping (word pc,0xdd8) (sp,496) /\
           nonoverlapping (a,200) (sp,496)
           ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
                  read PC s = word(pc + 0xd68) /\ read SP s = sp /\ read R0 s = a /\
                  read (memory :> bytes32 (word_add sp (word 456))) s = a /\
                  read events s = e)
             (\s. read PC s = word(pc + 0xdd0) /\
                  exists e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc sp /\
                    memaccess_inbounds e2 [a,200; word pc,0xdd8; sp,460] [a,200; sp,456])
             (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4; R5; R6; R7; R8; R9; R10; R11; R12] ,,
              MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [memory :> bytes(sp,456); memory :> bytes(a,200)] ,,
              MAYCHANGE [events])`,
  ASSUME_CALLEE_SAFETY_TAC KECCAK_INT_REGS_SAFE "regs" THEN
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC; SOME_FLAGS] THEN
  SUBGOAL_THEN `aarch32_nowrap (sp:int32) 456` ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap (sp:int32) 496` THEN
    REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word pc:int32,0xdd8) (sp,456)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_bx_target (word(pc + 0xda4):int32)` ASSUME_TAC THENL
   [REWRITE_TAC[aarch32_bx_target] THEN DISJ1_TAC THEN
    REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
      CONV_TAC DIVIDES_CONV];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (1--15) THEN
  FIRST_ASSUM(fun th ->
    if not(can (term_match [] `read events s15 = e'`) (concl th)) then
      failwith "Keccak wrapper event input"
    else USE_THEN "regs" (fun regs ->
      MP_TAC(SPECL [rhs(concl th); `sp:int32`; `pc:num`; `word(pc + 0xda4):int32`]
        (REWRITE_RULE[fst KECCAK_F1600_INT_EXEC; SOME_FLAGS;
                      NONOVERLAPPING_CLAUSES] regs)))) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC KECCAK_F1600_INT_EXEC "s16" THEN
  TRY STRIP_EXISTS_ASSUM_TAC THEN
  AARCH32_STEPS_TAC KECCAK_F1600_INT_EXEC (17--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let KECCAK_F1600_INT_SUBROUTINE_SAFE = prove
 (`exists f_events.
       forall e a pc stackpointer returnaddress.
           aligned 4 a /\ aarch32_nowrap a 200 /\
           32 divides pc /\ aarch32_nowrap (word pc) 0xdd8 /\
           nonoverlapping (word pc,0xdd8) (a,200) /\
           aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
           aarch32_nowrap (word_sub stackpointer (word 496)) 496 /\
           ALL (nonoverlapping (word_sub stackpointer (word 496),496))
               [word pc,0xdd8; a,200]
           ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_int_mc /\
                  read PC s = word(pc + 0xd60) /\
                  read SP s = stackpointer /\ read LR s = returnaddress /\
                  C_ARGUMENTS [a] s /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc (word_sub stackpointer (word 496)) returnaddress /\
                    memaccess_inbounds e2
                      [a,200; word pc,0xdd8; word_sub stackpointer (word 496),496]
                      [a,200; word_sub stackpointer (word 496),496])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(a,200);
                         memory :> bytes(word_sub stackpointer (word 496),496)])`,
  REWRITE_TAC[fst KECCAK_F1600_INT_EXEC] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2)
    KECCAK_F1600_INT_EXEC KECCAK_INT_WRAPPER_SAFE
    `[R4; R5; R6; R7; R8; R9; R10; R11]` 496 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
