(*
 * Copyright 2007-2016 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
needs "armv7/montgomery.ml";;

(* The A32 bytes of aws-lc's bn_mul_mont_nohw, as extracted from rind's
   armv7-unknown-linux-gnueabihf release build. *)
let bn_mul_mont_nohw_mc = define_assert_word_list "bn_mul_mont_nohw_mc"
  (term_of_bytes (load_file "armv7/bn_mul_mont_nohw.bin"))
[
  0xe59dc004; (* 0x000: ldr ip, [sp, #4] *)
  0xe92d0005; (* 0x004: push {r0, r2} *)
  0xe35c0002; (* 0x008: cmp ip, #2 *)
  0xe1a0000c; (* 0x00c: mov r0, ip *)
  0xb3a00000; (* 0x010: movlt r0, #0 *)
  0xb28dd008; (* 0x014: addlt sp, sp, #8 *)
  0xba00006d; (* 0x018: blt 1d4 *)
  0xe92d5ff0; (* 0x01c: push {r4, r5, r6, r7, r8, r9, sl, fp, ip, lr} *)
  0xe1a00100; (* 0x020: lsl r0, r0, #2 *)
  0xe04dd000; (* 0x024: sub sp, sp, r0 *)
  0xe24dd004; (* 0x028: sub sp, sp, #4 *)
  0xe2400004; (* 0x02c: sub r0, r0, #4 *)
  0xe0824000; (* 0x030: add r4, r2, r0 *)
  0xe08d0000; (* 0x034: add r0, sp, r0 *)
  0xe5908038; (* 0x038: ldr r8, [r0, #56] *)
  0xe5922000; (* 0x03c: ldr r2, [r2] *)
  0xe4915004; (* 0x040: ldr r5, [r1], #4 *)
  0xe4936004; (* 0x044: ldr r6, [r3], #4 *)
  0xe5988000; (* 0x048: ldr r8, [r8] *)
  0xe580403c; (* 0x04c: str r4, [r0, #60] *)
  0xe08ba295; (* 0x050: umull sl, fp, r5, r2 *)
  0xe5808038; (* 0x054: str r8, [r0, #56] *)
  0xe008089a; (* 0x058: mul r8, sl, r8 *)
  0xe3a0c000; (* 0x05c: mov ip, #0 *)
  0xe0aca896; (* 0x060: umlal sl, ip, r6, r8 *)
  0xe1a0400d; (* 0x064: mov r4, sp *)

  0xe4915004; (* 0x068: ldr r5, [r1], #4 *)
  0xe1a0a00b; (* 0x06c: mov sl, fp *)
  0xe4936004; (* 0x070: ldr r6, [r3], #4 *)
  0xe3a0b000; (* 0x074: mov fp, #0 *)
  0xe0aba295; (* 0x078: umlal sl, fp, r5, r2 *)
  0xe3a0e000; (* 0x07c: mov lr, #0 *)
  0xe0aec896; (* 0x080: umlal ip, lr, r6, r8 *)
  0xe09cc00a; (* 0x084: adds ip, ip, sl *)
  0xe484c004; (* 0x088: str ip, [r4], #4 *)
  0xe2aec000; (* 0x08c: adc ip, lr, #0 *)
  0xe1540000; (* 0x090: cmp r4, r0 *)
  0x1afffff3; (* 0x094: bne 68 *)
  0xe09cc00b; (* 0x098: adds ip, ip, fp *)
  0xe5904034; (* 0x09c: ldr r4, [r0, #52] *)
  0xe3a0e000; (* 0x0a0: mov lr, #0 *)
  0xe5908038; (* 0x0a4: ldr r8, [r0, #56] *)
  0xe2aee000; (* 0x0a8: adc lr, lr, #0 *)
  0xe580c000; (* 0x0ac: str ip, [r0] *)
  0xe1a0700d; (* 0x0b0: mov r7, sp *)
  0xe580e004; (* 0x0b4: str lr, [r0, #4] *)

  0xe0407007; (* 0x0b8: sub r7, r0, r7 *)
  0xe0411007; (* 0x0bc: sub r1, r1, r7 *)
  0xe5b42004; (* 0x0c0: ldr r2, [r4, #4]! *)
  0xe0433007; (* 0x0c4: sub r3, r3, r7 *)
  0xe5115004; (* 0x0c8: ldr r5, [r1, #-4] *)
  0xe59da000; (* 0x0cc: ldr sl, [sp] *)
  0xe5136004; (* 0x0d0: ldr r6, [r3, #-4] *)
  0xe59d7004; (* 0x0d4: ldr r7, [sp, #4] *)
  0xe3a0b000; (* 0x0d8: mov fp, #0 *)
  0xe0aba295; (* 0x0dc: umlal sl, fp, r5, r2 *)
  0xe5804034; (* 0x0e0: str r4, [r0, #52] *)
  0xe008089a; (* 0x0e4: mul r8, sl, r8 *)
  0xe3a0c000; (* 0x0e8: mov ip, #0 *)
  0xe0aca896; (* 0x0ec: umlal sl, ip, r6, r8 *)
  0xe1a0400d; (* 0x0f0: mov r4, sp *)

  0xe4915004; (* 0x0f4: ldr r5, [r1], #4 *)
  0xe09ba007; (* 0x0f8: adds sl, fp, r7 *)
  0xe4936004; (* 0x0fc: ldr r6, [r3], #4 *)
  0xe3a0b000; (* 0x100: mov fp, #0 *)
  0xe0aba295; (* 0x104: umlal sl, fp, r5, r2 *)
  0xe3a0e000; (* 0x108: mov lr, #0 *)
  0xe0aec896; (* 0x10c: umlal ip, lr, r6, r8 *)
  0xe2abb000; (* 0x110: adc fp, fp, #0 *)
  0xe5947008; (* 0x114: ldr r7, [r4, #8] *)
  0xe09cc00a; (* 0x118: adds ip, ip, sl *)
  0xe484c004; (* 0x11c: str ip, [r4], #4 *)
  0xe2aec000; (* 0x120: adc ip, lr, #0 *)
  0xe1540000; (* 0x124: cmp r4, r0 *)
  0x1afffff1; (* 0x128: bne f4 *)
  0xe09cc00b; (* 0x12c: adds ip, ip, fp *)
  0xe3a0e000; (* 0x130: mov lr, #0 *)
  0xe5904034; (* 0x134: ldr r4, [r0, #52] *)
  0xe2aee000; (* 0x138: adc lr, lr, #0 *)
  0xe5908038; (* 0x13c: ldr r8, [r0, #56] *)
  0xe09cc007; (* 0x140: adds ip, ip, r7 *)
  0xe590703c; (* 0x144: ldr r7, [r0, #60] *)
  0xe2aee000; (* 0x148: adc lr, lr, #0 *)
  0xe580c000; (* 0x14c: str ip, [r0] *)
  0xe580e004; (* 0x150: str lr, [r0, #4] *)
  0xe1540007; (* 0x154: cmp r4, r7 *)
  0x11a0700d; (* 0x158: movne r7, sp *)
  0x1affffd5; (* 0x15c: bne b8 *)

  0xe5902030; (* 0x160: ldr r2, [r0, #48] *)
  0xe1a0500d; (* 0x164: mov r5, sp *)
  0xe2800004; (* 0x168: add r0, r0, #4 *)
  0xe0405005; (* 0x16c: sub r5, r0, r5 *)
  0xe1a0400d; (* 0x170: mov r4, sp *)
  0xe1a01004; (* 0x174: mov r1, r4 *)
  0xe0433005; (* 0x178: sub r3, r3, r5 *)
  0xe0577007; (* 0x17c: subs r7, r7, r7 *)

  0xe4947004; (* 0x180: ldr r7, [r4], #4 *)
  0xe4936004; (* 0x184: ldr r6, [r3], #4 *)
  0xe0d77006; (* 0x188: sbcs r7, r7, r6 *)
  0xe4827004; (* 0x18c: str r7, [r2], #4 *)
  0xe1340000; (* 0x190: teq r4, r0 *)
  0x1afffff9; (* 0x194: bne 180 *)
  0xe2dee000; (* 0x198: sbcs lr, lr, #0 *)
  0xe1a0400d; (* 0x19c: mov r4, sp *)
  0xe0422005; (* 0x1a0: sub r2, r2, r5 *)

  0xe5947000; (* 0x1a4: ldr r7, [r4] *)
  0xe5925000; (* 0x1a8: ldr r5, [r2] *)
  0xe484d004; (* 0x1ac: str sp, [r4], #4 *)
  0x31a05007; (* 0x1b0: movcc r5, r7 *)
  0xe4825004; (* 0x1b4: str r5, [r2], #4 *)
  0xe1340000; (* 0x1b8: teq r4, r0 *)
  0x1afffff8; (* 0x1bc: bne 1a4 *)

  0xe1a0d000; (* 0x1c0: mov sp, r0 *)
  0xe28dd004; (* 0x1c4: add sp, sp, #4 *)
  0xe8bd5ff0; (* 0x1c8: pop {r4, r5, r6, r7, r8, r9, sl, fp, ip, lr} *)
  0xe28dd008; (* 0x1cc: add sp, sp, #8 *)
  0xe3a00001; (* 0x1d0: mov r0, #1 *)
  0xe12fff1e; (* 0x1d4: bx lr *)
];;

let BN_MUL_MONT_NOHW_EXEC = AARCH32_MK_EXEC_RULE bn_mul_mont_nohw_mc;;

(* ------------------------------------------------------------------------- *)
(* Word arithmetic of the A32 carry chains.                                   *)
(* ------------------------------------------------------------------------- *)

(* ADDS's carry, as the A32 model states it. *)
let NOHW_ADDS = prove
 (`!x y:int32.
     val x + val y =
     val(word_add x y) + 2 EXP 32 * bitval(~(val x + val y = val(word_add x y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN
  ASM_CASES_TAC `val(x:int32) + val(y:int32) < 2 EXP 32` THEN
  ASM_SIMP_TAC[MOD_LT; BITVAL_CLAUSES] THEN REPEAT STRIP_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int32) + val(y:int32)) MOD 2 EXP 32 =
                (val x + val y) - 2 EXP 32`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(x:int32) + val(y:int32) = (val x + val y) - 2 EXP 32)`
  (fun th -> REWRITE_TAC[th; BITVAL_CLAUSES]) THEN ASM_ARITH_TAC);;

(* A word of a number is its residue. *)
let NOHW_VAL_WORD = prove
 (`!x. val(word x:int32) = x MOD 2 EXP 32`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32]);;

let NOHW_SPLIT = prove
 (`!x. x = 2 EXP 32 * x DIV 2 EXP 32 + x MOD 2 EXP 32`,
  GEN_TAC THEN MP_TAC(SPECL [`x:num`; `2 EXP 32`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;

(* A sum below 2^32 is its word's value. *)
let NOHW_VAL_ADD = prove
 (`!x y. x + y < 2 EXP 32
         ==> val(word_add (word x) (word y):int32) = x + y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD; NOHW_VAL_WORD] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let NOHW_PROD_BOUND = prove
 (`!x:int32 y:int32. val x * val y <= 18446744065119617025`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `(2 EXP 32 - 1) * (2 EXP 32 - 1)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ARITH_TAC]);;

(* One step of either chain: UMLAL of x * y into a zero high word and the
   low word l, as the model states it, splits into a high and a low word. *)
let NOHW_UMLAL = prove
 (`!x:int32 y:int32 l.
     l < 2 EXP 32
     ==> 2 EXP 32 * val(word((val x * val y + 0 + l) DIV 2 EXP 32):int32) +
         val(word(val x * val y + 0 + l):int32) = val x * val y + l /\
         (val x * val y + 0 + l) DIV 2 EXP 32 < 2 EXP 32`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(SPECL [`x:int32`; `y:int32`] NOHW_PROD_BOUND) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(val(x:int32) * val(y:int32) + l) DIV 2 EXP 32 < 2 EXP 32`
  ASSUME_TAC THENL
   [REWRITE_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[NOHW_VAL_WORD; MOD_LT] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM NOHW_SPLIT]]);;

let VAL_BOUND_32 = prove
 (`!x:int32. val x < 2 EXP 32`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32]);;

let NOHW_BITVAL_LE = prove
 (`!b. bitval b <= 1`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  ARITH_TAC);;

let NOHW_INNER_ARITH_TAC =
  MAP_EVERY (fun (x,y) -> MP_TAC(SPECL [x;y] NOHW_PROD_BOUND))
   [`x:int32`,`y:int32`; `u:int32`,`v:int32`] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND_32))
   [`f:int32`; `t:int32`; `c:int32`; `s:int32`; `pl:int32`; `ql:int32`;
    `word_add (ql:int32) (pl:int32)`] THEN
  MP_TAC(SPEC `c1:bool` NOHW_BITVAL_LE) THEN
  MP_TAC(SPEC `c2:bool` NOHW_BITVAL_LE) THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t)
   [`val(f:int32) + val(t:int32) = val(s:int32) + 2 EXP 32 * bitval c1`;
    `2 EXP 32 * qh + val(ql:int32) = val(u:int32) * val(v:int32) + val(c:int32)`;
    `2 EXP 32 * ph + val(pl:int32) = val(x:int32) * val(y:int32) + val(s:int32)`;
    `val(ql:int32) + val(pl:int32) = val(word_add ql pl) + 2 EXP 32 * bitval c2`] THEN
  SPEC_TAC(`val(x:int32) * val(y:int32)`,`xy:num`) THEN
  SPEC_TAC(`val(u:int32) * val(v:int32)`,`uv:num`) THEN
  REPEAT GEN_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN ASM_ARITH_TAC;;

(* An inner-loop step, 0xf4 to 0x120: the low word f of the running
   x * y and t, a word of the accumulator, then u * v and c beside the low
   word of the first sum: its new high words, and the word it stores. *)
let NOHW_INNER_STEP = prove
 (`!(x:int32) (y:int32) (f:int32) (t:int32) (u:int32) (v:int32) (c:int32).
     2 EXP 32 *
     (val(word_add (word((val x * val y + 0 + val(word_add f t)) DIV 2 EXP 32))
                   (word(bitval(~(val f + val t = val(word_add f t))))):int32) +
      val(word_add (word((val u * val v + 0 + val c) DIV 2 EXP 32))
                   (word(bitval
                     (~(val(word(val u * val v + 0 + val c):int32) +
                        val(word(val x * val y + 0 + val(word_add f t)):int32) =
                        val(word(val u * val v + 0 + val c +
                                 val x * val y + 0 + val(word_add f t)):int32))))):int32)) +
     val(word_add (word(val u * val v + 0 + val c))
                  (word(val x * val y + 0 + val(word_add f t))):int32) =
     val x * val y + val u * val v + val f + val c + val t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(SPECL [`f:int32`; `t:int32`] NOHW_ADDS) THEN
  ABBREV_TAC `s:int32 = word_add f t` THEN
  ABBREV_TAC `c1 <=> ~(val(f:int32) + val(t:int32) = val(s:int32))` THEN
  DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_BOUND_32]
    (SPECL [`x:int32`; `y:int32`; `val(s:int32)`] NOHW_UMLAL)) THEN
  MP_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_BOUND_32]
    (SPECL [`u:int32`; `v:int32`; `val(c:int32)`] NOHW_UMLAL)) THEN
  ABBREV_TAC `ph = (val(x:int32) * val(y:int32) + val(s:int32)) DIV 2 EXP 32` THEN
  ABBREV_TAC `qh = (val(u:int32) * val(v:int32) + val(c:int32)) DIV 2 EXP 32` THEN
  ABBREV_TAC `pl:int32 = word(val(x:int32) * val(y:int32) + val(s:int32))` THEN
  ABBREV_TAC `ql:int32 = word(val(u:int32) * val(v:int32) + val(c:int32))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word ph:int32) = ph /\ val(word qh:int32) = qh`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[NOHW_VAL_WORD; MOD_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`ql:int32`; `pl:int32`] NOHW_ADDS) THEN
  ABBREV_TAC `c2 <=> ~(val(ql:int32) + val(pl:int32) = val(word_add ql pl))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `word(val(u:int32) * val(v:int32) + val(c:int32) +
         val(x:int32) * val(y:int32) + val(s:int32)):int32 = word_add ql pl`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ql"; "pl"] THEN REWRITE_TAC[GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ph + bitval c1 < 2 EXP 32 /\ qh + bitval c2 < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(ARITH_RULE
     `4294967296 * x <= 18446744073709551615 ==> x < 2 EXP 32`) THEN
    NOHW_INNER_ARITH_TAC;
    ASM_SIMP_TAC[NOHW_VAL_ADD] THEN NOHW_INNER_ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Words of numbers in memory.                                               *)
(* ------------------------------------------------------------------------- *)

let NOHW_READ_BYTES32 = prove
 (`!(p:int32) s. read (memory :> bytes32 p) s =
                 word(read (memory :> bytes(p,4)) s)`,
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read]);;

let NOHW_VAL_BYTES32 = prove
 (`!(p:int32) (m:int32->byte). val(read (bytes32 p) m) = read (bytes(p,4)) m`,
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[NOHW_VAL_WORD] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`p:int32`; `4`; `m:int32->byte`] READ_BYTES_BOUND) THEN
  REWRITE_TAC[read] THEN ARITH_TAC);;

(* m words then one more. *)
let NOHW_BYTES_SNOC = prove
 (`!(p:int32) m s.
     read (memory :> bytes(p,4 * (m + 1))) s =
     read (memory :> bytes(p,4 * m)) s +
     2 EXP (32 * m) * val(read (memory :> bytes32 (word_add p (word(4 * m)))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 * (m + 1) = 4 * m + 4`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE; NOHW_VAL_BYTES32] THEN
  REWRITE_TAC[ARITH_RULE `8 * 4 * m = 32 * m`]);;

(* The first word of m + 1, and the m after it. *)
let NOHW_BYTES_HEAD = prove
 (`!(p:int32) m v s.
     read (memory :> bytes(p,4 * (m + 1))) s = v
     ==> read (memory :> bytes32 p) s = word v /\
         read (memory :> bytes(word_add p (word 4),4 * m)) s = v DIV 2 EXP 32`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [REWRITE_TAC[NOHW_READ_BYTES32] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
    REWRITE_TAC[DIMINDEX_32; READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
    REWRITE_TAC[ARITH_RULE `MIN (4 * (m + 1)) 4 = 4`];
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_DIV] THEN
    REWRITE_TAC[ARITH_RULE `4 * (m + 1) - 4 = 4 * m`]]);;

let NOHW_MOD_STEP = prove
 (`!x j. x MOD 2 EXP (32 * (j + 1)) =
         x MOD 2 EXP (32 * j) +
         2 EXP (32 * j) * val(word(x DIV 2 EXP (32 * j)):int32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOHW_VAL_WORD] THEN
  REWRITE_TAC[ARITH_RULE `32 * (j + 1) = 32 * j + 32`; EXP_ADD; MOD_MULT_MOD] THEN
  ARITH_TAC);;

let NOHW_DIV_STEP = prove
 (`!x j. (x DIV 2 EXP (32 * j)) DIV 2 EXP 32 = x DIV 2 EXP (32 * (j + 1))`,
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let NOHW_WORD_ADD_ASSOC = prove
 (`!(x:int32) a b. word_add (word_add x (word a)) (word b) = word_add x (word(a + b))`,
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;

(* CMP of two offsets from one base: equal exactly when the offsets are. *)
let NOHW_CMP_EQ = prove
 (`!(x:int32) a b.
     a < 2 EXP 32 /\ b < 2 EXP 32
     ==> (val(word_sub (word_add x (word a)) (word_add x (word b))) = 0 <=> a = b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add x a) (word_add x b):int32 = word_sub a b`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; NOHW_VAL_WORD] THEN ASM_SIMP_TAC[MOD_LT]);;

(* Proves `aarch32_nowrap (word_add b (word d)) len` from an assumption that
   b's region stays below 2^32 and holds it. *)
let NOHW_NOWRAP_TAC : tactic = fun (asl,w) ->
  let b = lhand(rand(rator w)) in
  let th = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("aarch32_nowrap",_),b'),_) -> b' = b | _ -> false) asl) in
  (MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC (rand(concl th)) THEN
   ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) (asl,w);;

(* Generalizes the goal's `val (word_add x y)` terms, largest first, so that
   ring arithmetic treats each chain's words as atoms. *)
let NOHW_GEN_VALS_TAC : tactic = fun (asl,w) ->
  let rec tsize t = match t with
      Comb(f,x) -> tsize f + tsize x | Abs(_,b) -> 1 + tsize b | _ -> 1 in
  let ts = find_terms (fun t -> match t with
      Comb(Const("val",_),Comb(Comb(Const("word_add",_),_),_)) -> true
    | Comb(Const("bitval",_),_) -> true
    | _ -> false) w in
  let ts = sort (fun a b -> tsize a > tsize b) ts in
  MAP_EVERY (fun t -> W(fun (_,w) ->
     if free_in t w then SPEC_TAC(t,genvar `:num`) else ALL_TAC)) ts (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The inner loop, 0xf4 to 0x128, word j of the pass for word i of y.         *)
(* ------------------------------------------------------------------------- *)

(* The accumulator tp holds k + 1 words, the saved registers 40 bytes above
   it, and the four words above those, at te + 48 to te + 60 for
   te = tp + 4 (k - 1), z, the pointer to y's current word, the negative
   inverse w, and the pointer to y's last word. In the pass for word i of y,
   t the accumulator it began with and q its quotient word, before word j:
   the words below j - 1 are the new accumulator's, R11 and R12 the two
   chains' high words, R7 t's word j, and the words from j + 1 still t's. *)
let nohw_in_inv = new_definition
 `nohw_in_inv (k:num) (ap:int32) (bp:int32) (np:int32) (rp:int32) (tp:int32)
     (a:num) (b:num) (n:num) (w:int32) (i:num) (t:num) (q:int32) (j:num) s <=>
    read R0 s = word_add tp (word(4 * (k - 1))) /\
    read R1 s = word_add ap (word(4 * j)) /\
    read R2 s = word(b DIV 2 EXP (32 * i)) /\
    read R3 s = word_add np (word(4 * j)) /\
    read R4 s = word_add tp (word(4 * (j - 1))) /\
    read R7 s = word(t DIV 2 EXP (32 * j)) /\
    read R8 s = q /\ read SP s = tp /\
    read (memory :> bytes(ap,4 * k)) s = a /\
    read (memory :> bytes(bp,4 * k)) s = b /\
    read (memory :> bytes(np,4 * k)) s = n /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s =
      word_add bp (word(4 * i)) /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = w /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
      word_add bp (word(4 * (k - 1))) /\
    read (memory :> bytes(word_add tp (word(4 * (j + 1))),4 * (k - j))) s =
      t DIV 2 EXP (32 * (j + 1)) /\
    2 EXP 32 * read (memory :> bytes(tp,4 * (j - 1))) s +
    2 EXP (32 * j) * (val(read R11 s) + val(read R12 s)) =
    t MOD 2 EXP (32 * j) +
    a MOD 2 EXP (32 * j) * val(word(b DIV 2 EXP (32 * i)):int32) +
    n MOD 2 EXP (32 * j) * val q`;;

(* One word of the inner loop, ending at its head again or past its BNE. *)
let NOHW_INNER_BODY = prove
 (`!k ap bp np rp tp a b n w i t q j pc.
   1 <= j /\ j < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xf4) /\
         nohw_in_inv k ap bp np rp tp a b n w i t q j s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(if j + 1 < k then pc + 0xf4 else pc + 0x12c) /\
         nohw_in_inv k ap bp np rp tp a b n w i t q (j + 1) s)
    (MAYCHANGE [PC; R1; R3; R4; R5; R6; R7; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_in_inv] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?p. j = p + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB; ARITH_RULE `(p + 1) + 1 = p + 2`;
              ARITH_RULE `(p + 1) + 2 = p + 3`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add ap (word(4 * (p + 1)))) 4`;
    `aarch32_nowrap (word_add np (word(4 * (p + 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * p))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * p + 8))) 4`] THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(tp,4 * p))` THEN
  GHOST_INTRO_TAC `f:int32` `read R11` THEN
  GHOST_INTRO_TAC `c:int32` `read R12` THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`ap:int32`; `k:num`; `p + 1`; `s0:aarch32state`; `a:num`] MONT32_LOAD) THEN
  MP_TAC(SPECL [`np:int32`; `k:num`; `p + 1`; `s0:aarch32state`; `n:num`] MONT32_LOAD) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `t:num` (concl th) &&
     can (term_match [] `read (memory :> bytes(a,l)) s = x`) (concl th))) THEN
  SUBGOAL_THEN `k - (p + 1) = (k - (p + 2)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NOHW_BYTES_HEAD) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC; NOHW_DIV_STEP;
              ARITH_RULE `4 * (p + 2) + 4 = 4 * (p + 3)`;
              ARITH_RULE `(p + 2) + 1 = p + 3`] THEN
  REWRITE_TAC[ARITH_RULE `4 * (p + 2) = 4 * p + 8`] THEN STRIP_TAC THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--13) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NOHW_CMP_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `4 * p + 4 = 4 * (k - 1) <=> p + 2 = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [14] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `p + 1 < k ==> (p + 2 < k <=> ~(p + 2 = k))`] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NOHW_BYTES_SNOC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL
    [`word(a DIV 2 EXP (32 * (p + 1))):int32`; `word(b DIV 2 EXP (32 * i)):int32`;
     `f:int32`; `word(t DIV 2 EXP (32 * (p + 1))):int32`;
     `word(n DIV 2 EXP (32 * (p + 1))):int32`; `q:int32`; `c:int32`]
    NOHW_INNER_STEP)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `lo:num` (concl th) &&
     free_in `f:int32` (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `p + 2 = (p + 1) + 1`] THEN
  REWRITE_TAC[SPECL [`t:num`; `p + 1`] NOHW_MOD_STEP;
              SPECL [`a:num`; `p + 1`] NOHW_MOD_STEP;
              SPECL [`n:num`; `p + 1`] NOHW_MOD_STEP] THEN
  NOHW_GEN_VALS_TAC THEN
  REWRITE_TAC[ARITH_RULE `32 * ((p + 1) + 1) = 32 * p + 32 + 32 /\
                          32 * (p + 1) = 32 * p + 32`; EXP_ADD] THEN
  SPEC_TAC(`2 EXP (32 * p)`,`e:num`) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC REAL_RING);;


(* ------------------------------------------------------------------------- *)
(* The outer loop, 0xb8 to 0x15c, one pass for each word of y after the first. *)
(* ------------------------------------------------------------------------- *)

(* Before the pass for word i of y: R4 and the word at te + 52 point to y's
   previous word, R1 and R3 just past x and m, R7 is tp until the last pass
   has run, LR holds the accumulator's top word, and the k + 1 words of the
   accumulator t satisfy 2^(32i) t = (y mod 2^(32i)) x + q m for some q
   below 2^(32i). *)
let nohw_out_inv = new_definition
 `nohw_out_inv (k:num) (ap:int32) (bp:int32) (np:int32) (rp:int32) (tp:int32)
     (a:num) (b:num) (n:num) (w:int32) (i:num) s <=>
    read R0 s = word_add tp (word(4 * (k - 1))) /\
    read R1 s = word_add ap (word(4 * k)) /\
    read R3 s = word_add np (word(4 * k)) /\
    read R4 s = word_add bp (word(4 * (i - 1))) /\
    read R7 s = (if i < k then tp else word_add bp (word(4 * (k - 1)))) /\
    read R8 s = w /\ read SP s = tp /\
    read (memory :> bytes(ap,4 * k)) s = a /\
    read (memory :> bytes(bp,4 * k)) s = b /\
    read (memory :> bytes(np,4 * k)) s = n /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s =
      word_add bp (word(4 * (i - 1))) /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = w /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
      word_add bp (word(4 * (k - 1))) /\
    read LR s =
      word(read (memory :> bytes(tp,4 * (k + 1))) s DIV 2 EXP (32 * k)) /\
    ?q. q < 2 EXP (32 * i) /\
        2 EXP (32 * i) * read (memory :> bytes(tp,4 * (k + 1))) s =
        b MOD 2 EXP (32 * i) * a + q * n`;;

(* The quotient word cancels the accumulator's low word, as 2^32 divides
   n w + 1. *)
let NOHW_CANCEL = prove
 (`!n (w:int32) (x:int32).
     (n * val w + 1 == 0) (mod (2 EXP 32))
     ==> (val(word n:int32) * val(word_mul x w) + val x) MOD 2 EXP 32 = 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NOHW_VAL_WORD; VAL_WORD_MUL; DIMINDEX_32] THEN
  CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[GSYM CONG_0_DIVIDES; GSYM DIVIDES_MOD] THEN
  REWRITE_TAC[CONG_0_DIVIDES] THEN
  UNDISCH_TAC `(n * val(w:int32) + 1 == 0) (mod (2 EXP 32))` THEN
  REWRITE_TAC[CONG_0_DIVIDES] THEN
  SPEC_TAC(`val(x:int32)`,`x:num`) THEN SPEC_TAC(`val(w:int32)`,`w:num`) THEN
  SPEC_TAC(`2 EXP 32`,`e:num`) THEN CONV_TAC NUMBER_RULE);;

(* The outer loop's rewinds of x's and m's pointers, by te - tp. *)
let NOHW_REWIND = prove
 (`!(x:int32) (tp:int32) k.
     1 <= k
     ==> word_sub (word_add tp (word(4 * (k - 1)))) tp = word(4 * (k - 1)) /\
         word_sub (word_add x (word(4 * k))) (word(4 * (k - 1))) = word_add x (word 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `4 * k = 4 * (k - 1) + 4` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

(* Replaces the assumption `read c s = x` by tm, `read c s = y`, proven from
   it by rewriting with ths. *)
let NOHW_FIX_TAC (tm:term) (ths:thm list) : tactic =
  SUBGOAL_THEN tm MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC ths; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try lhs(concl th) = lhs tm with Failure _ -> false)) THEN
  DISCH_TAC;;

(* The outer loop's prelude, from 0xb8 to the inner loop at 0xf4: loads b_i,
   accumulates a_0 * b_i into the head word, and picks the reduction digit q
   that cancels it. *)
let NOHW_OUTER_PRELUDE = prove
 (`!k ap bp np rp tp a b n w i t pc.
   1 <= i /\ i < k /\ 4 * k + 60 <= 2 EXP 32 /\
   (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xb8) /\
         nohw_out_inv k ap bp np rp tp a b n w i s /\
         read (memory :> bytes(tp,4 * (k + 1))) s = t)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xf4) /\
         nohw_in_inv k ap bp np rp tp a b n w i t (read R8 s) 1 s)
    (MAYCHANGE [PC; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 52)),4)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_out_inv; nohw_in_inv] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?h. i = h + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `i - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_SUB] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--2) THEN
  NOHW_FIX_TAC `read R7 s2 = word(4 * (k - 1))` [NOHW_REWIND; ARITH_RULE `h + 1 < k ==> 1 <= k`] THEN
  NOHW_FIX_TAC `read R1 s2 = word_add ap (word 4)` [NOHW_REWIND; ARITH_RULE `h + 1 < k ==> 1 <= k`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add bp (word(4 * h + 4))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 52))) 4`] THEN
  MP_TAC(SPECL [`bp:int32`; `k:num`; `h + 1`; `s2:aarch32state`; `b:num`] MONT32_LOAD) THEN
  MP_TAC(SPECL [`ap:int32`; `k:num`; `0`; `s2:aarch32state`; `a:num`] MONT32_LOAD) THEN
  MP_TAC(SPECL [`np:int32`; `k:num`; `0`; `s2:aarch32state`; `n:num`] MONT32_LOAD) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; WORD_ADD_0; EXP; DIV_1;
     ARITH_RULE `4 * (h + 1) = 4 * h + 4`]) THEN
  SUBGOAL_THEN `read (memory :> bytes(tp,4 * (((k - 1) + 1) + 1))) s2 = t`
    (MP_TAC o MATCH_MP NOHW_BYTES_HEAD) THENL
   [SUBGOAL_THEN `((k - 1) + 1) + 1 = k + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[ARITH_RULE `4 * (k + 1) = 4 * k + 4`]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP NOHW_BYTES_HEAD))] THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC; DIV_DIV; GSYM EXP_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (3--4) THEN
  NOHW_FIX_TAC `read R3 s4 = word_add np (word 4)` [NOHW_REWIND; ARITH_RULE `h + 1 < k ==> 1 <= k`] THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (5--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOHW_WORD_ADD_ASSOC; ARITH_RULE `4 * h + 4 = 4 * (h + 1)`]; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  MP_TAC(ISPECL [`word a:int32`; `word (b DIV 2 EXP (32 * (h + 1))):int32`;
                 `val(word t:int32)`] NOHW_UMLAL) THEN
  REWRITE_TAC[VAL_BOUND_32] THEN
  ABBREV_TAC `p1 = val (word a:int32) * val (word (b DIV 2 EXP (32 * (h + 1))):int32) +
                   0 + val (word t:int32)` THEN
  MP_TAC(ISPECL [`word n:int32`; `word_mul (word p1) w:int32`; `val(word p1:int32)`] NOHW_UMLAL) THEN
  MP_TAC(ISPECL [`n:num`; `w:int32`; `word p1:int32`] NOHW_CANCEL) THEN
  ASM_REWRITE_TAC[VAL_BOUND_32; NOHW_VAL_WORD; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`((n MOD 4294967296 * val (word_mul (word p1:int32) w) + p1 MOD 4294967296) DIV
      4294967296) MOD 4294967296`, `x2:num`;
    `(n MOD 4294967296 * val (word_mul (word p1:int32) w) + p1 MOD 4294967296) DIV
      4294967296`, `q2:num`;
    `(n MOD 4294967296 * val (word_mul (word p1:int32) w) + p1 MOD 4294967296) MOD
      4294967296`, `y2:num`;
    `(p1 DIV 4294967296) MOD 4294967296`, `x1:num`;
    `p1 DIV 4294967296`, `q1:num`;
    `p1 MOD 4294967296`, `y1:num`;
    `n MOD 4294967296 * val (word_mul (word p1:int32) w)`, `nn:num`;
    `a MOD 4294967296 * (b DIV 2 EXP (32 * (h + 1))) MOD 4294967296`, `aa:num`;
    `t MOD 4294967296`, `tt:num`] THEN
  ARITH_TAC);;

(* The outer loop's tail, 0x12c to 0x15c: folds the inner loop's carries and
   the accumulator's top word into its top two words, and returns to 0xb8
   until the last pass. *)
let NOHW_VAL_BITVAL2 = prove
 (`!p q. val(word_add (word(bitval p)) (word(bitval q)):int32) = bitval p + bitval q`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NOHW_VAL_ADD THEN
  REWRITE_TAC[bitval] THEN REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let NOHW_BYTES_BOUND = prove
 (`!(p:int32) m s v. read (memory :> bytes(p,4 * m)) s = v ==> v < 2 EXP (32 * m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `32 * m = 8 * 4 * m`; READ_BYTES_BOUND]);;

let NOHW_DIGIT_BOUND = prove
 (`!lo e v d. lo < e /\ v < d ==> lo + e * v < e * d`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `e * (v + 1)` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL; LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
  ASM_ARITH_TAC);;

let NOHW_OUTER_TAIL = prove
 (`!k ap bp np rp tp a b n w i t q pc.
   1 <= i /\ i < k /\ 4 * k + 60 <= 2 EXP 32 /\ t < 2 EXP (32 * (k + 1)) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x12c) /\
         nohw_in_inv k ap bp np rp tp a b n w i t q k s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(if i + 1 < k then pc + 0xb8 else pc + 0x160) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * k)) /\
         read R3 s = word_add np (word(4 * k)) /\
         read R4 s = word_add bp (word(4 * i)) /\
         read R7 s = (if i + 1 < k then tp else word_add bp (word(4 * (k - 1)))) /\
         read R8 s = w /\ read SP s = tp /\
         read (memory :> bytes(ap,4 * k)) s = a /\
         read (memory :> bytes(bp,4 * k)) s = b /\
         read (memory :> bytes(np,4 * k)) s = n /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s =
           word_add bp (word(4 * i)) /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = w /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
           word_add bp (word(4 * (k - 1))) /\
         read LR s = word(read (memory :> bytes(tp,4 * (k + 1))) s DIV 2 EXP (32 * k)) /\
         2 EXP 32 * read (memory :> bytes(tp,4 * (k + 1))) s =
         t + a * val(word(b DIV 2 EXP (32 * i)):int32) + n * val q)
    (MAYCHANGE [PC; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 52)),4)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_in_inv] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add tp (word(4 * (k - 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 4))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 52))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 56))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 60))) 4`] THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(tp,4 * (k - 1)))` THEN
  GHOST_INTRO_TAC `f:int32` `read R11` THEN
  GHOST_INTRO_TAC `c:int32` `read R12` THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--11)) THEN
  (FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NOHW_CMP_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `4 * i = 4 * (k - 1) <=> i + 1 = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < k ==> (i + 1 < k <=> ~(i + 1 = k))`] THEN
  ASM_CASES_TAC `i + 1 = k` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (12--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) THEN
  (ASSUM_LIST(fun ths -> MAP_EVERY (ASSUME_TAC o MATCH_MP NOHW_BYTES_BOUND)
    (filter (can (MATCH_MP NOHW_BYTES_BOUND)) ths)) THEN
  SUBGOAL_THEN `t DIV 2 EXP (32 * k) < 2 EXP 32` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
    ASM_REWRITE_TAC[ARITH_RULE `32 * k + 32 = 32 * (k + 1)`]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(tp,4 * (k + 1))) s13 =
     lo + 2 EXP (32 * (k - 1)) *
          val(word_add (word_add c f) (word (t DIV 2 EXP (32 * k))):int32) +
     2 EXP (32 * k) *
     (bitval (~(val c + val f = val (word_add c f:int32))) +
      bitval(~(val (word_add c f:int32) + val (word (t DIV 2 EXP (32 * k)):int32) =
               val (word_add (word_add c f) (word (t DIV 2 EXP (32 * k))):int32))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `k + 1 = ((k - 1) + 1) + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NOHW_BYTES_SNOC] THEN
    REWRITE_TAC[ARITH_RULE `4 * ((k - 1) + 1) = 4 * (k - 1) + 4`] THEN
    ASM_REWRITE_TAC[NOHW_VAL_BITVAL2; GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `(k - 1) + 1 = k` SUBST1_TAC THENL [ASM_ARITH_TAC; REFL_TAC];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [SUBGOAL_THEN `lo + 2 EXP (32 * (k - 1)) *
        val(word_add (word_add c f) (word (t DIV 2 EXP (32 * k))):int32) < 2 EXP (32 * k)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `2 EXP (32 * k) = 2 EXP (32 * (k - 1)) * 2 EXP 32` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NOHW_DIGIT_BOUND THEN ASM_REWRITE_TAC[VAL_BOUND_32]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + b + c * d = d * c + (a + b)`] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; DIV_LT; ADD_CLAUSES; WORD_ADD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:num`; `2 EXP (32 * k)`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`c:int32`; `f:int32`] NOHW_ADDS) THEN
  MP_TAC(SPECL [`word_add c f:int32`; `word (t DIV 2 EXP (32 * k)):int32`] NOHW_ADDS) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `lo:num` (concl th) &&
     free_in `q:int32` (concl th))) THEN
  ASM_SIMP_TAC[MOD_LT; VAL_WORD_EQ; DIMINDEX_32] THEN
  SUBGOAL_THEN `2 EXP (32 * k) = 2 EXP (32 * (k - 1)) * 2 EXP 32` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  NOHW_GEN_VALS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC REAL_RING));;

let NOHW_PURE_PRE = prove
 (`!(step:A->A->bool) P Q C p.
     (!s. P s ==> p) /\ (p ==> ensures step P Q C) ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let NOHW_ENSURES_WEAKEN = prove
 (`!(step:A->A->bool) P Q C P' Q' C'.
     ensures step P' Q' C'
     ==> (!s. P s ==> P' s) /\ (!s. Q' s ==> Q s) /\ C' subsumed C
         ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC `C':A->A->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC `Q':A->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC `P':A->bool` THEN
  ASM_REWRITE_TAC[]);;


(* One pass of the outer loop, 0xb8 back to 0xb8, or on to 0x160 after the
   last: the prelude, the inner loop over words 1 to k - 1, and the tail. *)
let NOHW_OUTER_BODY = prove
 (`!k ap bp np rp tp a b n w i pc.
   1 <= i /\ i < k /\ 4 * k + 60 <= 2 EXP 32 /\
   (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xb8) /\
         nohw_out_inv k ap bp np rp tp a b n w i s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(if i + 1 < k then pc + 0xb8 else pc + 0x160) /\
         nohw_out_inv k ap bp np rp tp a b n w (i + 1) s)
    (MAYCHANGE [PC; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 52)),4)])`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `t:num` `read (memory :> bytes(tp,4 * (k + 1)))` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `t < 2 EXP (32 * (k + 1)) /\
              ?Q. Q < 2 EXP (32 * i) /\
                  2 EXP (32 * i) * t = b MOD 2 EXP (32 * i) * a + Q * n` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[nohw_out_inv] THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP NOHW_BYTES_BOUND o check (fun th ->
        can (term_match [] `read (memory :> bytes(tp,4 * (k + 1))) s = t`) (concl th)));
      ASM_MESON_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `Q:num` STRIP_ASSUME_TAC))]) THEN
  (REWRITE_TAC[SOME_FLAGS] THEN ENSURES_WHILE_AUP2_TAC `1` `k:num` `pc + 0xf4` `pc + 0x12c`
   `\j (s:aarch32state). nohw_in_inv k ap bp np rp tp a b n w i t (read R8 s) j s`) THEN
  (REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`; `t:num`; `pc:num`]
           NOHW_OUTER_PRELUDE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[]; REWRITE_TAC[]; REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    GHOST_INTRO_TAC `q:int32` `read R8` THEN
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`; `t:num`; `q:int32`;
                  `j:num`; `pc:num`] NOHW_INNER_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[] THEN MESON_TAC[];
      GEN_TAC THEN REWRITE_TAC[nohw_in_inv] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    GHOST_INTRO_TAC `q:int32` `read R8` THEN
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`; `t:num`; `q:int32`;
                  `pc:num`] NOHW_OUTER_TAIL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[] THEN MESON_TAC[];
      GEN_TAC THEN REWRITE_TAC[nohw_out_inv; ADD_SUB] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `Q + 2 EXP (32 * i) * val(q:int32)` THEN CONJ_TAC THENL
       [REWRITE_TAC[ARITH_RULE `32 * (i + 1) = 32 * i + 32`; EXP_ADD] THEN
        MATCH_MP_TAC NOHW_DIGIT_BOUND THEN ASM_REWRITE_TAC[VAL_BOUND_32];
        REWRITE_TAC[NOHW_MOD_STEP] THEN
        REWRITE_TAC[ARITH_RULE `32 * (i + 1) = 32 * i + 32`; EXP_ADD] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          can (term_match [] `2 EXP 32 * read (memory :> bytes(tp,4 * (k + 1))) s = x`)
              (concl th))) THEN
        UNDISCH_TAC `2 EXP (32 * i) * t = b MOD 2 EXP (32 * i) * a + Q * n` THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC REAL_RING];
      REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC]]));;


(* ------------------------------------------------------------------------- *)
(* The first pass, 0x020 to 0xb8, for word 0 of y, over an accumulator not    *)
(* yet written.                                                               *)
(* ------------------------------------------------------------------------- *)

(* At word j of the first pass: as the inner loop's invariant with no
   accumulator words to add. *)
let nohw_first_inv = new_definition
 `nohw_first_inv (k:num) (ap:int32) (bp:int32) (np:int32) (rp:int32) (tp:int32)
     (a:num) (b:num) (n:num) (w:int32) (q:int32) (j:num) s <=>
    read R0 s = word_add tp (word(4 * (k - 1))) /\
    read R1 s = word_add ap (word(4 * j)) /\
    read R2 s = word b /\
    read R3 s = word_add np (word(4 * j)) /\
    read R4 s = word_add tp (word(4 * (j - 1))) /\
    read R8 s = q /\ read SP s = tp /\
    read (memory :> bytes(ap,4 * k)) s = a /\
    read (memory :> bytes(bp,4 * k)) s = b /\
    read (memory :> bytes(np,4 * k)) s = n /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s = bp /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = w /\
    read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
      word_add bp (word(4 * (k - 1))) /\
    2 EXP 32 * read (memory :> bytes(tp,4 * (j - 1))) s +
    2 EXP (32 * j) * (val(read R11 s) + val(read R12 s)) =
    a MOD 2 EXP (32 * j) * val(word b:int32) + n MOD 2 EXP (32 * j) * val q`;;

(* A first-pass step, 0x068 to 0x08c: the inner loop's step with no
   accumulator word. *)
let NOHW_FIRST_STEP = prove
 (`!(x:int32) (y:int32) (f:int32) (u:int32) (v:int32) (c:int32).
     2 EXP 32 *
     (val(word((val x * val y + 0 + val f) DIV 2 EXP 32):int32) +
      val(word_add (word((val u * val v + 0 + val c) DIV 2 EXP 32))
                   (word(bitval
                     (~(val(word(val u * val v + 0 + val c):int32) +
                        val(word(val x * val y + 0 + val f):int32) =
                        val(word(val u * val v + 0 + val c +
                                 val x * val y + 0 + val f):int32))))):int32)) +
     val(word_add (word(val u * val v + 0 + val c))
                  (word(val x * val y + 0 + val f)):int32) =
     val x * val y + val u * val v + val f + val c`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:int32`; `y:int32`; `f:int32`; `word 0:int32`;
                `u:int32`; `v:int32`; `c:int32`] NOHW_INNER_STEP) THEN
  REWRITE_TAC[WORD_ADD_0; VAL_WORD_0; ADD_CLAUSES; BITVAL_CLAUSES]);;


(* One word of the first pass, ending at its head again or past its BNE. *)
let NOHW_FIRST_BODY = prove
 (`!k ap bp np rp tp a b n w q j pc.
   1 <= j /\ j < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x68) /\
         nohw_first_inv k ap bp np rp tp a b n w q j s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(if j + 1 < k then pc + 0x68 else pc + 0x98) /\
         nohw_first_inv k ap bp np rp tp a b n w q (j + 1) s)
    (MAYCHANGE [PC; R1; R3; R4; R5; R6; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_first_inv] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?p. j = p + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB; ARITH_RULE `(p + 1) + 1 = p + 2`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add ap (word(4 * (p + 1)))) 4`;
    `aarch32_nowrap (word_add np (word(4 * (p + 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * p))) 4`] THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(tp,4 * p))` THEN
  GHOST_INTRO_TAC `f:int32` `read R11` THEN
  GHOST_INTRO_TAC `c:int32` `read R12` THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`ap:int32`; `k:num`; `p + 1`; `s0:aarch32state`; `a:num`] MONT32_LOAD) THEN
  MP_TAC(SPECL [`np:int32`; `k:num`; `p + 1`; `s0:aarch32state`; `n:num`] MONT32_LOAD) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--11) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NOHW_CMP_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `4 * p + 4 = 4 * (k - 1) <=> p + 2 = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [12] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `p + 1 < k ==> (p + 2 < k <=> ~(p + 2 = k))`] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NOHW_BYTES_SNOC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL
    [`word(a DIV 2 EXP (32 * (p + 1))):int32`; `word b:int32`; `f:int32`;
     `word(n DIV 2 EXP (32 * (p + 1))):int32`; `q:int32`; `c:int32`]
    NOHW_FIRST_STEP)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `lo:num` (concl th) &&
     free_in `f:int32` (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `p + 2 = (p + 1) + 1`] THEN
  REWRITE_TAC[SPECL [`a:num`; `p + 1`] NOHW_MOD_STEP;
              SPECL [`n:num`; `p + 1`] NOHW_MOD_STEP] THEN
  NOHW_GEN_VALS_TAC THEN
  REWRITE_TAC[ARITH_RULE `32 * ((p + 1) + 1) = 32 * p + 32 + 32 /\
                          32 * (p + 1) = 32 * p + 32`; EXP_ADD] THEN
  SPEC_TAC(`2 EXP (32 * p)`,`e:num`) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC REAL_RING));;

(* The frame setup's pointer arithmetic: 4k, then tp from the saved
   registers' base, then te - tp. *)
let NOHW_FRAME_SETUP = prove
 (`!(tp:int32) k.
     1 <= k /\ 4 * k + 60 <= 2 EXP 32
     ==> word_shl (word k:int32) 2 = word(4 * k) /\
         word_sub (word_add tp (word(4 * k + 4))) (word(4 * k)) = word_add tp (word 4) /\
         word_sub (word_add tp (word 4)) (word 4) = tp /\
         word_sub (word(4 * k)) (word 4):int32 = word(4 * (k - 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]];
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    CONV_TAC WORD_RULE;
    SUBGOAL_THEN `4 * k = 4 * (k - 1) + 4` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]]);;


(* The first pass's prelude, 0x020 to 0x068: carves out the accumulator,
   saves w and y's last-word pointer, and picks the first reduction digit. *)
let NOHW_FIRST_PRELUDE = prove
 (`!k ap bp np rp tp n0p a b n w pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   aarch32_nowrap n0p 4 /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x20) /\
         read R0 s = word k /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read SP s = word_add tp (word(4 * k + 4)) /\
         read (memory :> bytes(ap,4 * k)) s = a /\
         read (memory :> bytes(bp,4 * k)) s = b /\
         read (memory :> bytes(np,4 * k)) s = n /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s = bp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = n0p /\
         read (memory :> bytes32 n0p) s = w)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x68) /\
         nohw_first_inv k ap bp np rp tp a b n w (read R8 s) 1 s)
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R8; R10; R11; R12; SP] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add tp (word(4 * (k - 1) + 56)),4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 60)),4)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_first_inv] THEN STRIP_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  MP_TAC(SPECL [`tp:int32`; `k:num`] NOHW_FRAME_SETUP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add tp (word(4 * (k - 1) + 56))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 60))) 4`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC; ALL_TAC])
   [`aarch32_nowrap ap 4`; `aarch32_nowrap bp 4`; `aarch32_nowrap np 4`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`ap:int32`; `k:num`; `0`; `s0:aarch32state`; `a:num`] MONT32_LOAD) THEN
  MP_TAC(SPECL [`bp:int32`; `k:num`; `0`; `s0:aarch32state`; `b:num`] MONT32_LOAD) THEN
  MP_TAC(SPECL [`np:int32`; `k:num`; `0`; `s0:aarch32state`; `n:num`] MONT32_LOAD) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; WORD_ADD_0; EXP; DIV_1]) THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--4)) THEN
  (AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (5--18) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) THEN
  (REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  ABBREV_TAC `P = val (word a:int32) * val (word b:int32)` THEN
  MP_TAC(ISPECL [`word n:int32`; `word_mul (word P) w:int32`; `val(word P:int32)`] NOHW_UMLAL) THEN
  MP_TAC(ISPECL [`n:num`; `w:int32`; `word P:int32`] NOHW_CANCEL) THEN
  MP_TAC(SPEC `P:num` NOHW_SPLIT) THEN
  SUBGOAL_THEN `P DIV 2 EXP 32 < 2 EXP 32` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(ISPECL [`word a:int32`; `word b:int32`] NOHW_PROD_BOUND) THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `val (word a:int32) * val (word b:int32) = P` THEN
  ASM_SIMP_TAC[VAL_BOUND_32; NOHW_VAL_WORD; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `(P DIV 4294967296) MOD 4294967296 = P DIV 4294967296` SUBST1_TAC
  THENL [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`((n MOD 4294967296 * val (word_mul (word P:int32) w) + P MOD 4294967296) DIV
      4294967296) MOD 4294967296`, `x2:num`;
    `(n MOD 4294967296 * val (word_mul (word P:int32) w) + P MOD 4294967296) DIV
      4294967296`, `q2:num`;
    `(n MOD 4294967296 * val (word_mul (word P:int32) w) + P MOD 4294967296) MOD
      4294967296`, `y2:num`;
    `P DIV 4294967296`, `q1:num`;
    `P MOD 4294967296`, `y1:num`;
    `n MOD 4294967296 * val (word_mul (word P:int32) w)`, `nn:num`;
    `a MOD 4294967296 * b MOD 4294967296`, `aa:num`] THEN
  ARITH_TAC));;

(* The first pass's tail, 0x098 to 0xb8: stores the accumulator's top two
   words, giving the outer loop's invariant for word 1 of y. *)
let NOHW_FIRST_TAIL = prove
 (`!k ap bp np rp tp a b n w q pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x98) /\
         nohw_first_inv k ap bp np rp tp a b n w q k s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xb8) /\
         nohw_out_inv k ap bp np rp tp a b n w 1 s)
    (MAYCHANGE [PC; R4; R7; R8; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_first_inv; nohw_out_inv] THEN
  STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= k ==> 1 < k`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add tp (word(4 * (k - 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 4))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 52))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 56))) 4`] THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(tp,4 * (k - 1)))` THEN
  GHOST_INTRO_TAC `f:int32` `read R11` THEN
  GHOST_INTRO_TAC `c:int32` `read R12` THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) THEN
  (ASSUM_LIST(fun ths -> MAP_EVERY (ASSUME_TAC o MATCH_MP NOHW_BYTES_BOUND)
    (filter (can (MATCH_MP NOHW_BYTES_BOUND)) ths)) THEN
  SUBGOAL_THEN `read (memory :> bytes(tp,4 * (k + 1))) s8 =
     lo + 2 EXP (32 * (k - 1)) * val(word_add c f:int32) +
     2 EXP (32 * k) * bitval (~(val c + val f = val (word_add c f:int32)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `k + 1 = ((k - 1) + 1) + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NOHW_BYTES_SNOC] THEN
    REWRITE_TAC[ARITH_RULE `4 * ((k - 1) + 1) = 4 * (k - 1) + 4`] THEN
    ASM_REWRITE_TAC[VAL_WORD_BITVAL; GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `(k - 1) + 1 = k` SUBST1_TAC THENL [ASM_ARITH_TAC; REFL_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `lo + 2 EXP (32 * (k - 1)) * val(word_add c f:int32) < 2 EXP (32 * k)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `2 EXP (32 * k) = 2 EXP (32 * (k - 1)) * 2 EXP 32` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NOHW_DIGIT_BOUND THEN ASM_REWRITE_TAC[VAL_BOUND_32]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + b + c * d = d * c + (a + b)`] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; DIV_LT; ADD_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `val(q:int32)` THEN
  REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV VAL_BOUND_32] THEN
  MP_TAC(SPECL [`c:int32`; `f:int32`] NOHW_ADDS) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `lo:num` (concl th) &&
     free_in `q:int32` (concl th))) THEN
  ASM_SIMP_TAC[MOD_LT; NOHW_VAL_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `2 EXP (32 * k) = 2 EXP (32 * (k - 1)) * 2 EXP 32` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  NOHW_GEN_VALS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC REAL_RING));;

(* The first pass, 0x020 to 0xb8: the prelude, the loop over words 1 to
   k - 1, and the tail. *)
let NOHW_FIRST_PASS = prove
 (`!k ap bp np rp tp n0p a b n w pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   aarch32_nowrap n0p 4 /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k]
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x20) /\
         read R0 s = word k /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read SP s = word_add tp (word(4 * k + 4)) /\
         read (memory :> bytes(ap,4 * k)) s = a /\
         read (memory :> bytes(bp,4 * k)) s = b /\
         read (memory :> bytes(np,4 * k)) s = n /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s = bp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = n0p /\
         read (memory :> bytes32 n0p) s = w)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xb8) /\
         nohw_out_inv k ap bp np rp tp a b n w 1 s)
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; SP; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 56)),4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 60)),4)])`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_AUP2_TAC `1` `k:num` `pc + 0x68` `pc + 0x98`
   `\j (s:aarch32state). nohw_first_inv k ap bp np rp tp a b n w (read R8 s) j s` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `n0p:int32`; `a:num`; `b:num`; `n:num`; `w:int32`; `pc:num`]
           NOHW_FIRST_PRELUDE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[]; REWRITE_TAC[]; REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    GHOST_INTRO_TAC `q:int32` `read R8` THEN
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `a:num`; `b:num`; `n:num`; `w:int32`; `q:int32`;
                  `j:num`; `pc:num`] NOHW_FIRST_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[] THEN MESON_TAC[];
      GEN_TAC THEN REWRITE_TAC[nohw_first_inv] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    GHOST_INTRO_TAC `q:int32` `read R8` THEN
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `a:num`; `b:num`; `n:num`; `w:int32`; `q:int32`; `pc:num`]
           NOHW_FIRST_TAIL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[] THEN MESON_TAC[]; REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC]]));;


(* ------------------------------------------------------------------------- *)
(* The final reduction, 0x160 to 0x1c8: subtracts m from the accumulator t   *)
(* into z, then keeps t on borrow. The copy overwrites only the low k words *)
(* of t with the stack pointer, leaving the top word untouched.             *)
(* ------------------------------------------------------------------------- *)

(* At word j of the subtraction: z's low j words are t - m's, less the
   borrow out of them, which the carry flag holds inverted. *)
let nohw_sub_inv = new_definition
 `nohw_sub_inv (k:num) (np:int32) (rp:int32) (tp:int32) (n:num) (t:num) (j:num) s <=>
    read R0 s = word_add tp (word(4 * k)) /\
    read R2 s = word_add rp (word(4 * j)) /\
    read R3 s = word_add np (word(4 * j)) /\
    read R4 s = word_add tp (word(4 * j)) /\
    read R5 s = word(4 * k) /\ read SP s = tp /\
    read LR s = word(t DIV 2 EXP (32 * k)) /\
    read (memory :> bytes(np,4 * k)) s = n /\
    read (memory :> bytes(tp,4 * (k + 1))) s = t /\
    read (memory :> bytes(rp,4 * j)) s + n MOD 2 EXP (32 * j) =
    t MOD 2 EXP (32 * j) + 2 EXP (32 * j) * bitval(~read CF s)`;;

(* The carry an SBC leaves, as an inequality: no borrow. *)
let NOHW_SBC_CF = prove
 (`!(x:int32) m b.
     (&(val x) - (&(val(word m:int32)) + &b):int = &(val(word_sub x (word(m + b))))) <=>
     val(word m:int32) + b <= val x`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH `a - b:int = c ==> &0 <= c ==> b <= a`)) THEN
    REWRITE_TAC[INT_POS; INT_OF_NUM_ADD; INT_OF_NUM_LE];
    DISCH_TAC THEN
    SUBGOAL_THEN `word(m + b):int32 = word(val(word m:int32) + b)` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
    SUBGOAL_THEN `val(word(val(word m:int32) + b):int32) = val(word m:int32) + b`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN
      MP_TAC(ISPEC `x:int32` VAL_BOUND_32) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; INT_OF_NUM_ADD]]);;

(* An SBC's result: x - m - b, plus 2^32 on a borrow. *)
let NOHW_SBC = prove
 (`!(x:int32) m b.
     b <= 1
     ==> val(word_sub x (word_add (word m) (word b))) + val(word m:int32) + b =
         val x + 2 EXP 32 * bitval(~(val(word m:int32) + b <= val x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word m) (word b):int32 = word(val(word m:int32) + b)`
  SUBST1_TAC THENL [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND_32) THEN MP_TAC(ISPEC `word m:int32` VAL_BOUND_32) THEN
  SPEC_TAC(`val(word m:int32)`,`y:num`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32; bitval] THEN
  ASM_CASES_TAC `y + b < 2 EXP 32` THENL
   [ASM_SIMP_TAC[MOD_LT] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `y + b = 2 EXP 32` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* TEQ of two offsets from one pointer: equal iff the offsets are. *)
let NOHW_TEQ_EQ = prove
 (`!(x:int32) a b.
     a < 2 EXP 32 /\ b < 2 EXP 32
     ==> (val(word_xor (word_add x (word a)) (word_add x (word b))) = 0 <=> a = b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_XOR_EQ_0;
              WORD_RULE `!x y z:int32. word_add x y = word_add x z <=> y = z`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32]);;

(* One word of the subtraction, ending at its head again or past its BNE. *)
let NOHW_SUB_BODY = prove
 (`!k np rp tp n t j pc.
   j < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; np,4 * k; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x180) /\
         nohw_sub_inv k np rp tp n t j s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(if j + 1 < k then pc + 0x180 else pc + 0x198) /\
         nohw_sub_inv k np rp tp n t (j + 1) s)
    (MAYCHANGE [PC; R2; R3; R4; R6; R7] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_sub_inv] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add np (word(4 * j))) 4`;
    `aarch32_nowrap (word_add rp (word(4 * j))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * j))) 4`] THEN
  GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(rp,4 * j))` THEN
  GHOST_INTRO_TAC `cf:bool` `read CF` THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`tp:int32`; `k + 1`; `j:num`; `s0:aarch32state`; `t:num`] MONT32_LOAD) THEN
  MP_TAC(SPECL [`np:int32`; `k:num`; `j:num`; `s0:aarch32state`; `n:num`] MONT32_LOAD) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC]) THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--5) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOHW_SBC_CF; NOHW_WORD_ADD_ASSOC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NOHW_TEQ_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `4 * j + 4 = 4 * k <=> j + 1 = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [6] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < k ==> (j + 1 < k <=> ~(j + 1 = k))`] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC]) THEN
  (REWRITE_TAC[NOHW_BYTES_SNOC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`word(t DIV 2 EXP (32 * j)):int32`; `n DIV 2 EXP (32 * j)`;
                `bitval(~cf)`] NOHW_SBC) THEN
  REWRITE_TAC[BITVAL_BOUND] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `lo:num` (concl th) &&
     free_in `cf:bool` (concl th))) THEN
  REWRITE_TAC[NOHW_MOD_STEP] THEN
  REWRITE_TAC[ARITH_RULE `32 * (j + 1) = 32 * j + 32`; EXP_ADD] THEN
  NOHW_GEN_VALS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN CONV_TAC REAL_RING));;


(* At word j of the selection: z's low j words are kept, the difference d's
   where it did not borrow and t's low words tl where it did, and the rest
   of d and tl are still to come. *)
let nohw_copy_inv = new_definition
 `nohw_copy_inv (k:num) (rp:int32) (tp:int32) (tl:num) (d:num) (c:bool) (j:num) s <=>
    read R0 s = word_add tp (word(4 * k)) /\
    read R2 s = word_add rp (word(4 * j)) /\
    read R4 s = word_add tp (word(4 * j)) /\
    read SP s = tp /\ (read CF s <=> c) /\
    read (memory :> bytes(rp,4 * j)) s = (if c then d else tl) MOD 2 EXP (32 * j) /\
    read (memory :> bytes(word_add rp (word(4 * j)),4 * (k - j))) s =
      d DIV 2 EXP (32 * j) /\
    read (memory :> bytes(word_add tp (word(4 * j)),4 * (k - j))) s =
      tl DIV 2 EXP (32 * j)`;;

(* One word of the selection, which also wipes t's word. *)
let NOHW_COPY_BODY = prove
 (`!k rp tp tl d c j pc.
   j < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap rp (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x1a4) /\
         nohw_copy_inv k rp tp tl d c j s)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(if j + 1 < k then pc + 0x1a4 else pc + 0x1c0) /\
         nohw_copy_inv k rp tp tl d c (j + 1) s)
    (MAYCHANGE [PC; R2; R4; R5; R7] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,4 * k + 4)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL; SOME_FLAGS; nohw_copy_inv] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add rp (word(4 * j))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * j))) 4`] THEN
  ASM_CASES_TAC `c:bool` THEN ASM_REWRITE_TAC[]) THEN
  (GHOST_INTRO_TAC `lo:num` `read (memory :> bytes(rp,4 * j))` THEN
  SUBGOAL_THEN `k - j = (k - (j + 1)) + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP NOHW_BYTES_HEAD o check (fun th ->
     can (term_match [] `read (memory :> bytes(word_add p (word(4 * j)),4 * (m + 1))) s = v`)
         (concl th)))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC; NOHW_DIV_STEP] THEN REPEAT STRIP_TAC THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--6)) THEN
  (FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NOHW_TEQ_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `4 * j + 4 = 4 * k <=> j + 1 = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [7] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < k ==> (j + 1 < k <=> ~(j + 1 = k))`] THEN
  REWRITE_TAC[NOHW_BYTES_SNOC; NOHW_MOD_STEP] THEN
  REWRITE_TAC[ARITH_RULE `4 * (j + 1) = 4 * j + 4`; NOHW_WORD_ADD_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[]));;


let NOHW_BYTES_0 = prove
 (`!(p:int32) s. read (memory :> bytes(p,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* The final selection's arithmetic: with t below 2n, the difference d
   where t's top word covers the borrow, and t's low words otherwise, are
   t mod n. *)
let NOHW_FINAL_ARITH = prove
 (`!e n t d b.
     d < e /\ n < e /\ d + n = t MOD e + e * bitval b /\ t < 2 * n
     ==> (if bitval b <= t DIV e then d else t MOD e) = t MOD n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t DIV e < 2` MP_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t:num`; `e:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `b:bool` BITVAL_BOUND) THEN
  UNDISCH_TAC `d + n = t MOD e + e * bitval b` THEN
  SPEC_TAC(`bitval b`,`bb:num`) THEN
  SPEC_TAC(`t DIV e`,`th:num`) THEN SPEC_TAC(`t MOD e`,`tl:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  (SUBGOAL_THEN `th = 0 \/ th = 1` MP_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)]) THEN
  (SUBGOAL_THEN `bb = 0 \/ bb = 1` MP_TAC THENL
    [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES]) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `if n <= t then 1 else 0` THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let NOHW_SBC_CF0 = prove
 (`!(x:int32) b.
     (&(val x) - (&0 + &b):int = &(val(word_sub x (word b)))) <=> b <= val x`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:int32`; `0`; `b:num`] NOHW_SBC_CF) THEN
  REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES]);;

let NOHW_BYTES_LOW = prove
 (`!(p:int32) m s v.
     read (memory :> bytes(p,4 * (m + 1))) s = v
     ==> read (memory :> bytes(p,4 * m)) s = v MOD 2 EXP (32 * m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `32 * m = 8 * 4 * m`; READ_BYTES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `MIN (4 * (m + 1)) (4 * m) = 4 * m`]);;

(* The final reduction, 0x160 to 0x1c8: with t below 2m, z = t mod m. *)
let NOHW_FINAL = prove
 (`!k np rp tp n t pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; np,4 * k; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x160) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R3 s = word_add np (word(4 * k)) /\
         read SP s = tp /\
         read LR s = word(t DIV 2 EXP (32 * k)) /\
         read (memory :> bytes(np,4 * k)) s = n /\
         read (memory :> bytes(tp,4 * (k + 1))) s = t /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x1c8) /\
         read SP s = word_add tp (word(4 * k + 4)) /\
         (t < 2 * n ==> read (memory :> bytes(rp,4 * k)) s = t MOD n))
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; SP; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,4 * k + 4)])`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_AUP2_TAC `0` `k:num` `pc + 0x180` `pc + 0x198`
   `\j (s:aarch32state). nohw_sub_inv k np rp tp n t j s` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[nohw_sub_inv; ALL] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0; NOHW_BYTES_0; MOD_1; ADD_CLAUSES; MULT_CLAUSES] THEN
    MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
     [`aarch32_nowrap (word_add tp (word(4 * (k - 1) + 48))) 4`] THEN
    ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
    SUBGOAL_THEN `4 * (k - 1) + 4 = 4 * k` SUBST1_TAC THENL
     [ASM_ARITH_TAC; CONV_TAC WORD_RULE];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `n:num`; `t:num`;
                  `j:num`; `pc:num`] NOHW_SUB_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[]; REWRITE_TAC[]; REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    ALL_TAC]) THEN
  (REWRITE_TAC[nohw_sub_inv] THEN
  GHOST_INTRO_TAC `d:num` `read (memory :> bytes(rp,4 * k))` THEN
  GHOST_INTRO_TAC `cf:bool` `read CF` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `d + n MOD 2 EXP (32 * k) = t MOD 2 EXP (32 * k) + 2 EXP (32 * k) * bitval(~cf) /\
              d < 2 EXP (32 * k) /\ n < 2 EXP (32 * k) /\ t < 2 EXP (32 * (k + 1))` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP NOHW_BYTES_BOUND) ORELSE
    ASM_MESON_TAC[NOHW_BYTES_BOUND];
    STRIP_TAC] THEN
  ENSURES_WHILE_AUP2_TAC `0` `k:num` `pc + 0x1a4` `pc + 0x1c0`
   `\j (s:aarch32state). nohw_copy_inv k rp tp (t MOD 2 EXP (32 * k)) d
       (bitval(~cf) <= val(word(t DIV 2 EXP (32 * k)):int32)) j s`) THEN
  (REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[nohw_copy_inv] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0; NOHW_BYTES_0; MOD_1; DIV_1; SUB_0] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NOHW_BYTES_LOW o check (fun th ->
      can (term_match [] `read (memory :> bytes(tp,4 * (k + 1))) s = t`) (concl th))) THEN
    AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOHW_SBC_CF0]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `rp:int32`; `tp:int32`; `t MOD 2 EXP (32 * k)`; `d:num`;
                  `bitval(~cf) <= val(word(t DIV 2 EXP (32 * k)):int32)`;
                  `j:num`; `pc:num`] NOHW_COPY_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[]; REWRITE_TAC[]; REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    REWRITE_TAC[nohw_copy_inv; SUB_REFL; MULT_CLAUSES] THEN
    ENSURES_INIT_TAC "s0" THEN
    AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[NOHW_WORD_ADD_ASSOC]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `t DIV 2 EXP (32 * k) < 2 EXP 32` ASSUME_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
      ASM_REWRITE_TAC[ARITH_RULE `32 * k + 32 = 32 * (k + 1)`]; ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32] THEN
    REWRITE_TAC[COND_RAND; COND_RATOR; MOD_MOD_REFL] THEN ASM_SIMP_TAC[MOD_LT] THEN
    MP_TAC(ISPECL [`2 EXP (32 * k)`; `n:num`; `t:num`; `d:num`; `~cf`]
      NOHW_FINAL_ARITH) THEN
    UNDISCH_TAC `d + n MOD 2 EXP (32 * k) = t MOD 2 EXP (32 * k) + 2 EXP (32 * k) * bitval(~cf)` THEN
    ASM_SIMP_TAC[MOD_LT] THEN COND_CASES_TAC THEN REWRITE_TAC[]]));;

(* The Montgomery result: from 2^(32k) t = a b + Q n with Q below 2^(32k)
   and a b at most 2^(32k) n, t is below 2n and congruent to a b / 2^(32k). *)
let NOHW_MONT_ARITH = prove
 (`!k n w a b t q.
     (n * w + 1 == 0) (mod (2 EXP 32)) /\ 1 <= k /\
     q < 2 EXP (32 * k) /\ 2 EXP (32 * k) * t = a * b + q * n /\
     a * b <= 2 EXP (32 * k) * n
     ==> t < 2 * n /\ t MOD n = (inverse_mod n (2 EXP (32 * k)) * a * b) MOD n`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `2 EXP (32 * k) * t < 2 EXP (32 * k) * (2 * n)` MP_TAC THENL
     [ALL_TAC; SIMP_TAC[LT_MULT_LCANCEL]] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `x <= e * n /\ y < e * n ==> x + y < e * (2 * n)`) THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    SUBGOAL_THEN `~(n = 0)` (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(0 * w + 1 == 0) (mod (2 EXP 32))` THEN
    REWRITE_TAC[CONG; MULT_CLAUSES; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `coprime(2 EXP (32 * k),n)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP; COPRIME_2] THEN DISJ1_TAC THEN
    REWRITE_TAC[GSYM NOT_EVEN] THEN DISCH_TAC THEN
    UNDISCH_TAC `(n * w + 1 == 0) (mod (2 EXP 32))` THEN
    REWRITE_TAC[CONG_0_DIVIDES] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[DIVIDES_TRANS]
      `!e x. e divides x ==> 2 divides e ==> 2 divides x`)) THEN
    REWRITE_TAC[DIVIDES_2; EVEN_ADD; EVEN_MULT; ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (REWRITE_TAC[GSYM CONG] THEN
  SUBGOAL_THEN `(2 EXP (32 * k) * inverse_mod n (2 EXP (32 * k)) == 1) (mod n)` MP_TAC
  THENL [ASM_MESON_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_SYM]; ALL_TAC] THEN
  UNDISCH_TAC `2 EXP (32 * k) * t = a * b + q * n` THEN
  SPEC_TAC(`inverse_mod n (2 EXP (32 * k))`,`v:num`) THEN
  SPEC_TAC(`2 EXP (32 * k)`,`e:num`) THEN CONV_TAC NUMBER_RULE));;

(* Lines 0x020-0x1c8 of bn_mul_mont_nohw: the first pass, the remaining k - 1
   outer passes and the final reduction leave a b / 2^(32k) mod n at rp. *)
let NOHW_CORE = prove
 (`!k ap bp np rp tp n0p a b n w pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\ aarch32_nowrap n0p 4 /\
   ALL (nonoverlapping (tp,4 * k + 60))
       [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x20) /\
         read R0 s = word k /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read SP s = word_add tp (word(4 * k + 4)) /\
         read (memory :> bytes(ap,4 * k)) s = a /\
         read (memory :> bytes(bp,4 * k)) s = b /\
         read (memory :> bytes(np,4 * k)) s = n /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s = bp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = n0p /\
         read (memory :> bytes32 n0p) s = w)
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x1c8) /\
         read SP s = word_add tp (word(4 * k + 4)) /\
         (a * b <= 2 EXP (32 * k) * n
          ==> read (memory :> bytes(rp,4 * k)) s =
              (inverse_mod n (2 EXP (32 * k)) * a * b) MOD n))
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; SP; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 52)),4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 56)),4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 60)),4)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_AUP2_TAC `1` `k:num` `pc + 0xb8` `pc + 0x160`
   `\i (s:aarch32state). nohw_out_inv k ap bp np rp tp a b n w i s` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `n0p:int32`; `a:num`; `b:num`; `n:num`; `w:int32`; `pc:num`]
           NOHW_FIRST_PASS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[]; REWRITE_TAC[]; REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`; `tp:int32`;
                  `a:num`; `b:num`; `n:num`; `w:int32`; `i:num`; `pc:num`]
           NOHW_OUTER_BODY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[]; REWRITE_TAC[]; REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC];
    ALL_TAC] THEN
  GHOST_INTRO_TAC `t:num` `read (memory :> bytes(tp,4 * (k + 1)))` THEN
  MATCH_MP_TAC NOHW_PURE_PRE THEN
  EXISTS_TAC `?q. q < 2 EXP (32 * k) /\ 2 EXP (32 * k) * t = a * b + q * n` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[nohw_out_inv] THEN STRIP_TAC THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `b MOD 2 EXP (32 * k) = b` ASSUME_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_MESON_TAC[NOHW_BYTES_BOUND]; ALL_TAC] THEN
    UNDISCH_TAC `2 EXP (32 * k) * read (memory :> bytes (tp,4 * (k + 1))) s =
                 b MOD 2 EXP (32 * k) * a + q * n` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `Q:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `n:num`; `t:num`; `pc:num`]
         NOHW_FINAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[nohw_out_inv; LT_REFL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:num`; `n:num`; `val(w:int32)`; `a:num`; `b:num`; `t:num`; `Q:num`]
           NOHW_MONT_ARITH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_MESON_TAC[]];
    REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC]);;

(* The frame's facts for its fixed-offset top, which the pushes and pops use,
   and its scratch area, which the core uses. *)
let NOHW_CONTAINED_TOP = prove
 (`!(stk:int32) m d l len.
     m + d + l <= len
     ==> contained_modulo (2 EXP 32) (val(word_add stk (word d)),l)
                                     (val(word_sub stk (word m)),len)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[contained_modulo] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `m + d + i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONG] THEN
  MP_TAC(WORD_RULE `word_add (word_sub (stk:int32) (word m)) (word(m + d + i)) =
                    word_add (word_add stk (word d)) (word i)`) THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[ADD_ASSOC] THEN SIMP_TAC[]);;

let NOHW_CONTAINED_TOP0 = prove
 (`!(stk:int32) m l len.
     m + l <= len
     ==> contained_modulo (2 EXP 32) (val stk,l) (val(word_sub stk (word m)),len)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`stk:int32`; `m:num`; `0`; `l:num`; `len:num`] NOHW_CONTAINED_TOP) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

let NOHW_NONOVERLAPPING_TOP = prove
 (`!(stk:int32) m l x len.
     nonoverlapping (word_sub stk (word m),m + l) (x,len)
     ==> nonoverlapping (stk,l) (x,len)`,
  REWRITE_TAC[nonoverlapping] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[NONOVERLAPPING_MODULO_SUBREGIONS; CONTAINED_MODULO_REFL; LE_REFL]
   `contained_modulo n (a',l') (a,l)
    ==> nonoverlapping_modulo n (a,l) (b,k) ==> nonoverlapping_modulo n (a',l') (b,k)`) THEN
  REWRITE_TAC[DIMINDEX_32] THEN MATCH_MP_TAC NOHW_CONTAINED_TOP0 THEN ARITH_TAC);;

let NOHW_NOWRAP_TOP = prove
 (`!(stk:int32) m l.
     aarch32_nowrap (word_sub stk (word m)) (m + l) /\ m + l <= 2 EXP 32
     ==> aarch32_nowrap stk l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aarch32_nowrap] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(stk:int32) = val(word_add (word_sub stk (word m)) (word m):int32)`
  SUBST1_TAC THENL [AP_TERM_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN CONV_TAC MOD_DOWN_CONV THEN
  MP_TAC(SPECL [`val(word_sub stk (word m):int32) + m`; `2 EXP 32`] MOD_LE) THEN
  ASM_ARITH_TAC);;

let NOHW_NONOVERLAPPING_PREFIX = prove
 (`!(a:int32) m l x len.
     nonoverlapping (a,m + l) (x,len) ==> nonoverlapping (a,m) (x,len)`,
  REWRITE_TAC[nonoverlapping] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`val(a:int32)`; `m + l:num`; `val(x:int32)`; `len:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL; LE_ADD]);;

let NOHW_NONOVERLAPPING_ADJ = prove
 (`!(x:int32) m l.
     m + l <= 2 EXP 32 ==> nonoverlapping (word_sub x (word m),m) (x,l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo; DIMINDEX_32; NOT_EXISTS_THM] THEN
  SUBGOAL_THEN `val(x:int32) = (val(word_sub x (word m):int32) + m) MOD 2 EXP 32`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `val(x:int32) = val(word_add (word_sub x (word m)) (word m):int32)`
    SUBST1_TAC THENL [AP_TERM_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN CONV_TAC MOD_DOWN_CONV THEN
    REFL_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`val(word_sub x (word m):int32)`,`v:num`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`] THEN
  STRIP_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  SUBGOAL_THEN `(v + m) + j = (v + i) + ((m + j) - i)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM CONG; NUMBER_RULE `(a == a + d) (mod n) <=> n divides d`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

(* The core's postcondition, without the loaded-code fact the big step
   reestablishes itself. *)
let NOHW_ENSURES_POST_DROP = prove
 (`!(step:A->A->bool) P A Q C h.
     (h ==> ensures step P (\s. A s /\ Q s) C) ==> (h ==> ensures step P Q C)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `h:bool`)) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP NOHW_ENSURES_WEAKEN) THEN
  SIMP_TAC[SUBSUMED_REFL]);;

(* The whole subroutine for k >= 2, the only sizes rind passes: the prologue
   saves R0, R2 and R4-R12 and LR below the caller's stack pointer, reads n0p
   and k from its two stack arguments, and builds the 4k + 4 byte scratch
   area below them; the epilogue pops the saved registers and returns 1. *)
let BN_MUL_MONT_NOHW_SUBROUTINE_CORRECT = prove
 (`!rp ap bp np n0p k a b n w pc stackpointer returnaddress.
     2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
     (n * val(w:int32) + 1 == 0) (mod (2 EXP 32)) /\
     aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
     aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
     aarch32_nowrap n0p 4 /\
     aarch32_nowrap (word_sub stackpointer (word(4 * k + 52))) (4 * k + 60) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word(4 * k + 52)),4 * k + 60))
         [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4] /\
     nonoverlapping (rp,4 * k) (np,4 * k) /\ nonoverlapping (rp,4 * k) (word pc,0x1d8)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
               read PC s = word pc /\ read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [rp; ap; bp; np] s /\
               read (memory :> bytes32 stackpointer) s = n0p /\
               read (memory :> bytes32 (word_add stackpointer (word 4))) s = word k /\
               read (memory :> bytes(ap,4 * k)) s = a /\
               read (memory :> bytes(bp,4 * k)) s = b /\
               read (memory :> bytes(np,4 * k)) s = n /\
               read (memory :> bytes32 n0p) s = w)
          (\s. read PC s = returnaddress /\ C_RETURN s = word 1 /\
               (a * b <= 2 EXP (32 * k) * n
                ==> read (memory :> bytes(rp,4 * k)) s =
                    (inverse_mod n (2 EXP (32 * k)) * a * b) MOD n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(rp,4 * k);
                      memory :> bytes(word_sub stackpointer (word(4 * k + 52)),4 * k + 4);
                      memory :> bytes(word_sub stackpointer (word 48),56)])`,
  REWRITE_TAC[ALL; C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
  WORD_FORALL_OFFSET_TAC 48 THEN X_GEN_TAC `stk:int32` THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add stk (word 48)) (word 48):int32 = stk`] THEN
  SUBGOAL_THEN `word_sub (word_add stk (word 48)) (word(4 * k + 52)):int32 =
                word_sub stk (word(4 * k + 4))` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `4 * k + 52 = (4 * k + 4) + 48`; GSYM WORD_ADD] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV)) THEN
  SUBGOAL_THEN `ALL (nonoverlapping (stk:int32,56))
                    [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4]`
  MP_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NOHW_NONOVERLAPPING_TOP THEN
    EXISTS_TAC `4 * k + 4` THEN
    ASM_REWRITE_TAC[ARITH_RULE `(4 * k + 4) + 56 = 4 * k + 60`];
    REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (stk:int32) 56` ASSUME_TAC THENL
   [MATCH_MP_TAC NOHW_NOWRAP_TOP THEN EXISTS_TAC `4 * k + 4` THEN
    ASM_REWRITE_TAC[ARITH_RULE `(4 * k + 4) + 56 = 4 * k + 60`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_sub stk (word(4 * k + 4)):int32,4 * k + 4) (word pc,472) /\
                nonoverlapping (word_sub stk (word(4 * k + 4)):int32,4 * k + 4) (stk,56)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NOHW_NONOVERLAPPING_PREFIX THEN EXISTS_TAC `56` THEN
      ASM_REWRITE_TAC[ARITH_RULE `(4 * k + 4) + 56 = 4 * k + 60`];
      MATCH_MP_TAC NOHW_NONOVERLAPPING_ADJ THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--4) THEN
  SUBGOAL_THEN `~read NF s4 /\ ~read VF s4` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word k) (word 2):int32 = word(k - 2)` SUBST1_TAC THENL
     [ASM_MESON_TAC[WORD_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN `ival(word k:int32) = &k /\ ival(word(k - 2):int32) = &(k - 2)`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN
      (MATCH_MP_TAC(MESON[IVAL_EQ_VAL]
       `val(x:int32) < 2 EXP (dimindex(:32) - 1) /\ val x = m ==> ival x = &m`) THEN
      REWRITE_TAC[DIMINDEX_32; VAL_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `k MOD 4294967296 = k /\ (k - 2) MOD 4294967296 = k - 2`
       (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);
      ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN UNDISCH_TAC `2 <= k` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let t = concl th in
    is_eq t && (lhs t = `read NF s4` || lhs t = `read VF s4`)))) THEN
  STRIP_TAC THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (5--8) THEN
  MP_TAC(MATCH_MP NOHW_ENSURES_POST_DROP (SPECL
   [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`;
    `word_sub stk (word(4 * k + 4)):int32`; `n0p:int32`;
    `a:num`; `b:num`; `n:num`; `w:int32`; `pc:num`] NOHW_CORE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  SUBGOAL_THEN `4 * (k - 1) + 48 = (4 * k + 4) + 40 /\ 4 * (k - 1) + 52 = (4 * k + 4) + 44 /\
                4 * (k - 1) + 56 = (4 * k + 4) + 48 /\ 4 * (k - 1) + 60 = (4 * k + 4) + 52`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub (x:int32) (word m)) (word(m + d)) =
                         word_add x (word d)`;
              WORD_RULE `word_add (word_sub (x:int32) (word m)) (word m) = x`;
              SOME_FLAGS] THEN
  AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s9" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (10--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The public trace: the branches and addresses depend only on the pointers, *)
(* k, SP and the code and return addresses, and stay within the operands    *)
(* and the frame.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Rewrites the assumption on ZF, from a CMP or TEQ of two offsets from one
   pointer, to the loop's exit test eq. *)
let NOHW_ZF_TAC (cmp_eq:thm) (eq:term) : tactic =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) cmp_eq t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN eq SUBST1_TAC THENL [ASM_ARITH_TAC; DISCH_TAC];;

(* A body lemma's postcondition: the next PC, the advanced pointers, and the
   trace. A case split on a flag fixes the trace function in its first case,
   so the second must match it instead. *)
let NOHW_BODY_POST_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
         DISCHARGE_SAFETY_PROPERTY_TAC;
         HINT_EXISTS_REFL_TAC THEN REPEAT CONJ_TAC THEN
         FIRST [REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN NO_TAC; BETA_TAC THEN REFL_TAC;
                DISCHARGE_MEMACCESS_INBOUNDS_TAC]];;

(* One word of the first pass, 0x068 back to 0x068 or on to 0x098. *)
let NOHW_FIRST_BODY_SAFE = prove
 (`exists f_events. !e k ap np tp m pc.
   m + 1 < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x68) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * (m + 1))) /\
         read R3 s = word_add np (word(4 * (m + 1))) /\
         read R4 s = word_add tp (word(4 * m)) /\
         read events s = e)
    (\s. read PC s = word(if m + 2 < k then pc + 0x68 else pc + 0x98) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * (m + 2))) /\
         read R3 s = word_add np (word(4 * (m + 2))) /\
         read R4 s = word_add tp (word(4 * (m + 1))) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k ap np tp m pc /\
           memaccess_inbounds e2 [ap,4 * k; np,4 * k; tp,4 * k + 60] [tp,4 * k + 60])
    (MAYCHANGE [PC; R1; R3; R4; R5; R6; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4)])`,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add ap (word(4 * (m + 1)))) 4`;
    `aarch32_nowrap (word_add np (word(4 * (m + 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * m))) 4`] THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--11) THEN
  NOHW_ZF_TAC NOHW_CMP_EQ `4 * m + 4 = 4 * (k - 1) <=> m + 2 = k` THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [12] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `m + 1 < k ==> (m + 2 < k <=> ~(m + 2 = k))`] THEN
  NOHW_BODY_POST_TAC);;

(* One word of the inner loop, 0x0f4 back to 0x0f4 or on to 0x12c. *)
let NOHW_INNER_BODY_SAFE = prove
 (`exists f_events. !e k ap np tp m pc.
   m + 1 < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xf4) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * (m + 1))) /\
         read R3 s = word_add np (word(4 * (m + 1))) /\
         read R4 s = word_add tp (word(4 * m)) /\
         read events s = e)
    (\s. read PC s = word(if m + 2 < k then pc + 0xf4 else pc + 0x12c) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * (m + 2))) /\
         read R3 s = word_add np (word(4 * (m + 2))) /\
         read R4 s = word_add tp (word(4 * (m + 1))) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k ap np tp m pc /\
           memaccess_inbounds e2 [ap,4 * k; np,4 * k; tp,4 * k + 60] [tp,4 * k + 60])
    (MAYCHANGE [PC; R1; R3; R4; R5; R6; R7; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4)])`,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add ap (word(4 * (m + 1)))) 4`;
    `aarch32_nowrap (word_add np (word(4 * (m + 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * m))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * m + 8))) 4`] THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--13) THEN
  NOHW_ZF_TAC NOHW_CMP_EQ `4 * m + 4 = 4 * (k - 1) <=> m + 2 = k` THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [14] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `m + 1 < k ==> (m + 2 < k <=> ~(m + 2 = k))`] THEN
  NOHW_BODY_POST_TAC);;

(* One word of the subtraction, 0x180 back to 0x180 or on to 0x198. *)
let NOHW_SUB_BODY_SAFE = prove
 (`exists f_events. !e k np rp tp j pc.
   j < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x180) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read R2 s = word_add rp (word(4 * j)) /\
         read R3 s = word_add np (word(4 * j)) /\
         read R4 s = word_add tp (word(4 * j)) /\
         read events s = e)
    (\s. read PC s = word(if j + 1 < k then pc + 0x180 else pc + 0x198) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read R2 s = word_add rp (word(4 * (j + 1))) /\
         read R3 s = word_add np (word(4 * (j + 1))) /\
         read R4 s = word_add tp (word(4 * (j + 1))) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k np rp tp j pc /\
           memaccess_inbounds e2 [np,4 * k; rp,4 * k; tp,4 * k + 60] [rp,4 * k])
    (MAYCHANGE [PC; R2; R3; R4; R6; R7] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k)])`,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add np (word(4 * j))) 4`;
    `aarch32_nowrap (word_add rp (word(4 * j))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * j))) 4`] THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--5) THEN
  NOHW_ZF_TAC NOHW_TEQ_EQ `4 * j + 4 = 4 * k <=> j + 1 = k` THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [6] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < k ==> (j + 1 < k <=> ~(j + 1 = k))`] THEN
  NOHW_BODY_POST_TAC);;

(* One word of the selection, 0x1a4 back to 0x1a4 or on to 0x1c0. Its
   conditional moves need the borrow decided, though neither choice changes
   an address. *)
let NOHW_COPY_BODY_SAFE = prove
 (`exists f_events. !e k rp tp j pc.
   j < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap rp (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8) /\
   nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x1a4) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read R2 s = word_add rp (word(4 * j)) /\
         read R4 s = word_add tp (word(4 * j)) /\
         read events s = e)
    (\s. read PC s = word(if j + 1 < k then pc + 0x1a4 else pc + 0x1c0) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read R2 s = word_add rp (word(4 * (j + 1))) /\
         read R4 s = word_add tp (word(4 * (j + 1))) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k rp tp j pc /\
           memaccess_inbounds e2 [rp,4 * k; tp,4 * k + 60] [rp,4 * k; tp,4 * k + 60])
    (MAYCHANGE [PC; R2; R4; R5; R7] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,4 * k + 4)])`,
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add rp (word(4 * j))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * j))) 4`] THEN
  ENSURES_INIT_TAC "s0" THEN
  ASM_CASES_TAC `read CF s0` THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--6) THEN
  NOHW_ZF_TAC NOHW_TEQ_EQ `4 * j + 4 = 4 * k <=> j + 1 = k` THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC [7] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < k ==> (j + 1 < k <=> ~(j + 1 = k))`] THEN
  NOHW_BODY_POST_TAC);;

(* The trace equation a big step leaves, substituted everywhere. *)
let NOHW_SUBST_TRACE_TAC =
  FIRST_X_ASSUM(fun th ->
    let l = lhs(concl th) in
    if is_var l && type_of l = `:aarch32_uarch_event list` then SUBST_ALL_TAC th
    else failwith "expected a trace equality");;

(* A loop's entry: no iterations, so an empty trace. *)
let NOHW_LOOP_START_TAC =
  ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 ENUMERATEL; APPEND; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0;
               ARITH_RULE `2 <= k ==> 0 < k - 1`] THEN
  REWRITE_TAC[memaccess_inbounds_def; ALL];;

(* One iteration of a loop from its body lemma, labelled "body": the big step,
   then the trace's next term and its accesses. *)
let NOHW_LOOP_STEP_TAC (args:term list) : tactic =
  ENSURES_INIT_TAC "s0" THEN
  USE_THEN "body" (MP_TAC o SPECL (`read events s0` :: args)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s1" THEN
  NOHW_SUBST_TRACE_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[ARITH_RULE `(i + 1) + 1 = i + 2 /\ (i + 1 < k - 1 <=> i + 2 < k)`] THEN
  ASM_REWRITE_TAC[ENUMERATEL_ADD1; APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND];;

(* A loop's exit, after its last iteration. *)
let NOHW_LOOP_EXIT_TAC =
  ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= k ==> (k - 1) + 1 = k`];;

(* The first pass's loop over words 1 to k - 1 of x and m. *)
let NOHW_FIRST_LOOP_SAFE = prove
 (`!k ap np tp pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x68) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word 4) /\
         read R3 s = word_add np (word 4) /\
         read R4 s = tp /\ read events s = e)
    (\s. read PC s = word(pc + 0x98) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * k)) /\
         read R3 s = word_add np (word(4 * k)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,4 * k; np,4 * k; tp,4 * k + 60] [tp,4 * k + 60])
    (MAYCHANGE [PC; R1; R3; R4; R5; R6; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:num->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NOHW_FIRST_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL (k - 1) (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np tp i pc)` THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP2_TAC `k - 1` `pc + 0x68` `pc + 0x98`
   `\i s. read R0 s = word_add tp (word(4 * (k - 1))) /\
          read R1 s = word_add ap (word(4 * (i + 1))) /\
          read R3 s = word_add np (word(4 * (i + 1))) /\
          read R4 s = word_add tp (word(4 * i)) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k ap np tp i pc))
            [ap,4 * k; np,4 * k; tp,4 * k + 60] [tp,4 * k + 60]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    NOHW_LOOP_START_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NOHW_LOOP_STEP_TAC [`k:num`; `ap:int32`; `np:int32`; `tp:int32`; `i:num`; `pc:num`];
    NOHW_LOOP_EXIT_TAC]);;

(* The inner loop over words 1 to k - 1 of x and m. *)
let NOHW_INNER_LOOP_SAFE = prove
 (`!k ap np tp pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap np (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xf4) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word 4) /\
         read R3 s = word_add np (word 4) /\
         read R4 s = tp /\ read events s = e)
    (\s. read PC s = word(pc + 0x12c) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * k)) /\
         read R3 s = word_add np (word(4 * k)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,4 * k; np,4 * k; tp,4 * k + 60] [tp,4 * k + 60])
    (MAYCHANGE [PC; R1; R3; R4; R5; R6; R7; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:num->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NOHW_INNER_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL (k - 1) (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np tp i pc)` THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP2_TAC `k - 1` `pc + 0xf4` `pc + 0x12c`
   `\i s. read R0 s = word_add tp (word(4 * (k - 1))) /\
          read R1 s = word_add ap (word(4 * (i + 1))) /\
          read R3 s = word_add np (word(4 * (i + 1))) /\
          read R4 s = word_add tp (word(4 * i)) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k ap np tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k ap np tp i pc))
            [ap,4 * k; np,4 * k; tp,4 * k + 60] [tp,4 * k + 60]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    NOHW_LOOP_START_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NOHW_LOOP_STEP_TAC [`k:num`; `ap:int32`; `np:int32`; `tp:int32`; `i:num`; `pc:num`];
    NOHW_LOOP_EXIT_TAC]);;

(* The subtraction's loop over the k words. *)
let NOHW_SUB_LOOP_SAFE = prove
 (`!k np rp tp pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x180) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read R2 s = rp /\ read R3 s = np /\ read R4 s = tp /\
         read events s = e)
    (\s. read PC s = word(pc + 0x198) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read R2 s = word_add rp (word(4 * k)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [np,4 * k; rp,4 * k; tp,4 * k + 60] [rp,4 * k])
    (MAYCHANGE [PC; R2; R3; R4; R6; R7] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:num->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NOHW_SUB_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL k (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k np rp tp i pc)` THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP2_TAC `k:num` `pc + 0x180` `pc + 0x198`
   `\i s. read R0 s = word_add tp (word(4 * k)) /\
          read R2 s = word_add rp (word(4 * i)) /\
          read R3 s = word_add np (word(4 * i)) /\
          read R4 s = word_add tp (word(4 * i)) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->int32->int32->num->num->aarch32_uarch_event list) k np rp tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k np rp tp i pc))
            [np,4 * k; rp,4 * k; tp,4 * k + 60] [rp,4 * k]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    NOHW_LOOP_START_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NOHW_LOOP_STEP_TAC [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `i:num`; `pc:num`];
    NOHW_LOOP_EXIT_TAC]);;

(* The selection's loop over the k words. *)
let NOHW_COPY_LOOP_SAFE = prove
 (`!k rp tp pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap rp (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8) /\
   nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x1a4) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read R2 s = rp /\ read R4 s = tp /\
         read events s = e)
    (\s. read PC s = word(pc + 0x1c0) /\
         read R0 s = word_add tp (word(4 * k)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [rp,4 * k; tp,4 * k + 60] [rp,4 * k; tp,4 * k + 60])
    (MAYCHANGE [PC; R2; R4; R5; R7] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,4 * k + 4)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:num->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NOHW_COPY_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL k (\i. (f:num->int32->int32->num->num->aarch32_uarch_event list) k rp tp i pc)` THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP2_TAC `k:num` `pc + 0x1a4` `pc + 0x1c0`
   `\i s. read R0 s = word_add tp (word(4 * k)) /\
          read R2 s = word_add rp (word(4 * i)) /\
          read R4 s = word_add tp (word(4 * i)) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->int32->num->num->aarch32_uarch_event list) k rp tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k rp tp i pc))
            [rp,4 * k; tp,4 * k + 60] [rp,4 * k; tp,4 * k + 60]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    NOHW_LOOP_START_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NOHW_LOOP_STEP_TAC [`k:num`; `rp:int32`; `tp:int32`; `i:num`; `pc:num`];
    NOHW_LOOP_EXIT_TAC]);;

(* One pass of the outer loop, 0x0b8 back to 0x0b8 or on to 0x160, around
   the inner loop. The inner loop's trace function must carry the prefix
   f_events_callee, the only free name FULL_UNIFY_F_EVENTS_TAC lets the
   pass's trace contain. Its MOVNE needs the exit test decided, so each case
   rewrites its back edge to the form both share. *)
let NOHW_OUTER_BODY_SAFE = prove
 (`exists f_events. !e k ap bp np tp m pc.
   m + 1 < k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8)
   ==> ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xb8) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * k)) /\
         read R3 s = word_add np (word(4 * k)) /\
         read R4 s = word_add bp (word(4 * m)) /\
         read R7 s = tp /\ read SP s = tp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s =
           word_add bp (word(4 * m)) /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
           word_add bp (word(4 * (k - 1))) /\
         read events s = e)
    (\s. read PC s = word(if m + 2 < k then pc + 0xb8 else pc + 0x160) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * k)) /\
         read R3 s = word_add np (word(4 * k)) /\
         read R4 s = word_add bp (word(4 * (m + 1))) /\
         read R7 s = (if m + 2 < k then tp else word_add bp (word(4 * (k - 1)))) /\
         read SP s = tp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s =
           word_add bp (word(4 * (m + 1))) /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
           word_add bp (word(4 * (k - 1))) /\
         exists e2. read events s = APPEND e2 e /\ e2 = f_events k ap bp np tp m pc /\
           memaccess_inbounds e2 [ap,4 * k; bp,4 * k; np,4 * k; tp,4 * k + 60]
                                 [tp,4 * k + 60])
    (MAYCHANGE [PC; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 52)),4)])`,
  X_CHOOSE_THEN `f_events_callee_inner:num->int32->int32->int32->num->aarch32_uarch_event list`
    (LABEL_TAC "inner")
    (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] NOHW_INNER_LOOP_SAFE) THEN
  META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add bp (word(4 * m + 4))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 4))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 52))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 56))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 60))) 4`] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--2) THEN
  NOHW_FIX_TAC `read R7 s2 = word(4 * (k - 1))` [NOHW_REWIND; ARITH_RULE `m + 1 < k ==> 1 <= k`] THEN
  NOHW_FIX_TAC `read R1 s2 = word_add ap (word 4)` [NOHW_REWIND; ARITH_RULE `m + 1 < k ==> 1 <= k`] THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (3--4) THEN
  NOHW_FIX_TAC `read R3 s4 = word_add np (word 4)` [NOHW_REWIND; ARITH_RULE `m + 1 < k ==> 1 <= k`] THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (5--15) THEN
  USE_THEN "inner" (MP_TAC o SPECL [`k:num`; `ap:int32`; `np:int32`; `tp:int32`; `pc:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN(MP_TAC o SPEC `read events s15`)] THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s16" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (17--27) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match [] `read ZF s <=> x`) (concl th))) THEN
  REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN
  W(fun (asl,w) -> let t = rand(lhand w) in
     MP_TAC(PART_MATCH (lhand o rand) NOHW_CMP_EQ t)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `4 * m + 4 = 4 * (k - 1) <=> m + 2 = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `m + 1 < k ==> (m + 2 < k <=> ~(m + 2 = k))`] THEN
  ASM_CASES_TAC `m + 2 = k` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (28--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST (map (fun (d,b) ->
    SUBGOAL_THEN (subst [d,`d:num`; b,`b:bool`]
      `EventJump (word(pc + 0x15c):int32,word(pc + d),b) =
       EventJump (word(pc + 0x15c),word(if m + 2 < k then pc + 0xb8 else pc + 0x160),(m + 2 < k))`)
    (fun th -> ONCE_REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[ARITH_RULE `m + 1 < k ==> (m + 2 < k <=> ~(m + 2 = k))`] THEN NO_TAC; ALL_TAC])
   [`0xb8`,`T`; `0x160`,`F`]) THEN
  NOHW_BODY_POST_TAC);;

(* The outer loop over words 1 to k - 1 of y. *)
let NOHW_OUTER_LOOP_SAFE = prove
 (`!k ap bp np tp pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap tp (4 * k + 60) /\
   nonoverlapping (tp,4 * k + 60) (word pc,0x1d8)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0xb8) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R1 s = word_add ap (word(4 * k)) /\
         read R3 s = word_add np (word(4 * k)) /\
         read R4 s = bp /\ read R7 s = tp /\ read SP s = tp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s = bp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
           word_add bp (word(4 * (k - 1))) /\
         read events s = e)
    (\s. read PC s = word(pc + 0x160) /\
         read R0 s = word_add tp (word(4 * (k - 1))) /\
         read R3 s = word_add np (word(4 * k)) /\
         read SP s = tp /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta [ap,4 * k; bp,4 * k; np,4 * k; tp,4 * k + 60]
                                  [tp,4 * k + 60])
    (MAYCHANGE [PC; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 52)),4)])`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `f:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list`
    (LABEL_TAC "body") NOHW_OUTER_BODY_SAFE THEN
  EXISTS_TAC `ENUMERATEL (k - 1) (\i. (f:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k ap bp np tp i pc)` THEN
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP2_TAC `k - 1` `pc + 0xb8` `pc + 0x160`
   `\i s. read R0 s = word_add tp (word(4 * (k - 1))) /\
          read R1 s = word_add ap (word(4 * k)) /\
          read R3 s = word_add np (word(4 * k)) /\
          read R4 s = word_add bp (word(4 * i)) /\
          read R7 s = (if i < k - 1 then tp else word_add bp (word(4 * (k - 1)))) /\
          read SP s = tp /\
          read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s =
            word_add bp (word(4 * i)) /\
          read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 60)))) s =
            word_add bp (word(4 * (k - 1))) /\
          read events s = APPEND (ENUMERATEL i (\i. (f:num->int32->int32->int32->int32->num->num->aarch32_uarch_event list) k ap bp np tp i pc)) e /\
          memaccess_inbounds (ENUMERATEL i (\i. f k ap bp np tp i pc))
            [ap,4 * k; bp,4 * k; np,4 * k; tp,4 * k + 60] [tp,4 * k + 60]` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    NOHW_LOOP_START_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    NOHW_LOOP_STEP_TAC
      [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `tp:int32`; `i:num`; `pc:num`];
    NOHW_LOOP_EXIT_TAC]);;

(* Replaces the assumption `read c s = x` by tm, `read c s = y`, where word
   arithmetic proves x = y. *)
let NOHW_FIX_WORD_TAC (tm:term) : tactic =
  SUBGOAL_THEN tm MP_TAC THENL
   [ASM_REWRITE_TAC[NOHW_WORD_ADD_ASSOC] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try lhs(concl th) = lhs tm with Failure _ -> false)) THEN
  DISCH_TAC;;

(* Exposes each run of concrete events between the loops' traces as an
   append, so that a left-associated trace splits at e. *)
let rec NOHW_PREFIXES_CONV tm =
  if is_comb tm then (TRY_CONV CONS_TO_APPEND_CONV THENC RAND_CONV NOHW_PREFIXES_CONV) tm
  else REFL tm;;

(* A trace's accesses: each loop's from its lemma, and each concrete one's
   within an operand or the frame, whose top the prologue addresses from the
   saved registers' base rather than from tp. *)
let NOHW_INBOUNDS_TAC =
  let contained = FIRST [CONTAINED_TAC;
    MATCH_MP_TAC NOHW_CONTAINED_TOP THEN ASM_ARITH_TAC;
    MATCH_MP_TAC NOHW_CONTAINED_TOP0 THEN ASM_ARITH_TAC] in
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
  (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE
   (REWRITE_TAC[memaccess_inbounds_def; ALL; EX; CONTAINED_MODULO_TRIVIAL; DIMINDEX_32] THEN
    REPEAT CONJ_TAC THEN
    REPEAT ((DISJ1_TAC THEN contained) ORELSE DISJ2_TAC ORELSE contained)));;

(* Lines 0x020-0x1c8: the first pass, the outer loop, and the final
   reduction, as NOHW_CORE. *)
let NOHW_CORE_SAFE = prove
 (`!k ap bp np rp tp n0p pc.
   2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
   aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
   aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
   aarch32_nowrap tp (4 * k + 60) /\ aarch32_nowrap n0p 4 /\
   ALL (nonoverlapping (tp,4 * k + 60)) [word pc,0x1d8; rp,4 * k] /\
   nonoverlapping (rp,4 * k) (word pc,0x1d8)
   ==> ?delta. !e. ensures aarch32
    (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
         read PC s = word(pc + 0x20) /\
         read R0 s = word k /\ read R1 s = ap /\ read R2 s = bp /\ read R3 s = np /\
         read SP s = word_add tp (word(4 * k + 4)) /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 48)))) s = rp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 52)))) s = bp /\
         read (memory :> bytes32 (word_add tp (word(4 * (k - 1) + 56)))) s = n0p /\
         read events s = e)
    (\s. read PC s = word(pc + 0x1c8) /\
         read SP s = word_add tp (word(4 * k + 4)) /\
         read events s = APPEND delta e /\
         memaccess_inbounds delta
           [ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4; tp,4 * k + 60]
           [rp,4 * k; tp,4 * k + 60])
    (MAYCHANGE [PC; R0; R1; R2; R3; R4; R5; R6; R7; R8; R10; R11; R12; SP; LR] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(rp,4 * k); memory :> bytes(tp,4 * k + 4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 52)),4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 56)),4);
                memory :> bytes(word_add tp (word(4 * (k - 1) + 60)),4)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `ap:int32`; `np:int32`; `tp:int32`; `pc:num`] NOHW_FIRST_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `first:aarch32_uarch_event list` (LABEL_TAC "first"))] THEN
  MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `tp:int32`; `pc:num`]
    NOHW_OUTER_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `outer:aarch32_uarch_event list` (LABEL_TAC "outer"))] THEN
  MP_TAC(SPECL [`k:num`; `np:int32`; `rp:int32`; `tp:int32`; `pc:num`] NOHW_SUB_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `sub:aarch32_uarch_event list` (LABEL_TAC "sub"))] THEN
  MP_TAC(SPECL [`k:num`; `rp:int32`; `tp:int32`; `pc:num`] NOHW_COPY_LOOP_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
    `copy:aarch32_uarch_event list` (LABEL_TAC "copy"))] THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MP_TAC(SPECL [`tp:int32`; `k:num`] NOHW_FRAME_SETUP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL [NOHW_NOWRAP_TAC; ALL_TAC])
   [`aarch32_nowrap (word_add tp (word(4 * (k - 1)))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 4))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 48))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 52))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 56))) 4`;
    `aarch32_nowrap (word_add tp (word(4 * (k - 1) + 60))) 4`] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--18) THEN
  REMOVE_THEN "first" (MP_TAC o SPEC `read events s18`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s19" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (20--27) THEN
  REMOVE_THEN "outer" (MP_TAC o SPEC `read events s27`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s28" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (29--36) THEN
  SUBGOAL_THEN `4 * (k - 1) + 4 = 4 * k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  NOHW_FIX_WORD_TAC `read R0 s36 = word_add tp (word(4 * k))` THEN
  NOHW_FIX_WORD_TAC `read R5 s36 = word(4 * k)` THEN
  NOHW_FIX_WORD_TAC `read R3 s36 = np` THEN
  REMOVE_THEN "sub" (MP_TAC o SPEC `read events s36`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s37" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (38--40) THEN
  NOHW_FIX_WORD_TAC `read R2 s40 = rp` THEN
  REMOVE_THEN "copy" (MP_TAC o SPEC `read events s40`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s41" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (42--43) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NOHW_WORD_ADD_ASSOC];
    CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]);;

(* The whole subroutine's trace for k >= 2: its branches and addresses
   depend only on the pointers, k, SP and the return address, and it reads
   only the operands, n0p and the frame, which reaches the two stack
   arguments, and writes only z and the frame. *)
let BN_MUL_MONT_NOHW_SUBROUTINE_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!rp ap bp np n0p k pc stackpointer returnaddress.
     2 <= k /\ 4 * k + 60 <= 2 EXP 32 /\
     aarch32_nowrap ap (4 * k) /\ aarch32_nowrap bp (4 * k) /\
     aarch32_nowrap np (4 * k) /\ aarch32_nowrap rp (4 * k) /\
     aarch32_nowrap n0p 4 /\
     aarch32_nowrap (word_sub stackpointer (word(4 * k + 52))) (4 * k + 60) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word(4 * k + 52)),4 * k + 60))
         [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4] /\
     nonoverlapping (rp,4 * k) (word pc,0x1d8)
     ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) bn_mul_mont_nohw_mc /\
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
                  word_sub stackpointer (word(4 * k + 52)),4 * k + 60]
                 [rp,4 * k; word_sub stackpointer (word(4 * k + 52)),4 * k + 60])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(rp,4 * k);
                      memory :> bytes(word_sub stackpointer (word(4 * k + 52)),4 * k + 4);
                      memory :> bytes(word_sub stackpointer (word 48),56)])`,
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`stackpointer:int32`,`stackpointer:int32`) THEN
  WORD_FORALL_OFFSET_TAC 48 THEN X_GEN_TAC `stk:int32` THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add stk (word 48)) (word 48):int32 = stk`] THEN
  SUBGOAL_THEN `word_sub (word_add stk (word 48)) (word(4 * k + 52)):int32 =
                word_sub stk (word(4 * k + 4))` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `4 * k + 52 = (4 * k + 4) + 48`; GSYM WORD_ADD] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV)) THEN
  SUBGOAL_THEN `ALL (nonoverlapping (stk:int32,56))
                    [word pc,0x1d8; ap,4 * k; bp,4 * k; np,4 * k; rp,4 * k; n0p,4]`
  MP_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NOHW_NONOVERLAPPING_TOP THEN
    EXISTS_TAC `4 * k + 4` THEN
    ASM_REWRITE_TAC[ARITH_RULE `(4 * k + 4) + 56 = 4 * k + 60`];
    REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (stk:int32) 56` ASSUME_TAC THENL
   [MATCH_MP_TAC NOHW_NOWRAP_TOP THEN EXISTS_TAC `4 * k + 4` THEN
    ASM_REWRITE_TAC[ARITH_RULE `(4 * k + 4) + 56 = 4 * k + 60`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_sub stk (word(4 * k + 4)):int32,4 * k + 4) (word pc,472) /\
                nonoverlapping (word_sub stk (word(4 * k + 4)):int32,4 * k + 4) (stk,56)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NOHW_NONOVERLAPPING_PREFIX THEN EXISTS_TAC `56` THEN
      ASM_REWRITE_TAC[ARITH_RULE `(4 * k + 4) + 56 = 4 * k + 60`];
      MATCH_MP_TAC NOHW_NONOVERLAPPING_ADJ THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `ap:int32`; `bp:int32`; `np:int32`; `rp:int32`;
                `word_sub stk (word(4 * k + 4)):int32`; `n0p:int32`; `pc:num`]
         NOHW_CORE_SAFE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  SUBGOAL_THEN `4 * (k - 1) + 48 = (4 * k + 4) + 40 /\ 4 * (k - 1) + 52 = (4 * k + 4) + 44 /\
                4 * (k - 1) + 56 = (4 * k + 4) + 48 /\ 4 * (k - 1) + 60 = (4 * k + 4) + 52`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub (x:int32) (word m)) (word(m + d)) =
                         word_add x (word d)`;
              WORD_RULE `word_add (word_sub (x:int32) (word m)) (word m) = x`;
              SOME_FLAGS] THEN
  DISCH_THEN(X_CHOOSE_THEN `core:aarch32_uarch_event list` (LABEL_TAC "core")) THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
    [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `R11`] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (1--4) THEN
  SUBGOAL_THEN `~read NF s4 /\ ~read VF s4` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word k) (word 2):int32 = word(k - 2)` SUBST1_TAC THENL
     [ASM_MESON_TAC[WORD_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN `ival(word k:int32) = &k /\ ival(word(k - 2):int32) = &(k - 2)`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN
      (MATCH_MP_TAC(MESON[IVAL_EQ_VAL]
       `val(x:int32) < 2 EXP (dimindex(:32) - 1) /\ val x = m ==> ival x = &m`) THEN
      REWRITE_TAC[DIMINDEX_32; VAL_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `k MOD 4294967296 = k /\ (k - 2) MOD 4294967296 = k - 2`
       (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);
      ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN UNDISCH_TAC `2 <= k` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let t = concl th in
    is_eq t && (lhs t = `read NF s4` || lhs t = `read VF s4`)))) THEN
  STRIP_TAC THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (5--8) THEN
  REMOVE_THEN "core" (MP_TAC o SPEC `read events s8`) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN AARCH32_BIGSTEP_TAC BN_MUL_MONT_NOHW_EXEC "s9" THEN
  AARCH32_STEPS_TAC BN_MUL_MONT_NOHW_EXEC (10--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC(LAND_CONV NOHW_PREFIXES_CONV) THEN REWRITE_TAC[APPEND_ASSOC] THEN
    EXISTS_E2_TAC allowed_vars_e;
    NOHW_INBOUNDS_TAC]));;
