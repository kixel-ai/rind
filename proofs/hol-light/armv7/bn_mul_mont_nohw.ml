(* SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0 *)

needs "aarch32/proofs/base.ml";;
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
