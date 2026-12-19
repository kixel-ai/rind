(* SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0 *)

needs "aarch32/proofs/base.ml";;

(* The 32-bit digit of the little-endian byte range at word index i. *)
let MONT32_LOAD = prove
 (`!(p:int32) k i s a.
        read (memory :> bytes(p,4 * k)) s = a /\ i < k
        ==> read (memory :> bytes32(word_add p (word(4 * i)))) s =
            word(a DIV 2 EXP (32 * i))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_THEN `read (memory :> bytes(p:int32,4 * k)) s = a`
    (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;
              ARITH_RULE `32 * i = 8 * (4 * i)`; READ_BYTES_DIV] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < k ==> MIN (4 * k - 4 * i) 4 = 4`] THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read]);;
