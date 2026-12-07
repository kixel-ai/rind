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

(* The quotient digit chosen from the low word cancels that word. The
   negative inverse can be the low word of the caller's 64-bit inverse. *)
let MONT32_CANCEL = prove
 (`!n w x. (n * w + 1) MOD 2 EXP 64 = 0
           ==> (x + n * ((w MOD 2 EXP 32 * x) MOD 2 EXP 32))
               MOD 2 EXP 32 = 0`,
  REPEAT STRIP_TAC THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[GSYM DIVIDES_MOD] THEN
  SUBGOAL_THEN `2 EXP 32 divides (n * w + 1)` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `2 EXP 64` THEN
    ASM_REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(MP_TAC o SPEC `x:num` o MATCH_MP DIVIDES_RMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC NUM_RING]);;

(* One outer iteration appends a multiplier digit b and a quotient digit q
   to the low parts y and u. This also applies inside a group of eight NEON
   iterations, before the next group is read. *)
let MONT32_ACCUMULATE = prove
 (`!p acc next a y n u b q.
        p * acc = a * y + n * u /\ u < p /\ q < 2 EXP 32 /\
        2 EXP 32 * next = acc + a * b + n * q
        ==> (p * 2 EXP 32) * next = a * (y + p * b) + n * (u + p * q) /\
            u + p * q < p * 2 EXP 32`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(p * r) * next = p * (r * next)`] THEN
    ASM_REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;
    TRANS_TAC LTE_TRANS `p * (q + 1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC]]);;

(* A reduced operand and b,q < 2^32 keep the next accumulator below 2n.
   For the split scalar accumulations and reduce_limb, one word product
   plus a word and a carry fits in two words. *)
let MONT32_ACCUMULATOR_BOUND = prove
 (`!a n b q acc next.
        a < n /\ b < 2 EXP 32 /\ q < 2 EXP 32 /\ acc < 2 * n /\
        2 EXP 32 * next = acc + a * b + n * q
        ==> next < 2 * n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * b <= n * (2 EXP 32 - 1) /\
                n * q <= n * (2 EXP 32 - 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n * (2 EXP 32 - 1) + n = 2 EXP 32 * n` ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP 32 * next < 2 EXP 32 * (2 * n)` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `r * (2 * n) = 2 * (r * n)`] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LT_MULT_LCANCEL] THEN ARITH_TAC]);;

let MONT32_MULADD_BOUND = prove
 (`!a b c carry.
        a < 2 EXP 32 /\ b < 2 EXP 32 /\ c < 2 EXP 32 /\ carry < 2 EXP 32
        ==> a * b + c + carry < 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * b <= (2 EXP 32 - 1) * (2 EXP 32 - 1)` MP_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC]);;

(* Subtracting n once gives both the reduced value and its Montgomery
   congruence, in the multiplication form used by the RSA proofs. *)
let MONT32_FINAL = prove
 (`!r n a b q t.
        r * t = a * b + q * n /\ t < 2 * n
        ==> let z = if t < n then t else t - n in
            z < n /\ (r * z == a * b) (mod n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `(r * t == a * b) (mod n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONG; MOD_MULT_ADD];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[CONG; MOD_MULT_ADD];
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `r * t = r * n + r * (t - n)` MP_TAC THENL
     [REWRITE_TAC[GSYM LEFT_ADD_DISTRIB] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN(fun th ->
        MP_TAC(REWRITE_RULE[CONG; th; MOD_MULT_ADD]
          (ASSUME `(r * t == a * b) (mod n)`))) THEN REWRITE_TAC[CONG]]]);;
