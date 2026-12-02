(* SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0 *)

needs "aarch32/proofs/base.ml";;

(* Read a section of the anchored image as the machine's little-endian
   memory words. A proof of the table uses the same bytes as execution. *)
let KECCAK_READ_BYTELIST_EQ_BYTES = prove
 (`!(x:int32) l k (s:aarch32state).
        read (memory :> bytelist(x,k)) s = l <=>
        LENGTH l = k /\
        read (memory :> bytes(x,k)) s = num_of_bytelist l`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  MESON_TAC[NUM_OF_BYTELIST_OF_NUM_EQ; BYTELIST_OF_NUM_OF_BYTELIST;
            READ_BYTES_BOUND_ALT; LENGTH_BYTELIST_OF_NUM]);;

let KECCAK_LOADED_WORD32 = prove
 (`!(s:aarch32state) (a:int32) b0 b1 b2 b3.
      bytes_loaded s a [b0;b1;b2;b3]
      ==> read (memory :> bytes32 a) s = word(num_of_bytelist [b0;b1;b2;b3])`,
  REWRITE_TAC[bytes_loaded; KECCAK_READ_BYTELIST_EQ_BYTES] THEN
  ONCE_REWRITE_TAC[bytes32] THEN
  REWRITE_TAC[asword; READ_COMPONENT_COMPOSE; through; read] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN SIMP_TAC[]);;

let KECCAK_LOADED_WORD64 = prove
 (`!(s:aarch32state) (a:int32) b0 b1 b2 b3 b4 b5 b6 b7.
      bytes_loaded s a [b0;b1;b2;b3;b4;b5;b6;b7]
      ==> read (memory :> bytes64 a) s = word(num_of_bytelist [b0;b1;b2;b3;b4;b5;b6;b7])`,
  REWRITE_TAC[bytes_loaded; KECCAK_READ_BYTELIST_EQ_BYTES] THEN
  ONCE_REWRITE_TAC[bytes64] THEN
  REWRITE_TAC[asword; READ_COMPONENT_COMPOSE; through; read] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN SIMP_TAC[]);;

let KECCAK_READ_LITERAL_RULE mc bits off =
  let code = lhs(concl mc) and len = mk_small_numeral (bits / 8) in
  let th = SPECL [`s:aarch32state`; `word pc:int32`; code;
                  mk_small_numeral off; len] aligned_bytes_loaded_sub_list in
  let th = CONV_RULE
    (LAND_CONV (RAND_CONV DIVIDES_CONV) THENC
     RAND_CONV (RAND_CONV (REWRITE_CONV[mc] THENC SUB_LIST_CONV) THENC
                REWR_CONV aligned_bytes_loaded)) th in
  let loaded = if bits = 32 then KECCAK_LOADED_WORD32 else KECCAK_LOADED_WORD64 in
  let th = MATCH_MP loaded (CONJUNCT2 (UNDISCH (REWRITE_RULE[] th))) in
  GEN_ALL (DISCH_ALL
    (REWRITE_RULE[GSYM WORD_ADD; ADD_CLAUSES]
      (CONV_RULE(RAND_CONV(RAND_CONV(REWRITE_CONV[num_of_bytelist] THENC
                                    DEPTH_CONV WORD_NUM_RED_CONV THENC
                                    NUM_REDUCE_CONV))) th)));;
