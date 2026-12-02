(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* What rind's proofs of AArch32 NEON routines share: 128-bit values and     *)
(* blocks in memory, and keeping the terms stepping leaves small.            *)
(* ========================================================================= *)

needs "aarch32/proofs/base.ml";;

(* ------------------------------------------------------------------------- *)
(* 128-bit values in memory.                                                 *)
(* ------------------------------------------------------------------------- *)

(* A 128-bit load or store is of two 64-bit halves. *)
let READ_BYTES128_HALVES = prove
 (`!(a:int32) s x.
     read (memory :> bytes128 a) s = x
     ==> read (memory :> bytes64 a) s = word_subword x (0,64) /\
         read (memory :> bytes64 (word_add a (word 8))) s =
         word_subword x (64,64)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

let WORD_ADD_ADD_WORD = prove
 (`!k a b. word_add (word_add k (word a)) (word b):int32 = word_add k (word (a + b))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; WORD_ADD]);;

(* VREV64.8 of a block and a swap of its halves reverse its bytes. *)
let REV64_BYTEREVERSE = prove
 (`!b:int128. word_join (word_reversefields 8 (word_subword b (0,64):int64))
                        (word_reversefields 8 (word_subword b (64,64):int64)) =
              word_bytereverse b`,
  GEN_TAC THEN REWRITE_TAC[WORD_BYTEREVERSE_REVERSEFIELDS] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_JOIN; BIT_WORD_SUBWORD;
              BIT_WORD_REVERSEFIELDS; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Blocks in memory, as in proofs/hol-light/x86_64/aes_hw_lib.ml.            *)
(* ------------------------------------------------------------------------- *)

(* blocks_num f j m is the 16m bytes of the blocks f j, ..., f (j + m - 1)
   read as a little-endian number, as memory holds them one after another. *)
let blocks_num = define
 `(!f j. blocks_num (f:num->int128) j 0 = 0) /\
  (!f j m. blocks_num f j (SUC m) =
           val(f j) + 2 EXP 128 * blocks_num f (j + 1) m)`;;

let BLOCKS_ADD_MULT_EXP_EQ = prove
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

let READ_BYTES128_VAL = prove
 (`!(a:int32) s x. read (memory :> bytes128 a) s = x <=>
                   read (memory :> bytes(a,16)) s = val(x:int128)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES128_WBYTES] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let READ_BLOCKS = prove
 (`!m (f:num->int128) j (a:int32) s.
        read (memory :> bytes(a,16 * m)) s = blocks_num f j m <=>
        !i. i < m ==> read (memory :> bytes128(word_add a (word(16 * i)))) s =
                      f(j + i)`,
  INDUCT_TAC THEN REWRITE_TAC[blocks_num; CONJUNCT1 LT; MULT_CLAUSES] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * m + 16 = 16 + 16 * m`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `8 * 16 = 128`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BLOCKS_ADD_MULT_EXP_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `(f:num->int128) j` VAL_BOUND) THEN
    MP_TAC(ISPECL [`a:int32`; `16`] READ_BYTES_BOUND) THEN
    REWRITE_TAC[DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM READ_BYTES128_VAL] THEN
  REWRITE_TAC[FORALL_LT_SUC_SPLIT] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `(j + 1) + i = SUC(j + i)`]);;

(* A list mapped is the sequence of its elements mapped. *)
let MAP_LIST_OF_SEQ_EL = prove
 (`!(f:A->B) l. MAP f l = list_of_seq (\j. f (EL j l)) (LENGTH l)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM LIST_OF_SEQ_EQ_SELF] THEN
  REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Keeping the terms stepping leaves small.                                  *)
(* ------------------------------------------------------------------------- *)

(* Replaces the assumption `read c s = t` with `read c s = target`, proving
   t = target with tac, so later steps carry target's smaller term. *)
let REPLACE_READ_TAC c target (tac:tactic) =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t) when c' = c ->
        SUBGOAL_THEN (mk_eq(t,target)) (fun eq -> ASSUME_TAC(TRANS th eq))
        THENL [tac; ALL_TAC]
    | _ -> failwith "REPLACE_READ_TAC");;

(* Renames the values of the components cs to fresh variables, so stepping
   on doesn't drag along the terms a computation left in scratch registers. *)
let FORGET_READS_TAC cs =
  MAP_EVERY (fun c ->
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t)
          when c' = c && not(is_var t) ->
            MP_TAC th THEN SPEC_TAC(t,genvar(type_of t)) THEN
            GEN_TAC THEN DISCH_TAC
      | _ -> failwith "FORGET_READS_TAC")) cs;;

(* Abbreviates the current value of component c as v. *)
let ABBREV_READ_TAC c v =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t) when c' = c ->
        ABBREV_TAC (mk_eq(mk_var(v,type_of t),t))
    | _ -> failwith "ABBREV_READ_TAC");;

(* Expands the abbreviations vs, from their defining assumptions t = v with
   t not a component's read. *)
let EXPAND_ABBREVS_TAC vs : tactic = fun (asl,w as gl) ->
  let isread t = try fst(dest_const(fst(strip_comb t))) = "read" with Failure _ -> false in
  let ths = filter (fun th -> let c = concl th in
      is_eq c && is_var (rhs c) && mem (fst(dest_var(rhs c))) vs && not (isread (lhs c)))
    (map snd asl) in
  REWRITE_TAC (map SYM ths) gl;;
