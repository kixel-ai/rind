(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* AES on the AArch32 crypto extension, and AES-CTR's 32-bit counter blocks, *)
(* which rind's proofs of aws-lc's aesv8-armx routines state results in.     *)
(* ========================================================================= *)

(* Every value here is little-endian, as the routines load a block or round
   key from memory: byte i of a 128-bit word is its bits 8i to 8i + 7, which
   is how Vale's AES spec lays out a state (its quad32), so Lean restates
   these definitions over Vale's own (Rind/Armv7/AesHw.lean). *)

needs "aarch32/proofs/base.ml";;

(* ------------------------------------------------------------------------- *)
(* The ciphers, as the instructions run them.                                *)
(* ------------------------------------------------------------------------- *)

(* aesv8_encrypt ks b is the cipher of the block b under the round keys
   ks = [k0; ...; kn]: AESE and AESMC with k0 to k(n-2), AESE with k(n-1),
   then XOR kn, which is how aes_hw_encrypt and aes_hw_ctr32_encrypt_blocks
   run it. AESE XORs its key in before SubBytes and ShiftRows, so these are
   FIPS 197's rounds grouped differently. *)
let aesv8_rounds = define
 `(!s:int128. aesv8_rounds [] s = s) /\
  (!k ks s:int128. aesv8_rounds (CONS k ks) s = aesv8_rounds ks (aesmc (aese s k)))`;;

let aesv8_encrypt = new_definition
 `aesv8_encrypt (ks:int128 list) (b:int128) =
    word_xor (aese (aesv8_rounds (BUTLAST (BUTLAST ks)) b) (LAST (BUTLAST ks)))
             (LAST ks)`;;

(* aesv8_decrypt is the same with AESD and AESIMC: FIPS 197's equivalent
   inverse cipher, under the schedule aes_hw_set_decrypt_key writes. *)
let aesv8_dec_rounds = define
 `(!s:int128. aesv8_dec_rounds [] s = s) /\
  (!k ks s:int128. aesv8_dec_rounds (CONS k ks) s =
                   aesv8_dec_rounds ks (aesimc (aesd s k)))`;;

let aesv8_decrypt = new_definition
 `aesv8_decrypt (ks:int128 list) (b:int128) =
    word_xor (aesd (aesv8_dec_rounds (BUTLAST (BUTLAST ks)) b) (LAST (BUTLAST ks)))
             (LAST ks)`;;

(* ------------------------------------------------------------------------- *)
(* Round keys and blocks in memory.                                          *)
(* ------------------------------------------------------------------------- *)

(* A 128-bit load or store is of two 64-bit halves. *)
let AESV8_BYTES128_HALVES = prove
 (`!(a:int32) s x.
     read (memory :> bytes128 a) s = x
     ==> read (memory :> bytes64 a) s = word_subword x (0,64) /\
         read (memory :> bytes64 (word_add a (word 8))) s =
         word_subword x (64,64)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[]);;

let AESV8_ADD_ADD = prove
 (`!k a b. word_add (word_add k (word a)) (word b):int32 = word_add k (word (a + b))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; WORD_ADD]);;

let rec AESV8_SUCS_CONV tm = TRY_CONV (num_CONV THENC RAND_CONV AESV8_SUCS_CONV) tm;;

(* AESV8_EXPAND n: a list of n elements is the list of them. *)
let AESV8_EXPAND n =
  let ks = `ks:int128 list` in
  let lst = mk_list(map (fun i -> mk_comb(mk_comb(`EL:num->int128 list->int128`,
                       mk_small_numeral i), ks)) (0--(n-1)), `:int128`) in
  let len = mk_eq(`LENGTH(ks:int128 list)`, mk_small_numeral n) in
  prove(mk_imp(len, mk_eq(ks, lst)),
    SPEC_TAC(ks,ks) THEN
    GEN_TAC THEN CONV_TAC(LAND_CONV(RAND_CONV AESV8_SUCS_CONV)) THEN
    REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
    REPEAT(REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let AESV8_EXPAND_11 = AESV8_EXPAND 11;;
let AESV8_EXPAND_13 = AESV8_EXPAND 13;;
let AESV8_EXPAND_15 = AESV8_EXPAND 15;;

(* The ciphers of a schedule of n round keys, as their rounds. *)
let AESV8_CIPHER_CONV =
  REWRITE_CONV[aesv8_encrypt; aesv8_decrypt; BUTLAST; LAST; NOT_CONS_NIL;
               aesv8_rounds; aesv8_dec_rounds];;

(* With round key j of ks at key + 16 j among the assumptions, for each
   j < n, adds each key's two 64-bit halves, as the loads read them. *)
let AESV8_KEY_HALVES_TAC n =
  FIRST_X_ASSUM(fun th ->
    if is_forall (concl th) &&
       can (find_term (fun t -> try fst(dest_const(rator(rator t))) = "EL"
                                with Failure _ -> false)) (concl th)
    then MAP_EVERY (fun j ->
           let th' = CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
                       (MP (SPEC (mk_small_numeral j) th)
                           (EQT_ELIM(NUM_REDUCE_CONV
                              (mk_binop `(<):num->num->bool` (mk_small_numeral j)
                                 (mk_small_numeral n))))) in
           let th'' = REWRITE_RULE[WORD_ADD_0] th' in
           let halves = MATCH_MP AESV8_BYTES128_HALVES th'' in
           STRIP_ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
                              (REWRITE_RULE[AESV8_ADD_ADD] halves)))
         (0--(n-1))
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Simplifying a register's value as the proof steps on.                      *)
(* ------------------------------------------------------------------------- *)

(* Replaces the assumption `read c s = t` with `read c s = target`, proving
   t = target with tac, so later steps carry target's smaller term. *)
let AESV8_REPLACE_TAC c target (tac:tactic) =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t) when c' = c ->
        SUBGOAL_THEN (mk_eq(t,target)) (fun eq -> ASSUME_TAC(TRANS th eq))
        THENL [tac; ALL_TAC]
    | _ -> failwith "AESV8_REPLACE_TAC");;

(* Renames the values of the components cs to fresh variables, so stepping
   on doesn't drag along the terms a computation left in scratch registers. *)
let AESV8_FORGET_TAC cs =
  MAP_EVERY (fun c ->
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c'),_)),t)
          when c' = c && not(is_var t) ->
            MP_TAC th THEN SPEC_TAC(t,genvar(type_of t)) THEN
            GEN_TAC THEN DISCH_TAC
      | _ -> failwith "AESV8_FORGET_TAC")) cs;;

(* Proves a linear identity among 64-bit carry-less products, as GHASH's
   Karatsuba steps and reductions leave them: each product of two 64-bit
   words is generalized to a variable, outermost first, and the rest is
   bit-blasted. *)
let AESV8_PMUL_BITBLAST_TAC : tactic = fun (asl,w as gl) ->
  let is_atom t =
    match t with
      Comb(Comb(Const("word_pmul",ty),_),_) ->
        ty = `:int64->int64->int128`
    | _ -> false in
  let size t = length(find_terms (fun _ -> true) t) in
  let atoms = sort (fun a b -> size a > size b) (setify (find_terms is_atom w)) in
  (MAP_EVERY (fun a -> SPEC_TAC(a, genvar(type_of a))) atoms THEN
   REPEAT GEN_TAC THEN BITBLAST_TAC) gl;;
