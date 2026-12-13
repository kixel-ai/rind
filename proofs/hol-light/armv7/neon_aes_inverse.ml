(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Equivalent inverse cipher, on the little-endian state loaded by both
   NEON ciphers, with the big-endian FIPS 197 keys in decryption order.
   Each middle key already includes InvMixColumns. *)
needs "armv7/neon_aes_lemmas.ml";;
needs "armv7/aesv8_spec.ml";;

let NEON_AES_INV_SHIFT_LANES = NEON_AES_LANE_EQS
  (LAND_CONV (REWRITE_CONV[aes_inv_shift_rows; word_join_list_16_8]) THENC FIPS_LANE_SIMP_CONV)
  `word_subword (aes_inv_shift_rows (x:int128)) (p,8):byte`;;

let NEON_AES_INV_SUB_LANES = NEON_AES_LANE_EQS
  (LAND_CONV (REWRITE_CONV[aes_sub_bytes; aes_sub_bytes_select; word_join_list_16_8]) THENC FIPS_LANE_SIMP_CONV)
  `word_subword (aes_sub_bytes joined_GF2_inv (x:int128)) (p,8):byte`;;

let NEON_AES_INV_MIX_LANES = NEON_AES_LANE_EQS
  (LAND_CONV (REWRITE_CONV[aes_inv_mix_columns; word_join_list_16_8]) THENC
   FIPS_LANE_SIMP_CONV THENC REWRITE_CONV[aes_inv_mix_word] THENC FIPS_LANE_SIMP_CONV)
  `word_subword (aes_inv_mix_columns (x:int128)) (p,8):byte`;;

let aes_eq_inv_rounds = define
 `aes_eq_inv_rounds 0 (ks:int128 list) (x:int128) = word_xor x (word_bytereverse (EL 0 ks)) /\
  aes_eq_inv_rounds (SUC i) ks x =
    word_xor (aes_inv_mix_columns (aes_sub_bytes joined_GF2_inv
       (aes_inv_shift_rows (aes_eq_inv_rounds i ks x)))) (word_bytereverse (EL (SUC i) ks))`;;

let aes_eq_inv_cipher = new_definition
 `aes_eq_inv_cipher n ks x =
    word_xor (aes_sub_bytes joined_GF2_inv (aes_inv_shift_rows (aes_eq_inv_rounds n ks x)))
             (word_bytereverse (EL (n + 1) ks))`;;

(* AESD and AESIMC take a key before the round's column mixing. Folding
   the first AddRoundKey into the input groups the same rounds as FIPS. *)
let AES_EQ_INV_CIPHER = prove
 (`!n ks x. (n = 9 \/ n = 11 \/ n = 13) /\ LENGTH ks = n + 2 ==>
    aes_eq_inv_cipher n ks x = aesv8_decrypt (MAP word_bytereverse ks) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[aes_eq_inv_cipher] THEN
  UNDISCH_TAC `LENGTH (ks:int128 list) = n + 2` THEN
  UNDISCH_TAC `n = 9 \/ n = 11 \/ n = 13` THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
  map (fun expand ->
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun len ->
      GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MATCH_MP expand len]) THEN
    REWRITE_TAC[MAP] THEN CONV_TAC(RAND_CONV AESV8_CIPHER_CONV) THEN
    REWRITE_TAC[aesimc; aesd] THEN
    CONV_TAC(LAND_CONV(TOP_DEPTH_CONV (fun tm ->
      let f,args = strip_comb tm in
      if f = `aes_eq_inv_rounds` && length args = 3 then
        (TRY_CONV (RATOR_CONV(RATOR_CONV(RAND_CONV num_CONV))) THENC
         GEN_REWRITE_CONV I [aes_eq_inv_rounds]) tm
      else failwith "aes_eq_inv_rounds"))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC)
    [AESV8_EXPAND_11; AESV8_EXPAND_13; AESV8_EXPAND_15]);;
