(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* aws-lc's vpaes_decrypt_key_to_bsaes, on the same extraction and using
   the same nibble transform as the encryption schedule conversion. *)

needs "armv7/vpaes_encrypt_key_to_bsaes.ml";;

let () =
  let symbols = Bytes.to_string (load_file "armv7/vpaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "vpaes_decrypt_key_to_bsaes %d" 0xb00)
                   (String.split_on_char '\n' symbols)) then
    failwith "vpaes_decrypt_key_to_bsaes: expected the entry at offset 0xb00";;

(* The input transform D is linear. The inverse S-box's affine offset
   enters through the round key, so a byte b of a key is D(b XOR 0x63). *)
let vpaes_db = new_definition
 `vpaes_db (b:byte) : byte =
    word_xor (aarch32_tbl 2 (word 0x12771772f491f19486e383e660056500) (word_ushr b 4))
             (aarch32_tbl 2 (word 0x154a411e114e451a0f505b040b545f00) (word_and b (word 15)))`;;

let vpaes_dmap = new_definition
 `vpaes_dmap (x:int128) : int128 = usimd16 (\b. vpaes_db (word_xor b (word 0x63))) x`;;

(* ks holds FIPS 197 equivalent inverse keys in decryption order, the
   first byte most significant. The middle keys have InvMixColumns
   already applied. The three shuffles in the inverse round put the key
   one row ahead of the data. *)
let vpaes_dec_schedule = new_definition
 `vpaes_dec_schedule n (ks:int128 list) =
    list_of_seq
      (\j. let x = word_bytereverse (EL j ks) in
           if j = 0 then vpaes_dmap x
           else vpaes_tbl (if j <= n then vpaes_dmap (vpaes_tbl x (vpaes_mc_forward 0))
                           else x) (vpaes_sr j))
      (n + 2)`;;

let vpaes_unskew = new_definition
 `vpaes_unskew x =
    vpaes_transform (word 0x6440bb9f6044bf9b9cb8436798bc4763)
                    (word 0xb49bad829db284ab1f30062936192f00) x`;;

let VPAES_UNSKEW_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xb49bad829db284ab1f30062936192f00)
                              (word_ushr (vpaes_db (word_xor b (word 0x63))) 4))
               (aarch32_tbl 2 (word 0x6440bb9f6044bf9b9cb8436798bc4763)
                              (word_and (vpaes_db (word_xor b (word 0x63))) (word 15))) = b`,
  BYTE_CASES_TAC (REWRITE_CONV[vpaes_db] THENC VPAES_BYTE_CONV));;

let VPAES_UNSKEW = prove
 (`!x. vpaes_unskew (vpaes_dmap x) = x`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_unskew; vpaes_transform; vpaes_dmap] THEN
  REWRITE_TAC[VPAES_UNSKEW_BYTE]);;

let VPAES_UNSHIFT = prove
 (`!j x. vpaes_tbl (vpaes_tbl x (vpaes_sr j)) (vpaes_sr (3 * j)) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vpaes_sr] THEN
  ONCE_REWRITE_TAC[GSYM MOD_MULT_RMOD] THEN
  SUBGOAL_THEN `j MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`j MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  REPEAT CONJ_TAC THEN VPAES_SPLIT_LANES_TAC [] THEN REWRITE_TAC[]);;

let VPAES_DEC_ROTATE = prove
 (`!x. vpaes_tbl (vpaes_tbl x (vpaes_mc_forward 0))
                 (word 0x0f0c0d0e0b08090a0704050603000102) =
       usimd4 (word_reversefields 8) x`,
  GEN_TAC THEN VPAES_LANES_TAC [] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* The conversion removes the two permutations and the affine transform.
   The first and last keys need only one of the two kinds of operation. *)
let vpaes_dec_to_bsaes_key = new_definition
 `vpaes_dec_to_bsaes_key n j (x:int128) : int128 =
    if j = 0 then usimd4 (word_reversefields 8) (vpaes_unskew x)
    else if j <= n then
      vpaes_tbl (vpaes_unskew (vpaes_tbl x (vpaes_sr (3 * j))))
                (word 0x0f0c0d0e0b08090a0704050603000102)
    else usimd4 (word_reversefields 8) (vpaes_tbl x (vpaes_sr (3 * j)))`;;

let VPAES_DEC_TO_BSAES_SCHEDULE = prove
 (`!n ks j. j < n + 2
            ==> vpaes_dec_to_bsaes_key n j (EL j (vpaes_dec_schedule n ks)) =
                EL j (bsaes_schedule n ks)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[vpaes_dec_schedule; EL_LIST_OF_SEQ; BSAES_SCHEDULE_EL; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[vpaes_dec_to_bsaes_key; VPAES_UNSKEW; VPAES_REV32_BSAES] THEN
  ASM_CASES_TAC `j <= n` THEN
  ASM_REWRITE_TAC[VPAES_UNSHIFT; VPAES_UNSKEW; VPAES_DEC_ROTATE; VPAES_REV32_BSAES]);;

(* The conversion starts at sr[3] and walks the same tables as
   VPAES_SHIFT_NEXT, decreasing the row shift once per key. *)
let VPAES_DEC_SR_NEXT = prove
 (`!pc j. 128 divides pc
          ==> word_and (word_add (word (pc + 128 + 16 * ((3 * j) MOD 4))) (word 48))
                       (word 4294967231):int32 =
              word (pc + 128 + 16 * ((3 * (j + 1)) MOD 4))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  SUBGOAL_THEN `(3 * j) MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`(3 * j) MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  FIRST(map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) VPAES_SHIFT_NEXT));;

let VPAES_UNSKEW_LOAD =
  CONJ (UNDISCH (VPAES_TABLE_READ_RULE 0xa20))
       (UNDISCH (VPAES_TABLE_READ_RULE 0xa30)) |> DISCH_ALL;;

let BSAES_UNSKEW_TAC = BSAES_TRANSFORM_AT_TAC VPAES_UNSKEW_LOAD
  `word (pc + 2592):int32`
  `word 0x6440bb9f6044bf9b9cb8436798bc4763:int128`
  `word 0xb49bad829db284ab1f30062936192f00:int128`;;

(* R3 walks ShiftRows backwards. R11 points to opt_then_skew, Q12
   holds the combined row rotation and word reversal. *)
let BSAES_DEC_INV = `\i s.
   read R0 s = word_add dst (word (16 * (i + 1))) /\
   read R1 s = word_add src (word (16 * (i + 1))) /\
   read R2 s = word ((n + 1) - i) /\
   read R3 s = word (pc + 128 + 16 * ((3 * (i + 1)) MOD 4)) /\
   read R11 s = word (pc + 2592) /\
   read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
   read Q12 s = word 0x0f0c0d0e0b08090a0704050603000102 /\
   read (memory :> bytes(src,16 * (n + 2))) s = vpaes_blocks_num (\j. EL j kv) 0 (n + 2) /\
   read (memory :> bytes32 (word_add dst (word 240))) s = word (n + 1) /\
   read (memory :> bytes(dst,16 * (i + 1))) s =
     vpaes_blocks_num (\j. vpaes_dec_to_bsaes_key n j (EL j kv)) 0 (i + 1)`;;

let VPAES_DECRYPT_KEY_TO_BSAES_CORE = prove
 (bsaes_core_goal 0xb04 0xb74 `vpaes_dec_to_bsaes_key`,
  CONCRETIZE_F_EVENTS_TAC
   `\(src:int32) (dst:int32) (n:num) (pc:num).
      APPEND (f_ev_post src dst n pc)
        (APPEND (ENUMERATEL n (f_ev_loop src dst n pc)) (f_ev_entry src dst n pc))
      :(aarch32_uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS; VPAES_BUF_BLOCKS] THEN
  MAP_EVERY X_GEN_TAC [`e:aarch32_uarch_event list`; `src:int32`; `dst:int32`; `n:num`;
                       `kv:int128 list`; `pc:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(n = 0) /\ n <= 13` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `n:num` `pc + 0xb34` `pc + 0xb34` BSAES_DEC_INV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN BSAES_SRC_HALVES_TAC `0` THEN
    CTR_STEPS_TAC (1--3) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES o
                MATCH_MP (VPAES_TABLE_READ_RULE 0xa40)) THEN
    CTR_STEPS_TAC (4--10) THEN
    BSAES_UNSKEW_TAC 11 `EL 0 (kv:int128 list)` 0xb2c THEN CTR_STEPS_TAC (12--13) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUB_0];
      CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `read (memory :> bytes128 dst) s13 = vpaes_dec_to_bsaes_key n 0 (EL 0 kv)`
        MP_TAC THENL
       [MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[vpaes_dec_to_bsaes_key; vpaes_unskew] THEN
        CONV_TAC(ONCE_DEPTH_CONV AARCH32_SIMD_EXPAND_CONV) THEN REWRITE_TAC[];
        REWRITE_TAC[VPAES_READ_BYTES128_VAL; ONE; vpaes_blocks_num; MULT_CLAUSES;
                    ADD_CLAUSES] THEN BETA_TAC THEN REWRITE_TAC[]];
      DISCHARGE_SAFETY_PROPERTY_TAC];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[COND_ID] THEN
    BSAES_KEY_IN_TAC `i + 1` `3 * (i + 1)` THEN
    CTR_STEPS_TAC [8] THEN
    MP_TAC(SPECL [`n:num`; `i:num`] BSAES_ZF) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th; CONJUNCT2 th])) THEN
    CTR_STEPS_TAC [9;10] THEN BSAES_UNSKEW_TAC 11 `y:int128` 0xb5c THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM vpaes_unskew]) THEN
    ABBREV_TAC `q1' = read Q1 s11` THEN
    CTR_STEPS_TAC (12--13) THEN
    VP_FOLD_TAC `Q1` `vpaes_tbl (vpaes_unskew y) (word 0x0f0c0d0e0b08090a0704050603000102)`
      [VPAES_TABLE_ZX] THEN
    CTR_STEPS_TAC (14--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(i + 1 = 0) /\ i + 1 <= n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[VP_ADD_ADD; ARITH_RULE `16 * (i + 1) + 16 = 16 * ((i + 1) + 1)`];
      REWRITE_TAC[VP_ADD_ADD; ARITH_RULE `16 * (i + 1) + 16 = 16 * ((i + 1) + 1)`];
      ASM_SIMP_TAC[VPAES_DEC_SR_NEXT];
      BSAES_KEY_OUT_TAC [vpaes_dec_to_bsaes_key];
      DISCHARGE_SAFETY_PROPERTY_TAC];

    REWRITE_TAC[ARITH_RULE `(n + 1) - n = 1`] THEN
    BSAES_KEY_IN_TAC `n + 1` `3 * (n + 1)` THEN CTR_STEPS_TAC (8--11) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `~(n + 1 = 0) /\ ~(n + 1 <= n)` STRIP_ASSUME_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `n + 2 = (n + 1) + 1`] THEN BSAES_KEY_OUT_TAC [vpaes_dec_to_bsaes_key];
      DISCHARGE_SAFETY_PROPERTY_TAC]]);;

let VPAES_DECRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT =
  prove_bsaes_conversion 0xb00 `vpaes_dec_to_bsaes_key` VPAES_DECRYPT_KEY_TO_BSAES_CORE;;

let VPAES_DECRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT =
  prove_bsaes_schedule 0xb00 `vpaes_dec_schedule`
    VPAES_DECRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT VPAES_DEC_TO_BSAES_SCHEDULE;;

let VPAES_DECRYPT_KEY_TO_BSAES_SAFE =
  prove_bsaes_conversion_safe 0xb00 VPAES_DECRYPT_KEY_TO_BSAES_SUBROUTINE_CORRECT;;
