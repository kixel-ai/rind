(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Decryption uses the same inversion in GF(2^8) as encryption. The byte
   tables change the input basis and combine the inverse S-box with the
   four coefficients of the inverse MixColumns matrix. *)
needs "armv7/neon_aes_inverse.ml";;
needs "armv7/vpaes_decrypt_key_to_bsaes.ml";;

let () =
  let symbols = Bytes.to_string (load_file "armv7/vpaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "vpaes_decrypt %d" 0x560)
                   (String.split_on_char '\n' symbols)) then
    failwith "vpaes_decrypt: expected the entry at offset 0x560";;

let vpaes_dlin = new_definition
 `vpaes_dlin (b:byte) : byte =
    word_xor (word_and (word_ishr (word_shl b 7) 7) (word 0x5f))
   (word_xor (word_and (word_ishr (word_shl b 6) 7) (word 0x54))
   (word_xor (word_and (word_ishr (word_shl b 5) 7) (word 0x04))
   (word_xor (word_and (word_ishr (word_shl b 4) 7) (word 0x1a))
   (word_xor (word_and (word_ishr (word_shl b 3) 7) (word 0x65))
   (word_xor (word_and (word_ishr (word_shl b 2) 7) (word 0x05))
   (word_xor (word_and (word_ishr (word_shl b 1) 7) (word 0xe6))
             (word_and (word_ishr b 7) (word 0x94))))))))`;;

(* D as the GF(2)-linear map it is. *)
let VPAES_DB_DLIN = prove
 (`!b. vpaes_db b = vpaes_dlin b`,
  BYTE_CASES_TAC (REWRITE_CONV[vpaes_db] THENC VPAES_BYTE_CONV THENC REWRITE_CONV[vpaes_dlin] THENC WORD_REDUCE_CONV));;

let VPAES_DB_XOR = prove
 (`!a b. vpaes_db (word_xor a b) = word_xor (vpaes_db a) (vpaes_db b)`,
  REWRITE_TAC[VPAES_DB_DLIN; vpaes_dlin] THEN BITBLAST_TAC);;

(* The key tables combine the change of basis with the four coefficients
   of InvMixColumns. The E table also supplies D(0x63). *)
let VPAES_DKS_BYTE_CONV =
  REWRITE_CONV[vpaes_db; vpaes_tb; FFmul0D; FFmul0B; FFmul0E; FFmul09; FFmul;
               JOINED_FFMUL_0D_CLAUSE; JOINED_FFMUL_0B_CLAUSE;
               JOINED_FFMUL_0E_CLAUSE; JOINED_FFMUL_09_CLAUSE] THENC
  VPAES_BYTE_CONV;;


let VPAES_DSB_BYTE_CONV =
  REWRITE_CONV[aes_sub_byte; JOINED_GF2_INV_CLAUSE] THENC VPAES_DKS_BYTE_CONV;;

let VPAES_DSBO_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xc7aa6db9d4943e2d1387ea537ef94000) (vpaes_iob (vpaes_db (word_xor b (word 0x63)))))
               (aarch32_tbl 2 (word 0xca4b8159d8c58e9c12d7560f93441d00) (vpaes_job (vpaes_db (word_xor b (word 0x63))))) =
       aes_sub_byte joined_GF2_inv b`,
  BYTE_CASES_TAC VPAES_DSB_BYTE_CONV);;

let VPAES_DSB9_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xcad51f504f994cc9851c03539a86d600) (vpaes_iob (vpaes_db (word_xor b (word 0x63)))))
               (aarch32_tbl 2 (word 0x725e2c9eb2fba565c03b1789ecd74900) (vpaes_job (vpaes_db (word_xor b (word 0x63))))) =
       vpaes_db (FFmul09 (aes_sub_byte joined_GF2_inv b))`,
  BYTE_CASES_TAC VPAES_DSB_BYTE_CONV);;

let VPAES_DSBD_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xf56e9b13882a44397d57ccdfe6b1a200) (vpaes_iob (vpaes_db (word_xor b (word 0x63)))))
               (aarch32_tbl 2 (word 0x2931180d15deefd33ce2faf724c6cb00) (vpaes_job (vpaes_db (word_xor b (word 0x63))))) =
       vpaes_db (FFmul0D (aes_sub_byte joined_GF2_inv b))`,
  BYTE_CASES_TAC VPAES_DSB_BYTE_CONV);;

let VPAES_DSBB_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0x602646f6b0f2d404d022649296b44200) (vpaes_iob (vpaes_db (word_xor b (word 0x63)))))
               (aarch32_tbl 2 (word 0xf3ff0c3e3255aa6bc19498a6cd596700) (vpaes_job (vpaes_db (word_xor b (word 0x63))))) =
       vpaes_db (FFmul0B (aes_sub_byte joined_GF2_inv b))`,
  BYTE_CASES_TAC VPAES_DSB_BYTE_CONV);;

let VPAES_DSBE_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0x2242600464b4f6b046f2929626d4d000) (vpaes_iob (vpaes_db (word_xor b (word 0x63)))))
               (aarch32_tbl 2 (word 0x9467f36b98593e320c55a6cdffaac100) (vpaes_job (vpaes_db (word_xor b (word 0x63))))) =
       vpaes_db (FFmul0E (aes_sub_byte joined_GF2_inv b))`,
  BYTE_CASES_TAC VPAES_DSB_BYTE_CONV);;

let vpaes_dec_state = new_definition
 `vpaes_dec_state j (x:int128) = vpaes_tbl (vpaes_dmap x) (vpaes_sr j)`;;

(* Each pair of tables contributes one coefficient of InvMixColumns.
   Keep the intermediate rotations folded between the four VTBL groups. *)
let vpaes_dec_9 = new_definition
 `vpaes_dec_9 (io:int128) (jo:int128) (k:int128) =
    word_xor k
             (word_xor (vpaes_tbl (word 0xcad51f504f994cc9851c03539a86d600) io)
                       (vpaes_tbl (word 0x725e2c9eb2fba565c03b1789ecd74900) jo))`;;

let vpaes_dec_d = new_definition
 `vpaes_dec_d j (io:int128) (jo:int128) (k:int128) =
    word_xor (vpaes_tbl (vpaes_dec_9 io jo k) (vpaes_mc_forward (4 - j MOD 4)))
             (word_xor (vpaes_tbl (word 0xf56e9b13882a44397d57ccdfe6b1a200) io)
                       (vpaes_tbl (word 0x2931180d15deefd33ce2faf724c6cb00) jo))`;;

let vpaes_dec_b = new_definition
 `vpaes_dec_b j (io:int128) (jo:int128) (k:int128) =
    word_xor (vpaes_tbl (vpaes_dec_d j io jo k) (vpaes_mc_forward (4 - j MOD 4)))
             (word_xor (vpaes_tbl (word 0x602646f6b0f2d404d022649296b44200) io)
                       (vpaes_tbl (word 0xf3ff0c3e3255aa6bc19498a6cd596700) jo))`;;

let vpaes_dec_mid = new_definition
 `vpaes_dec_mid j (io:int128) (jo:int128) (k:int128) =
    word_xor (vpaes_tbl (vpaes_dec_b j io jo k) (vpaes_mc_forward (4 - j MOD 4)))
             (word_xor (vpaes_tbl (word 0x2242600464b4f6b046f2929626d4d000) io)
                       (vpaes_tbl (word 0x9467f36b98593e320c55a6cdffaac100) jo))`;;

let vpaes_dec_last = new_definition
 `vpaes_dec_last j (io:int128) (jo:int128) (k:int128) =
    let y = word_xor (vpaes_tbl (word 0xc7aa6db9d4943e2d1387ea537ef94000) io)
                     (vpaes_tbl (word 0xca4b8159d8c58e9c12d7560f93441d00) jo) in
    vpaes_tbl (word_xor y k) (vpaes_sr j)`;;

let vpaes_dec_first = new_definition
 `vpaes_dec_first (k:int128) (x:int128) =
    word_xor (vpaes_transform (word 0x154a411e114e451a0f505b040b545f00)
                              (word 0x12771772f491f19486e383e660056500) x) k`;;

let VPAES_DEC_FIRST = prove
 (`!x k. vpaes_dec_first (vpaes_dmap k) x = vpaes_dec_state 0 (word_xor x k)`,
  REPEAT GEN_TAC THEN
  VPAES_SPLIT_LANES_TAC [vpaes_dec_first; vpaes_transform; vpaes_dec_state; vpaes_dmap] THEN
  REWRITE_TAC[VPAES_DB_XOR] THEN REWRITE_TAC[vpaes_db] THEN REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["aarch32_tbl"] THEN BITBLAST_TAC);;

let VPAES_DEC_ROUND = prove
 (`!i x k. vpaes_dec_mid (SUC i) (vpaes_io (vpaes_dec_state i x)) (vpaes_jo (vpaes_dec_state i x))
            (vpaes_dec_state (SUC i) (vpaes_tbl k (vpaes_mc_forward 0))) =
          vpaes_dec_state (SUC i) (word_xor (aes_inv_mix_columns (aes_sub_bytes joined_GF2_inv
            (aes_inv_shift_rows x))) k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vpaes_dec_mid; vpaes_dec_b; vpaes_dec_d; vpaes_dec_9; vpaes_dec_state; vpaes_sr] THEN
  VPAES_MOD4_CASES_TAC THEN REPEAT CONJ_TAC THEN
  VPAES_SPLIT_LANES_TAC ([vpaes_dmap; VPAES_IO_SIMD; VPAES_JO_SIMD] @ NEON_AES_INV_SHIFT_LANES @
                         NEON_AES_INV_SUB_LANES @ NEON_AES_INV_MIX_LANES) THEN
  REWRITE_TAC[VPAES_DSB9_BYTE; VPAES_DSBD_BYTE; VPAES_DSBB_BYTE; VPAES_DSBE_BYTE] THEN
  REWRITE_TAC[VPAES_DB_XOR] THEN REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["vpaes_db"] THEN BITBLAST_TAC);;

let VPAES_DEC_LAST = prove
 (`!i x k. ODD i ==>
    vpaes_dec_last (SUC i) (vpaes_io (vpaes_dec_state i x)) (vpaes_jo (vpaes_dec_state i x))
      (vpaes_tbl k (vpaes_sr (SUC i))) =
    word_xor (aes_sub_bytes joined_GF2_inv (aes_inv_shift_rows x)) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vpaes_dec_last; vpaes_dec_state; vpaes_sr] THEN
  SUBGOAL_THEN `ODD i <=> ODD (i MOD 4)` SUBST1_TAC THENL
   [REWRITE_TAC[ODD_MOD; ARITH_RULE `4 = 2 * 2`; MOD_MOD]; ALL_TAC] THEN
  VPAES_MOD4_CASES_TAC THEN REWRITE_TAC[ODD; ARITH] THEN REPEAT CONJ_TAC THEN
  VPAES_SPLIT_LANES_TAC ([vpaes_dmap; VPAES_IO_SIMD; VPAES_JO_SIMD] @
                         NEON_AES_INV_SHIFT_LANES @ NEON_AES_INV_SUB_LANES) THEN
  REWRITE_TAC[VPAES_DSBO_BYTE]);;


let vpaes_dec_rounds = define
 `vpaes_dec_rounds 0 (ks:int128 list) (x:int128) = x /\
  vpaes_dec_rounds (SUC i) ks x =
    vpaes_dec_mid (SUC i) (vpaes_io (vpaes_dec_rounds i ks x)) (vpaes_jo (vpaes_dec_rounds i ks x))
                  (EL (SUC i) ks)`;;

let vpaes_dec_cipher = new_definition
 `vpaes_dec_cipher n (ks:int128 list) (x:int128) =
    let y = vpaes_dec_rounds n ks (vpaes_dec_first (EL 0 ks) x) in
    vpaes_dec_last (n + 1) (vpaes_io y) (vpaes_jo y) (EL (n + 1) ks)`;;

let VPAES_DEC_EL = prove
 (`!n ks j. j < n + 2 ==>
    EL j (vpaes_dec_schedule n ks) =
      (if j = 0 then vpaes_dmap (word_bytereverse (EL j ks))
       else if j <= n then vpaes_dec_state j
         (vpaes_tbl (word_bytereverse (EL j ks)) (vpaes_mc_forward 0))
       else vpaes_tbl (word_bytereverse (EL j ks)) (vpaes_sr j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[vpaes_dec_schedule; EL_LIST_OF_SEQ; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[vpaes_dec_state]);;

let VPAES_DEC_ROUNDS = prove
 (`!i n ks x. i <= n ==>
    vpaes_dec_rounds i (vpaes_dec_schedule n ks)
      (vpaes_dec_first (EL 0 (vpaes_dec_schedule n ks)) x) =
    vpaes_dec_state i (aes_eq_inv_rounds i ks x)`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[vpaes_dec_rounds; aes_eq_inv_rounds; VPAES_DEC_EL; ARITH_RULE `0 < n + 2`; VPAES_DEC_FIRST];
    REWRITE_TAC[vpaes_dec_rounds; aes_eq_inv_rounds] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (SPECL [`n:num`;`ks:int128 list`;`x:int128`] th)
      (ARITH_RULE `SUC i <= n ==> i <= n` |> fun le -> MP le (ASSUME `SUC i <= n`))]) THEN
    ASM_SIMP_TAC[VPAES_DEC_EL; ARITH_RULE `SUC i <= n ==> SUC i < n + 2`; NOT_SUC; VPAES_DEC_ROUND]]);;

let VPAES_DEC_CIPHER = prove
 (`!n ks x. (n = 9 \/ n = 11 \/ n = 13) /\ LENGTH ks = n + 2 ==>
    vpaes_dec_cipher n (vpaes_dec_schedule n ks) x =
      aesv8_decrypt (MAP word_bytereverse ks) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ODD n` ASSUME_TAC THENL
   [UNDISCH_TAC `n = 9 \/ n = 11 \/ n = 13` THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  REWRITE_TAC[vpaes_dec_cipher; LET_DEF; LET_END_DEF; VPAES_DEC_ROUNDS; LE_REFL] THEN
  ASM_SIMP_TAC[VPAES_DEC_ROUNDS; LE_REFL; VPAES_DEC_EL; ARITH_RULE `n + 1 < n + 2`;
               ARITH_RULE `~(n + 1 = 0)`; ARITH_RULE `~(n + 1 <= n)`; GSYM ADD1; VPAES_DEC_LAST] THEN
  REWRITE_TAC[ADD1; GSYM aes_eq_inv_cipher] THEN MATCH_MP_TAC AES_EQ_INV_CIPHER THEN ASM_REWRITE_TAC[]);;

let VPAES_DEC_LOAD off =
  let half i =
    let th = UNDISCH (SPEC_ALL (CODE_READ_RULE vpaes_ctr32_mc (off + i))) in
    if i = 0 then th else
    let addr = mk_binop `word_add:int32->int32->int32` (vpaes_at off)
                         (mk_comb(`word:num->int32`,mk_small_numeral i)) in
    REWRITE_RULE[SYM (VP_ADDR_CONV addr)] th in
  DISCH_ALL (end_itlist CONJ (map half [0;8;16;24]));;

let VP_DEC_FOLD_TAC (r:term) (spec:term) (defs:thm list) : tactic =
  fun (asl,w as gl) ->
    let (_,th) = find (fun (_,th) -> let c = concl th in
       is_eq c && (try rand(rator(lhand c)) = r with _ -> false) &&
       is_var(rand(lhand c))) asl in
    let eq = prove(mk_eq(rand(concl th), spec), VPAES_LANES_TAC defs THEN REWRITE_TAC[VPAES_TABLE_ZX] THEN
      REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["aarch32_tbl";"word_subword"] THEN BITBLAST_TAC) in
    let th' = TRANS th eq in
    (UNDISCH_THEN (concl th) (K ALL_TAC) THEN ASSUME_TAC th') gl;;

let VPAES_DEC_INV = `\i s.
  (read R9 s = word_add key (word (16 * (i + 2))) /\
   read R8 s = word (n - i) /\
   read R11 s = word (pc + (128 + 16 * ((n + 1) MOD 4))) /\
   read LR s = returnaddress /\
   read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
   read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
   read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
   read (memory :> bytes(key,16 * (n + 2))) s = vpaes_blocks_num (\j. EL j kv) 0 (n + 2) /\
   read Q2 s = vpaes_io (vpaes_dec_rounds i kv (vpaes_dec_first (EL 0 kv) x)) /\
   read Q3 s = vpaes_jo (vpaes_dec_rounds i kv (vpaes_dec_first (EL 0 kv) x)) /\
   read Q0 s = EL (i + 1) kv /\
   read Q5 s = vpaes_mc_forward (4 - (i + 1) MOD 4)) /\
  (read ZF s <=> i = n)`;;

let VPAES_DEC_MID_MOD = prove
 (`!i. vpaes_dec_mid i = vpaes_dec_mid (i MOD 4)`,
  REWRITE_TAC[FUN_EQ_THM; vpaes_dec_mid; vpaes_dec_b; vpaes_dec_d; MOD_MOD_REFL]);;

let VPAES_DEC_LAST_MOD = prove
 (`!i. vpaes_dec_last i = vpaes_dec_last (i MOD 4)`,
  REWRITE_TAC[FUN_EQ_THM; vpaes_dec_last] THEN
  ONCE_REWRITE_TAC[el 2 VPAES_MOD4_LEMMAS] THEN REWRITE_TAC[MOD_MOD_REFL]);;

let VPAES_DEC_ROUNDS_ADD1 = prove
 (`!i ks x. vpaes_dec_rounds (i + 1) ks x =
            vpaes_dec_mid (i + 1) (vpaes_io (vpaes_dec_rounds i ks x)) (vpaes_jo (vpaes_dec_rounds i ks x))
                      (EL (i + 1) ks)`,
  REWRITE_TAC[GSYM ADD1; vpaes_dec_rounds]);;

let VP_DEC_MID_TERM w =
  find_term (fun t -> is_comb t &&
    (try fst(dest_const(fst(strip_comb t))) = "vpaes_dec_mid" && length(snd(strip_comb t)) = 4
     with Failure _ -> false)) w;;

let VP_DEC_ROUND_CASE_TAC : tactic =
  fun (asl,w as gl) ->
  let m = VP_DEC_MID_TERM w in
  (SUBGOAL_THEN `aarch32_nowrap (word_add key (word (16 * (i + 2))):int32) 16` ASSUME_TAC THENL
    [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `244` THEN ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `i < n` THEN UNDISCH_TAC `n <= 13` THEN ARITH_TAC;
     ALL_TAC] THEN
   MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q1:int128`,`read Q1`; `q4:int128`,`read Q4`; `q12:int128`,`read Q12`;
     `q13:int128`,`read Q13`; `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
   REWRITE_TAC[vpaes_mc_forward] THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN ENSURES_INIT_TAC "s0" THEN
   VP_KEY_HALVES_TAC [`i + 2`] THEN CTR_STEPS_TAC [1] THEN
   let args = snd(strip_comb m) in
   let load off = FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (VPAES_DEC_LOAD off)) in
   load 0x360 THEN CTR_STEPS_TAC [2] THEN load 0x380 THEN CTR_STEPS_TAC (3--9) THEN
   VP_DEC_FOLD_TAC `Q0` (list_mk_comb(`vpaes_dec_9`,tl args)) [vpaes_dec_9] THEN
   load 0x3a0 THEN CTR_STEPS_TAC (10--18) THEN
   VP_DEC_FOLD_TAC `Q0` (list_mk_comb(`vpaes_dec_d`,args)) [vpaes_dec_d] THEN
   load 0x3c0 THEN CTR_STEPS_TAC (19--27) THEN
   VP_DEC_FOLD_TAC `Q0` (list_mk_comb(`vpaes_dec_b`,args)) [vpaes_dec_b] THEN
   CTR_STEPS_TAC (28--36) THEN VP_DEC_FOLD_TAC `Q0` m [vpaes_dec_mid] THEN
   CTR_STEPS_TAC (37--53) THEN
   VP_FOLD_TAC `Q2` (mk_comb(`vpaes_io`, m)) [vpaes_io] THEN
   CTR_STEPS_TAC [54] THEN VP_FOLD_TAC `Q3` (mk_comb(`vpaes_jo`, m)) [vpaes_jo] THEN
   CTR_STEPS_TAC [55] THEN
   VP_BODY_FINAL_TAC) gl;;

let VP_DEC_LAST_TERM w =
  find_term (fun t -> is_comb t &&
    (try fst(dest_const(fst(strip_comb t))) = "vpaes_dec_last" && length(snd(strip_comb t)) = 4
     with Failure _ -> false)) w;;

let VP_DEC_EXIT_CASE_TAC : tactic =
  fun (asl,w as gl) ->
  let m = VP_DEC_LAST_TERM w in
  (MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q1:int128`,`read Q1`; `q4:int128`,`read Q4`] THEN
   ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC [1;2] THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (VPAES_DEC_LOAD 0x340)) THEN CTR_STEPS_TAC (3--5) THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (VPAES_DEC_LOAD 0x350)) THEN CTR_STEPS_TAC (6--8) THEN
   CTR_CSTEPS_TAC [9] THEN CTR_STEPS_TAC (10--13) THEN
   VP_DEC_FOLD_TAC `Q0` m [vpaes_dec_last] THEN CTR_STEPS_TAC [14] THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) gl;;

let VPAES_DECRYPT_CORE_CORRECT = prove
 (`!key n kv x pc returnaddress.
     (n = 9 \/ n = 11 \/ n = 13) /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
     aarch32_nowrap key 244 /\ aarch32_bx_target returnaddress
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
               read PC s = word (pc + 0x3e0) /\
               read LR s = returnaddress /\
               read R2 s = key /\
               read Q0 s = x /\
               read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
               read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
               read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
               read (memory :> bytes32 (word_add key (word 240))) s = word n /\
               (!j. j < n + 2
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j kv))
          (\s. read PC s = returnaddress /\
               read Q0 s = vpaes_dec_cipher n kv x)
          (MAYCHANGE [PC; R7; R8; R9; R10; R11] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q12; Q13; Q14; Q15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `0 < n /\ n <= 13` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `n:num` `pc + 0x440` `pc + 0x51c` VPAES_DEC_INV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    (* In: the input transform and round key 0, and the first round's top,
       through its BNE. *)
    SUBGOAL_THEN `word_add (word_and (word_xor (word_shl (word n) 4) (word 48)) (word 48))
                        (word (pc + 128)):int32 = word (pc + (128 + 16 * ((n + 1) MOD 4)))`
      ASSUME_TAC THENL
     [UNDISCH_TAC `n = 9 \/ n = 11 \/ n = 13` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[vpaes_dec_rounds; vpaes_mc_forward] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
     [`q1:int128`,`read Q1`; `q2:int128`,`read Q2`; `q3:int128`,`read Q3`;
      `q4:int128`,`read Q4`; `q5:int128`,`read Q5`; `q12:int128`,`read Q12`;
      `q13:int128`,`read Q13`] THEN
    ENSURES_INIT_TAC "s0" THEN VP_KEY_HALVES_TAC [`0`; `1`] THEN CTR_STEPS_TAC (1--3) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (VPAES_DEC_LOAD 0x320)) THEN
    CTR_STEPS_TAC (4--15) THEN CTR_CSTEPS_TAC [16] THEN CTR_STEPS_TAC (17--20) THEN
    VP_DEC_FOLD_TAC `Q0` `vpaes_dec_first (EL 0 kv) x` [vpaes_dec_first; vpaes_transform] THEN
    CTR_STEPS_TAC (21--38) THEN
    VP_FOLD_TAC `Q2` `vpaes_io (vpaes_dec_first (EL 0 kv) x)` [vpaes_io] THEN
    CTR_STEPS_TAC [39] THEN
    VP_FOLD_TAC `Q3` `vpaes_jo (vpaes_dec_first (EL 0 kv) x)` [vpaes_jo] THEN
    CTR_STEPS_TAC [40] THEN
    SUBGOAL_THEN `~(val(word n:int32) = 0)` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC(ARITH_RULE `m = n /\ 0 < n ==> ~(m = 0)`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC `n <= 13` THEN ARITH_TAC; ALL_TAC] THEN
    CTR_STEPS_TAC [41] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_0];

    (* Round i + 1, from the head to the next round's top: the rotations it
       uses in Q5 move backwards one column per round. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[VPAES_DEC_ROUNDS_ADD1; ARITH_RULE `(i + 1) + 2 = i + 3 /\ (i + 1) + 1 = i + 2`] THEN
    ABBREV_TAC `y = vpaes_dec_rounds i kv (vpaes_dec_first (EL 0 kv) x)` THEN
    ABBREV_TAC `a = vpaes_io y` THEN ABBREV_TAC `b = vpaes_jo y` THEN
    ABBREV_TAC `k = EL (i + 1) (kv:int128 list)` THEN
    GEN_REWRITE_TAC (ONCE_DEPTH_CONV) [VPAES_DEC_MID_MOD] THEN
    SUBGOAL_THEN `(i + 2) MOD 4 = ((i + 1) MOD 4 + 1) MOD 4` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `i + 2 = (i + 1) + 1`] THEN
      MP_TAC(SPECL [`i + 1`; `1`; `4`] MOD_ADD_MOD) THEN CONV_TAC NUM_REDUCE_CONV THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + 1) MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`(i + 1) MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN VP_DEC_ROUND_CASE_TAC;

    (* Back to the head while rounds remain. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read ZF (s0:aarch32state) <=> (i:num) = n` THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC VPAES_CTR32_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (* Out: the last round, whose ShiftRows reads sr at (n + 1) MOD 4, and
       the return. *)
    REWRITE_TAC[vpaes_dec_cipher] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ABBREV_TAC `y = vpaes_dec_rounds n kv (vpaes_dec_first (EL 0 kv) x)` THEN
    ABBREV_TAC `a = vpaes_io y` THEN ABBREV_TAC `b = vpaes_jo y` THEN
    ABBREV_TAC `k = EL (n + 1) (kv:int128 list)` THEN
    GEN_REWRITE_TAC (ONCE_DEPTH_CONV) [VPAES_DEC_LAST_MOD] THEN
    SUBGOAL_THEN `(n + 1) MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`(n + 1) MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN VP_DEC_EXIT_CASE_TAC]);;

let VPAES_DECRYPT_CORRECT = prove
 (`!inp out key n kv x pc.
     (n = 9 \/ n = 11 \/ n = 13) /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
     aarch32_nowrap inp 16 /\ aarch32_nowrap out 16 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0xbe4) (out,16)
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
               read PC s = word (pc + 0x568) /\
               C_ARGUMENTS [inp; out; key] s /\
               read (memory :> bytes128 inp) s = x /\
               read (memory :> bytes32 (word_add key (word 240))) s = word n /\
               (!j. j < n + 2
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j kv))
          (\s. read PC s = word (pc + 0x578) /\
               read (memory :> bytes128 out) s = vpaes_dec_cipher n kv x)
          (MAYCHANGE [PC; LR; R7; R8; R9; R10; R11] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 out] ,,
           MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; fst VPAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES;
              VPAES_KEY_BLOCKS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  GHOST_INTRO_TAC `q0:int128` `read Q0` THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES o
    check (can (term_match [] `read (memory :> bytes128 a) s = x`) o concl)) THEN
  (* The load, the preheat, and the call. *)
  CTR_CSTEPS_TAC (1--10) THEN
  MP_TAC(SPECL [`key:int32`; `n:num`; `kv:int128 list`; `x:int128`; `pc:num`;
                `word (pc + 0x574):int32`]
           (REWRITE_RULE[fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS] VPAES_DECRYPT_CORE_CORRECT)) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
    ASM_MESON_TAC[aligned_bytes_loaded_aligned];
    ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s11" THEN
  (* The store. *)
  CTR_CSTEPS_TAC [12] THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[AARCH32_JOIN_HALVES]);;

(* From entry to return, through the prologue's push of R7-R11 and LR and
   vpush of D8-D11 into the 56 bytes below SP, and the epilogue's pops. *)
let VPAES_DECRYPT_SUBROUTINE_CORRECT = prove
 (`!inp out key n kv x pc stackpointer returnaddress.
     (n = 9 \/ n = 11 \/ n = 13) /\ n <= 13 /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
     aarch32_nowrap inp 16 /\ aarch32_nowrap out 16 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0xbe4) (out,16) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 56)) 56 /\
     ALL (nonoverlapping (word_sub stackpointer (word 56),56))
         [word pc,0xbe4; inp,16; out,16; key,244]
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
               read PC s = word (pc + 0x560) /\
               read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [inp; out; key] s /\
               read (memory :> bytes128 inp) s = x /\
               read (memory :> bytes32 (word_add key (word 240))) s = word n /\
               (!j. j < n + 2
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j kv))
          (\s. read PC s = returnaddress /\
               read (memory :> bytes128 out) s = vpaes_dec_cipher n kv x)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes128 out] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 56),56)])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2) ~qreglist:`[Q4; Q5]`
    VPAES_CTR32_EXEC
    (REWRITE_RULE[fst VPAES_CTR32_EXEC; VPAES_KEY_BLOCKS] VPAES_DECRYPT_CORRECT)
    `[R7; R8; R9; R10; R11]` 56);;

(* AES-128, AES-192, or AES-256, with n 9, 11, or 13: given the round keys
   ks in the form vpaes_dec_schedule puts them, the routine leaves FIPS 197's
   inverse cipher of the block, each in a block's byte order. *)
let VPAES_DECRYPT_FIPS197_SUBROUTINE_CORRECT = prove
 (`!inp out key n ks x pc stackpointer returnaddress.
     (n = 9 \/ n = 11 \/ n = 13) /\ LENGTH ks = n + 2 /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
     aarch32_nowrap inp 16 /\ aarch32_nowrap out 16 /\ aarch32_nowrap key 244 /\
     nonoverlapping (word pc,0xbe4) (out,16) /\
     aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
     aarch32_nowrap (word_sub stackpointer (word 56)) 56 /\
     ALL (nonoverlapping (word_sub stackpointer (word 56),56))
         [word pc,0xbe4; inp,16; out,16; key,244]
     ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
               read PC s = word (pc + 0x560) /\
               read SP s = stackpointer /\
               read LR s = returnaddress /\
               C_ARGUMENTS [inp; out; key] s /\
               read (memory :> bytes128 inp) s = x /\
               read (memory :> bytes32 (word_add key (word 240))) s = word n /\
               (!j. j < n + 2
                    ==> read (memory :> bytes128 (word_add key (word(16 * j)))) s =
                        EL j (vpaes_dec_schedule n ks)))
          (\s. read PC s = returnaddress /\
               read (memory :> bytes128 out) s =
               aesv8_decrypt (MAP word_bytereverse ks) x)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes128 out] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 56),56)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `n <= 13` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`;`ks:int128 list`;`x:int128`] VPAES_DEC_CIPHER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VPAES_DECRYPT_SUBROUTINE_CORRECT THEN ASM_REWRITE_TAC[]);;

(* The core first takes 41 instructions through the input transform and
   the top of round one, then 56 per middle round, then 13 through BX LR. *)
let VPAES_DECRYPT_CORE_SAFE = prove
 (`!n. n = 9 \/ n = 11 \/ n = 13
       ==> ?f_events. !e key pc ret.
         128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
         aarch32_nowrap key 244 /\ aarch32_bx_target ret
         ==> ensures aarch32
              (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
                   read PC s = word (pc + 0x3e0) /\
                   read LR s = ret /\ read R2 s = key /\
                   read (memory :> bytes32 (word_add key (word 240))) s = word n /\
                   read events s = e)
              (\s. read PC s = ret /\
                   ?e2. read events s = APPEND e2 e /\ e2 = f_events key pc ret /\
                        memaccess_inbounds e2 [word pc,0xbe4; key,244] [])
              (MAYCHANGE [PC; R7; R8; R9; R10; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q12; Q13; Q14; Q15] ,,
               MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  VPAES_BLOCK_CORE_SAFE_TAC VPAES_CTR32_EXEC (fun n -> 41 + 56 * n + 13));;

let VPAES_DECRYPT_SAFE = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n inp out key pc ret sp.
     (n = 9 \/ n = 11 \/ n = 13) /\ 128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\
     aarch32_nowrap key 244 /\ aarch32_nowrap inp 16 /\ aarch32_nowrap out 16 /\
     aarch32_bx_target ret /\ aligned 4 sp /\ aarch32_nowrap (word_sub sp (word 56)) 56 /\
     ALL (nonoverlapping (word_sub sp (word 56),56)) [word pc,0xbe4; inp,16; out,16; key,244] /\
     nonoverlapping (word pc,0xbe4) (out,16)
     ==> ?delta. !e. ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = word (pc + 0x560) /\
               read SP s = sp /\ read LR s = ret /\ C_ARGUMENTS [inp;out;key] s /\
               read (memory :> bytes32 (word_add key (word 240))) s = word n /\ read events s = e)
          (\s. read PC s = ret /\ read events s = APPEND delta e /\
               memaccess_inbounds delta [word pc,0xbe4; inp,16; key,244; word_sub sp (word 56),56]
                                        [out,16; word_sub sp (word 56),56])
          (\s s'. T)`,
  VPAES_BLOCK_SAFE_TAC VPAES_CTR32_EXEC VPAES_DECRYPT_CORE_SAFE `word (pc + 0x574):int32`));;
