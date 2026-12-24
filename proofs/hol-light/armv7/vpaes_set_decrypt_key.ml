(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* aws-lc's vpaes_set_decrypt_key shares the expansion with encryption.
   Only the placement and representation of each round key differ. *)
needs "armv7/vpaes_decrypt.ml";;

let () =
  let symbols = Bytes.to_string (load_file "armv7/vpaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "vpaes_set_decrypt_key %d" 0x9e0)
                   (String.split_on_char '\n' symbols)) then
    failwith "vpaes_set_decrypt_key: expected the entry at offset 0x9e0";;

(* FIPS 197 KeyExpansionEIC in decryption order. The keys are big-endian,
   while the AArch32 model's inverse MixColumns takes little-endian words. *)
let aes_fips_dec_keys = new_definition
 `aes_fips_dec_keys n (ks:int128 list) =
    list_of_seq
      (\j. let k = EL ((n + 1) - j) ks in
           if j = 0 \/ j = n + 1 then k
           else word_bytereverse (aes_inv_mix_columns (word_bytereverse k))) (n + 2)`;;

let vpaes_dec_key = new_definition
 `vpaes_dec_key j (x:int128) =
    vpaes_tbl (vpaes_dmap (vpaes_tbl (aes_inv_mix_columns x) (vpaes_mc_forward 0)))
              (vpaes_sr j)`;;

let VPAES_DEC_SCHEDULE_EL = prove
 (`!j n ks. j < n + 2 ==>
    EL j (vpaes_dec_schedule n (aes_fips_dec_keys n ks)) =
    (if j = 0 then vpaes_dmap (word_bytereverse (EL (n + 1) ks))
     else if j <= n then vpaes_dec_key j (word_bytereverse (EL ((n + 1) - j) ks))
     else vpaes_tbl (word_bytereverse (EL 0 ks)) (vpaes_sr j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[vpaes_dec_schedule; aes_fips_dec_keys; EL_LIST_OF_SEQ; LET_DEF; LET_END_DEF] THEN
  MP_TAC(MP (ARITH_RULE `j < n + 2 ==> j = 0 \/ (~(j = 0) /\ j <= n /\ ~(j = n + 1)) \/
                     (~(j = 0) /\ ~(j <= n) /\ j = n + 1)`) (ASSUME `j < n + 2`)) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUB_0; SUB_REFL; ARITH_RULE `0 < n + 2`;
               EL_LIST_OF_SEQ; vpaes_dec_key; WORD_BYTEREVERSE_BYTEREVERSE]);;

let VPAES_DKSD_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0x5fdc69eaab289d1e41c277f4b5368300) (word_ushr (vpaes_tb b) 4))
               (aarch32_tbl 2 (word 0x0740e3a45a1dbef9feb91a5da3e44700) (word_and (vpaes_tb b) (word 15))) =
       vpaes_db (FFmul0D b)`,
  BYTE_CASES_TAC VPAES_DKS_BYTE_CONV);;

let VPAES_DKSB_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xd993256f7e3482c8115beda7b6fc4a00) (word_ushr (vpaes_tb b) 4))
               (aarch32_tbl 2 (word 0x03d653861cc94c999a4fca1f8550d500) (word_and (vpaes_tb b) (word 15))) =
       vpaes_db (FFmul0B b)`,
  BYTE_CASES_TAC VPAES_DKS_BYTE_CONV);;

let VPAES_DKSE_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xcd5ef96a20b31487a23196054fdc7be8) (word_ushr (vpaes_tb b) 4))
               (aarch32_tbl 2 (word 0x53859a4c994f5086d5031cca1fc9d600) (word_and (vpaes_tb b) (word 15))) =
       vpaes_db (word_xor (FFmul0E b) (word 0x63))`,
  BYTE_CASES_TAC VPAES_DKS_BYTE_CONV);;

let VPAES_DKS9_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0x8bb89face9dafdce4576516227143300) (word_ushr (vpaes_tb b) 4))
               (aarch32_tbl 2 (word 0x4aed933482255bfcb6116fc87ed9a700) (word_and (vpaes_tb b) (word 15))) =
       vpaes_db (FFmul09 b)`,
  BYTE_CASES_TAC VPAES_DKS_BYTE_CONV);;

let VPAES_DESKEW_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0x2841c2abf49d1e775f36b5dc83ea6900)
                              (word_ushr (word_xor (vpaes_tb b) (word 0x5b)) 4))
               (aarch32_tbl 2 (word 0x1dfeb95a5dbef91a07e4a34047a4e300)
                              (word_and (word_xor (vpaes_tb b) (word 0x5b)) (word 15))) =
       vpaes_db (word_xor b (word 0x63))`,
  BYTE_CASES_TAC VPAES_DKS_BYTE_CONV);;

let VPAES_DESKEW = prove
 (`!x. vpaes_transform (word 0x1dfeb95a5dbef91a07e4a34047a4e300)
                      (word 0x2841c2abf49d1e775f36b5dc83ea6900)
                      (word_xor (vpaes_tmap x) (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b)) =
       vpaes_dmap x`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_transform; vpaes_dmap] THEN
  REWRITE_TAC[VPAES_DESKEW_BYTE]);;

let vpaes_dks_d = new_definition
 `vpaes_dks_d (x:int128) =
    vpaes_transform (word 0x0740e3a45a1dbef9feb91a5da3e44700)
                    (word 0x5fdc69eaab289d1e41c277f4b5368300) x`;;

let vpaes_dks_b = new_definition
 `vpaes_dks_b (x:int128) =
    word_xor (vpaes_transform (word 0x03d653861cc94c999a4fca1f8550d500)
                    (word 0xd993256f7e3482c8115beda7b6fc4a00) x)
             (vpaes_tbl (vpaes_dks_d x) (vpaes_mc_forward 0))`;;

let vpaes_dks_e = new_definition
 `vpaes_dks_e (x:int128) =
    word_xor (vpaes_transform (word 0x53859a4c994f5086d5031cca1fc9d600)
                    (word 0xcd5ef96a20b31487a23196054fdc7be8) x)
             (vpaes_tbl (vpaes_dks_b x) (vpaes_mc_forward 0))`;;

let vpaes_dks = new_definition
 `vpaes_dks (x:int128) =
    word_xor (vpaes_transform (word 0x4aed933482255bfcb6116fc87ed9a700)
                    (word 0x8bb89face9dafdce4576516227143300) x)
             (vpaes_tbl (vpaes_dks_e x) (vpaes_mc_forward 0))`;;

let VPAES_DKS = prove
 (`!x. vpaes_dks (vpaes_tmap x) =
       vpaes_dmap (vpaes_tbl (aes_inv_mix_columns x) (vpaes_mc_forward 0))`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC
    ([vpaes_dks; vpaes_dks_e; vpaes_dks_b; vpaes_dks_d; vpaes_transform; vpaes_dmap] @ NEON_AES_INV_MIX_LANES) THEN
  REWRITE_TAC[VPAES_DKSD_BYTE; VPAES_DKSB_BYTE; VPAES_DKSE_BYTE; VPAES_DKS9_BYTE; VPAES_DB_XOR] THEN
  REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["vpaes_db"] THEN BITBLAST_TAC);;

(* The four doublewords at a post-incrementing VLD1's addresses. *)
let VPAES_DEC_LOADS = map VPAES_DEC_LOAD [0x580;0x5a0;0x5c0;0x5e0];;

let VPAES_SCHEDULE_MANGLE_DECRYPT_CORRECT = prove
 (`!pc dst shift j x ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap shift 16 /\
     aarch32_nowrap dst 16 /\ aarch32_bx_target ret /\
     nonoverlapping (word pc,0xbe4) (dst,16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x8b0) /\ read LR s = ret /\
            read R2 s = word_add dst (word 16) /\ read R3 s = word 1 /\ read R8 s = shift /\
            read Q0 s = vpaes_tmap x /\ read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read (memory :> bytes128 shift) s = vpaes_sr j /\ read events s = e)
       (\s. read PC s = ret /\ read R2 s = dst /\
            read R8 s = word_and (word_add shift (word 48)) (word 0xffffffbf) /\
            read (memory :> bytes128 dst) s = vpaes_dec_key j x /\
            read events s = APPEND
              [EventJump (word (pc + 0x9ac),ret,T); EventStore (dst,16); EventLoad (shift,16);
               EventLoad (word (pc + 0x5e0),32); EventLoad (word (pc + 0x5c0),32);
               EventLoad (word (pc + 0x5a0),32); EventLoad (word (pc + 0x580),32);
               EventJump (word (pc + 0x8c0),word (pc + 0x900),T); EventLoad (word pc,16)] e)
       (MAYCHANGE [PC; R2; R8; R11] ,, MAYCHANGE [Q1; Q2; Q3; Q4; Q5; Q13; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 dst] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; SOME_FLAGS; APPEND] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = vpaes_tmap x` THEN ABBREV_TAC `sr = vpaes_sr j` THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q1:int128`,`read Q1`; `q2:int128`,`read Q2`; `q3:int128`,`read Q3`;
     `q5:int128`,`read Q5`; `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) THEN
  CTR_CSTEPS_TAC (1--4) THEN CTR_STEPS_TAC (5--8) THEN
  let load i = FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (el i VPAES_DEC_LOADS)) in
  load 0 THEN CTR_STEPS_TAC (9--13) THEN load 1 THEN CTR_STEPS_TAC (14--15) THEN
  VP_DEC_FOLD_TAC `Q13` `vpaes_dks_d k` [vpaes_dks_d; vpaes_transform] THEN
  CTR_STEPS_TAC (16--22) THEN load 2 THEN CTR_STEPS_TAC [23;24] THEN
  VP_DEC_FOLD_TAC `Q13` `vpaes_dks_b k` [vpaes_dks_b; vpaes_transform] THEN
  CTR_STEPS_TAC (25--31) THEN load 3 THEN CTR_STEPS_TAC [32;33] THEN
  VP_DEC_FOLD_TAC `Q13` `vpaes_dks_e k` [vpaes_dks_e; vpaes_transform] THEN
  CTR_STEPS_TAC (34--42) THEN
  VP_DEC_FOLD_TAC `Q3` `vpaes_dks k` [vpaes_dks; vpaes_transform] THEN
  CTR_STEPS_TAC [43] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add dst (word 16)) (word 16):int32 = dst`]) THEN
  CTR_STEPS_TAC (44--49) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[vpaes_dec_key; GSYM VPAES_DKS] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[vpaes_tbl] THEN CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN
  REWRITE_TAC[VPAES_TABLE_ZX]);;

let VPAES_DESKEW_LOAD = CONJ (UNDISCH (VPAES_TABLE_READ_RULE 0x630))
                             (UNDISCH (VPAES_TABLE_READ_RULE 0x640)) |> DISCH_ALL;;

(* The final expanded key is stored first in the decryption schedule. *)
let VPAES_SCHEDULE_LAST_DECRYPT_CORRECT = prove
 (`!pc dst x e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap dst 16 /\
     nonoverlapping (word pc,0xbe4) (dst,16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x770) /\ read R2 s = word_add dst (word 16) /\
            read R3 s = word 1 /\ read Q0 s = vpaes_tmap x /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\ read events s = e)
       (\s. read PC s = word (pc + 0x7a4) /\ read R2 s = dst /\
            read (memory :> bytes128 dst) s = vpaes_dmap x /\
            read events s = APPEND
              [EventStore (dst,16);
               EventJump (word (pc + 0x8a0),word (pc + 0x7a0),T); EventLoad (word (pc + 0x630),32);
               EventJump (word (pc + 0x79c),word (pc + 0x880),T);
               EventJump (word (pc + 0x778),word (pc + 0x794),T)] e)
       (MAYCHANGE [PC; LR; R2; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 dst] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; SOME_FLAGS; APPEND] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--6) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add dst (word 16)) (word 16):int32 = dst`]) THEN
  BSAES_TRANSFORM_AT_TAC VPAES_DESKEW_LOAD (vpaes_at 0x630)
    `word 0x1dfeb95a5dbef91a07e4a34047a4e300:int128`
    `word 0x2841c2abf49d1e775f36b5dc83ea6900:int128` 7
    `word_xor (vpaes_tmap x) (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b)` 0x7a0 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VPAES_DESKEW]) THEN
  CTR_STEPS_TAC [8] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[]);;

(* Decryption starts at the far end of the schedule. Store the original
   bytes, shifted for the last inverse round, but expand the same transformed
   key in Q0 and Q7 that encryption uses. *)
let VPAES_SCHEDULE_FIRST_DECRYPT_CORRECT = prove
 (`!pc src dst x offset j e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap src 16 /\ aarch32_nowrap dst 16 /\
     aarch32_nowrap (word (pc + (128 + offset))) 16 /\
     nonoverlapping (word pc,0xbe4) (dst,16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x674) /\ read R0 s = src /\ read R2 s = dst /\
            read R3 s = word 1 /\ read R8 s = word offset /\
            read (memory :> bytes128 (word (pc + (128 + offset)))) s = vpaes_sr j /\
            read (memory :> bytes128 src) s = x /\ read events s = e)
       (\s. read PC s = word (pc + 0x6b8) /\ read R0 s = word_add src (word 16) /\
            read R8 s = word_xor (word (pc + (128 + offset))) (word 48) /\
            read R11 s = word (pc + 0xe0) /\
            read Q0 s = vpaes_tmap x /\ read Q7 s = vpaes_tmap x /\
            read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read (memory :> bytes128 dst) s = vpaes_tbl x (vpaes_sr j) /\
            read events s = APPEND
              [EventStore (dst,16); EventLoad (word (pc + (128 + offset)),16);
               EventJump (word (pc + 0x698),word (pc + 0x6a4),T);
               EventJump (word (pc + 0x8a0),word (pc + 0x688),T); EventLoad (word (pc + 0xe0),32);
               EventJump (word (pc + 0x684),word (pc + 0x880),T); EventLoad (src,16);
               EventJump (word (pc + 0x668),word (pc + 0x678),T); EventLoad (word (pc + 0x600),16);
               EventLoad (word (pc + 0xc0),32); EventJump (word (pc + 0x674),word (pc + 0x650),T)] e)
       (MAYCHANGE [PC; LR; R0; R8; R10; R11] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q7; Q8; Q9; Q10; Q11; Q12; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 dst] ,, MAYCHANGE [events])`,
  VPAES_SCHEDULE_START_TAC (GHOST_INTRO_TAC `q3:int128` `read Q3`) THEN CTR_STEPS_TAC (8--10) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_add (word offset) (word (pc + 128)):int32 = word (pc + (128 + offset))`]) THEN
  CTR_STEPS_TAC (11--17) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[vpaes_tbl] THEN CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN
  REWRITE_TAC[VPAES_TABLE_ZX]);;

(* The key expansion is identical for the two directions. Decryption
   counts the destination slots down and stores the last key at dst. *)
let vpaes_store_dec_key_tac rounds sn i k ret post =
  let j = rounds+1-i in
  match ret with
  | None ->
    VPAES_SCHEDULE_CALL_TAC sn [`pc:num`; `dst:int32`; k] VPAES_SCHEDULE_LAST_DECRYPT_CORRECT post
  | Some addr ->
    let sr = j mod 4 in
    let table = vpaes_at (128+16*sr) in
    let srth = (REWRITE_CONV[vpaes_sr] THENC NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EL_CONV)
      (mk_comb(`vpaes_sr`,mk_small_numeral j)) in
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP (el sr VPAES_SR_LOADS)) THEN
    VPAES_SCHEDULE_CALL_TAC sn
      [`pc:num`; vpaes_dst j; table; mk_small_numeral j; k; vpaes_at addr]
      VPAES_SCHEDULE_MANGLE_DECRYPT_CORRECT (srth::post) THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (el sr VPAES_SHIFT_NEXT) th]));;

(* At each size, the caller gets zero from the loop counter in R0. *)
let vpaes_dec_loop_goal bits =
  let rounds = bits / 32 + 5 in
  let start,secret,first,tail,keys = match bits with
    | 128 -> 0x6c4,[`key:int128`],`word_bytereverse key:int128`,`word_bytereverse key:int128`,
             `aes128_key_expansion key`
    | 192 -> 0x6ec,[`key:192 word`],`word_bytereverse (vpaes_192_quad key 0)`,
             `word_bytereverse (vpaes_192_quad key 2)`,`aes192_key_expansion key`
    | 256 -> 0x738,[`hi:int128`; `lo:int128`],`word_bytereverse hi:int128`,`word_bytereverse lo:int128`,
             `aes256_key_expansion hi lo`
    | _ -> failwith "vpaes_dec_loop_goal" in
  let n = mk_small_numeral in
  let body = vsubst [vpaes_at start,`entry:int32`; vpaes_dst (rounds+1),`out:int32`;
                    vpaes_at (128 + 16 * (rounds mod 4)),`shift:int32`;
                    first,`first:int128`; tail,`tail:int128`; keys,`keys:int128 list`;
                    n rounds,`rounds:num`;n (rounds+1),`last:num`;n (rounds+2),`count:num`;
                    n (16*(rounds+2)),`size:num`]
   `128 divides pc /\ aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap dst 244 /\
    nonoverlapping (word pc,0xbe4) (dst,244)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\ read PC s = entry /\
           read R2 s = out /\ read R3 s = word 1 /\ read R8 s = shift /\
           read Q0 s = vpaes_tmap tail /\ read Q7 s = vpaes_tmap first /\
           read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
           read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
           read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
           read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
           read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
           read (memory :> bytes128 out) s = vpaes_tbl first (vpaes_sr last) /\ read events s = e)
      (\s. read PC s = word (pc + 0x7a4) /\ read R0 s = word 0 /\
           (!j. j < count ==> read (memory :> bytes128 (word_add dst (word (16*j)))) s =
                    EL j (vpaes_dec_schedule rounds (aes_fips_dec_keys rounds keys))) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f_events dst pc /\
                 memaccess_inbounds e2 [word pc,0xbe4] [dst,244]))
      (MAYCHANGE [PC; LR; R0; R2; R8; R11] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(dst,size)] ,, MAYCHANGE [events])` in
  let f = find (fun v -> name_of v = "f_events") (frees body) in
  mk_exists(f,list_mk_forall([`e:aarch32_uarch_event list`;`pc:num`;`dst:int32`] @ secret,body));;

let prove_vpaes_dec_loop bits loop steps first =
  let rounds = bits / 32 + 5 in
  prove(vpaes_dec_loop_goal bits,
    META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst VPAES_CTR32_EXEC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `aarch32_nowrap dst 16` ASSUME_TAC THENL
     [MATCH_MP_TAC VPAES_NOWRAP_MONO THEN EXISTS_TAC `244` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    (if bits = 192 then CTR_STEPS_TAC (1--3) THEN VPAES_192_USE_PAIR_TAC `Q6` `s3:aarch32state` 4
     else CTR_STEPS_TAC [1]) THEN
    MAP_EVERY (loop (vpaes_store_dec_key_tac rounds)) steps THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[VPAES_DEC_SCHEDULE_EL; first; ARITH; WORD_ADD_0];
      DISCHARGE_SAFETY_PROPERTY_TAC]);;

let VPAES_DEC_128_LOOP_CORRECT = prove_vpaes_dec_loop 128 VPAES_LOOP_128_TAC (0--9) VPAES_128_FIRST;;
let VPAES_DEC_192_LOOP_CORRECT = prove_vpaes_dec_loop 192 VPAES_LOOP_192_TAC (0--3) VPAES_192_KEY;;
let VPAES_DEC_256_LOOP_CORRECT = prove_vpaes_dec_loop 256 VPAES_LOOP_256_TAC (0--6) VPAES_256_FIRST;;

let vpaes_dec_setup_goal = vpaes_setup_goal_at 0x9e0
  `\n ks. vpaes_dec_schedule n (aes_fips_dec_keys n ks)`;;

(* R8 picks sr[2] for the first store of AES-128 and AES-256, sr[0]
   for AES-192. XOR 48 then selects the preceding table. *)
let VPAES_DEC_SHIFT_FIRST = prove
 (`!pc. 128 divides pc ==>
        word_xor (word (pc + 160)) (word 48):int32 = word (pc + 144) /\
        word_xor (word (pc + 128)) (word 48):int32 = word (pc + 176)`,
  REWRITE_TAC[divides] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `128*x + 160 = 128*(x+1) + 32 /\ 128*x + 144 = 128*(x+1) + 16 /\
                          128*x + 128 = 128*(x+1) /\ 128*x + 176 = 128*(x+1) + 48`] THEN
  REWRITE_TAC[WORD_ADD; VP_WORD_SHL_128] THEN
  SPEC_TAC(`word_add (word x) (word 1):int32`,`y:int32`) THEN GEN_TAC THEN
  SIMP_TAC[WORD_ADD_OR;
           BITBLAST_RULE `word_and (word_shl y 7) (word 16):int32 = word 0`;
           BITBLAST_RULE `word_and (word_shl y 7) (word 32):int32 = word 0`;
           BITBLAST_RULE `word_and (word_shl y 7) (word 48):int32 = word 0`] THEN
  BITBLAST_TAC);;

let VPAES_DEC_WRAPPER_IN_TAC loop size raw =
  let last = size / 4 + 6 in
  let sr = last mod 4 in
  let srth = (REWRITE_CONV[vpaes_sr] THENC NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EL_CONV)
    (mk_comb(`vpaes_sr`,mk_small_numeral last)) in
  VPAES_WRAPPER_PUSH_TAC loop size THEN CTR_STEPS_TAC (6--14) THEN
  RULE_ASSUM_TAC(CONV_RULE (REWRITE_CONV[VP_ADD_ADD] THENC NUM_REDUCE_CONV)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (el sr VPAES_SR_LOADS)) THEN
  VPAES_SCHEDULE_CALL_TAC 15
    [`pc:num`; `src:int32`; vpaes_dst last; raw; mk_small_numeral (16*sr); mk_small_numeral last]
    VPAES_SCHEDULE_FIRST_DECRYPT_CORRECT [srth] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (SPEC_ALL VPAES_DEC_SHIFT_FIRST) th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM srth]);;

let VPAES_SET_DECRYPT_KEY_128_SUBROUTINE_CORRECT = prove
 (vpaes_dec_setup_goal 128 [`key:int128`] `word_bytereverse key:int128` `\a:int32 s:aarch32state. T`
    `aes128_key_expansion key`,
  VPAES_DEC_WRAPPER_IN_TAC VPAES_DEC_128_LOOP_CORRECT 16 `word_bytereverse key:int128` THEN
  CTR_STEPS_TAC (16--18) THEN VPAES_WRAPPER_POP_TAC 4 18 [`key:int128`]);;

let VPAES_SET_DECRYPT_KEY_192_SUBROUTINE_CORRECT = prove
 (vpaes_dec_setup_goal 192 [`key:192 word`] `word_bytereverse (vpaes_192_quad key 0)`
    `\a s. read (memory :> bytes64 (word_add a (word 16))) s = word_bytereverse (word_subword (key:192 word) (0,64):int64)`
    `aes192_key_expansion key`,
  VPAES_DEC_WRAPPER_IN_TAC VPAES_DEC_192_LOOP_CORRECT 24 `word_bytereverse (vpaes_192_quad key 0)` THEN
  CTR_STEPS_TAC (16--19) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add a (word 16)) (word 8):int32 = word_add a (word 8)`]) THEN
  SUBGOAL_THEN `read (memory :> bytes128 (word_add src (word 8))) s19 = word_bytereverse (vpaes_192_quad key 2)`
    ASSUME_TAC THENL [MATCH_MP_TAC VPAES_192_LOAD_TAIL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  VPAES_LOAD_TAIL_TAC 20 `word_bytereverse (vpaes_192_quad key 2)` 0x6ec THEN
  TRY (CONJ_TAC THENL
   [REWRITE_TAC[VPAES_192_INPUT] THEN BITBLAST_TAC;
    CONV_TAC(TOP_DEPTH_CONV VP_ADDR_CONV) THEN ASM_REWRITE_TAC[]] THEN NO_TAC) THEN
  VPAES_WRAPPER_POP_TAC 4 22 [`key:192 word`]);;

let VPAES_SET_DECRYPT_KEY_256_SUBROUTINE_CORRECT = prove
 (vpaes_dec_setup_goal 256 [`hi:int128`; `lo:int128`] `word_bytereverse hi:int128`
    `\a s. read (memory :> bytes128 (word_add a (word 16))) s = word_bytereverse lo`
    `aes256_key_expansion hi lo`,
  VPAES_DEC_WRAPPER_IN_TAC VPAES_DEC_256_LOOP_CORRECT 32 `word_bytereverse hi:int128` THEN
  CTR_STEPS_TAC [16;17] THEN VPAES_LOAD_TAIL_TAC 18 `word_bytereverse lo:int128` 0x738 THEN
  VPAES_WRAPPER_POP_TAC 4 20 [`hi:int128`; `lo:int128`]);;

let VPAES_SET_DECRYPT_KEY_SAFE = prove_vpaes_setup_safe 0x9e0
  VPAES_SET_DECRYPT_KEY_128_SUBROUTINE_CORRECT VPAES_SET_DECRYPT_KEY_192_SUBROUTINE_CORRECT
  VPAES_SET_DECRYPT_KEY_256_SUBROUTINE_CORRECT;;
