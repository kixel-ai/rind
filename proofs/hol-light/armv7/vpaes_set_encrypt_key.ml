(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* The basis changes in aws-lc's vpaes key schedule. The ctr32 extraction
   includes the schedule helpers and resolves the BLs to them. *)

needs "armv7/vpaes_ctr32.ml";;

(* The 16 low-nibble and 16 high-nibble entries fill Q14 and Q15. All
   lookups use VTBL on those registers after the one 32-byte load. *)
let vpaes_transform = new_definition
 `vpaes_transform lo hi x =
    word_xor (vpaes_tbl hi (vpaes_hi x)) (vpaes_tbl lo (vpaes_lo x))`;;

(* The input tables take a key into the cipher's basis. The output tables
   invert that change, byte by byte, before the last round key is stored. *)
let VPAES_TRANSFORM_IPT = prove
 (`!x. vpaes_transform (word 0xcabae09052227808c2b2e8985a2a7000)
                      (word 0xcd80b1fcb0fdcc814c01307d317c4d00) x = vpaes_tmap x`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_transform; vpaes_tb] THEN
  REWRITE_TAC[WORD_XOR_SYM]);;

let VPAES_OPT_BYTE = prove
 (`!b. word_xor (aarch32_tbl 2 (word 0xe10d5db1b05c0ce001edbd5150bcec00)
                              (word_ushr (vpaes_tb b) 4))
               (aarch32_tbl 2 (word 0xf7974121debe6808ff9f4929d6b66000)
                              (word_and (vpaes_tb b) (word 15))) = b`,
  BYTE_CASES_TAC VPAES_BYTE_CONV);;

let VPAES_TRANSFORM_OPT = prove
 (`!x. vpaes_transform (word 0xf7974121debe6808ff9f4929d6b66000)
                      (word 0xe10d5db1b05c0ce001edbd5150bcec00) (vpaes_tmap x) = x`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_transform] THEN
  REWRITE_TAC[VPAES_OPT_BYTE]);;

let VPAES_SCHEDULE_TRANSFORM_CORRECT = prove
 (`!pc table lo hi x ret e.
     aarch32_nowrap table 32 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x880) /\ read LR s = ret /\
            read R11 s = table /\ read Q0 s = x /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read (memory :> bytes128 table) s = lo /\
            read (memory :> bytes128 (word_add table (word 16))) s = hi /\
            read events s = e)
       (\s. read PC s = ret /\ read Q0 s = vpaes_transform lo hi x /\
            read events s =
              CONS (EventJump (word (pc + 0x8a0),ret)) (CONS (EventLoad (table,32)) e))
       (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q14; Q15] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q2:int128`,`read Q2`; `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun tm -> UNDISCH_THEN tm
    (STRIP_ASSUME_TAC o CONV_RULE (ONCE_DEPTH_CONV NUM_REDUCE_CONV) o
     REWRITE_RULE[VP_ADD_ADD] o MATCH_MP VPAES_BYTES128_HALVES))
    [`read (memory :> bytes128 table) s0 = lo`;
     `read (memory :> bytes128 (word_add table (word 16))) s0 = hi`] THEN
  CTR_STEPS_TAC (1--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  VPAES_LANES_TAC [vpaes_transform] THEN
  REWRITE_TAC[prove(`!h:int128. word_join (word 0:int128) h :256 word = word_zx h`,
                    CONV_TAC WORD_BLAST)]);;

(* _vpaes_schedule_192_smear finishes a six-word expansion. Q7's last
   two words are already expanded. XOR its last word into both remaining
   words, carrying the first into the second as Algorithm 2 prescribes.
   Q0 collects four consecutive words, Q6 saves the new pair for the loop. *)
let VPAES_SCHEDULE_192_SMEAR_CORRECT = prove
 (`!pc a b c d low ret e.
     aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x7b0) /\ read LR s = ret /\
            read Q7 s = word_join (word_join b a:int64) (low:int64) /\
            read Q6 s = word_join (word_join d c:int64) (word 0:int64) /\
            read events s = e)
       (\s. let w = word_xor (c:int32) b in
            let pair = word_join (word_xor (d:int32) w) w:int64 in
            read PC s = ret /\
            read Q0 s = word_join pair (word_join b (a:int32):int64) /\
            read Q6 s = word_join pair (word 0:int64) /\
            read events s = CONS (EventJump (word (pc + 0x7d4),ret)) e)
       (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q6] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN REPEAT CONJ_TAC THEN BITBLAST_TAC);;

(* Each of four little-endian words accumulates the preceding words. *)
let vpaes_prefix_xor = new_definition
 `vpaes_prefix_xor (k:int128) =
    let p = word_xor k (word_shl k 32) in word_xor p (word_shl p 64)`;;

(* The S-box tables are shared with the cipher. The schedule cancels the
   affine offset with Q12, leaving SubWord in the transformed basis. *)
let VPAES_SCHEDULE_SUB = prove
 (`!x. vpaes_a (vpaes_io (vpaes_tmap x)) (vpaes_jo (vpaes_tmap x))
             (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b) =
       vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) x)`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_a; VPAES_IO_SIMD; VPAES_JO_SIMD] THEN
  REWRITE_TAC[VPAES_SB1_KEY] THEN REPEAT CONJ_TAC THEN
  CONV_TAC WORD_RULE);;

(* The common tail of _vpaes_schedule_round and _vpaes_schedule_low_round.
   The former has already rotated its word and added Rcon. The latter enters
   here with a broadcast word for AES-256's extra SubWord. *)
let VPAES_SCHEDULE_LOW_ROUND_CORRECT = prove
 (`!pc k x ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x7f8) /\ read LR s = ret /\
            read Q0 s = vpaes_tmap x /\ read Q7 s = k /\ read Q4 s = word 0 /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\ read events s = e)
       (\s. let y = word_xor (vpaes_prefix_xor k)
                            (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) x)) in
            read PC s = ret /\ read Q0 s = y /\ read Q7 s = y /\
            read events s = CONS (EventJump (word (pc + 0x874),ret))
                                 (CONS (EventLoad (word (pc + 0x120),32)) e))
       (MAYCHANGE [PC; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q7; Q14; Q15] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; GSYM VPAES_SCHEDULE_SUB] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = vpaes_tmap x` THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q2:int128`,`read Q2`; `q3:int128`,`read Q3`;
     `q14:int128`,`read Q14`; `q15:int128`,`read Q15`] THEN
  ENSURES_INIT_TAC "s0" THEN CTR_CSTEPS_TAC (1--2) THEN CTR_STEPS_TAC (3--23) THEN
  VP_FOLD_TAC `Q3` `vpaes_io z` [vpaes_io] THEN CTR_STEPS_TAC [24] THEN
  VP_FOLD_TAC `Q2` `vpaes_jo z` [vpaes_jo] THEN CTR_STEPS_TAC (25--32) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[vpaes_a; vpaes_prefix_xor] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT CONJ_TAC THEN VPAES_LANES_TAC [] THEN
  REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["aarch32_tbl"] THEN BITBLAST_TAC);;
