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

let VPAES_TABLE_ZX = prove
 (`!h:int128. word_join (word 0:int128) h :256 word = word_zx h`, CONV_TAC WORD_BLAST);;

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

(* _vpaes_key_preheat reads Rcon past the encrypt prefix, at 0x600, and
   the inverse tables from that prefix at 0xc0. *)
let VPAES_RCON_LOAD = CONJ
  (UNDISCH (SPEC_ALL (VPAES_READ_RULE vpaes_ctr32_mc 0x600)))
  (REWRITE_RULE[WORD_RULE
    `word (pc + 0x608):int32 = word_add (word (pc + 0x600)) (word 8)`]
    (UNDISCH (SPEC_ALL (VPAES_READ_RULE vpaes_ctr32_mc 0x608))))
  |> DISCH_ALL;;

let VPAES_KEY_PREHEAT_CORRECT = prove
 (`!pc ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x650) /\ read LR s = ret /\ read events s = e)
       (\s. read PC s = ret /\ read R10 s = word (pc + 0xc0) /\ read R11 s = word (pc + 0x600) /\
            read Q8 s = word 0x702a98084d7c7d811f8391b9af9deeb6 /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read events s = APPEND [EventJump (word (pc + 0x668),ret);
              EventLoad (word (pc + 0x600),16); EventLoad (word (pc + 0xc0),32)] e)
       (MAYCHANGE [PC; R10; R11] ,, MAYCHANGE [Q8; Q9; Q10; Q11; Q12] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; APPEND] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--4) THEN CTR_CSTEPS_TAC [5] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_RCON_LOAD) THEN CTR_STEPS_TAC (6--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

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
  REWRITE_TAC[VPAES_TABLE_ZX]);;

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

(* The broadcast and VEXT #1 select bytes 13,14,15,12 of Q0 four times:
   FIPS 197's RotWord on the last little-endian word. *)
let vpaes_rotword = new_definition
 `vpaes_rotword x =
    vpaes_tbl x (word 0x0c0f0e0d0c0f0e0d0c0f0e0d0c0f0e0d)`;;

let VPAES_ROTWORD_TMAP = prove
 (`!x. vpaes_rotword (vpaes_tmap x) = vpaes_tmap (vpaes_rotword x)`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [vpaes_rotword] THEN REWRITE_TAC[]);;

let VPAES_SCHEDULE_ROUND_CORRECT = prove
 (`!pc k x rc ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_bx_target ret
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x7e0) /\ read LR s = ret /\
            read Q0 s = vpaes_tmap x /\ read Q7 s = k /\ read Q8 s = rc /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q10 s = word 0x040703090a0b0c020e05060f0d080180 /\
            read Q11 s = word 0x030d0e0c0205080901040a060f0b0780 /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\ read events s = e)
       (\s. let y = word_xor (vpaes_prefix_xor (word_xor k (word_ushr rc 120)))
                     (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2) (vpaes_rotword x))) in
            read PC s = ret /\ read Q0 s = y /\ read Q7 s = y /\ read Q8 s = word_rol rc 8 /\
            read events s = CONS (EventJump (word (pc + 0x874),ret))
                                 (CONS (EventLoad (word (pc + 0x120),32)) e))
       (MAYCHANGE [PC; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q7; Q8; Q14; Q15] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = vpaes_tmap x` THEN ENSURES_INIT_TAC "s0" THEN CTR_STEPS_TAC (1--6) THEN
  SUBGOAL_THEN `read Q0 s6 = vpaes_tmap (vpaes_rotword x)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VPAES_ROTWORD_TMAP] THEN
    VPAES_SPLIT_LANES_TAC [vpaes_rotword] THEN REPEAT CONJ_TAC THEN BITBLAST_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read Q7 s6 = word_xor k (word_ushr rc 120) /\ read Q8 s6 = word_rol rc 8`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN BITBLAST_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `word_xor k (word_ushr rc 120):int128`; `vpaes_rotword x`;
                `ret:int32`; `e:(aarch32_uarch_event)list`] VPAES_SCHEDULE_LOW_ROUND_CORRECT) THEN
  ASM_REWRITE_TAC[fst VPAES_CTR32_EXEC] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s7" THENL
   [ASM_MESON_TAC[]; ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The circulant in _vpaes_schedule_mangle commutes with the linear input
   transform. Each output byte combines three copies of its affine offset. *)
let VPAES_MANGLE_MIX = prove
 (`!x. vpaes_mix3 (word_xor (vpaes_tmap x) (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b)) =
       word_xor (vpaes_tmap (vpaes_mix3 x)) (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b)`,
  GEN_TAC THEN VPAES_SPLIT_LANES_TAC [] THEN REWRITE_TAC[VPAES_TB_XOR] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let VPAES_SCHEDULE_MANGLE_ENCRYPT_CORRECT = prove
 (`!pc dst shift j x ret e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap shift 16 /\
     aarch32_nowrap (word_add dst (word 16)) 16 /\ aarch32_bx_target ret /\
     nonoverlapping (word pc,0xbe4) (word_add dst (word 16),16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x8b0) /\ read LR s = ret /\
            read R2 s = dst /\ read R3 s = word 0 /\ read R8 s = shift /\
            read Q0 s = vpaes_tmap x /\ read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read (memory :> bytes128 shift) s = vpaes_sr (4 - j MOD 4) /\ read events s = e)
       (\s. read PC s = ret /\ read R2 s = word_add dst (word 16) /\
            read R8 s = word_and (word_add shift (word 48)) (word 0xffffffbf) /\
            read (memory :> bytes128 (word_add dst (word 16))) s = vpaes_key j x /\
            read events s = APPEND
              [EventJump (word (pc + 0x9ac),ret); EventStore (word_add dst (word 16),16);
               EventJump (word (pc + 0x8f0),word (pc + 0x998)); EventLoad (shift,16);
               EventJump (word (pc + 0x8c0),word (pc + 0x8c4)); EventLoad (word pc,16)] e)
       (MAYCHANGE [PC; R2; R8; R11] ,, MAYCHANGE [Q1; Q2; Q3; Q4; Q5] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 (word_add dst (word 16))] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; SOME_FLAGS; APPEND] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = vpaes_tmap x` THEN ABBREV_TAC `sr = vpaes_sr (4 - j MOD 4)` THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
    [`q1:int128`,`read Q1`; `q2:int128`,`read Q2`; `q3:int128`,`read Q3`;
     `q5:int128`,`read Q5`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) THEN
  CTR_CSTEPS_TAC (1--4) THEN CTR_STEPS_TAC (5--16) THEN
  SUBGOAL_THEN `read Q3 s16 =
    vpaes_mix3 (word_xor k (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b))`
    (fun th -> FIRST_X_ASSUM (K ALL_TAC o check (fun a -> is_eq (concl a) &&
      lhs (concl a) = lhs (concl th))) THEN ASSUME_TAC th) THENL
   [ASM_REWRITE_TAC[] THEN VPAES_LANES_TAC [vpaes_mix3] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  CTR_STEPS_TAC (17--23) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN REWRITE_TAC[VP_ADD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[vpaes_key; GSYM VPAES_MANGLE_MIX] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[vpaes_tbl] THEN CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN
  REWRITE_TAC[VPAES_TABLE_ZX]);;

(* The last store permutes the transformed key, removes the affine offset
   and returns it to the FIPS byte basis through the output tables. *)
let VPAES_LAST_KEY_INPUT = prove
 (`!j x. word_xor (vpaes_tbl (vpaes_tmap x) (vpaes_sr j))
                  (word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b) =
         vpaes_tmap (vpaes_key_last j x)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[el 2 VPAES_MOD4_LEMMAS; VPAES_KEY_LAST_MOD] THEN
  SUBGOAL_THEN `j MOD 4 < 4` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`j MOD 4`,`r:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  VPAES_SPLIT_LANES_TAC [vpaes_key_last] THEN REWRITE_TAC[VPAES_TB_XOR] THEN
  REWRITE_TAC[prove(`vpaes_tb (word 0x63) = word 0x5b`, CONV_TAC VPAES_BYTE_CONV)]);;

(* Two adjacent doublewords of the extracted code as a VLD1 table. *)
let VPAES_TABLE_READ_RULE off =
  let half i = UNDISCH(SPEC_ALL(VPAES_READ_RULE vpaes_ctr32_mc i)) in
  let lo = half off and hi = half (off + 8) in
  let addr = rand(rand(rand(rator(lhs(concl lo))))) in
  let tm = vsubst [addr,`a:int32`] `read (memory :> bytes128 a) (s:aarch32state)` in
  DISCH_ALL((REWRITE_CONV[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THENC
             TOP_DEPTH_CONV VP_ADDR_CONV THENC REWRITE_CONV[lo;hi] THENC
             WORD_REDUCE_CONV) tm);;

let VPAES_OPT_LOAD = CONJ (UNDISCH (VPAES_TABLE_READ_RULE 0x610))
                          (UNDISCH (VPAES_TABLE_READ_RULE 0x620)) |> DISCH_ALL;;

let VPAES_SCHEDULE_LAST_ENCRYPT_CORRECT = prove
 (`!pc dst shift j x e.
     aarch32_nowrap (word pc) 0xbe4 /\ aarch32_nowrap shift 16 /\
     aarch32_nowrap (word_add dst (word 16)) 16 /\
     nonoverlapping (word pc,0xbe4) (word_add dst (word 16),16)
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) vpaes_ctr32_mc /\
            read PC s = word (pc + 0x770) /\ read R2 s = dst /\ read R3 s = word 0 /\
            read R8 s = shift /\ read Q0 s = vpaes_tmap x /\
            read Q9 s = word 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f /\
            read Q12 s = word 0x5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b /\
            read (memory :> bytes128 shift) s = vpaes_sr j /\ read events s = e)
       (\s. read PC s = word (pc + 0x7a4) /\ read R2 s = word_add dst (word 16) /\
            read (memory :> bytes128 (word_add dst (word 16))) s = vpaes_key_last j x /\
            read events s = APPEND
              [EventStore (word_add dst (word 16),16);
               EventJump (word (pc + 0x8a0),word (pc + 0x7a0)); EventLoad (word (pc + 0x610),32);
               EventJump (word (pc + 0x79c),word (pc + 0x880)); EventLoad (shift,16);
               EventJump (word (pc + 0x778),word (pc + 0x77c))] e)
       (MAYCHANGE [PC; LR; R2; R11] ,, MAYCHANGE [Q0; Q1; Q2; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes128 (word_add dst (word 16))] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst VPAES_CTR32_EXEC; SOME_FLAGS; APPEND] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = vpaes_tmap x` THEN ABBREV_TAC `sr = vpaes_sr j` THEN
  GHOST_INTRO_TAC `q1:int128` `read Q1` THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_BYTES128_HALVES) THEN CTR_STEPS_TAC (1--12) THEN
  SUBGOAL_THEN `read Q0 s12 = vpaes_tmap (vpaes_key_last j x)`
    (fun th -> FIRST_X_ASSUM (K ALL_TAC o check (fun a -> is_eq (concl a) &&
      lhs (concl a) = lhs (concl th))) THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[GSYM VPAES_LAST_KEY_INPUT] THEN ASM_REWRITE_TAC[vpaes_tbl] THEN
    CONV_TAC AARCH32_SIMD_EXPAND_CONV THEN REWRITE_TAC[VPAES_TABLE_ZX]; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `word (pc + 0x610):int32`;
                `word 0xf7974121debe6808ff9f4929d6b66000:int128`;
                `word 0xe10d5db1b05c0ce001edbd5150bcec00:int128`;
                `vpaes_tmap (vpaes_key_last j x)`; `word (pc + 0x7a0):int32`;
                `read events s12`] VPAES_SCHEDULE_TRANSFORM_CORRECT) THEN
  ASM_REWRITE_TAC[fst VPAES_CTR32_EXEC; VPAES_TRANSFORM_OPT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[WORD_ADD] THEN MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN
      EXISTS_TAC `0xbe4` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VPAES_OPT_LOAD) THEN
  AARCH32_BIGSTEP_TAC VPAES_CTR32_EXEC "s13" THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV VP_ADDR_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub (word_add dst (word 32)) (word 16):int32 = word_add dst (word 16)`]) THEN
  CTR_STEPS_TAC [14] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VPAES_BYTES128_JOIN THEN ASM_REWRITE_TAC[VP_ADD_ADD; ARITH]);;

(* The key schedule keeps each four FIPS words byte-reversed and transformed
   in one register. The prefix XOR adds each preceding word to its successor. *)
let vpaes_pack = new_definition
 `vpaes_pack ws = vpaes_tmap (word_bytereverse (word_join4_32_128 ws))`;;

let VPAES_PREFIX_LANES =
  map (fun i ->
    let byte j = vsubst [mk_small_numeral (8 * j), `p:num`] `word_subword (x:int128) (p,8):byte` in
    let lane = byte i in
    let terms = map (fun w -> byte (4 * w + i mod 4)) (0--(i / 4)) in
    let rhs = end_itlist (mk_binop `word_xor:byte->byte->byte`) terms in
    let lhs = vsubst [`vpaes_prefix_xor x`, `x:int128`] lane in
    GEN_ALL(prove(mk_eq(lhs,rhs),
      REWRITE_TAC[vpaes_prefix_xor] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BITBLAST_TAC)))
    (0--15);;

let VPAES_SUB_ROT_LANES =
  map (fun i ->
    let s = mk_small_numeral (8 * i) and r = mk_small_numeral (8 * ((i + 3) mod 4)) in
    GEN_ALL (prove(vsubst [s,`p:num`; r,`q:num`]
      `word_subword (word_rol (w:int32) 8) (p,8):byte = word_subword w (q,8)`,
      BITBLAST_TAC))) (0--3);;

(* Expanding four words from a rotated SubWord, including the Rcon, covers
   each AES-128 round and the high four words of every AES-192/256 round. *)
let VPAES_EXPAND_FOUR = prove
 (`!a b c d f g h k rc.
     word_xor
       (vpaes_prefix_xor (word_xor (vpaes_pack (a,b,c,d)) (vpaes_pack (rc,word 0,word 0,word 0))))
       (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2)
                    (vpaes_rotword (word_bytereverse (word_join4_32_128 (f,g,h,k)))))) =
     (let u = aes_kexp_core rc k a in
      let v = word_xor b u in let w = word_xor c v in vpaes_pack (u,v,w,word_xor d w))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  VPAES_SPLIT_LANES_TAC
    ([vpaes_pack; word_join4_32_128; aes_kexp_core; aes_subword; vpaes_rotword] @
     VPAES_PREFIX_LANES @ VPAES_SUB_ROT_LANES) THEN
  REWRITE_TAC[VPAES_TB_XOR; prove(`vpaes_tb (word 0) = word 0`, CONV_TAC VPAES_BYTE_CONV)] THEN
  REPEAT CONJ_TAC THEN VPAES_GEN_ATOMS_TAC ["vpaes_tb"] THEN BITBLAST_TAC);;

(* AES-256's second four words use an unrotated SubWord without a round constant. *)
let VPAES_EXPAND_FOUR_LOW = prove
 (`!a b c d k.
     word_xor (vpaes_prefix_xor (vpaes_pack (a,b,c,d)))
       (vpaes_tmap (usimd16 (aes_sub_byte joined_GF2)
                    (word_bytereverse (word_join4_32_128 (k,k,k,k))))) =
     (let u = aes_kexp_sub k a in
      let v = word_xor b u in let w = word_xor c v in vpaes_pack (u,v,w,word_xor d w))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  VPAES_SPLIT_LANES_TAC ([vpaes_pack; word_join4_32_128; aes_kexp_sub; aes_subword] @
                         VPAES_PREFIX_LANES) THEN
  REWRITE_TAC[VPAES_TB_XOR] THEN REPEAT CONJ_TAC THEN
  VPAES_GEN_ATOMS_TAC ["vpaes_tb"] THEN BITBLAST_TAC);;

(* Q8 is rotated one byte after each full round. Its high byte holds the
   transformed FIPS round constant for that round. *)
let VPAES_RCON_WORDS = map (fun i ->
  prove(vsubst [mk_small_numeral i,`i:num`]
    `word_ushr (word_rol (word 0x702a98084d7c7d811f8391b9af9deeb6:int128) (8 * i)) 120 =
       vpaes_pack (EL i aes_rcon,word 0,word 0,word 0)`,
    REWRITE_TAC[vpaes_pack; aes_rcon] THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    REWRITE_TAC[word_join4_32_128] THEN CONV_TAC WORD_REDUCE_CONV THEN
    VPAES_SPLIT_LANES_TAC [] THEN CONV_TAC VPAES_BYTE_CONV)) (0--9);;
