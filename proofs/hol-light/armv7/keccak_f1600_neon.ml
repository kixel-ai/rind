(*
 * Copyright 2017-2026 The OpenSSL Project Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *)

needs "aarch32/proofs/base.ml";;
needs "aarch32/proofs/consttime.ml";;
needs "armv7/lib.ml";;
needs "arm/proofs/utils/keccak_spec.ml";;

(* The span starts at the round constants and ends at the wrapper's
   return. Check the wrapper's symbol as well as the bytes. *)
let keccak_f1600_neon_mc = define_assert_word_list "keccak_f1600_neon_mc"
  (term_of_bytes (load_file "armv7/keccak_f1600_neon.bin"))
[
  (* Round constants, little-endian words. *)
  0x00000001; 0x00000000;
  0x00008082; 0x00000000;
  0x0000808a; 0x80000000;
  0x80008000; 0x80000000;
  0x0000808b; 0x00000000;
  0x80000001; 0x00000000;
  0x80008081; 0x80000000;
  0x00008009; 0x80000000;
  0x0000008a; 0x00000000;
  0x00000088; 0x00000000;
  0x80008009; 0x00000000;
  0x8000000a; 0x00000000;
  0x8000808b; 0x00000000;
  0x0000008b; 0x80000000;
  0x00008089; 0x80000000;
  0x00008003; 0x80000000;
  0x00008002; 0x80000000;
  0x00000080; 0x80000000;
  0x0000800a; 0x00000000;
  0x8000000a; 0x80000000;
  0x80008081; 0x80000000;
  0x00008080; 0x80000000;
  0x80000001; 0x00000000;
  0x80008008; 0x80000000;

  (* Permutation. *)
  0xe2801010; (* add r1, r0, #16 *)
  0xe24f20cc; (* sub r2, pc, #204 *)
  0xe3a03018; (* mov r3, #24 *)
  0xeaffffff; (* b 0xd0 *)
  0xf4008adf; (* vst1.64 {d8, d9}, [r0:64] *)
  0xf340a15a; (* veor q13, q0, q5 *)
  0xf44127df; (* vst1.64 {d18}, [r1:64] *)
  0xf342c15c; (* veor q14, q1, q6 *)
  0xf344e15e; (* veor q15, q2, q7 *)
  0xf34aa1bb; (* veor d26, d26, d27 *)
  0xf34cb1bd; (* veor d27, d28, d29 *)
  0xf346c170; (* veor q14, q3, q8 *)
  0xf3088172; (* veor q4, q4, q9 *)
  0xf34ee1bf; (* veor d30, d30, d31 *)
  0xf34cf1bd; (* veor d31, d28, d29 *)
  0xf3489119; (* veor d25, d8, d9 *)
  0xf34aa1f4; (* veor q13, q13, q10 *)
  0xf34ec1f6; (* veor q14, q15, q11 *)
  0xf34991b8; (* veor d25, d25, d24 *)
  0xf23a88ea; (* vadd.i64 q4, q13, q13 *)
  0xf27ce8ec; (* vadd.i64 q15, q14, q14 *)
  0xf27928a9; (* vadd.i64 d18, d25, d25 *)
  0xf38184fa; (* vsri.64 q4, q13, #0x3f *)
  0xf3c1e4fc; (* vsri.64 q15, q14, #0x3f *)
  0xf3c124b9; (* vsri.64 d18, d25, #0x3f *)
  0xf3499199; (* veor d25, d25, d9 *)
  0xf34aa1fe; (* veor q13, q13, q15 *)
  0xf34cc1b2; (* veor d28, d28, d18 *)
  0xf34dd198; (* veor d29, d29, d8 *)
  0xf3000139; (* veor d0, d0, d25 *)
  0xf3011139; (* veor d1, d1, d25 *)
  0xf30aa139; (* veor d10, d10, d25 *)
  0xf30bb139; (* veor d11, d11, d25 *)
  0xf34441b9; (* veor d20, d20, d25 *)
  0xf302213a; (* veor d2, d2, d26 *)
  0xf303313a; (* veor d3, d3, d26 *)
  0xf30cc13a; (* veor d12, d12, d26 *)
  0xf30dd13a; (* veor d13, d13, d26 *)
  0xf34551ba; (* veor d21, d21, d26 *)
  0xf26ba1bb; (* vorr d26, d27, d27 *)
  0xf306613c; (* veor d6, d6, d28 *)
  0xf307713c; (* veor d7, d7, d28 *)
  0xf34001bc; (* veor d16, d16, d28 *)
  0xf34111bc; (* veor d17, d17, d28 *)
  0xf34771bc; (* veor d23, d23, d28 *)
  0xf4208adf; (* vld1.64 {d8, d9}, [r0:64] *)
  0xf26dc1bd; (* vorr d28, d29, d29 *)
  0xf46127df; (* vld1.64 {d18}, [r1:64] *)
  0xf304417a; (* veor q2, q2, q13 *)
  0xf30ee17a; (* veor q7, q7, q13 *)
  0xf34661bb; (* veor d22, d22, d27 *)
  0xf308817c; (* veor q4, q4, q14 *)
  0xf34221fc; (* veor q9, q9, q14 *)
  0xf34881bd; (* veor d24, d24, d29 *)
  0xf262a112; (* vorr d26, d2, d2 *)
  0xf2ac2593; (* vshl.i64 d2, d3, #0x2c *)
  0xf264b114; (* vorr d27, d4, d4 *)
  0xf2ab459e; (* vshl.i64 d4, d14, #0x2b *)
  0xf266c116; (* vorr d28, d6, d6 *)
  0xf29565b1; (* vshl.i64 d6, d17, #0x15 *)
  0xf268d118; (* vorr d29, d8, d8 *)
  0xf28e85b8; (* vshl.i64 d8, d24, #0xe *)
  0xf3ac2493; (* vsri.64 d2, d3, #0x14 *)
  0xf3ab449e; (* vsri.64 d4, d14, #0x15 *)
  0xf39564b1; (* vsri.64 d6, d17, #0x2b *)
  0xf38e84b8; (* vsri.64 d8, d24, #0x32 *)
  0xf2943599; (* vshl.i64 d3, d9, #0x14 *)
  0xf299e5b0; (* vshl.i64 d14, d16, #0x19 *)
  0xf2cf159f; (* vshl.i64 d17, d15, #0xf *)
  0xf2c285b5; (* vshl.i64 d24, d21, #0x2 *)
  0xf3943499; (* vsri.64 d3, d9, #0x2c *)
  0xf399e4b0; (* vsri.64 d14, d16, #0x27 *)
  0xf3cf149f; (* vsri.64 d17, d15, #0x31 *)
  0xf3c284b5; (* vsri.64 d24, d21, #0x3e *)
  0xf2bd95b6; (* vshl.i64 d9, d22, #0x3d *)
  0xf28af59c; (* vshl.i64 d15, d12, #0xa *)
  0xf2f75597; (* vshl.i64 d21, d7, #0x37 *)
  0xf3bd94b6; (* vsri.64 d9, d22, #0x3 *)
  0xf2f307a3; (* vext.8 d16, d19, d19, #0x7 *)
  0xf38af49c; (* vsri.64 d15, d12, #0x36 *)
  0xf3f75497; (* vsri.64 d21, d7, #0x9 *)
  0xf2e765b2; (* vshl.i64 d22, d18, #0x27 *)
  0xf286c595; (* vshl.i64 d12, d5, #0x6 *)
  0xf2ad759d; (* vshl.i64 d7, d13, #0x2d *)
  0xf3e764b2; (* vsri.64 d22, d18, #0x19 *)
  0xf2f731a7; (* vext.8 d19, d23, d23, #0x1 *)
  0xf386c495; (* vsri.64 d12, d5, #0x3a *)
  0xf3ad749d; (* vsri.64 d7, d13, #0x13 *)
  0xf2d225b4; (* vshl.i64 d18, d20, #0x12 *)
  0xf2e9759b; (* vshl.i64 d23, d11, #0x29 *)
  0xf283559a; (* vshl.i64 d5, d10, #0x3 *)
  0xf2a4d591; (* vshl.i64 d13, d1, #0x24 *)
  0xf3d224b4; (* vsri.64 d18, d20, #0x2e *)
  0xf3e9749b; (* vsri.64 d23, d11, #0x17 *)
  0xf383549a; (* vsri.64 d5, d10, #0x3d *)
  0xf3a4d491; (* vsri.64 d13, d1, #0x1c *)
  0xf29c15bc; (* vshl.i64 d1, d28, #0x1c *)
  0xf281a5ba; (* vshl.i64 d10, d26, #0x1 *)
  0xf29bb5bd; (* vshl.i64 d11, d29, #0x1b *)
  0xf2fe45bb; (* vshl.i64 d20, d27, #0x3e *)
  0xf39c14bc; (* vsri.64 d1, d28, #0x24 *)
  0xf381a4ba; (* vsri.64 d10, d26, #0x3f *)
  0xf39bb4bd; (* vsri.64 d11, d29, #0x25 *)
  0xf3fe44bb; (* vsri.64 d20, d27, #0x2 *)
  0xf254a152; (* vbic q13, q2, q1 *)
  0xf256c154; (* vbic q14, q3, q2 *)
  0xf258e156; (* vbic q15, q4, q3 *)
  0xf34aa1d0; (* veor q13, q13, q0 *)
  0xf34cc1d2; (* veor q14, q14, q1 *)
  0xf304417e; (* veor q2, q2, q15 *)
  0xf440aadf; (* vst1.64 {d26, d27}, [r0:64] *)
  0xf250a158; (* vbic q13, q0, q4 *)
  0xf252e150; (* vbic q15, q1, q0 *)
  0xf22c21fc; (* vorr q1, q14, q14 *)
  0xf306617a; (* veor q3, q3, q13 *)
  0xf308817e; (* veor q4, q4, q15 *)
  0xf25ea15c; (* vbic q13, q7, q6 *)
  0xf22a015a; (* vorr q0, q5, q5 *)
  0xf250c1de; (* vbic q14, q8, q7 *)
  0xf26ce15c; (* vorr q15, q6, q6 *)
  0xf30aa17a; (* veor q5, q5, q13 *)
  0xf252a1f0; (* vbic q13, q9, q8 *)
  0xf30cc17c; (* veor q6, q6, q14 *)
  0xf250c172; (* vbic q14, q0, q9 *)
  0xf30ee17a; (* veor q7, q7, q13 *)
  0xf25ea1d0; (* vbic q13, q15, q0 *)
  0xf34001fc; (* veor q8, q8, q14 *)
  0xf264c1f4; (* vorr q14, q10, q10 *)
  0xf34221fa; (* veor q9, q9, q13 *)
  0xf46297dd; (* vld1.64 {d25}, [r2:64]! *)
  0xf256a1b5; (* vbic d26, d22, d21 *)
  0xf257b1b6; (* vbic d27, d23, d22 *)
  0xf4200adf; (* vld1.64 {d0, d1}, [r0:64] *)
  0xf34441ba; (* veor d20, d20, d26 *)
  0xf258a1b7; (* vbic d26, d24, d23 *)
  0xf34551bb; (* veor d21, d21, d27 *)
  0xf25cb1b8; (* vbic d27, d28, d24 *)
  0xf34661ba; (* veor d22, d22, d26 *)
  0xf25da1bc; (* vbic d26, d29, d28 *)
  0xf34771bb; (* veor d23, d23, d27 *)
  0xf3000139; (* veor d0, d0, d25 *)
  0xf34881ba; (* veor d24, d24, d26 *)
  0xe2533001; (* subs r3, r3, #1 *)
  0x1affff73; (* bne 0xd0 *)
  0xe12fff1e; (* bx lr *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)
  0xe320f000; (* nop *)

  (* Rust-callable wrapper. *)
  0xe92d4010; (* push {r4, lr} *)
  0xed2d8b10; (* vpush {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe1a04000; (* mov r4, r0 *)
  0xf420079d; (* vld1.32 {d0}, [r0:64]! *)
  0xf420279d; (* vld1.32 {d2}, [r0:64]! *)
  0xf420479d; (* vld1.32 {d4}, [r0:64]! *)
  0xf420679d; (* vld1.32 {d6}, [r0:64]! *)
  0xf420879d; (* vld1.32 {d8}, [r0:64]! *)
  0xf420179d; (* vld1.32 {d1}, [r0:64]! *)
  0xf420379d; (* vld1.32 {d3}, [r0:64]! *)
  0xf420579d; (* vld1.32 {d5}, [r0:64]! *)
  0xf420779d; (* vld1.32 {d7}, [r0:64]! *)
  0xf420979d; (* vld1.32 {d9}, [r0:64]! *)
  0xf420a79d; (* vld1.32 {d10}, [r0:64]! *)
  0xf420c79d; (* vld1.32 {d12}, [r0:64]! *)
  0xf420e79d; (* vld1.32 {d14}, [r0:64]! *)
  0xf460079d; (* vld1.32 {d16}, [r0:64]! *)
  0xf460279d; (* vld1.32 {d18}, [r0:64]! *)
  0xf420b79d; (* vld1.32 {d11}, [r0:64]! *)
  0xf420d79d; (* vld1.32 {d13}, [r0:64]! *)
  0xf420f79d; (* vld1.32 {d15}, [r0:64]! *)
  0xf460179d; (* vld1.32 {d17}, [r0:64]! *)
  0xf460379d; (* vld1.32 {d19}, [r0:64]! *)
  0xf460429d; (* vld1.32 {d20, d21, d22, d23}, [r0:64]! *)
  0xf460879f; (* vld1.32 {d24}, [r0:64] *)
  0xe1a00004; (* mov r0, r4 *)
  0xebffff4c; (* bl 0xc0 *)
  0xe1a00004; (* mov r0, r4 *)
  0xf400079d; (* vst1.32 {d0}, [r0:64]! *)
  0xf400279d; (* vst1.32 {d2}, [r0:64]! *)
  0xf400479d; (* vst1.32 {d4}, [r0:64]! *)
  0xf400679d; (* vst1.32 {d6}, [r0:64]! *)
  0xf400879d; (* vst1.32 {d8}, [r0:64]! *)
  0xf400179d; (* vst1.32 {d1}, [r0:64]! *)
  0xf400379d; (* vst1.32 {d3}, [r0:64]! *)
  0xf400579d; (* vst1.32 {d5}, [r0:64]! *)
  0xf400779d; (* vst1.32 {d7}, [r0:64]! *)
  0xf400979d; (* vst1.32 {d9}, [r0:64]! *)
  0xf400a79d; (* vst1.32 {d10}, [r0:64]! *)
  0xf400c79d; (* vst1.32 {d12}, [r0:64]! *)
  0xf400e79d; (* vst1.32 {d14}, [r0:64]! *)
  0xf440079d; (* vst1.32 {d16}, [r0:64]! *)
  0xf440279d; (* vst1.32 {d18}, [r0:64]! *)
  0xf400b79d; (* vst1.32 {d11}, [r0:64]! *)
  0xf400d79d; (* vst1.32 {d13}, [r0:64]! *)
  0xf400f79d; (* vst1.32 {d15}, [r0:64]! *)
  0xf440179d; (* vst1.32 {d17}, [r0:64]! *)
  0xf440379d; (* vst1.32 {d19}, [r0:64]! *)
  0xf440429d; (* vst1.32 {d20, d21, d22, d23}, [r0:64]! *)
  0xf440879f; (* vst1.32 {d24}, [r0:64] *)
  0xecbd8b10; (* vpop {d8, d9, d10, d11, d12, d13, d14, d15} *)
  0xe8bd8010; (* pop {r4, pc} *)
];;

let () =
  let offset = int_of_string (String.trim (Bytes.to_string
    (load_file "armv7/keccak_f1600_neon.offset"))) in
  if offset <> 0x320 then
    failwith "keccak_f1600_neon: unexpected wrapper entry offset";;

let KECCAK_F1600_NEON_EXEC = AARCH32_MK_EXEC_RULE keccak_f1600_neon_mc;;

(* D registers pack two adjacent rows within a column. The wrapper's
   permutation of the register numbers recovers the usual row-major order. *)
let keccak_neon_lanes = define
 `keccak_neon_lanes s =
    [read D0 s; read D2 s; read D4 s; read D6 s; read D8 s;
     read D1 s; read D3 s; read D5 s; read D7 s; read D9 s;
     read D10 s; read D12 s; read D14 s; read D16 s; read D18 s;
     read D11 s; read D13 s; read D15 s; read D17 s; read D19 s;
     read D20 s; read D21 s; read D22 s; read D23 s; read D24 s]`;;

let KECCAK_NEON_DREGS = REWRITE_RULE(AARCH32_DREGS @
                         [AARCH32_HALF_READS]) keccak_neon_lanes;;

let KECCAK_NEON_GHOST_TAC =
  MAP_EVERY (fun n ->
    GHOST_INTRO_TAC (mk_var("q" ^ string_of_int n,`:int128`))
      (mk_comb(`read:(aarch32state,int128)component->aarch32state->int128`,
               parse_term ("Q" ^ string_of_int n)))) (0--12);;

let KECCAK_NEON_JOIN_BITWISE = prove
 (`(!(a:int64) (b:int64) (c:int64) (d:int64).
      word_xor (word_join a b:int128) (word_join c d) =
      word_join (word_xor a c) (word_xor b d)) /\
   (!(a:int64) (b:int64) (c:int64) (d:int64).
      word_and (word_join a b:int128) (word_join c d) =
      word_join (word_and a c) (word_and b d)) /\
   (!(a:int64) (b:int64) (c:int64) (d:int64).
      word_or (word_join a b:int128) (word_join c d) =
      word_join (word_or a c) (word_or b d)) /\
   (!(a:int64) (b:int64). word_not (word_join a b:int128) = word_join (word_not a) (word_not b))`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* Normalize across Q-register operations before a later D-register
   instruction projects a lane. This keeps the joins from nesting. *)
let KECCAK_NEON_VALUE_CONV =
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC
    GEN_REWRITE_CONV I (CONJUNCTS KECCAK_NEON_JOIN_BITWISE @ [WORD_OR_REFL]));;

let keccak_neon_is_q_fact th =
  try
    match lhs(concl th) with
    | Comb(Comb(Const("read",_),Const(name,_)),_) ->
        String.length name >= 2 && name.[0] = 'Q'
    | _ -> false
  with Failure _ -> false;;

let KECCAK_NEON_NORM_TAC =
  RULE_ASSUM_TAC (fun th ->
    if keccak_neon_is_q_fact th
    then CONV_RULE(RAND_CONV KECCAK_NEON_VALUE_CONV) th
    else th);;

let KECCAK_NEON_STEPS_TAC execth steps =
  MAP_EVERY (fun n ->
    AARCH32_STEPS_TAC execth [n] THEN KECCAK_NEON_NORM_TAC) steps;;

let KECCAK_NEON_SPLIT_TAC =
  RULE_ASSUM_TAC (fun th ->
    if keccak_neon_is_q_fact th
    then TRANS th (SYM (INST [rhs(concl th),`x:int128`] AARCH32_JOIN_HALVES))
    else th);;

let KECCAK_NEON_ROUND_CORRECT = prove
 (`!a c rc A pc.
        aligned 8 a /\ aarch32_nowrap a 24 /\
        aligned 8 c /\ aarch32_nowrap c 8 /\
        nonoverlapping (a,24) (c,8) /\
        nonoverlapping (word pc,0x3f0) (a,24)
        ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
                  read PC s = word (pc + 0xd0) /\
                  read R0 s = a /\ read R1 s = word_add a (word 16) /\
                  read R2 s = c /\ read (memory :> bytes64 c) s = rc /\
                  keccak_neon_lanes s = A)
             (\s. read PC s = word (pc + 0x2f8) /\
                  read R2 s = word_add c (word 8) /\
                  keccak_neon_lanes s = keccak_round rc A)
             (MAYCHANGE [PC; R2] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                         Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
              MAYCHANGE [memory :> bytes(a,24)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst KECCAK_F1600_NEON_EXEC; NONOVERLAPPING_CLAUSES;
              KECCAK_NEON_DREGS] THEN
  REPEAT STRIP_TAC THEN KECCAK_NEON_GHOST_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    let lanes = find (fun th -> is_eq(concl th) && rhs(concl th) = `A:int64 list`) ths in
    SUBST_ALL_TAC (SYM (REWRITE_RULE (filter keccak_neon_is_q_fact ths) lanes))) THEN
  KECCAK_NEON_SPLIT_TAC THEN
  KECCAK_NEON_STEPS_TAC KECCAK_F1600_NEON_EXEC (1--138) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[keccak_round] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC KECCAK_NEON_VALUE_CONV THEN REWRITE_TAC[CONS_11] THEN
  REPEAT CONJ_TAC THEN KECCAK_BITBLAST_TAC);;

(* Read each table from the anchored code before using it in a round. *)
let KECCAK_NEON_LITERAL = prove
 (`!i. i < 24 ==> !pc s.
        aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc
        ==> read (memory :> bytes64 (word(pc + 8 * i))) s = EL i round_constants`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; round_constants] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC(map (fun i -> CODE_READ_RULE keccak_f1600_neon_mc (8 * i))
    (0--23)));;

(* The trace is recorded most recent event first. The first 24 bytes of
   the state hold three saved lanes during theta and two during chi. *)
let keccak_neon_round_events = define
 `keccak_neon_round_events (a:int32) (c:int32) =
    [EventLoad (a,16); EventLoad (c,8); EventStore (a,16);
     EventLoad (word_add a (word 16),8); EventLoad (a,16);
     EventStore (word_add a (word 16),8); EventStore (a,16)]`;;

let KECCAK_NEON_ROUND_SAFE = prove
 (`!a c pc e.
        aligned 8 a /\ aarch32_nowrap a 24 /\
        aligned 8 c /\ aarch32_nowrap c 8 /\
        nonoverlapping (word pc,0x3f0) (a,24)
        ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
                  read PC s = word (pc + 0xd0) /\
                  read R0 s = a /\ read R1 s = word_add a (word 16) /\
                  read R2 s = c /\ read events s = e)
             (\s. read PC s = word (pc + 0x2f8) /\
                  read R2 s = word_add c (word 8) /\
                  read events s = APPEND (keccak_neon_round_events a c) e /\
                  memaccess_inbounds (keccak_neon_round_events a c)
                    [a,24; c,8] [a,24])
             (MAYCHANGE [PC; R2] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                         Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
              MAYCHANGE [memory :> bytes(a,24)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst KECCAK_F1600_NEON_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[keccak_neon_round_events; APPEND] THEN
  AARCH32_SIM_TAC KECCAK_F1600_NEON_EXEC (1--138) THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

(* The table pointer and round count are public loop state. *)
let KECCAK_NEON_CONSTANT_ADDRESS = prove
 (`!i pc.
        i < 24 /\ 32 divides pc /\ aarch32_nowrap (word pc) 0x3f0
        ==> aligned 8 (word(pc + 8 * i):int32) /\
            aarch32_nowrap (word(pc + 8 * i)) 8`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    REWRITE_TAC[WORD_ADD] THEN
    MATCH_MP_TAC(SPECL [`word pc:int32`; `0x3f0`; `8 * i`; `8`]
       AARCH32_NOWRAP_OFFSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* The Z flag depends only on the public round counter. *)
let KECCAK_NEON_COUNT = prove
 (`!i. i < 24
        ==> word_sub (word(24 - i)) (word 1):int32 = word(24 - (i + 1)) /\
            (val(word(24 - (i + 1)):int32) = 0 <=> i + 1 = 24)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

let KECCAK_NEON_REGS_CORRECT = prove
 (`!a A pc returnaddress.
        aligned 8 a /\ aarch32_nowrap a 24 /\
        32 divides pc /\ aarch32_nowrap (word pc) 0x3f0 /\
        nonoverlapping (word pc,0x3f0) (a,24) /\
        aarch32_bx_target returnaddress
        ==> ensures aarch32
          (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
               read PC s = word(pc + 0xc0) /\
               read LR s = returnaddress /\ read R0 s = a /\
               keccak_neon_lanes s = A)
          (\s. read PC s = returnaddress /\
               keccak_neon_lanes s = keccak 24 A)
          (MAYCHANGE [PC; R1; R2; R3] ,, MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                      Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
           MAYCHANGE [memory :> bytes(a,24)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst KECCAK_F1600_NEON_EXEC; SOME_FLAGS;
              NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `24` `pc + 0xd0` `pc + 0x2fc`
   `\i s. (read R0 s = a /\ read R1 s = word_add a (word 16) /\
           read R2 s = word(pc + 8 * i) /\ read R3 s = word(24 - i) /\
           read LR s = returnaddress /\ keccak_neon_lanes s = keccak i A) /\
           (read ZF s <=> i = 24)` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[KECCAK_NEON_DREGS] THEN REPEAT CONJ_TAC THENL
   [AARCH32_SIM_TAC KECCAK_F1600_NEON_EXEC (1--4) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; keccak];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`i:num`; `pc:num`] KECCAK_NEON_CONSTANT_ADDRESS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `nonoverlapping (a:int32,24) (word(pc + 8 * i),8)` ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPEC `i:num` KECCAK_NEON_LITERAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`pc:num`; `s0:aarch32state`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:int32`; `word(pc + 8 * i):int32`;
                  `EL i round_constants`; `keccak i A`; `pc:num`]
       (REWRITE_RULE[NONOVERLAPPING_CLAUSES; KECCAK_NEON_DREGS] KECCAK_NEON_ROUND_CORRECT)) THEN
    ASM_REWRITE_TAC[] THEN
    AARCH32_BIGSTEP_TAC KECCAK_F1600_NEON_EXEC "s1" THEN
    AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC [2] THEN
    MP_TAC(SPEC `i:num` KECCAK_NEON_COUNT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[keccak; LEFT_ADD_DISTRIB; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    UNDISCH_TAC `read ZF (s0:aarch32state) <=> i = 24` THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN DISCH_TAC THEN
    AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    AARCH32_SIM_TAC KECCAK_F1600_NEON_EXEC [1;2] THEN
    ASM_REWRITE_TAC[]]);;

(* The complete register permutation reads only the iota table and the
   first three lanes, which it also uses as scratch. *)
let KECCAK_NEON_REGS_SAFE = prove
 (`exists f_events.
       forall e a pc returnaddress.
           aligned 8 a /\ aarch32_nowrap a 24 /\
           32 divides pc /\ aarch32_nowrap (word pc) 0x3f0 /\
           nonoverlapping (word pc,0x3f0) (a,24) /\
           aarch32_bx_target returnaddress
           ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
                  read PC s = word(pc + 0xc0) /\
                  read LR s = returnaddress /\ read R0 s = a /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc returnaddress /\
                    memaccess_inbounds e2 [a,24; word pc,0x3f0] [a,24])
             (MAYCHANGE [PC; R1; R2; R3] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                         Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
              MAYCHANGE [memory :> bytes(a,24)] ,, MAYCHANGE [events])`,
  CONCRETIZE_F_EVENTS_TAC
   `\(a:int32) (pc:num) (returnaddress:int32).
        APPEND (f_ev_post a pc returnaddress)
          (APPEND (ENUMERATEL 24 (f_ev_loop a pc returnaddress))
                  (f_ev_entry a pc returnaddress)) : aarch32_uarch_event list` THEN
  REPEAT META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS; fst KECCAK_F1600_NEON_EXEC] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `24` `pc + 0xd0` `pc + 0x300`
   `\i s. read R0 s = a /\ read R1 s = word_add a (word 16) /\
          read R2 s = word(pc + 8 * i) /\ read R3 s = word(24 - i) /\
          read LR s = returnaddress` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
    AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
    AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i:num`; `pc:num`] KECCAK_NEON_CONSTANT_ADDRESS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
  FIRST_ASSUM(fun th ->
    if not(can (term_match [] `read events s0 = e'`) (concl th)) then
      failwith "Keccak event input"
    else MP_TAC(SPECL [`a:int32`; `word(pc + 8 * i):int32`; `pc:num`; rhs(concl th)]
      (REWRITE_RULE[fst KECCAK_F1600_NEON_EXEC; NONOVERLAPPING_CLAUSES]
        KECCAK_NEON_ROUND_SAFE))) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC KECCAK_F1600_NEON_EXEC "s1" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC [2] THEN
  MP_TAC(SPEC `i:num` KECCAK_NEON_COUNT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC [3] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[LEFT_ADD_DISTRIB; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 24 ==> (i + 1 < 24 <=> ~(i + 1 = 24))`] THEN
  TRY (CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[keccak_neon_round_events; APPEND; GSYM APPEND_ASSOC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Include the lane transfers and the AAPCS save and restore in the trace. *)
let KECCAK_NEON_WRAPPER_SAFE = prove
 (`exists f_events.
       forall e a pc.
           aligned 8 a /\ aarch32_nowrap a 200 /\
           32 divides pc /\ aarch32_nowrap (word pc) 0x3f0 /\
           nonoverlapping (word pc,0x3f0) (a,200)
           ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
                  read PC s = word(pc + 0x328) /\
                  read R0 s = a /\ read events s = e)
             (\s. read PC s = word(pc + 0x3e8) /\
                  exists e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc /\
                    memaccess_inbounds e2 [a,200; word pc,0x3f0] [a,200])
             (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                         Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
              MAYCHANGE [memory :> bytes(a,200)] ,, MAYCHANGE [events])`,
  ASSUME_CALLEE_SAFETY_TAC KECCAK_NEON_REGS_SAFE "regs" THEN
  META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[fst KECCAK_F1600_NEON_EXEC; SOME_FLAGS] THEN
  SUBGOAL_THEN `aarch32_nowrap (a:int32) 24` ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap (a:int32) 200` THEN
    REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word pc:int32,0x3f0) (a,24)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_bx_target (word(pc + 0x38c):int32)` ASSUME_TAC THENL
   [REWRITE_TAC[aarch32_bx_target] THEN
    DISJ1_TAC THEN REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
      CONV_TAC DIVIDES_CONV];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC (1--25) THEN
  FIRST_ASSUM(fun th ->
    if not(can (term_match [] `read events s25 = e'`) (concl th)) then
      failwith "Keccak wrapper event input"
    else USE_THEN "regs" (fun regs ->
      MP_TAC(SPECL [rhs(concl th); `a:int32`; `pc:num`; `word(pc + 0x38c):int32`]
        (REWRITE_RULE[fst KECCAK_F1600_NEON_EXEC; SOME_FLAGS;
                      NONOVERLAPPING_CLAUSES] regs)))) THEN
  ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC KECCAK_F1600_NEON_EXEC "s26" THEN
  TRY STRIP_EXISTS_ASSUM_TAC THEN
  AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC (27--49) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let KECCAK_F1600_NEON_SUBROUTINE_SAFE = prove
 (`exists f_events.
       forall e a pc stackpointer returnaddress.
           aligned 8 a /\ aarch32_nowrap a 200 /\
           32 divides pc /\ aarch32_nowrap (word pc) 0x3f0 /\
           nonoverlapping (word pc,0x3f0) (a,200) /\
           aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
           aarch32_nowrap (word_sub stackpointer (word 72)) 72 /\
           ALL (nonoverlapping (word_sub stackpointer (word 72),72))
               [word pc,0x3f0; a,200]
           ==> ensures aarch32
             (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
                  read PC s = word(pc + 0x320) /\
                  read SP s = stackpointer /\ read LR s = returnaddress /\
                  C_ARGUMENTS [a] s /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc (word_sub stackpointer (word 72)) returnaddress /\
                    memaccess_inbounds e2
                      [a,200; word pc,0x3f0; word_sub stackpointer (word 72),72]
                      [a,200; word_sub stackpointer (word 72),72])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(a,200);
                         memory :> bytes(word_sub stackpointer (word 72),72)])`,
  REWRITE_TAC[fst KECCAK_F1600_NEON_EXEC] THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2)
    ~qreglist:`[Q4; Q5; Q6; Q7]` KECCAK_F1600_NEON_EXEC
    KECCAK_NEON_WRAPPER_SAFE `[R4]` 72 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Carry lane equalities across individual loads and stores. *)
let KECCAK_NEON_PROJECT_LANES_TAC lanes =
  W (fun (asl,_) ->
    let th = find (fun th -> is_eq(concl th) && rhs(concl th) = lanes)
      (map snd asl) in
    MAP_EVERY (fun i ->
      let project = mk_comb(`EL:num->int64 list->int64`,mk_small_numeral i) in
      ASSUME_TAC(CONV_RULE(LAND_CONV EL_CONV) (AP_TERM project th))) (0--24));;

let KECCAK_NEON_WRAPPER_CORRECT = prove
 (`!a A pc.
        aligned 8 a /\ aarch32_nowrap a 200 /\
        32 divides pc /\ aarch32_nowrap (word pc) 0x3f0 /\
        nonoverlapping (word pc,0x3f0) (a,200)
        ==> ensures aarch32
           (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
                read PC s = word(pc + 0x328) /\
                read R0 s = a /\ wordlist_from_memory (a,25) s = A)
           (\s. read PC s = word(pc + 0x3e8) /\
                wordlist_from_memory (a,25) s = keccak 24 A)
           (MAYCHANGE [PC; LR; R0; R1; R2; R3; R4] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                       Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
            MAYCHANGE [memory :> bytes(a,200)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst KECCAK_F1600_NEON_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aarch32_nowrap (a:int32) 24` ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap (a:int32) 200` THEN
    REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word pc:int32,0x3f0) (a,24)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_bx_target (word(pc + 0x38c):int32)` ASSUME_TAC THENL
   [REWRITE_TAC[aarch32_bx_target] THEN
    DISJ1_TAC THEN REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
      CONV_TAC DIVIDES_CONV];
    ALL_TAC] THEN
  KECCAK_NEON_GHOST_TAC THEN ENSURES_INIT_TAC "s0" THEN
  W (fun (asl,_) ->
    let input = try
      find (fun th -> is_eq(concl th) && rhs(concl th) = `A:int64 list`)
        (map snd asl)
      with Failure _ -> failwith "Keccak wrapper input list" in
    ASSUME_TAC(CONV_RULE(LAND_CONV LENGTH_CONV)
      (AP_TERM `LENGTH:int64 list->num` input))) THEN
  KECCAK_NEON_PROJECT_LANES_TAC `A:int64 list` THEN
  KECCAK_NEON_SPLIT_TAC THEN
  KECCAK_NEON_STEPS_TAC KECCAK_F1600_NEON_EXEC (1--25) THEN
  MP_TAC(SPECL [`a:int32`; `A:int64 list`; `pc:num`; `word(pc+0x38c):int32`]
    (REWRITE_RULE[NONOVERLAPPING_CLAUSES; SOME_FLAGS;
                  KECCAK_NEON_DREGS] KECCAK_NEON_REGS_CORRECT)) THEN
  ASM_REWRITE_TAC[] THEN
  AARCH32_BIGSTEP_TAC KECCAK_F1600_NEON_EXEC "s26" THEN
  TRY (ASM_REWRITE_TAC[] THEN CONV_TAC KECCAK_NEON_VALUE_CONV THEN
       ASM_REWRITE_TAC[] THEN
       TRY (CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC (fst(EQ_IMP_RULE(ISPEC `A:int64 list` LENGTH_EQ_25))) THEN
            ASM_REWRITE_TAC[]) THEN NO_TAC) THEN
  KECCAK_NEON_PROJECT_LANES_TAC `keccak 24 A` THEN
  AARCH32_STEPS_TAC KECCAK_F1600_NEON_EXEC (27--49) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC KECCAK_NEON_VALUE_CONV THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC (fst(EQ_IMP_RULE(ISPEC `keccak 24 A` LENGTH_EQ_25))) THEN
  MATCH_MP_TAC LENGTH_KECCAK THEN ASM_MESON_TAC[]);;

let KECCAK_F1600_NEON_SUBROUTINE_CORRECT = prove
 (`!a A pc stackpointer returnaddress.
        aligned 8 a /\ aarch32_nowrap a 200 /\
        32 divides pc /\ aarch32_nowrap (word pc) 0x3f0 /\
        nonoverlapping (word pc,0x3f0) (a,200) /\
        aarch32_bx_target returnaddress /\ aligned 4 stackpointer /\
        aarch32_nowrap (word_sub stackpointer (word 72)) 72 /\
        ALL (nonoverlapping (word_sub stackpointer (word 72),72))
            [word pc,0x3f0; a,200]
        ==> ensures aarch32
           (\s. aligned_bytes_loaded s (word pc) keccak_f1600_neon_mc /\
                read PC s = word(pc + 0x320) /\
                read SP s = stackpointer /\ read LR s = returnaddress /\
                C_ARGUMENTS [a] s /\ wordlist_from_memory (a,25) s = A)
           (\s. read PC s = returnaddress /\
                wordlist_from_memory (a,25) s = keccak 24 A)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(a,200);
                       memory :> bytes(word_sub stackpointer (word 72),72)])`,
  let expand = ONCE_DEPTH_CONV WORDLIST_FROM_MEMORY_CONV in
  CONV_TAC expand THEN
  AARCH32_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2)
    ~qreglist:`[Q4; Q5; Q6; Q7]` KECCAK_F1600_NEON_EXEC
    (CONV_RULE expand KECCAK_NEON_WRAPPER_CORRECT) `[R4]` 72);;
