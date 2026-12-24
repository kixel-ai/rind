(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* aws-lc's bitsliced CBC decryption uses the same object and stack key
   converter as CTR32. The inverse S-box returns the eight planes in the
   register order Q0, Q1, Q6, Q4, Q2, Q7, Q3, Q5. *)
needs "armv7/bsaes_ctr32.ml";;
needs "armv7/neon_aes_inverse.ml";;

let () =
  let symbols = Bytes.to_string (load_file "armv7/bsaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "bsaes_cbc_encrypt %d" 0xed0)
                   (String.split_on_char '\n' symbols)) then
    failwith "bsaes_cbc_encrypt: expected the entry at offset 0xed0";;

(* The affine offset folded into the key by _bsaes_key_convert
   now enters at the input of the inverse S-box. *)
let bsaes_inv63 = new_definition
 `bsaes_inv63 (c:byte) = aes_sub_byte joined_GF2_inv (word_xor c (word 0x63))`;;

let bsaes_invsub = new_definition
 `bsaes_invsub xs = bsaes_transpose (MAP (usimd16 bsaes_inv63) (bsaes_transpose xs))`;;

let BSAES_INV_TT =
  let bytes = Array.init 256 (fun i ->
    AES_SUB_BYTE_CONV (mk_comb(`aes_sub_byte joined_GF2_inv`,
      mk_comb(`word:num->byte`,mk_small_numeral (i lxor 0x63))))) in
  map (fun j ->
    let n = bsaes_truth_table (fun c ->
      let v = dest_small_numeral (rand(rand(concl bytes.(c)))) in (v lsr j) land 1 = 1) in
    let tm = vsubst [mk_small_numeral j, `j:num`; mk_numeral n, `n:num`]
      `!c:byte. bit j (bsaes_inv63 c) <=> bit (val c) (word n:256 word)` in
    prove(tm, REWRITE_TAC[BSAES_FORALL_BYTE] THEN CONV_TAC EXPAND_CASES_CONV THEN
              REWRITE_TAC[bsaes_inv63] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
              REWRITE_TAC[WORD_XOR_0] THEN REWRITE_TAC(Array.to_list bytes) THEN
              REWRITE_TAC[BIT_WORD; VAL_WORD; DIMINDEX_8; DIMINDEX_CONV `dimindex(:256)`] THEN
              CONV_TAC NUM_REDUCE_CONV)) (0--7);;

let BSAES_INV_SBOX_CORE = prove
 (`!pc x0 x1 x2 x3 x4 x5 x6 x7.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x224) /\
          read Q0 s = x0 /\ read Q1 s = x1 /\ read Q2 s = x2 /\ read Q3 s = x3 /\
          read Q4 s = x4 /\ read Q5 s = x5 /\ read Q6 s = x6 /\ read Q7 s = x7)
     (\s. read PC s = word (pc + 0x430) /\
          read Q0 s = EL 0 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q1 s = EL 1 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q6 s = EL 2 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q4 s = EL 3 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q2 s = EL 4 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q7 s = EL 5 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q3 s = EL 6 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q5 s = EL 7 (bsaes_invsub [x0;x1;x2;x3;x4;x5;x6;x7]))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--131) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_SUB_TT_TAC_FOR bsaes_invsub BSAES_INV_TT);;

let BSAES_DEC_BITSLICE_CORE = prove
 (`!pc x0 x1 x2 x3 x4 x5 x6 x7.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x70) /\
          read Q0 s = x0 /\ read Q1 s = x1 /\ read Q2 s = x2 /\ read Q3 s = x3 /\
          read Q4 s = x4 /\ read Q5 s = x5 /\ read Q6 s = x6 /\ read Q7 s = x7)
     (\s. read PC s = word (pc + 0x19c) /\
          read Q0 s = EL 0 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q1 s = EL 1 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q2 s = EL 2 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q3 s = EL 3 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q4 s = EL 4 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q5 s = EL 5 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q6 s = EL 6 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]) /\
          read Q7 s = EL 7 (bsaes_transpose [x0;x1;x2;x3;x4;x5;x6;x7]))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--75) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_BITS_TAC);;

let BSAES_DEC_ENTRY_CORE = prove
 (`!pc x0 x1 x2 x3 x4 x5 x6 x7 k.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x10) /\
          read Q0 s = x0 /\ read Q1 s = x1 /\ read Q2 s = x2 /\ read Q3 s = x3 /\
          read Q4 s = x4 /\ read Q5 s = x5 /\ read Q6 s = x6 /\ read Q7 s = x7 /\
          read Q8 s = word 0x0004080c0d0105090a0e0206070b0f03 /\ read Q9 s = k)
     (\s. read PC s = word (pc + 0x70) /\
          read Q0 s = bsaes_perm bsaes_m0isr (word_xor x0 k) /\
          read Q1 s = bsaes_perm bsaes_m0isr (word_xor x1 k) /\
          read Q2 s = bsaes_perm bsaes_m0isr (word_xor x2 k) /\
          read Q3 s = bsaes_perm bsaes_m0isr (word_xor x3 k) /\
          read Q4 s = bsaes_perm bsaes_m0isr (word_xor x4 k) /\
          read Q5 s = bsaes_perm bsaes_m0isr (word_xor x5 k) /\
          read Q6 s = bsaes_perm bsaes_m0isr (word_xor x6 k) /\
          read Q7 s = bsaes_perm bsaes_m0isr (word_xor x7 k))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q10; Q11; Q12; Q13; Q14; Q15])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--24) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  BSAES_BITS_TAC);;

let bsaes_dec_key_xor_core tbl n =
  let tm = vsubst [tbl, `tbl:num list`; mk_numeral (Num.num_of_string n), `n:num`]
  `!pc a p0 p1 p2 p3 p4 p5 p6 p7 k0 k1 k2 k3 k4 k5 k6 k7.
   aarch32_nowrap (word pc) 0x135c /\ aligned 4 a /\ aarch32_nowrap a 128
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x1b0) /\
          read R4 s = a /\
          read (memory :> bytes128 a) s = k0 /\
          read (memory :> bytes128 (word_add a (word 16))) s = k1 /\
          read (memory :> bytes128 (word_add a (word 32))) s = k2 /\
          read (memory :> bytes128 (word_add a (word 48))) s = k3 /\
          read (memory :> bytes128 (word_add a (word 64))) s = k4 /\
          read (memory :> bytes128 (word_add a (word 80))) s = k5 /\
          read (memory :> bytes128 (word_add a (word 96))) s = k6 /\
          read (memory :> bytes128 (word_add a (word 112))) s = k7 /\
          read Q12 s = word n /\
          read Q0 s = p0 /\ read Q1 s = p1 /\ read Q2 s = p2 /\ read Q3 s = p3 /\
          read Q4 s = p4 /\ read Q5 s = p5 /\ read Q6 s = p6 /\ read Q7 s = p7)
     (\s. read PC s = word (pc + 0x224) /\ read R4 s = word_add a (word 128) /\
          read Q0 s = bsaes_perm tbl (word_xor p0 k0) /\
          read Q1 s = bsaes_perm tbl (word_xor p1 k1) /\
          read Q2 s = bsaes_perm tbl (word_xor p2 k2) /\
          read Q3 s = bsaes_perm tbl (word_xor p3 k3) /\
          read Q4 s = bsaes_perm tbl (word_xor p4 k4) /\
          read Q5 s = bsaes_perm tbl (word_xor p5 k5) /\
          read Q6 s = bsaes_perm tbl (word_xor p6 k6) /\
          read Q7 s = bsaes_perm tbl (word_xor p7 k7))
     (MAYCHANGE [PC; R4] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11] ,,
      MAYCHANGE [events])` in
  prove(tm,
    REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    BSAES_HALVES_TAC THEN BSAES_STEPS_TAC (1--29) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_BITS_TAC);;

let BSAES_KEY_XOR_ISR_CORE =
  bsaes_dec_key_xor_core `bsaes_isr` "0x0f0e0d0c080b0a090504070602010003";;
let BSAES_KEY_XOR_ISRM0_CORE =
  bsaes_dec_key_xor_core `bsaes_isrm0` "0x0306090c00070a0d01040b0e0205080f";;

let BSAES_DEC_UNBITSLICE_CORE = prove
 (`!pc a p0 p1 p2 p3 p4 p5 p6 p7 k.
   aarch32_nowrap (word pc) 0x135c /\ aligned 4 a /\ aarch32_nowrap a 16
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x580) /\
          read R4 s = a /\ read (memory :> bytes128 a) s = k /\
          read Q0 s = p0 /\ read Q1 s = p1 /\ read Q6 s = p2 /\ read Q4 s = p3 /\
          read Q2 s = p4 /\ read Q7 s = p5 /\ read Q3 s = p6 /\ read Q5 s = p7)
     (\s. read PC s = word (pc + 0x6d0) /\
          read Q0 s = word_xor (EL 0 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q1 s = word_xor (EL 1 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q6 s = word_xor (EL 2 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q4 s = word_xor (EL 3 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q2 s = word_xor (EL 4 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q7 s = word_xor (EL 5 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q3 s = word_xor (EL 6 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k /\
          read Q5 s = word_xor (EL 7 (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7])) k)
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11] ,,
      MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_HALVES_TAC THEN BSAES_STEPS_TAC (1--84) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN BSAES_BITS_TAC);;

let BSAES_IMC_CORE = prove
 (`!pc p0 p1 p2 p3 p4 p5 p6 p7.
   aarch32_nowrap (word pc) 0x135c
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x438) /\
          read Q0 s = p0 /\ read Q1 s = p1 /\ read Q6 s = p2 /\ read Q4 s = p3 /\
          read Q2 s = p4 /\ read Q7 s = p5 /\ read Q3 s = p6 /\ read Q5 s = p7)
     (\s. read PC s = word (pc + 0x560) /\
          read Q0 s = EL 0 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q1 s = EL 1 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q2 s = EL 2 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q3 s = EL 3 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q4 s = EL 4 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q5 s = EL 5 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q6 s = EL 6 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))) /\
          read Q7 s = EL 7 (bsaes_transpose (MAP bsaes_imc (bsaes_transpose [p0;p1;p2;p3;p4;p5;p6;p7]))))
     (MAYCHANGE [PC] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BSAES_STEPS_TAC (1--74) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  BSAES_BITS_TAC);;

(* _bsaes_decrypt8 fuses InvShiftRows into the key xor before each
   inverse S-box. It expects the affine offset before the S-box, also
   on the whitening key. *)
let bsaes_lisr = new_definition
 `bsaes_lisr (x:int128) = word_xor (aes_inv_shift_rows x) (word 0x63636363636363636363636363636363)`;;

let bsaes_disr = new_definition
 `bsaes_disr (x:int128) = bsaes_perm bsaes_m0 (bsaes_lisr x)`;;

let BSAES_INV63_OFFSET = prove
 (`!x:byte. bsaes_inv63 (word_xor x (word 0x63)) = aes_sub_byte joined_GF2_inv x`,
  REWRITE_TAC[bsaes_inv63; WORD_BLAST `word_xor (word_xor x y) y:byte = x`]);;

(* InvMixColumns's multiplications as repeated doubling in GF(2^8). *)
let BSAES_INV_MUL =
  let cases eval tm = prove(tm,
    REWRITE_TAC[BSAES_FORALL_BYTE] THEN CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
    CONV_TAC(LAND_CONV eval THENC
             RAND_CONV(REWRITE_CONV[bsaes_xtime] THENC DEPTH_CONV WORD_RED_CONV)) THEN
    REWRITE_TAC[]) in
  [cases FFMUL09_CONV `!b. FFmul09 b = word_xor (bsaes_xtime (bsaes_xtime (bsaes_xtime b))) b`;
   cases FFMUL0B_CONV `!b. FFmul0B b = word_xor (bsaes_xtime (bsaes_xtime (bsaes_xtime b)))
                                     (word_xor (bsaes_xtime b) b)`;
   cases FFMUL0D_CONV `!b. FFmul0D b = word_xor (bsaes_xtime (bsaes_xtime (bsaes_xtime b)))
                                     (word_xor (bsaes_xtime (bsaes_xtime b)) b)`;
   cases FFMUL0E_CONV `!b. FFmul0E b = word_xor (bsaes_xtime (bsaes_xtime (bsaes_xtime b)))
                                     (word_xor (bsaes_xtime (bsaes_xtime b)) (bsaes_xtime b))`];;

let BSAES_DEC_LANES_TAC =
  let rw = GEN_REWRITE_CONV I
    (BSAES_PERM_LANES @ BYTEREVERSE_LANES @ BSAES_ROL_LANES @ USIMD16_LANES @
     NEON_AES_INV_SHIFT_LANES @ NEON_AES_INV_SUB_LANES @ NEON_AES_INV_MIX_LANES @ BSAES_INV_MUL @
     [bsaes_disr; bsaes_lisr; bsaes_keyd; bsaes_last_key; bsaes_mc; bsaes_imc;
      bsaes_m0isr; bsaes_isr; bsaes_isrm0; bsaes_m0; BSAES_INV63_OFFSET]) in
  let conv = TOP_DEPTH_CONV
   (rw ORELSEC WORD_SIMPLE_SUBWORD_CONV ORELSEC REWR_CONV WORD_SUBWORD_XOR ORELSEC
    WORD_RED_CONV ORELSEC NUM_RED_CONV ORELSEC EL_CONV) in
  GEN_REWRITE_TAC I [NEON_AES_WORD_EQ_BYTES] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC(BINOP_CONV conv) THEN BSAES_BYTE_BLAST_TAC;;

let BSAES_DEC_ENTRY_REG = prove
 (`!x k. bsaes_perm bsaes_m0isr (word_xor x (bsaes_last_key k)) =
         bsaes_disr (word_xor x (word_bytereverse k))`,
  REPEAT GEN_TAC THEN BSAES_DEC_LANES_TAC);;

let BSAES_DEC_ROUND_REG = prove
 (`!s k. bsaes_perm bsaes_isr (word_xor (bsaes_imc (usimd16 bsaes_inv63 (bsaes_disr s))) (bsaes_keyd k)) =
         bsaes_disr (word_xor (aes_inv_mix_columns (aes_sub_bytes joined_GF2_inv
           (aes_inv_shift_rows s))) (word_bytereverse k))`,
  REPEAT GEN_TAC THEN BSAES_DEC_LANES_TAC);;

let BSAES_DEC_LAST_ROUND_REG = prove
 (`!s k. bsaes_perm bsaes_isrm0 (word_xor (bsaes_imc (usimd16 bsaes_inv63 (bsaes_disr s))) (bsaes_keyd k)) =
         bsaes_lisr (word_xor (aes_inv_mix_columns (aes_sub_bytes joined_GF2_inv
           (aes_inv_shift_rows s))) (word_bytereverse k))`,
  REPEAT GEN_TAC THEN BSAES_DEC_LANES_TAC);;

let BSAES_DEC_FINAL_REG = prove
 (`!s k. word_xor (usimd16 bsaes_inv63 (bsaes_lisr s)) (word_bytereverse k) =
         word_xor (aes_sub_bytes joined_GF2_inv (aes_inv_shift_rows s)) (word_bytereverse k)`,
  REPEAT GEN_TAC THEN BSAES_DEC_LANES_TAC);;

let bsaes_dec_head = new_definition
 `bsaes_dec_head n i (x:int128) (ks:int128 list) =
    (if i < n then bsaes_disr else bsaes_lisr) (aes_eq_inv_rounds i ks x)`;;

let BSAES_ISR_BOUNDS = prove
 (`(!p. p < 16 ==> EL p bsaes_isr < 16) /\ (!p. p < 16 ==> EL p bsaes_isrm0 < 16)`,
  REWRITE_TAC[bsaes_isr; bsaes_isrm0] THEN CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let BSAES_DEC_ROUND_PLANES = prove
 (`!n i ks xs j.
     i < n /\ LENGTH xs = 8 /\ j < 8
     ==> let t = bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs) in
         let u = bsaes_invsub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t] in
         bsaes_perm (if i + 1 < n then bsaes_isr else bsaes_isrm0)
          (word_xor (EL j (bsaes_transpose (MAP bsaes_imc (bsaes_transpose
                       [EL 0 u; EL 1 u; EL 2 u; EL 3 u; EL 4 u; EL 5 u; EL 6 u; EL 7 u]))))
                    (EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (i + 1) ks)))))) =
         EL j (bsaes_transpose (MAP (\x. bsaes_dec_head n (i + 1) x ks) xs))`,
  REPEAT STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[bsaes_invsub; BSAES_TRANSPOSE_ELS] THEN
  ASM_SIMP_TAC[BSAES_TRANSPOSE_TRANSPOSE; LENGTH_MAP] THEN
  MP_TAC(ISPECL [`if i + 1 < n then bsaes_isr else bsaes_isrm0`;
                 `MAP bsaes_imc (MAP (usimd16 bsaes_inv63)
                    (MAP (\x. bsaes_dec_head n i x ks) (xs:int128 list)))`;
                 `bsaes_keyd (EL (i + 1) ks)`; `j:num`] BSAES_PERM_XOR_TRANSPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP] THEN COND_CASES_TAC THEN REWRITE_TAC[BSAES_ISR_BOUNDS];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM MAP_o] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:int128` THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[o_THM; bsaes_dec_head] THEN
  ASM_REWRITE_TAC[GSYM ADD1; aes_eq_inv_rounds] THEN REWRITE_TAC[ADD1] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BSAES_DEC_ROUND_REG; BSAES_DEC_LAST_ROUND_REG]);;

let BSAES_DEC_FINAL_PLANES = prove
 (`!n ks xs j.
     LENGTH xs = 8 /\ j < 8
     ==> let t = bsaes_transpose (MAP (\x. bsaes_dec_head n n x ks) xs) in
         let u = bsaes_invsub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t] in
         word_xor (EL j (bsaes_transpose
                           [EL 0 u; EL 1 u; EL 2 u; EL 3 u; EL 4 u; EL 5 u; EL 6 u; EL 7 u]))
                  (word_bytereverse (EL (n + 1) ks)) =
         word_xor (aes_sub_bytes joined_GF2_inv (aes_inv_shift_rows (aes_eq_inv_rounds n ks (EL j xs))))
                  (word_bytereverse (EL (n + 1) ks))`,
  REPEAT STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[bsaes_invsub; BSAES_TRANSPOSE_ELS] THEN
  ASM_SIMP_TAC[BSAES_TRANSPOSE_TRANSPOSE; LENGTH_MAP; EL_MAP] THEN
  REWRITE_TAC[bsaes_dec_head; LT_REFL; BSAES_DEC_FINAL_REG]);;

let BSAES_DEC_CONSTS =
  let ths = map bsaes_read_rule [0x710; 0x718; 0x720; 0x728; 0x730; 0x738] in
  let alt = map (fun off ->
      let th = bsaes_read_rule (off + 8) in
      let a = mk_comb(`word:num->int32`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
      let a' = mk_binop `word_add:int32->int32->int32` a `word 8:int32` in
      let eq = (REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV) a' in
      PURE_ONCE_REWRITE_RULE[SYM eq] th) [0x710; 0x720; 0x730] in
  DISCH_ALL (end_itlist CONJ (map UNDISCH_ALL (ths @ alt)));;

let bsaes_dec8_xs = `[c0;c1;c2;c3;c4;c5;c6;c7:int128]`;;

let bsaes_dec8_inv = vsubst [bsaes_dec8_xs, `xs:int128 list`]
 `\i s. read Q0 s = EL 0 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read Q1 s = EL 1 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read Q2 s = EL 2 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read Q3 s = EL 3 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read Q4 s = EL 4 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read Q5 s = EL 5 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read Q6 s = EL 6 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read Q7 s = EL 7 (bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)) /\
        read R4 s = word_add base (word (128 * i)) /\ read R5 s = word (n - i) /\
        read R6 s = word (pc + (if i < n then 0x720 else 0x730)) /\ read LR s = ret /\
        (!r j. r < n /\ j < 8
               ==> read (memory :> bytes128 (word_add base (word (128 * r + 16 * j)))) s =
                   EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
        read (memory :> bytes128 (word_add base (word (128 * n)))) s =
        word_bytereverse (EL (n + 1) ks)`;;

let BSAES_DEC_ROUND_KEY_TAC core steps =
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC steps THEN
  MP_TAC(SPECL ([`pc:num`; `word_add base (word (128 * i)):int32`] @ bsaes_els `v:int128 list` @
                bsaes_els `bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (i + 1) (ks:int128 list))))`)
         core) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s10" THEN
  SUBGOAL_THEN `word_add (word_add base (word (128 * i))) (word 128):int32 =
                word_add base (word (128 * (i + 1)))` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[COND_ID] THEN REPEAT CONJ_TAC THEN
  W(fun (_,w) ->
    let j = lhand(rand w) in
    MP_TAC(CONV_RULE (TOP_DEPTH_CONV let_CONV)
      (SPECL [`n:num`; `i:num`; `ks:int128 list`; `xs:int128 list`; j] BSAES_DEC_ROUND_PLANES))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let BSAES_DEC_FINAL_TAC : tactic =
  W(fun (_,w) ->
    let j = lhand(lhand(lhand w)) in
    MP_TAC(CONV_RULE (TOP_DEPTH_CONV let_CONV)
      (SPECL [`n:num`; `ks:int128 list`; `xs:int128 list`; j] BSAES_DEC_FINAL_PLANES))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "xs" THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[aes_eq_inv_cipher];;

(* After the whitening key and .LM0ISR have been loaded, with R4 pointing
   to the first middle key, each lane decrypts its own input independently. *)
let BSAES_DECRYPT8_ALT_CORRECT = prove
 (`!pc n ks base ret c0 c1 c2 c3 c4 c5 c6 c7.
   aarch32_nowrap (word pc) 0x135c /\ 0 < n /\ n <= 13 /\
   aligned 4 base /\ aarch32_nowrap base (128 * n + 16) /\ aarch32_bx_target ret
   ==> ensures aarch32
     (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0x10) /\
          read Q0 s = c0 /\ read Q1 s = c1 /\
          read Q2 s = c2 /\ read Q3 s = c3 /\
          read Q4 s = c4 /\ read Q5 s = c5 /\
          read Q6 s = c6 /\ read Q7 s = c7 /\
          read Q8 s = word 0x0004080c0d0105090a0e0206070b0f03 /\
          read Q9 s = bsaes_last_key (EL 0 ks) /\
          read R4 s = base /\ read R5 s = word (n + 1) /\ read R6 s = word (pc + 0x720) /\
          read LR s = ret /\
          (!r j. r < n /\ j < 8
                 ==> read (memory :> bytes128 (word_add base (word (128 * r + 16 * j)))) s =
                     EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
          read (memory :> bytes128 (word_add base (word (128 * n)))) s =
          word_bytereverse (EL (n + 1) ks))
     (\s. read PC s = ret /\
          read Q0 s = aes_eq_inv_cipher n ks c0 /\
          read Q1 s = aes_eq_inv_cipher n ks c1 /\
          read Q6 s = aes_eq_inv_cipher n ks c2 /\
          read Q4 s = aes_eq_inv_cipher n ks c3 /\
          read Q2 s = aes_eq_inv_cipher n ks c4 /\
          read Q7 s = aes_eq_inv_cipher n ks c5 /\
          read Q3 s = aes_eq_inv_cipher n ks c6 /\
          read Q5 s = aes_eq_inv_cipher n ks c7)
     (MAYCHANGE [PC; R4; R5; R6] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `n:num` `pc + 0x224` `pc + 0x224` bsaes_dec8_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    (* The whitening, the first InvShiftRows, and the bitslice. *)
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`pc:num`; `c0:int128`; `c1:int128`; `c2:int128`;
                  `c3:int128`; `c4:int128`; `c5:int128`;
                  `c6:int128`; `c7:int128`; `bsaes_last_key (EL 0 ks)`]
                 BSAES_DEC_ENTRY_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BSAES_DEC_ENTRY_REG]) THEN
    MP_TAC(SPECL [`pc:num`; `bsaes_disr (word_xor c0 (word_bytereverse (EL 0 ks)))`; `bsaes_disr (word_xor c1 (word_bytereverse (EL 0 ks)))`;
                  `bsaes_disr (word_xor c2 (word_bytereverse (EL 0 ks)))`; `bsaes_disr (word_xor c3 (word_bytereverse (EL 0 ks)))`;
                  `bsaes_disr (word_xor c4 (word_bytereverse (EL 0 ks)))`; `bsaes_disr (word_xor c5 (word_bytereverse (EL 0 ks)))`;
                  `bsaes_disr (word_xor c6 (word_bytereverse (EL 0 ks)))`; `bsaes_disr (word_xor c7 (word_bytereverse (EL 0 ks)))`]
                 BSAES_DEC_BITSLICE_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s2" THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (3--4) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MAP; bsaes_dec_head; aes_eq_inv_rounds; MULT_CLAUSES; WORD_ADD_0; SUB_0] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;

    (* A middle round: inverse S-box, InvMixColumns, the next key's load, and its xor
       with InvShiftRows, by .LISR before a middle round or .LISRM0 before the
       last. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ABBREV_TAC (mk_eq(`xs:int128 list`, bsaes_dec8_xs)) THEN BSAES_LENGTH_XS_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `t = bsaes_transpose (MAP (\x. bsaes_dec_head n i x ks) xs)` THEN
    MP_TAC(SPECL (`pc:num` :: bsaes_els `t:int128 list`) BSAES_INV_SBOX_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    ABBREV_TAC `u = bsaes_invsub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t]` THEN
    SUBGOAL_THEN `val(word (n - i):int32) = n - i` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [2] THEN
    SUBGOAL_THEN `word_sub (word (n - i)) (word 1):int32 = word (n - (i + 1)) /\
                  val(word (n - (i + 1)):int32) = n - (i + 1) /\
                  &(n - i) - &1:int = &(n - (i + 1)) /\
                  (n - (i + 1) = 0 <=> ~(i + 1 < n))`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `n - i = (n - (i + 1)) + 1` SUBST1_TAC THENL
         [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
        MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
        REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [3] THEN
    MP_TAC(SPECL (`pc:num` :: bsaes_els `u:int128 list`) BSAES_IMC_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s4" THEN
    ABBREV_TAC `v = bsaes_transpose (MAP bsaes_imc (bsaes_transpose
                      [EL 0 u; EL 1 u; EL 2 u; EL 3 u; EL 4 u; EL 5 u; EL 6 u; EL 7 u]))` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BSAES_DEC_CONSTS o
      check (fun th -> fst(strip_comb(concl th)) =
                       `aligned_bytes_loaded:aarch32state->int32->byte list->bool`)) THEN
    SUBGOAL_THEN `word (pc + (if i < n then 1824 else 1840)):int32 = word (pc + 1824)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `aligned 4 (word (pc + 1824):int32) /\ aligned 4 (word (pc + 1840):int32)`
      STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
    SUBGOAL_THEN `aarch32_nowrap (word (pc + 1824):int32) 16 /\
                  aarch32_nowrap (word (pc + 1840):int32) 16` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC BSAES_NOWRAP_CODE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [5] THEN
    BSAES_FRAME_KEYS_TAC `s5:aarch32state` THEN
    ASM_CASES_TAC `i + 1 < n` THEN BSAES_USE_CASE_TAC THENL
     [BSAES_DEC_ROUND_KEY_TAC BSAES_KEY_XOR_ISR_CORE (6--7);
      AARCH32_STEPS_TAC BSAES_CTR32_EXEC [6] THEN BSAES_R6_TAC THEN
      BSAES_DEC_ROUND_KEY_TAC BSAES_KEY_XOR_ISRM0_CORE (7--9)];

    (* The last round: S-box, the counter's borrow out, the bitslice back
       to blocks, the last round key, and the return. *)
    ABBREV_TAC (mk_eq(`xs:int128 list`, bsaes_dec8_xs)) THEN BSAES_LENGTH_XS_TAC THEN
    REWRITE_TAC[SUB_REFL; LT_REFL] THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `t = bsaes_transpose (MAP (\x. bsaes_dec_head n n x ks) xs)` THEN
    MP_TAC(SPECL (`pc:num` :: bsaes_els `t:int128 list`) BSAES_INV_SBOX_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    ABBREV_TAC `u = bsaes_invsub [EL 0 t; EL 1 t; EL 2 t; EL 3 t; EL 4 t; EL 5 t; EL 6 t; EL 7 t]` THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (2--3) THEN
    MP_TAC(SPECL [`base:int32`; `n:num`; `n:num`; `16`] BSAES_FRAME_ADDR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL ([`pc:num`; `word_add base (word (128 * n)):int32`] @ bsaes_els `u:int128 list` @
                  [`word_bytereverse (EL (n + 1) (ks:int128 list))`]) BSAES_DEC_UNBITSLICE_CORE) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s4" THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [5] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN BSAES_DEC_FINAL_TAC]);;

let BSAES_DECRYPT8_CORE_SAFE = prove
 (`!n. n = 9 \/ n = 11 \/ n = 13
    ==> ?f_events. !e pc base ret.
        aarch32_nowrap (word pc) 0x135c /\
        aligned 4 base /\ aarch32_nowrap base (128 * n + 32) /\ aarch32_bx_target ret
        ==> ensures aarch32
            (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
                 read PC s = word pc /\ read R4 s = base /\
                 read R5 s = word (n + 1) /\
                 read LR s = ret /\ read events s = e)
            (\s. read PC s = ret /\
                 ?delta. read events s = APPEND delta e /\ delta = f_events pc base ret /\
                         memaccess_inbounds delta [word pc,0x135c;base,128 * n + 32] [])
            (MAYCHANGE [PC; R4; R5; R6] ,,
             MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
  map (fun rounds ->
    (* Entry, first middle round, remaining middle rounds and their final
       table switch, then the last round and return. *)
    let count lo hi = (hi - lo) / 4 + 1 in
    let steps = count 0x0 0x1a0 + count 0x224 0x568 +
                (rounds - 1) * count 0x1b0 0x568 + 2 +
                count 0x1b0 0x434 + count 0x580 0x6d0 in
    META_EXISTS_TAC THEN REWRITE_TAC[SOME_FLAGS; fst BSAES_CTR32_EXEC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun off ->
      SUBGOAL_THEN (subst[mk_small_numeral off,`off:num`] `aligned 4 (word (pc + off):int32)`) ASSUME_TAC THENL
       [REWRITE_TAC[WORD_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
        ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC]) [0x710;0x720;0x730] THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (1--steps) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_SAFETY_PROPERTY_TAC)
    [9;11;13]);;

(* The fifth argument points to the mutable IV. Below the saved registers
   are its spill slot and the converted schedule. R2 starts in bytes. *)
let BSAES_CBC_LENGTH = prove
 (`!nb. 16 * nb < 2 EXP 32 ==> word_ushr (word (16 * nb)) 4:int32 = word nb`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ushr] THEN ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN ARITH_TAC);;

let BSAES_CBC_ENTER_CORRECT = prove
 (`!pc nb n (key:int32) (ivec:int32) (frame:int32).
    16 * nb < 2 EXP 32 /\ aligned 4 frame /\ aarch32_nowrap frame (144 + 128 * n + 4) /\ aarch32_nowrap key 244 /\
    aligned 4 key /\ aarch32_nowrap (word pc) 0x135c
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0xedc) /\
           read R12 s = word_add frame (word (144 + 128 * n)) /\
           read SP s = word_add frame (word (48 + 128 * n)) /\
           read R3 s = key /\ read R2 s = word (16 * nb) /\
           read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
           read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1))
      (\s. read PC s = word (pc + 0xe30) /\ read LR s = word (pc + 0xf08) /\
           read R8 s = ivec /\ read R9 s = word_add frame (word (32 + 128 * n)) /\
           read R2 s = word nb /\ read R10 s = word (n + 1) /\ read R4 s = key /\ read R5 s = word (n + 1) /\
           read R12 s = frame /\ read SP s = frame)
      (MAYCHANGE [PC; LR; SP; R2; R4; R5; R8; R9; R10; R12] ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (word_add frame (word (144 + 128 * n)):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
     [CONV_TAC DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
       [CONV_TAC DIVIDES_CONV; MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV]]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add frame (word (144 + 128 * n))) 4` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `144 + 128 * n + 4` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (word_add key (word 240):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add key (word 240)) 4` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `244` THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[BSAES_CBC_LENGTH; WORD_SHL_WORD; GSYM WORD_ADD; GSYM ADD_ASSOC; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
  CONV_TAC WORD_RULE);;

(* The inverse S-box consumes the affine offset on input. The caller
   folds it into key zero and stores the last key unchanged. *)
let BSAES_CBC_PREPARE_CORRECT = prove
 (`!pc n ks (frame:int32) (ivec:int32) iv.
    n <= 13 /\ aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\
    aarch32_nowrap ivec 16 /\
    nonoverlapping (word pc,0x135c) (frame,32 + 128 * n) /\
    nonoverlapping (ivec,16) (frame,32 + 128 * n)
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0xf08) /\
           read SP s = frame /\ read R6 s = word (pc + 0x770) /\
           read R8 s = ivec /\ read R12 s = word_add frame (word (16 + 128 * n)) /\
           read Q7 s = word 0x63636363636363636363636363636363 /\
           read Q15 s = word_bytereverse (EL (n + 1) ks) /\
           read (memory :> bytes128 frame) s = word_bytereverse (EL 0 ks) /\
           read (memory :> bytes128 ivec) s = iv)
      (\s. read PC s = word (pc + 0xf20) /\ read Q15 s = iv /\
           read (memory :> bytes128 frame) s = bsaes_last_key (EL 0 ks) /\
           read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
             word_bytereverse (EL (n + 1) ks))
      (MAYCHANGE [PC] ,, MAYCHANGE [Q6; Q7; Q15] ,,
       MAYCHANGE [memory :> bytes(frame,16);
                  memory :> bytes(word_add frame (word (16 + 128 * n)),16)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (word_add frame (word (16 + 128 * n)):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
     [CONV_TAC DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
       [CONV_TAC DIVIDES_CONV; MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC DIVIDES_CONV]]; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap (word_add frame (word (16 + 128 * n))) 16` ASSUME_TAC THENL
   [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `32 + 128 * n` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aarch32_nowrap frame 16` ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap frame (32 + 128 * n)` THEN
    REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add frame (word (16 + 128 * n)):int32,16) (frame,16)`
    ASSUME_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_32;
       WORD_RULE `word_sub (word_add a b) a:int32 = b`] THEN
    ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32; ARITH_RULE `n <= 13 ==> 16 + 128 * n < 2 EXP 32`] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN BSAES_HALVES_TAC THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD; bsaes_last_key] THEN
  ASM_REWRITE_TAC[AARCH32_JOIN_HALVES; WORD_XOR_SYM] THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let BSAES_CBC_SETUP_CORRECT = prove
 (`!pc nb n ks (frame:int32) (key:int32) (ivec:int32) iv.
     0 < n /\ n <= 13 /\ aarch32_nowrap (word pc) 0x135c /\
     16 * nb < 2 EXP 32 /\ aligned 4 frame /\ aligned 4 key /\ aarch32_nowrap key 244 /\ aarch32_nowrap ivec 16 /\
     aarch32_nowrap frame (144 + 128 * n + 4) /\
     ALL (nonoverlapping (frame,32 + 128 * n)) [word pc,0x135c; key,244; ivec,16]
     ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
            read PC s = word (pc + 0xedc) /\
            read R12 s = word_add frame (word (144 + 128 * n)) /\
            read SP s = word_add frame (word (48 + 128 * n)) /\
            read R3 s = key /\ read R2 s = word (16 * nb) /\
            read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
            read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1) /\
            read (memory :> bytes(key,16 * (n + 2))) s =
              blocks_num (\j. EL j (bsaes_schedule n ks)) 0 (n + 2) /\
            read (memory :> bytes128 ivec) s = iv)
       (\s. read PC s = word (pc + 0xf20) /\
            read SP s = frame /\ read R8 s = ivec /\
            read R9 s = word_add frame (word (32 + 128 * n)) /\
            read R2 s = word nb /\ read R10 s = word (n + 1) /\
            read Q15 s = iv /\
            read (memory :> bytes128 frame) s = bsaes_last_key (EL 0 ks) /\
            (!r j. r < n /\ j < 8
              ==> read (memory :> bytes128 (word_add frame (word (16 + 128 * r + 16 * j)))) s =
                    EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
            read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
              word_bytereverse (EL (n + 1) ks))
       (MAYCHANGE [PC; LR; SP; R2; R4; R5; R6; R8; R9; R10; R12] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(frame,32 + 128 * n)] ,,
        MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`; `nb:num`; `n:num`; `key:int32`; `ivec:int32`; `frame:int32`] BSAES_CBC_ENTER_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
  SUBGOAL_THEN `aarch32_nowrap frame (16 + 128 * n) /\ aarch32_nowrap frame (32 + 128 * n)`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `aarch32_nowrap frame (144 + 128 * n + 4)` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `n:num`; `ks:int128 list`; `key:int32`; `frame:int32`;
                `word(pc + 0xf08):int32`] BSAES_KEY_CONVERT_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `aarch32_nowrap key 244` THEN REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC;
      REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]];
    ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s2" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `16 * 8 * n = 128 * n`]) THEN
  MP_TAC(SPECL [`pc:num`; `n:num`; `ks:int128 list`; `frame:int32`; `ivec:int32`; `iv:int128`]
               BSAES_CBC_PREPARE_CORRECT) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; NONOVERLAPPING_CLAUSES] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s3" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM (ARITH_RULE `16 * 8 * n = 128 * n`); GSYM MULT_ASSOC; READ_BLOCKS] o
    check (can (term_match [] `read (memory :> bytes(a,len)) s = blocks_num (bsaes_key_planes ks) 0 m`) o concl)) THEN
  DISCH_THEN(MP_TAC o SPEC `8 * r + j`) THEN
  ASM_SIMP_TAC[BSAES_KEY_PLANE_INDEX; ADD_CLAUSES; WORD_ADD_ADD_WORD; LEFT_ADD_DISTRIB;
               ARITH_RULE `16 * 8 * r = 128 * r`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* The full case follows BMI with NF clear. The byte count bound also keeps
   the block count below the signed range of SUBS. *)
let BSAES_CBC_BRANCH_CORRECT = prove
 (`!pc r e. 8 <= r /\ 16 * r < 2 EXP 32
      ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
            read PC s = word (pc + 0xf20) /\ read R2 s = word r /\ read events s = e)
       (\s. read PC s = word (pc + 0xf28) /\ read R2 s = word (r - 8) /\
            read events s = CONS (EventJump (word (pc + 0xf24),word (pc + 0xf28),F)) e)
       (MAYCHANGE [PC; R2] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BSAES_CTR32_EXEC [1] THEN
  SUBGOAL_THEN `~(ival (word (r - 8):int32) < &0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MSB_IVAL; MSB_VAL; DIMINDEX_32] THEN
    ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32; ARITH_RULE `16 * r < 2 EXP 32 ==> r - 8 < 2 EXP 32`] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (SPECL [`r:num`;`8`] WORD_SUB_WORD_LE) (ASSUME `8 <= r`);
                              ASSUME `~(ival (word (r - 8):int32) < &0)`]) THEN
  AARCH32_STEPS_TAC BSAES_CTR32_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Each batch reloads the original ciphertext before the first store.
   The chain at the end of the batch is still ciphertext, in Q15. *)
let bsaes_cbc_prev = new_definition
 `bsaes_cbc_prev (iv:int128) (inp:num->int128) i = if i = 0 then iv else inp (i - 1)`;;

let bsaes_cbc_plain = new_definition
 `bsaes_cbc_plain n ks iv inp i =
    word_xor (aes_eq_inv_cipher n ks (inp i)) (bsaes_cbc_prev iv inp i)`;;

let BSAES_CBC_PREV_ADD = prove
 (`!iv inp i j. 0 < j ==> bsaes_cbc_prev iv inp (i + j) = inp (i + (j - 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bsaes_cbc_prev] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < j ==> ~(i + j = 0) /\ (i + j) - 1 = i + (j - 1)`]);;

(* Steps through BL, return PC, then steps through the branch back to
   the loop head or on to the epilogue. The wrapper only sends these sizes. *)
let bsaes_cbc_batch_steps = function
  | 8 -> 11,0xf4c,21
  | 7 -> 25,0xffc,19
  | 6 -> 24,0x1058,17
  | _ -> failwith "bsaes_cbc_batch_steps";;

let BSAES_CBC_BEGIN_TAC count =
  if count < 8 then AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--2)
  else
    MP_TAC(SPECL [`pc:num`;`r:num`;`read events s0`] BSAES_CBC_BRANCH_CORRECT) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s2";;

let prove_bsaes_cbc_batch count =
  let before,ret,after = bsaes_cbc_batch_steps count in
  let c = mk_small_numeral count in
  let r = if count = 8 then `r:num` else c in
  let vars,body = strip_forall
   `!pc n ks (frame:int32) (next:int32) (buf:int32) (inp:num->int128) iv i.
      aarch32_nowrap (word pc) 0x135c /\ 0 < n /\ n <= 13 /\
      (c = 8 ==> 8 <= r /\ 16 * r < 2 EXP 32) /\
      aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\
      aligned 4 next /\ aarch32_nowrap next 16 /\ aarch32_nowrap buf (16 * c) /\
      ALL (nonoverlapping (next,16)) [word pc,0x135c;frame,32 + 128 * n;buf,16 * c] /\
      nonoverlapping (word pc,0x135c) (buf,16 * c)
      ==> ensures aarch32
       (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0xf20) /\
            read SP s = frame /\ read R9 s = next /\ read R10 s = word (n + 1) /\
            read R0 s = buf /\ read R1 s = buf /\ read R2 s = word r /\
            read Q15 s = bsaes_cbc_prev iv inp i /\
            read (memory :> bytes128 frame) s = bsaes_last_key (EL 0 ks) /\
            (!a j. a < n /\ j < 8
             ==> read (memory :> bytes128 (word_add frame (word (16 + 128 * a + 16 * j)))) s =
                  EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (a + 1) ks))))) /\
            read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
              word_bytereverse (EL (n + 1) ks) /\
            read (memory :> bytes(buf,16 * c)) s = blocks_num inp i c)
       (\s. read PC s = word (pc + (if c = 8 then 0xf20 else 0x1198)) /\
            (c = 8 ==> read R0 s = word_add buf (word 128) /\
                       read R1 s = word_add buf (word 128) /\ read R2 s = word (r - 8)) /\
            read Q15 s = bsaes_cbc_prev iv inp (i + c) /\
            read (memory :> bytes(buf,16 * c)) s = blocks_num (bsaes_cbc_plain n ks iv inp) i c)
       (MAYCHANGE [PC; LR; R0; R1; R2; R4; R5; R6] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * c);memory :> bytes(next,16)] ,,
        MAYCHANGE [events])` in
  let read_blocks = CONV_RULE NUM_REDUCE_CONV (SPEC c READ_BLOCKS) in
  let expand = FIRST_CONV [BLOCKS_EXPAND_CONV;
    GEN_REWRITE_CONV I [read_blocks] THENC EXPAND_CASES_CONV THENC
    NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0; ADD_CLAUSES]] in
  let inputs = map (fun j ->
    if j >= count then mk_var("q" ^ string_of_int j,`:int128`)
    else if j = 0 then `(inp:num->int128) i`
    else vsubst [mk_small_numeral j,`j:num`] `(inp:num->int128) (i + j)`) (0--7) in
  let goal = list_mk_forall(vars @ (if count = 8 then [r] else []),
    vsubst [c,`c:num`;r,`r:num`] body) in
  prove(goal,
    REWRITE_TAC[fst BSAES_CTR32_EXEC; ALL; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY (fun j -> GHOST_INTRO_TAC (el j inputs) (if j = 6 then `read Q6` else `read Q7`)) (count--7) THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE expand o
      check (can (term_match [] `read (memory :> bytes(a,n)) s = blocks_num inp j r`) o concl)) THEN
    BSAES_HALVES_TAC THEN
    SUBGOAL_THEN `aligned 4 (word (pc + 0x710):int32) /\ aligned 4 (word_add frame (word 16):int32)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REWRITE_TAC[WORD_ADD] THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
    SUBGOAL_THEN `aarch32_nowrap (word_add frame (word 16)) (128 * n + 16)` ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `32 + 128 * n` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `aarch32_nowrap (word (pc + 0x710):int32) 16` ASSUME_TAC THENL
     [MATCH_MP_TAC BSAES_NOWRAP_CODE THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
    BSAES_CBC_BEGIN_TAC count THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (3--(before+3)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC; WORD_ADD_ADD_WORD; AARCH32_JOIN_HALVES]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BSAES_DEC_CONSTS o
      check (fun th -> fst(strip_comb(concl th)) =
                       `aligned_bytes_loaded:aarch32state->int32->byte list->bool`)) THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC [before+4] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[AARCH32_JOIN_HALVES; WORD_ADD_ADD_WORD; ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    let ret_tm = vsubst [mk_small_numeral ret,`off:num`] `word (pc + off):int32` in
    MP_TAC(SPECL ([`pc:num`; `n:num`; `ks:int128 list`; `word_add frame (word 16):int32`; ret_tm] @ inputs)
           BSAES_DECRYPT8_ALT_CORRECT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; WORD_ADD_ADD_WORD; GSYM ADD_ASSOC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC ("s" ^ string_of_int (before+5)) THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC ((before+6)--(before+5+after)) THEN
    ENSURES_FINAL_STATE_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV expand) THEN
    REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); WORD_ADD_ADD_WORD; bsaes_cbc_plain] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[AARCH32_JOIN_HALVES; BSAES_CBC_PREV_ADD; ARITH; ADD_CLAUSES]);;

let BSAES_CBC_BATCH8_CORRECT = prove_bsaes_cbc_batch 8;;
let BSAES_CBC_BATCH6_CORRECT = prove_bsaes_cbc_batch 6;;
let BSAES_CBC_BATCH7_CORRECT = prove_bsaes_cbc_batch 7;;

(* The prefix contains plaintext, the suffix still contains the original
   input, and Q15 joins them even when the next batch is short. *)
let bsaes_cbc_loop_inv =
 `\i s. read SP s = frame /\ read R9 s = next /\
         read R10 s = word (n + 1) /\
         read R0 s = word_add buf (word (16 * (8 * i))) /\
         read R1 s = word_add buf (word (16 * (8 * i))) /\ read R2 s = word (nb - 8 * i) /\
         read Q15 s = bsaes_cbc_prev iv inp (8 * i) /\
         read (memory :> bytes128 frame) s = bsaes_last_key (EL 0 ks) /\
         (!r j. r < n /\ j < 8
           ==> read (memory :> bytes128 (word_add frame (word (16 + 128 * r + 16 * j)))) s =
                EL j (bsaes_transpose (REPLICATE 8 (bsaes_keyd (EL (r + 1) ks))))) /\
         read (memory :> bytes128 (word_add frame (word (16 + 128 * n)))) s =
           word_bytereverse (EL (n + 1) ks) /\
         read (memory :> bytes(buf,16 * (8 * i))) s =
           blocks_num (bsaes_cbc_plain n ks iv inp) 0 (8 * i) /\
         read (memory :> bytes(word_add buf (word (16 * (8 * i))),16 * (nb - 8 * i))) s =
           blocks_num inp (8 * i) (nb - 8 * i)`;;

let BSAES_CBC_DO_BATCH_TAC i count =
  let args = [`pc:num`; `n:num`; `ks:int128 list`; `frame:int32`; `next:int32`;
              vsubst[i,`i:num`] `word_add buf (word (16 * (8 * i))):int32`;
              `inp:num->int128`; `iv:int128`; vsubst[i,`i:num`] `8 * i`] in
  let params,th = match count with
    | 8 -> args @ [`nb - 8 * i`],BSAES_CBC_BATCH8_CORRECT
    | 6 -> args,BSAES_CBC_BATCH6_CORRECT
    | _ -> args,BSAES_CBC_BATCH7_CORRECT in
  MP_TAC(SPECL params th) THEN
  ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
      [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN
       ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
       ASM_ARITH_TAC; NONOVERLAPPING_TAC]; ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1";;

let BSAES_CBC_LOOP_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 <= nb - 8 * i /\ ~(nb - 8 * i < 8)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `nb - 8 * i = 8 + (nb - 8 * (i + 1))`
    (fun th -> RULE_ASSUM_TAC(fun t ->
      if can (term_match [] `read (memory :> bytes(a,len)) s = blocks_num f j k`) (concl t)
      then REWRITE_RULE[th; BLOCKS_APPEND; ADD_CLAUSES] t else t)) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl))) THEN
  BSAES_CBC_DO_BATCH_TAC `i:num` 8 THEN
  ENSURES_FINAL_STATE_TAC THEN
  let advance = ARITH_RULE `8 * (i + 1) = 8 * i + 8` in
  RULE_ASSUM_TAC(REWRITE_RULE[advance; WORD_ADD_ADD_WORD;
                ARITH_RULE `(nb - 8 * i) - 8 = nb - (8 * i + 8)`]) THEN
  REWRITE_TAC[advance] THEN GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN
  REWRITE_TAC[WORD_ADD_ADD_WORD; LEFT_ADD_DISTRIB; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[COND_ID];;

let BSAES_CBC_LOOP_EXIT_TAC =
  let tail count =
    let eq = ASSUME (mk_eq(`nb - 8 * k`,mk_small_numeral count)) in
    UNDISCH_THEN `nb - 8 * k = nb MOD 8` (K ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq THEN
    (if count = 0 then AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--4)
     else BSAES_CBC_DO_BATCH_TAC `k:num` count) THEN
    ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `nb = 8 * k + (nb - 8 * k)` (fun th -> GEN_REWRITE_TAC ONCE_DEPTH_CONV [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    (if count = 0 then ASM_REWRITE_TAC[ADD_CLAUSES]
     else GEN_REWRITE_TAC ONCE_DEPTH_CONV [BLOCKS_APPEND] THEN
       ASM_REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]) in
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `nb - 8 * k = 0 \/ nb - 8 * k = 6 \/ nb - 8 * k = 7` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL map tail [0;6;7]];;

let BSAES_CBC_LOOP_CORRECT = prove
 ((let vars, body = strip_forall `!pc nb n ks (buf:int32) (frame:int32) (next:int32) iv (inp:num->int128).
    8 <= nb /\ (nb MOD 8 = 0 \/ nb MOD 8 = 6 \/ nb MOD 8 = 7) /\ 16 * nb < 2 EXP 32 /\ 0 < n /\ n <= 13 /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aligned 4 frame /\ aarch32_nowrap frame (32 + 128 * n) /\ aligned 4 next /\ aarch32_nowrap next 16 /\
    ALL (nonoverlapping (buf,16 * nb)) [word pc,0x135c; frame,32 + 128 * n; next,16] /\
    ALL (nonoverlapping (next,16)) [word pc,0x135c; frame,32 + 128 * n]
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\ read PC s = word (pc + 0xf20) /\ cbc_invariant 0 s)
      (\s. read PC s = word (pc + 0x1198) /\
           read (memory :> bytes(buf,16 * nb)) s =
             blocks_num (bsaes_cbc_plain n ks iv inp) 0 nb /\
           read Q15 s = bsaes_cbc_prev iv inp nb)
      (MAYCHANGE [PC; LR; R0; R1; R2; R4; R5; R6] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb);memory :> bytes(next,16)] ,,
       MAYCHANGE [events])` in
    list_mk_forall (vars, vsubst [bsaes_cbc_loop_inv,`cbc_invariant:num->aarch32state->bool`] body)),
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN BETA_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `?k. 8 * k <= nb /\ nb < 8 * k + 8 /\ nb - 8 * k = nb MOD 8` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `nb DIV 8` THEN MP_TAC(SPECL [`nb:num`; `8`] DIVISION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `k:num` `pc + 0xf20` `pc + 0xf20`
    bsaes_cbc_loop_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    BSAES_CBC_LOOP_BODY_TAC;
    BSAES_CBC_LOOP_EXIT_TAC]);;

(* Despite its name, bsaes_cbc_encrypt implements CBC decryption. The
   final store exposes the last ciphertext to the caller's vpaes tail. *)
let BSAES_CBC_ENCRYPT_SUBROUTINE_CORRECT = prove
 (`!n pc nb (buf:int32) key ks inp ivec iv (frame:int32) ret.
    (n = 9 \/ n = 11 \/ n = 13) /\ LENGTH ks = n + 2 /\ 8 <= nb /\
    (nb MOD 8 = 0 \/ nb MOD 8 = 6 \/ nb MOD 8 = 7) /\ 16 * nb < 2 EXP 32 /\
    aligned 4 frame /\ aligned 4 key /\ aarch32_bx_target ret /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aarch32_nowrap frame (144 + 128 * n + 4) /\ aarch32_nowrap key 244 /\ aarch32_nowrap ivec 16 /\
    nonoverlapping (word pc,0x135c) (buf,16 * nb) /\
    nonoverlapping (word pc,0x135c) (ivec,16) /\ nonoverlapping (buf,16 * nb) (ivec,16) /\
    ALL (nonoverlapping (frame,144 + 128 * n))
        [word pc,0x135c; buf,16 * nb; key,244; ivec,16;
         word_add frame (word (144 + 128 * n)),4]
    ==> ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0xed0) /\
           read SP s = word_add frame (word (144 + 128 * n)) /\ read LR s = ret /\
           C_ARGUMENTS [buf; buf; word (16 * nb); key] s /\
           read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
           read (memory :> bytes32 (word_add (word_add frame (word (144 + 128 * n))) (word 4))) s = word 0 /\
           read (memory :> bytes128 ivec) s = iv /\
           read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1) /\
           (!j. j < n + 2
                 ==> read (memory :> bytes128 (word_add key (word (16 * j)))) s =
                        EL j (bsaes_schedule n ks)) /\
           (!i. i < nb
                 ==> read (memory :> bytes128 (word_add buf (word (16 * i)))) s = inp i))
      (\s. read PC s = ret /\
           (!i. i < nb
                 ==> read (memory :> bytes128 (word_add buf (word (16 * i)))) s =
                      word_xor (aesv8_decrypt (MAP word_bytereverse ks) (inp i))
                               (bsaes_cbc_prev iv inp i)) /\
           read (memory :> bytes128 ivec) s = inp (nb - 1))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(buf,16 * nb); memory :> bytes(ivec,16); memory :> bytes(frame,144 + 128 * n)])`,
  let rounds_case n =
    CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_" ^ fst(dest_const c)) c)
      [`R4`; `R5`; `R6`; `R7`; `R8`; `R9`; `R10`; `Q4`; `Q5`; `Q6`; `Q7`] THEN
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--3) THEN
    let rounds = mk_small_numeral n in
    let next = mk_binop `word_add:int32->int32->int32` `frame:int32`
                 (mk_comb(`word:num->int32`,mk_small_numeral (32+128*n))) in
    MP_TAC(SPECL [`pc:num`;`nb:num`;rounds;`ks:int128 list`;`frame:int32`;`key:int32`;`ivec:int32`;`iv:int128`]
                 BSAES_CBC_SETUP_CORRECT) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s4" THEN
    MAP_EVERY (fun (off,len) ->
      MP_TAC(SPECL [`frame:int32`;mk_small_numeral (148 + 128*n);
                    mk_small_numeral off;mk_small_numeral len] AARCH32_NOWRAP_OFFSET) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC)
      [0,32 + 128*n; 32 + 128*n,16] THEN
    MP_TAC(SPECL [`pc:num`;`nb:num`;rounds;`ks:int128 list`;`buf:int32`;`frame:int32`;next;`iv:int128`;
                  `inp:num->int128`] BSAES_CBC_LOOP_CORRECT) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; ALL; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s5" THENL
     [REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; SUB_0; blocks_num;
                  READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL; bsaes_cbc_prev] THEN
       REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    AARCH32_STEPS_TAC BSAES_CTR32_EXEC (6--10) THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
    ASM_REWRITE_TAC[AARCH32_JOIN_HALVES] THEN
    SUBGOAL_THEN `~(nb = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[bsaes_cbc_prev]] in
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              fst BSAES_CTR32_EXEC; ALL; NONOVERLAPPING_CLAUSES; READ_BLOCKS_0] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(\i. word_xor (aesv8_decrypt (MAP word_bytereverse ks) (inp i))
                           (bsaes_cbc_prev iv inp i)) = bsaes_cbc_plain n ks iv inp` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; bsaes_cbc_plain] THEN ASM_SIMP_TAC[AES_EQ_INV_CIPHER];
    ALL_TAC] THEN
  UNDISCH_TAC `n = 9 \/ n = 11 \/ n = 13` THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
  map rounds_case [9;11;13]);;

let BSAES_CBC_BATCH_SAFE = prove
 (`!n pc r (frame:int32) (next:int32) (buf:int32).
    (n = 9 \/ n = 11 \/ n = 13) /\ (r = 0 \/ r = 6 \/ r = 7 \/ 8 <= r) /\ 16 * r < 2 EXP 32 /\
    aarch32_nowrap (word pc) 0x135c /\
    aligned 4 frame /\ aarch32_nowrap frame (128 * n + 32) /\
    aligned 4 next /\ aarch32_nowrap next 16 /\
    aarch32_nowrap buf (16 * r) /\
    nonoverlapping (word pc,0x135c) (next,16) /\
    nonoverlapping (word pc,0x135c) (buf,16 * r)
    ==> ?delta. !e. ensures aarch32
        (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
             read PC s = word (pc + 0xf20) /\ read SP s = frame /\
             read R9 s = next /\
             read R10 s = word (n + 1) /\
             read R0 s = buf /\ read R1 s = buf /\ read R2 s = word r /\ read events s = e)
        (\s. read PC s = word (pc + if r < 8 then 0x1198 else 0xf20) /\
             (8 <= r ==> read R0 s = word_add buf (word 128) /\
                        read R1 s = word_add buf (word 128) /\ read R2 s = word (r - 8)) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [word pc,0x135c;frame,128 * n + 32;next,16;buf,16 * r]
                                      [next,16;buf,16 * r])
        (MAYCHANGE [PC; LR; R0; R1; R2; R4; R5; R6] ,,
         MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * r);memory :> bytes(next,16)] ,,
         MAYCHANGE [events])`,
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  let cipher count =
    let before,ret,after = bsaes_cbc_batch_steps count in
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    BSAES_CBC_BEGIN_TAC count THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (3--before) THEN
    let ret_tm = vsubst [mk_small_numeral ret,`off:num`] `word (pc + off):int32` in
    let ev = mk_comb(`read events:aarch32state->aarch32_uarch_event list`,
                     mk_var("s" ^ string_of_int before,`:aarch32state`)) in
    REMOVE_THEN "core" (MP_TAC o SPECL [ev; `pc:num`; `frame:int32`; ret_tm]) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
      ASM_MESON_TAC[aligned_bytes_loaded_aligned]; ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC ("s" ^ string_of_int (before+1)) THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC ((before+2)--(before+1+after)) THEN finish in
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC `n:num` BSAES_DECRYPT8_CORE_SAFE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f_events_callee:num->int32->int32->aarch32_uarch_event list`
    (LABEL_TAC "core")) THEN
  UNDISCH_TAC `r = 0 \/ r = 6 \/ r = 7 \/ 8 <= r` THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[ARITH] THEN SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN AARCH32_STEPS_TAC BSAES_CTR32_EXEC (1--4) THEN finish;
    SUBST_ALL_TAC (ASSUME `r = 6`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN cipher 6;
    SUBST_ALL_TAC (ASSUME `r = 7`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN cipher 7;
    SUBGOAL_THEN `~(r < 8) /\ aarch32_nowrap buf 128 /\
                  nonoverlapping (word pc,0x135c) (buf,128)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        UNDISCH_TAC `aarch32_nowrap buf (16 * r)` THEN REWRITE_TAC[aarch32_nowrap] THEN ASM_ARITH_TAC;
        NONOVERLAPPING_TAC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN cipher 8]);;

(* After the full batches there is always one more visit to the loop
   head. A zero residue branches directly to the IV write-back. *)
let BSAES_CBC_LOOP_SAFE = prove
 (`!n pc nb (buf:int32) (frame:int32) (next:int32).
    (n = 9 \/ n = 11 \/ n = 13) /\ 8 <= nb /\
    (nb MOD 8 = 0 \/ nb MOD 8 = 6 \/ nb MOD 8 = 7) /\ 16 * nb < 2 EXP 32 /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aligned 4 frame /\ aarch32_nowrap frame (128 * n + 32) /\
    aligned 4 next /\ aarch32_nowrap next 16 /\
    nonoverlapping (word pc,0x135c) (next,16) /\
    nonoverlapping (word pc,0x135c) (buf,16 * nb)
    ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0xf20) /\ read SP s = frame /\
           read R9 s = next /\ read R10 s = word (n + 1) /\
           read R0 s = buf /\ read R1 s = buf /\ read R2 s = word nb /\ read events s = e)
      (\s. read PC s = word (pc + 0x1198) /\ read events s = APPEND delta e /\
           memaccess_inbounds delta [word pc,0x135c;frame,128 * n + 32;next,16;buf,16 * nb]
                                    [next,16;buf,16 * nb])
      (MAYCHANGE [PC; LR; R0; R1; R2; R4; R5; R6] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(buf,16 * nb);memory :> bytes(next,16)] ,,
       MAYCHANGE [events])`,
  REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `?k. 0 < k /\ 8 * (k - 1) <= nb /\ nb < 8 * k /\ nb MOD 8 = nb - 8 * (k - 1)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `nb DIV 8 + 1` THEN
    MP_TAC(SPECL [`nb:num`; `8`] DIVISION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] BSAES_CBC_BATCH_SAFE) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f:num->num->num->int32->int32->int32->aarch32_uarch_event list` (LABEL_TAC "batch")) THEN
  let trace =
    `\i. (f:num->num->num->int32->int32->int32->aarch32_uarch_event list)
           n pc (nb - 8 * i) frame next (word_add buf (word (16 * (8 * i))))` in
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [`k:num`; trace]) THEN GEN_TAC THEN
  ENSURES_WHILE_UP2_TAC `k:num` `pc + 0xf20` `pc + 0x1198`
   (vsubst [trace,`tr:num->aarch32_uarch_event list`]
    `\i s. read SP s = frame /\ read R9 s = next /\
           read R10 s = word (n + 1) /\
           (i < k ==> read R0 s = word_add buf (word (16 * (8 * i))) /\
                      read R1 s = word_add buf (word (16 * (8 * i))) /\ read R2 s = word (nb - 8 * i)) /\
           read events s = APPEND (ENUMERATEL i tr) e /\
           memaccess_inbounds (ENUMERATEL i tr)
             [word pc,0x135c;frame,128 * n + 32;next,16;buf,16 * nb] [next,16;buf,16 * nb]`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; CONJUNCT1 ENUMERATEL; APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(nb - 8 * i = 0 \/ nb - 8 * i = 6 \/ nb - 8 * i = 7 \/ 8 <= nb - 8 * i) /\ 16 * (nb - 8 * i) < 2 EXP 32 /\
                  16 * (8 * i) + 16 * (nb - 8 * i) = 16 * nb /\
                  (8 <= nb - 8 * i <=> i + 1 < k)` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [ASM_CASES_TAC `i = k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `aarch32_nowrap (word_add buf (word (16 * (8 * i)))) (16 * (nb - 8 * i))` ASSUME_TAC THENL
     [MATCH_MP_TAC AARCH32_NOWRAP_OFFSET THEN EXISTS_TAC `16 * nb` THEN ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    REMOVE_THEN "batch" (MP_TAC o SPECL [`n:num`;`pc:num`;`nb - 8 * i`;`frame:int32`;`next:int32`;
                                     `word_add buf (word (16 * (8 * i))):int32`]) THEN
    ASM_REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `read events s0`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `i < k`]) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s1" THEN
    ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `(nb - 8 * i < 8 <=> ~(i + 1 < k)) /\
                  (nb - 8 * i - 8 = nb - 8 * (i + 1))` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `i + 1 < k` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ADD_WORD; GSYM APPEND_ASSOC;
                               ASSUME `nb - 8 * i - 8 = nb - 8 * (i + 1)`]) THEN
    ASM_SIMP_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; MEMACCESS_INBOUNDS_APPEND;
                    ARITH_RULE `16 * (8 * (i + 1)) = 16 * (8 * i) + 128`] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let BSAES_CBC_ENCRYPT_SAFE =
 REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (prove
 (`!n pc nb (buf:int32) key ivec (frame:int32) ret.
    (n = 9 \/ n = 11 \/ n = 13) /\ 8 <= nb /\
    (nb MOD 8 = 0 \/ nb MOD 8 = 6 \/ nb MOD 8 = 7) /\ 16 * nb < 2 EXP 32 /\
    aligned 4 frame /\ aligned 4 key /\ aarch32_bx_target ret /\
    aarch32_nowrap (word pc) 0x135c /\ aarch32_nowrap buf (16 * nb) /\
    aarch32_nowrap frame (144 + 128 * n + 4) /\ aarch32_nowrap key 244 /\ aarch32_nowrap ivec 16 /\
    nonoverlapping (word pc,0x135c) (buf,16 * nb) /\
    nonoverlapping (word pc,0x135c) (ivec,16) /\ nonoverlapping (buf,16 * nb) (ivec,16) /\
    ALL (nonoverlapping (frame,144 + 128 * n))
        [word pc,0x135c; buf,16 * nb; key,244; ivec,16;
         word_add frame (word (144 + 128 * n)),4]
    ==> ?delta. !e. ensures aarch32
      (\s. aligned_bytes_loaded s (word pc) bsaes_ctr32_mc /\
           read PC s = word (pc + 0xed0) /\
           read SP s = word_add frame (word (144 + 128 * n)) /\ read LR s = ret /\
           C_ARGUMENTS [buf; buf; word (16 * nb); key] s /\
           read (memory :> bytes32 (word_add frame (word (144 + 128 * n)))) s = ivec /\
           read (memory :> bytes32 (word_add key (word 240))) s = word (n + 1) /\ read events s = e)
      (\s. read PC s = ret /\ read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word pc,0x135c; key,244; ivec,16; buf,16 * nb; frame,144 + 128 * n + 4]
             [buf,16 * nb; ivec,16; frame,144 + 128 * n])
      (\s s'. T)`,
  let rounds_case n =
    CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    let rounds = mk_small_numeral n in
    let next = mk_binop `word_add:int32->int32->int32` `frame:int32`
                 (mk_comb(`word:num->int32`,mk_small_numeral (32+128*n))) in
    MAP_EVERY (fun (off,len) ->
      MP_TAC(SPECL [`frame:int32`;mk_small_numeral (148 + 128*n);
                    mk_small_numeral off;mk_small_numeral len] AARCH32_NOWRAP_OFFSET) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC)
      [0,16 + 128*n; 0,32 + 128*n; 32 + 128*n,16] THEN
    MP_TAC(SPECL [rounds;`pc:num`;`nb:num`;`buf:int32`;`frame:int32`;next] BSAES_CBC_LOOP_SAFE) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `loop:aarch32_uarch_event list` (LABEL_TAC "loop")) THEN
    MP_TAC(SPEC rounds BSAES_KEY_CONVERT_SAFE) THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_THEN
      `convert:num->int32->int32->int32->aarch32_uarch_event list` (LABEL_TAC "convert")) THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (1--14) THEN
    REMOVE_THEN "convert" (MP_TAC o SPECL [`read events s14`; `pc:num`; `key:int32`; `frame:int32`;
                                       `word(pc + 0xf08):int32`]) THEN
    REWRITE_TAC[fst BSAES_CTR32_EXEC; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (NONOVERLAPPING_TAC ORELSE
       (REWRITE_TAC[aarch32_bx_target; WORD_ADD] THEN DISJ1_TAC THEN
        CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN
        ASM_MESON_TAC[aligned_bytes_loaded_aligned]) ORELSE
       (UNDISCH_TAC `aarch32_nowrap key 244` THEN REWRITE_TAC[aarch32_nowrap] THEN ARITH_TAC));
      ALL_TAC] THEN
    AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s15" THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (16--21) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (SPEC `nb:num` BSAES_CBC_LENGTH) (ASSUME `16 * nb < 2 EXP 32`)]) THEN
    REMOVE_THEN "loop" (MP_TAC o SPEC `read events s21`) THEN
    ASM_REWRITE_TAC[] THEN AARCH32_BIGSTEP_TAC BSAES_CTR32_EXEC "s22" THEN
    MAP_EVERY BSAES_TRACE_STEP_TAC (23--27) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN
    CONJ_TAC THENL
     [CONV_TAC(LAND_CONV(TOP_DEPTH_CONV(fun tm ->
        if can dest_list tm then failwith "literal trace" else CONS_TO_APPEND_CONV tm))) THEN
      REWRITE_TAC[APPEND_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SAFE_UNIFY_REFL_TAC allowed_vars_e (ref []);
      REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
      (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC)] in
  REWRITE_TAC[C_ARGUMENTS; fst BSAES_CTR32_EXEC; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
  map rounds_case [9;11;13]));;
