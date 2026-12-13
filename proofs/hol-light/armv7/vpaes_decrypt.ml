(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Decryption uses the same inversion in GF(2^8) as encryption. The byte
   tables change the input basis and combine the inverse S-box with the
   four coefficients of the inverse MixColumns matrix. *)
needs "armv7/vpaes_ctr32.ml";;

let () =
  let symbols = Bytes.to_string (load_file "armv7/vpaes_ctr32.symbols") in
  if not (List.mem (Printf.sprintf "vpaes_decrypt %d" 0x560)
                   (String.split_on_char '\n' symbols)) then
    failwith "vpaes_decrypt: expected the entry at offset 0x560";;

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
