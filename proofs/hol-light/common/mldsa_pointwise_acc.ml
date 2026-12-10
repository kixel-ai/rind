(*
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Symbolic execution of rind's ML-DSA multiply-accumulate blocks, x86_64's
   and aarch64's mldsa_pointwise_acc_l{4,5,7}, each a loop of 16 iterations
   that the proofs unroll into one to two thousand steps. Every step rewrites
   each assumption about the state for the next state (common/execution.ml's
   ASSUMPTION_STATE_UPDATE_TAC), so a step costs time in proportion to the
   size of all those assumptions, which upstream's tactic keeps for the whole
   run: one per 32-byte (x86_64) or 16-byte (aarch64) block of both inputs,
   and each output block's full symbolic value once it is stored.

   Iteration j loads only the inputs' blocks at offsets 64 * j to
   64 * j + 63 within each 1024-byte polynomial, so once it is done this
   drops those blocks' assumptions, one iteration late, so a miscount of the
   loop's steps would cost speed and not the proof. It also abbreviates each
   stored output block's value to a variable, which it substitutes back after
   the last step, so the rest of the proof sees the terms upstream's does. *)

(* Prints the seconds since the last lap, so the log shows which phase of a
   proof its time goes to; what a proof's total adds beyond its laps is the
   replay of its tactics' justifications. *)
let mldsa_acc_clock = ref 0.0;;

let mldsa_acc_lap phase =
  let now = Unix.gettimeofday () in
  if phase <> "" then Printf.printf "  %s: %.0f s
%!" phase (now -. !mldsa_acc_clock);
  mldsa_acc_clock := now;;

let MLDSA_ACC_TIME_TAC phase : tactic = fun g -> mldsa_acc_lap phase; ALL_TAC g;;

(* `read (memory :> bytesN addr) s = v` to (addr, v); fails on any other. *)
let mldsa_acc_memory_read tm =
  let l,v = dest_eq tm in
  let rd,comp = dest_comb(rator l) in
  let mc,bytes = dest_comb comp in
  if fst(dest_const rd) = "read" && fst(dest_const(rand mc)) = "memory"
  then rand bytes,v else failwith "mldsa_acc_memory_read";;

(* `word_add p (word k)` to (p, k), and any other address to (addr, 0). *)
let mldsa_acc_base_offset addr =
  try let f,w = dest_comb addr in
      let wa,p = dest_comb f in
      let wd,k = dest_comb w in
      if fst(dest_const wa) = "word_add" && fst(dest_const wd) = "word"
      then p,dest_small_numeral k else failwith ""
  with Failure _ -> addr,0;;

let MLDSA_ACC_DISCARD_CONSUMED_TAC inputs limit =
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    try let p,k = mldsa_acc_base_offset(fst(mldsa_acc_memory_read(concl th))) in
        mem p inputs && k mod 1024 < limit
    with Failure _ -> false);;

let mldsa_acc_out_prefix = "mldsa_acc_out_";;
let mldsa_acc_out_count = ref 0;;

let MLDSA_ACC_ABBREV_STORES_TAC output : tactic = fun (asl,w) ->
  let stored th =
    try let addr,v = mldsa_acc_memory_read(concl th) in
        fst(mldsa_acc_base_offset addr) = output && not(is_var v)
    with Failure _ -> false in
  let abbrev th =
    let v = rand(concl th) in
    incr mldsa_acc_out_count;
    let n = mldsa_acc_out_prefix ^ string_of_int !mldsa_acc_out_count in
    ABBREV_TAC(mk_eq(mk_var(n,type_of v),v)) in
  MAP_EVERY abbrev (filter stored (map snd asl)) (asl,w);;

(* Undoes MLDSA_ACC_ABBREV_STORES_TAC: each `t = mldsa_acc_out_n` it left,
   not the reads of the state that it rewrote to that variable. *)
let MLDSA_ACC_EXPAND_STORES_TAC =
  let is_read t =
    try fst(dest_const(rator(rator t))) = "read" with Failure _ -> false in
  let is_out th =
    let t,v = dest_eq(concl th) in
    is_var v && not(is_read t) &&
    let n = fst(dest_var v) and m = String.length mldsa_acc_out_prefix in
    String.length n > m && String.sub n 0 m = mldsa_acc_out_prefix in
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check is_out));;

(* Runs `step n` for n = 1 to `steps`, the loop's 16 iterations of `body`
   steps each starting after `prologue` steps, `inputs` the pointers to the
   blocks the loop reads and `output` the one to those it writes. *)
let MLDSA_ACC_STEPS_TAC step prologue body inputs output steps =
  MLDSA_ACC_TIME_TAC "" THEN
  MAP_EVERY (fun n ->
    step n THEN
    (if n > prologue && (n - prologue) mod body = 0 then
       MLDSA_ACC_DISCARD_CONSUMED_TAC inputs
         (64 * ((n - prologue) / body - 1)) THEN
       MLDSA_ACC_ABBREV_STORES_TAC output
     else ALL_TAC))
    (1--steps) THEN
  MLDSA_ACC_EXPAND_STORES_TAC THEN
  MLDSA_ACC_TIME_TAC "stepping";;
