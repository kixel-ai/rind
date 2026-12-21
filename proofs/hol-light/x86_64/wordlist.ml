(* SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0 *)

needs "x86/proofs/base.ml";;

(* Package the reads of a fixed-size array as one word list. Prove both
   forms, since the reads can end a predicate or have more facts after
   them. The individual addresses come from WORDLIST_FROM_MEMORY_CONV. *)
let RIND_WORDLIST_RULE tm =
  let words = WORDLIST_FROM_MEMORY_CONV tm in
  let reads,ty = dest_list (rhs(concl words)),hd(snd(dest_type(type_of tm))) in
  let xs = map (fun i -> mk_var("x" ^ string_of_int i,ty)) (0--(length reads - 1)) in
  let eq = mk_eq(tm,mk_list(xs,ty))
  and facts = map2 (fun r x -> mk_eq(r,x)) reads xs in
  let pack = prove(mk_iff(list_mk_conj facts,eq),
    REWRITE_TAC[words; CONS_11]) in
  let rest = prove(mk_iff(list_mk_conj(facts @ [`p:bool`]),mk_conj(eq,`p:bool`)),
    REWRITE_TAC[words; CONS_11; CONJ_ASSOC]) in
  fun th -> PURE_REWRITE_RULE[pack;rest] (CONV_RULE (TOP_DEPTH_CONV let_CONV) th);;
