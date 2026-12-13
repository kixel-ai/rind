(* This driver loads the pinned upstream checkout, including its decoder. *)
loadt "x86/proofs/base.ml";;

let flag_registers = [`CF`; `ZF`; `SF`; `OF`];;
let gpr_registers =
  [`RAX`; `RCX`; `RDX`; `RBX`; `RSP`; `RBP`; `RSI`; `RDI`;
   `R8`; `R9`; `R10`; `R11`; `R12`; `R13`; `R14`; `R15`];;

let flag_bool bits i = if bits land (1 lsl i) <> 0 then `T` else `F`;;
let flag_words s = map num_of_string (String.split_on_char ' ' s);;
let flag_reads regs = map (fun r ->
  mk_comb(mk_icomb(`read:(x86state,A)component->x86state->A`,r),`s:x86state`))
  regs;;

(* The upstream stepping tactic names fresh undefined results this way. *)
let flag_undefined t =
  let t = if is_neg t then rand t else t in
  is_var t && String.starts_with ~prefix:"undefined_" (fst(dest_var t));;

let flag_case allow line =
  match String.split_on_char '\t' line with
  | [name;width;bytes;input;flags;output;mask;values] ->
    let bytes = flag_words bytes and mask = int_of_string mask in
    let code = mk_flist (map (curry mk_comb `word:num->byte` o mk_numeral) bytes) in
    let execth = X86_MK_EXEC_RULE(REFL code) in
    let decoded = filter option_is_some (Array.to_list (snd execth)) in
    let instr = match decoded with
      | [Some th] -> snd(dest_pair(rand(rand(snd(strip_forall(concl th))))))
      | _ -> failwith "expected exactly one decoded instruction" in
    (* The decoder lowers two-operand IMUL to IMUL3 with the destination
       repeated as a source, and calls the STC constructor STCF. *)
    let expected = match name with "IMUL" -> "IMUL3" | "STC" -> "STCF" | _ -> name in
    if fst(dest_const(fst(strip_comb instr))) <> expected then
      failwith ("decoded as " ^ string_of_term instr);
    let gprs = flag_reads gpr_registers and flags_read = flag_reads flag_registers in
    let reg_eqs values = map2 (fun read n ->
      mk_eq(read,mk_comb(`word:num->int64`,mk_numeral n))) gprs (flag_words values) in
    let flag_eqs bits = mapi (fun i read ->
      mk_eq(read,flag_bool (int_of_string bits) i)) flags_read in
    let goal = vsubst
      [mk_abs(`s:x86state`,list_mk_conj(reg_eqs input @ flag_eqs flags)),
         `input:x86state->bool`;
       mk_abs(`s:x86state`,mk_flist (vsubst [mk_small_numeral(length bytes),`len:num`]
                   `read RIP s = word(pc + len)` :: reg_eqs output @ flag_eqs values)),
         `output:x86state->bool list`;
       code,`code:byte list`]
      `ensures x86
          (\s. bytes_loaded s (word pc) code /\ read RIP s = word pc /\ input s)
          (\s. observe ((output:x86state->bool list) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RBX; RSP; RBP; RSI; RDI;
                       R8; R9; R10; R11; R12; R13; R14; R15] ,,
           MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events])` in
    (* The uninterpreted observer keeps each simplified equality in its
       own list slot, including T and F. Undefined flags stay symbolic. *)
    let _,goals,_ =
      (CONV_TAC (DEPTH_CONV BETA_CONV) THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC execth [1] THEN
       ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
       CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]) ([],goal) in
    let results = match goals with
      | [_,Comb(obs,results)] when obs = `observe:bool list->bool` -> dest_list results
      | _ -> List.iter (fun (_,g) -> print_endline (string_of_term g)) goals;
             failwith "execution did not finish" in
    let regs,flags = chop_list (1 + length gprs) results in
    List.iter2 (fun r result ->
      if result <> `T` then failwith ("register " ^ string_of_term r ^
        " residue: " ^ string_of_term result)) (`RIP` :: gpr_registers) regs;
    List.iteri (fun i result ->
      if mask land (1 lsl i) <> 0 && result <> `T` then begin
        let flag = string_of_term (List.nth flag_registers i) in
        let kind =
          if result = `F` then "value"
          else if flag_undefined result then "undefined"
          else failwith ("unresolved " ^ flag ^ ": " ^ string_of_term result) in
        let key = String.concat "\t" [name;width;flag;kind] in
        if List.mem key allow then print_endline ("Allowed mismatch\t" ^ key)
        else failwith (flag ^ " " ^ kind ^ " residue: " ^ string_of_term result)
      end) flags
  | _ -> failwith "invalid fixture row";;

let flag_read_lines path =
  let file = open_in path in
  Fun.protect ~finally:(fun () -> close_in file) (fun () ->
    let rec loop acc =
      match input_line file with line -> loop (line::acc) | exception End_of_file -> rev acc in
    loop []);;

let () =
  let fixture,allow = match Array.to_list Sys.argv with
    | [_;fixture;allow] -> fixture,allow
    | _ -> failwith "expected fixture shard and allowlist" in
  let allow = map (fun line -> match String.split_on_char '\t' line with
      | [name;width;flag;kind;reason;source] when reason <> "" && source <> "" ->
        String.concat "\t" [name;width;flag;kind]
      | _ -> failwith "invalid allowlist row") (flag_read_lines allow) in
  let lines = flag_read_lines fixture in
  List.iteri (fun i line ->
    try flag_case allow line with Failure reason ->
      failwith (Printf.sprintf "case %d: %s: %s" (i+1) reason line)) lines;
  Printf.printf "Finished HOL flag comparison: %d cases\n%!" (length lines);;
