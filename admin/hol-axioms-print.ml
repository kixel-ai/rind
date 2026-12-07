(* Prints the checked theorem's conclusion as typed JSON, with the frame's
   ABI abbreviations expanded. This file does not change how goals are proved. *)

let rind_axiom_out = open_out rind_axiom_file;;

let rind_axiom_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c ->
    match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 || Char.code c > 126 ->
        Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"';
  Buffer.contents b;;

let rec rind_axiom_type ty =
  if is_vartype ty then "[\"U\"," ^ rind_axiom_string (dest_vartype ty) ^ "]" else
  let name, args = dest_type ty in
  "[\"T\"," ^ rind_axiom_string name ^ ",[" ^
  String.concat "," (map rind_axiom_type args) ^ "]]";;

(* Numerals print as their value; everything else as its constructor. *)
let rec rind_axiom_term tm =
  if is_numeral tm then
    "[\"N\"," ^ rind_axiom_string (string_of_num (dest_numeral tm)) ^ "]"
  else match tm with
  | Var(n, ty) -> "[\"V\"," ^ rind_axiom_string n ^ "," ^ rind_axiom_type ty ^ "]"
  | Const(n, ty) -> "[\"C\"," ^ rind_axiom_string n ^ "," ^ rind_axiom_type ty ^ "]"
  | Comb(f, x) -> "[\"A\"," ^ rind_axiom_term f ^ "," ^ rind_axiom_term x ^ "]"
  | Abs(v, b) -> "[\"L\"," ^ rind_axiom_term v ^ "," ^ rind_axiom_term b ^ "]";;

let rind_axiom_emit kind name body =
  output_string rind_axiom_out
    ("{\"kind\":" ^ rind_axiom_string kind ^ ",\"name\":" ^ rind_axiom_string name ^
     "," ^ body ^ "}\n");
  flush rind_axiom_out;;

(* The frame abbreviations a subroutine theorem uses, rewritten to the lists
   their definitions give, so the frame check sees each register by name. *)
let rind_axiom_expand =
  PURE_REWRITE_RULE [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS];;

let rind_axiom_theorem name th =
  if hyp th <> [] then failwith (name ^ " has hypotheses") else
  rind_axiom_emit "theorem" name
    ("\"concl\":" ^ rind_axiom_term (concl (rind_axiom_expand th)));;

let rind_axiom_definition name =
  let is_def th =
    try let l = fst (dest_eq (snd (strip_forall (concl th)))) in
        fst (dest_const (repeat rator l)) = name
    with Failure _ -> false in
  match filter is_def (definitions ()) with
  | [th] -> rind_axiom_emit "definition" name ("\"concl\":" ^ rind_axiom_term (concl th))
  | _ -> failwith ("no single definition of " ^ name);;
