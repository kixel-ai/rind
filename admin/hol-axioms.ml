(* Loaded by the program `admin/hol-axioms program` writes, after the target's
   `proofs/base.ml` and before the proofs whose theorems Lean axioms cite. It
   replaces `prove` with a stub that admits its goal, so loading a proof file
   parses and type-checks every statement as the real proof does, without
   running its tactics. The output is only statements: whether each is proven
   stays with the proof's own check (upstream's published proof, or `admin/prove
   hol-light` for rind's own). Nothing the program prints is ever a theorem
   rind relies on as proven by this run.

   `rind_axiom_theorem` prints a theorem's conclusion as JSON, fully
   parenthesized and with every type, its frame's ABI abbreviations expanded
   by rewriting with their definitions. `rind_axiom_definition` prints a
   constant's definition alike, and `rind_axiom_outside` the instructions of a
   trimmed routine outside its core theorem's range, which
   `admin/hol-axioms` checks write only what the prologue and epilogue may. *)

let prove (tm, (_ : tactic)) = new_axiom tm;;

let rind_axiom_out = open_out "statements.json";;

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

(* `the_definitions` holds the equations `new_definition` and `define` return,
   which for `define` differ from the kernel's: there the constant is the
   choice `new_specification` makes, whose equation `define` then proves.
   Several may define one constant, which HOL Light accepts only where they
   agree, so a numeral any of them gives is the constant's value. *)
let rind_axiom_definition name =
  let is_def th =
    try let l = fst (dest_eq (snd (strip_forall (concl th)))) in
        fst (dest_const (repeat rator l)) = name
    with Failure _ -> false in
  let cs = setify (map concl (filter is_def (!the_definitions))) in
  let numerals = filter (fun c -> is_numeral (rhs c)) cs in
  let values = setify (map (fun c -> string_of_num (dest_numeral (rhs c))) numerals) in
  match cs, values with
  | [c], _ | c :: _, [_] ->
      let c = if values = [] then c else hd numerals in
      rind_axiom_emit "definition" name ("\"concl\":" ^ rind_axiom_term c)
  | _ -> failwith ("no single definition of " ^ name ^ ": " ^ String.concat "; " (map string_of_term cs));;

(* The offsets `n` of the conjunct `read RIP s = word (pc + n)`, 0 for
   `word pc`, or of each disjunct of a conjunct that is a disjunction of them,
   of the precondition or postcondition `cond`, about the trimmed routine of
   `len` bytes: `n` is a numeral, `LENGTH tmc`, or `LENGTH (BUTLAST tmc)`. *)
let rind_axiom_rips len cond =
  let _, body = dest_abs cond in
  let offset t =
    if is_numeral t then Num.int_of_num (dest_numeral t) else
    match t with
    | Comb(Const("LENGTH", _), Comb(Const("BUTLAST", _), _)) -> len - 1
    | Comb(Const("LENGTH", _), _) -> len
    | _ -> failwith ("rind_axiom_rips: " ^ string_of_term t) in
  let rip c =
    try (match lhs c with
         | Comb(Comb(Const("read", _), Const("RIP", _)), _) ->
             let a = rand (rhs c) in Some (if is_var a then 0 else offset (rand a))
         | _ -> None)
    with Failure _ -> None in
  let rips c =
    let ds = map rip (disjuncts c) in
    if exists (fun d -> d = None) ds then None else Some (map (function Some n -> n | None -> 0) ds) in
  match mapfilter (fun c -> match rips c with Some ns -> ns | None -> failwith "") (conjuncts body) with
  | [ns] -> ns
  | _ -> failwith "rind_axiom_rips";;

(* The byte list `tm` split after its first `n` bytes, the first part as a
   list of concrete bytes, which fails on a relocated field among them. *)
let rec rind_axiom_split n tm =
  if n = 0 then [], tm else
  match tm with
  | Comb(Comb(Const("CONS", _), b), l) ->
      let bs, rest = rind_axiom_split (n - 1) l in b :: bs, rest
  | _ -> failwith "rind_axiom_split: a relocated field or the end";;

(* The instructions of the concrete byte list `bytes`, each with its offset
   from `off` and its length. *)
let rind_axiom_decode off bytes =
  let rec go off = function
    | [] -> []
    | (len, inst) :: rest -> (off, len, inst) :: go (off + len) rest in
  go off (decode_all (mk_list (bytes, `:byte`)));;

(* The instructions of the trimmed routine `tmc` (the theorem defining it)
   before the range of its core theorem `core`, and after each of its exits:
   `admin/hol-axioms` reads each exit's up to its first `ret`. *)
let rind_axiom_outside name tmc core =
  let body = snd (strip_forall (concl core)) in
  let body = if is_imp body then snd (dest_imp body) else body in
  let ens = snd (strip_comb body) in
  let pre = el 1 ens and post = el 2 ens in
  let bytes = rhs (snd (strip_forall (concl tmc))) in
  let len = length (dest_list bytes) in
  let start = match rind_axiom_rips len pre with [n] -> n | _ -> failwith "rind_axiom_outside: two entries" in
  let stops = rind_axiom_rips len post in
  let prologue, _ = rind_axiom_split start bytes in
  let insn (off, len, inst) =
    "[" ^ string_of_int off ^ "," ^ string_of_int len ^ "," ^ rind_axiom_term inst ^ "]" in
  let epilogue stop =
    let _, tail = rind_axiom_split stop bytes in
    "[" ^ String.concat "," (map insn (rind_axiom_decode stop (dest_list tail))) ^ "]" in
  rind_axiom_emit "outside" name
    ("\"start\":" ^ string_of_int start ^
     ",\"stops\":[" ^ String.concat "," (map string_of_int stops) ^ "]" ^
     ",\"prologue\":[" ^ String.concat "," (map insn (rind_axiom_decode 0 prologue)) ^
     "],\"epilogues\":[" ^ String.concat "," (map epilogue stops) ^ "]");;
