(* The offset `n` in the conjunct `read RIP s = word (pc + n)`, or 0 for
   `word pc`, of the precondition or postcondition `cond`. *)
let rind_axiom_rip cond =
  let _, body = dest_abs cond in
  let is_rip c =
    try (match lhs c with
         | Comb(Comb(Const("read", _), Const("RIP", _)), _) -> true
         | _ -> false)
    with Failure _ -> false in
  match filter is_rip (conjuncts body) with
  | [c] -> let a = rand (rhs c) in
           if is_var a then 0 else Num.int_of_num (dest_numeral (rand a))
  | _ -> failwith "rind_axiom_rip";;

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
   before and after the range of its core theorem `core`. *)
let rind_axiom_outside name tmc core =
  let body = snd (strip_forall (concl core)) in
  let body = if is_imp body then snd (dest_imp body) else body in
  let ens = snd (strip_comb body) in
  let pre = el 1 ens and post = el 2 ens in
  let start = rind_axiom_rip pre and stop = rind_axiom_rip post in
  let bytes = rhs (snd (strip_forall (concl tmc))) in
  let prologue, _ = rind_axiom_split start bytes in
  let _, tail = rind_axiom_split stop bytes in
  let epilogue = dest_list tail in
  let insn (off, len, inst) =
    "[" ^ string_of_int off ^ "," ^ string_of_int len ^ "," ^ rind_axiom_term inst ^ "]" in
  rind_axiom_emit "outside" name
    ("\"start\":" ^ string_of_int start ^ ",\"stop\":" ^ string_of_int stop ^
     ",\"prologue\":[" ^ String.concat "," (map insn (rind_axiom_decode 0 prologue)) ^
     "],\"epilogue\":[" ^ String.concat "," (map insn (rind_axiom_decode stop epilogue)) ^ "]");;
