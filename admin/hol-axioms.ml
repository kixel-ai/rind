(* Loaded by the program `admin/hol-axioms program` writes, after the target's
   `proofs/base.ml` and before the proofs whose theorems Lean axioms cite. It
   replaces `prove` with a stub that admits its goal, so loading a proof file
   parses and type-checks every statement as the real proof does, without
   running its tactics. The output is only statements: whether each is proven
   stays with the proof's own check (upstream's published proof, or `admin/prove
   hol-light` for rind's own). Nothing the program prints is ever a theorem
   rind relies on as proven by this run.

   `rind_axiom_outside` prints the x86 instructions outside a core theorem's
   range, whose register writes the generator checks. *)

loadt "hol-axioms-print.ml";;
let prove (tm, (_ : tactic)) = new_axiom tm;;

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
