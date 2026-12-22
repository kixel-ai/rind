"""Lean text for a block lemma: the symbolic run's results as `E` terms.

A block lemma (`<name>_bv`) states what one straight-line block of
`rsaz_1024_sqr_avx2` leaves: each stored vector's lanes, in store order,
and each named register lane or general-purpose register, as `E.bv` of
the term the emulator computed. `simp` runs the block with the lemmas in
`SIMP` and checks each by `rfl`.
"""

from sqrsym import lean

SIMP = """execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32, execAlu32,
      VG.X86_64.State.setReg32, Rind.X86_64.RsazSqr.m, Rind.X86_64.RsazSqr.vop,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, off_off,
      BitVec.reduceOfNat, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, load64_of, load256_of, store256W_of, reduceCtorEq, ↓reduceIte,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, List.map_nil, List.append_nil,
      gpr_setV, mem_setV, xmm_setV, ymmHi_setV_256, ymmHi_setV_128, xmm_setReg, ymmHi_setReg, xmm_setFlags',
      ymmHi_setFlags, xmm_arithFlags, ymmHi_arithFlags, gpr_storeW, mem_storeW, xmm_storeW, ymmHi_storeW,
      VOp.exec, XBinOp.eval, VBinOp.sse, psrlq29', VG.X86_64.State.lane, VG.X86_64.State.ymm, qword, dword,
      ext_lo, ext_hi, ext_lo32, ext_hi32, dword_app0, dword_app2, q256_0, q256_1, q256_2, q256_3, permQwords_93,
      ext4_lo, ext4_hi, readW_lane0, readW_lane1, readW128_words, rd_apart, rd_sep,
      BitVec.ofInt_mul, BitVec.ofInt_toInt, and_app128, xor_app128, xor_self64, lo32_fold, blend3, blend3_hi,
      qOf_fold, bcast_qOf, setWidth_lit, Nat.reduceLeDiff, and_self, and_true, true_and"""

PROJ = """VG.X86_64.State.ymm, q256_0, q256_1, q256_2, q256_3, xmm_setV, ymmHi_setV_256, ymmHi_setV_128, xmm_setReg,
      ymmHi_setReg, xmm_setFlags', ymmHi_setFlags, xmm_arithFlags, ymmHi_arithFlags, gpr_setV, gpr_setReg,
      gpr_setFlags, gpr_arithFlags, mem_setV, mem_setReg, mem_setFlags, mem_arithFlags, rd_setV, rd_setReg,
      rd_setFlags, rd_arithFlags, wr_setV, wr_setReg, wr_setFlags, wr_arithFlags, gpr_storeW, mem_storeW, xmm_storeW,
      ymmHi_storeW, rd_storeW, wr_storeW, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd, q256_z0, q256_z1,
      q256_z2, q256_z3, zf_setReg, zf_setV, zf_storeW, zf_setFlags, zf_arithFlags"""


def addr(base, off):
    return f"{base} + {off}#64"


def bv(e):
    return f"E.bv {lean(e)}"


def lane_fact(reg, i, e):
    return f"qword256 (s'.vg.ymm .{reg}) {i} = {bv(e)}"


def mem_chain(stores):
    """The nested stores, the first innermost, as `simp` leaves them."""
    m = "s.vg.mem"
    for (base, off), lanes in stores:
        m = f"({m}.writeW ({addr(base, off)}) (v4 ({bv(lanes[0])}) ({bv(lanes[1])}) ({bv(lanes[2])}) ({bv(lanes[3])})))"
    return m


def disch(names):
    """The side conditions' discharger: regions and separations by the hypotheses naming them."""
    # `apply` first, so a hypothesis whose bases do not match fails before
    # its bounds' `decide` runs (which would log an error, not backtrack).
    alts = ["assumption", "decide", "(apply sep_same <;> decide)"] + [f"(apply {n} <;> decide)" for n in names]
    body = "\n    | ".join(alts)
    return f"""((try simp only [wr_setReg, rd_setReg, wr_setMem, rd_setMem, wr_arithFlags, rd_arithFlags, wr_setFlags,
    rd_setFlags, rd_setV, wr_setV, rd_storeW, wr_storeW]) <;>
    no_recover first
    | {body})"""


# The run leaves its trace as appended singleton maps; `rfl` against the list is far slower.
TRACE = "simp only [{}, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.singleton_append, List.append_assoc]"


def leaks(trace):
    """The run's trace: one address per memory operand, in instruction order."""
    return "[" + ", ".join(f".addr ({addr(b, o)})" for b, o in trace) + "]"


def trace_def(name, args, what, trace):
    return f"""/-- The trace of {what}: its addresses alone. -/
def {name} {args} : List Leak :=
  {leaks(trace)}

"""


def theorem(name, code, args, hyps, rewrites, disch_names, facts, frame_regs, keep, heartbeats=40000000, alts=(), unfold=None, lemmas="", sep=True, trace=None):
    """`name`: ∃ s' t, the block's run, and each fact, proved by `simp` and `rfl`.

    `unfold` names what `simp` unfolds to reach the instructions, when `code` is not a constant;
    `lemmas` adds to the run's simp set; `sep=False` drops `rd_sep` from it. `trace`, a Lean term,
    states the run's trace in place of `t`.
    """
    allf = facts + [f"(∀ r, r ∉ [{', '.join('.' + r for r in frame_regs)}] → s'.vg.gpr r = s.vg.gpr r)"] + keep
    conj = " ∧\n      ".join(allf)
    hyp = "\n    ".join(hyps)
    rw = ", ".join(rewrites)
    extra = "".join(f"\n      | {a}" for a in alts)
    return f"""set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option maxHeartbeats {heartbeats} in
set_option maxRecDepth 200000 in
theorem {name} {args}
    {hyp} :
    {"∃ s' t" if trace is None else "∃ s'"}, execBlock I {code} s = some (s', {trace or "t"}) ∧
      {conj} := by
  apply {"ex_of_eq'" if trace is None else "ex_of_eq"}
  · rw [execBlock_acc]
    simp (config := {{ maxSteps := 40000000 }}) (disch := {disch(disch_names)}) only [{unfold or code}, {rw}, {lemmas}{SIMP if sep else SIMP.replace(' rd_sep,', '')}]
    rfl{"" if trace is None else chr(10) + "  · " + TRACE.format(trace.split()[0])}
  · simp only [{PROJ}, {rw}]
    refine ⟨{", ".join(["?_"] * len(allf))}⟩
    all_goals first
      | trivial
      | rfl{extra}
      | (intro r hr
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [hr])
"""
