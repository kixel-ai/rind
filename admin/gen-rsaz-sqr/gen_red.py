"""The reduction's lemmas: `reduceHead`, one `reduceBody` iteration, and the tail's high-half adds.

The body's leaves take their bounds from a function `b` of the leaf's
index (`body_leaf`), which `E.bv` and `E.nat` ignore: one block lemma and
one value identity serve all nine iterations, each with its own bounds.
"""

from gen_sqr import FTR, HDR, L, read_hyp
from leanbv import bv, lane_fact, leaks, mem_chain, theorem, trace_def
from sqrsym import St, block, lean, step

K = "s.vg.gpr .rcx"
MASK = 2**29 - 1


def n_reader(base, off, fb=None):
    if base == "N":
        assert off % 8 == 0 and 0 <= off < 320, off
        return L(f"nw {off}", MASK if off < 288 else 0)
    if base == "F" and fb is not None:
        assert off % 8 == 0, off
        return L(f"fw {off}", fb(off))
    raise Exception((base, off))


def run(name, s, upto=None):
    stores = []
    for ins in block(name)[:upto]:
        step(s, ins)
        if "Store" in ins:
            a = s.trace[-1]
            stores.append((a, [s.mem[(a[0], a[1] + 8 * i)] for i in range(4)]))
    return stores


def head_state(fb=lambda off: 0):
    s = St(lambda a: n_reader(*a, fb=fb))
    s.g["rsp"] = ("ptr", "F", 0)
    s.g["r13"] = ("ptr", "N", 128)
    for r in range(16):
        s.v[f"xmm{r}"] = [L(f"Y .xmm{r} {i}", 0) for i in range(4)]
    stores = run("reduceHead", s)
    return s, stores


def body_leaf(name):
    """A body input's index into the bound function: lanes of `ymm1`..`ymm8`, the pending digit, `r10`..`r12`, the modulus."""
    if name.startswith("nw "):
        return 36 + int(name[3:]) // 8
    if name == "Y .xmm12 0":
        return 32
    if name.startswith("s.vg.gpr .r1"):
        return 33 + int(name[-1])
    r, i = name[len("Y .xmm") :].split()
    assert 1 <= int(r) <= 8, name
    return 4 * (int(r) - 1) + int(i)


def body_state(bf=lambda i: f"(b {i})"):
    """One iteration from leaves bounded by `bf` of their index."""

    def reader(a):
        base, off = a
        assert base == "N" and off % 8 == 0 and 0 <= off < 320, a
        n = f"nw {off}"
        return L(n, bf(body_leaf(n)))

    s = St(reader)
    s.g["rsp"] = ("ptr", "F", 0)
    s.g["r13"] = ("ptr", "N", 128)
    for r in ("r10", "r11", "r12"):
        n = f"s.vg.gpr .{r}"
        s.g[r] = L(n, bf(body_leaf(n)))
    s.g["rax"] = ("q", s.g["r10"], K)
    s.g["r14"] = ("count", 9)
    for r in range(16):
        s.v[f"xmm{r}"] = [L(f"Y .xmm{r} {i}", bf(body_leaf(f"Y .xmm{r} {i}")) if 1 <= r <= 8 else "0") for i in range(4)]
    s.v["xmm12"] = [L("Y .xmm12 0", bf(32))] * 4
    digits = []
    stores = []
    for ins in block("reduceBody"):
        step(s, ins)
        if "Store" in ins:
            a = s.trace[-1]
            stores.append((a, [s.mem[(a[0], a[1] + 8 * i)] for i in range(4)]))
        if ".alu32 .and" in ins:
            digits.append(s.g["rax"])
    return s, stores, digits


def tail_state(bounds=None, fb=lambda off: 0):
    b = bounds or {}
    s = St(lambda a: n_reader(*a, fb=fb))
    s.g["rsp"] = ("ptr", "F", 0)
    s.g["rbx"] = ("ptr", "F", 192)
    for r in range(16):
        s.v[f"xmm{r}"] = [L(f"Y .xmm{r} {i}", b.get((r, i), 0)) for i in range(4)]
    run("reduceTail", s, 12)
    return s


COMMON = "(s : S) (F N : Addr) (Y : XReg → Nat → BitVec 64)"
LANES = "(hy : ∀ r, s.vg.xmm r = Y r 1 ++ Y r 0) (hh : ∀ r, s.vg.ymmHi r = Y r 3 ++ Y r 2)"
KEEP15 = ["s'.vg.xmm .xmm15 = s.vg.xmm .xmm15", "s'.vg.ymmHi .xmm15 = s.vg.ymmHi .xmm15"]
KEEP = ["s'.vg.rd = s.vg.rd", "s'.vg.wr = s.vg.wr", "s'.lo = s.lo"]


def regions(base, length, name, write=False):
    out = [
        f"(r{name} : ∀ c, c + 32 ≤ {length} → InRegions (s.vg.rd ++ s.vg.wr) ({base} + BitVec.ofNat 64 c) 32)",
        f"(r{name}8 : ∀ c, c + 8 ≤ {length} → InRegions (s.vg.rd ++ s.vg.wr) ({base} + BitVec.ofNat 64 c) 8)",
    ]
    if write:
        out.append(f"(w{name} : ∀ c, c + 32 ≤ {length} → InRegions s.vg.wr ({base} + BitVec.ofNat 64 c) 32)")
    return out


def head():
    """`reduceHead`: carry columns 32 to 43 once, load the low columns, and start column 0's digit.

    The columns' leaves carry the bounds the four passes leave (`colBound 4`).
    """
    from gen_steps import col_bounds

    cb = col_bounds()[4]
    s, stores = head_state(fb=lambda off: cb[off // 8])
    assert [a for a, _ in stores] == [("F", 288), ("F", 320)], stores
    facts = [f"s'.vg.mem = {mem_chain(stores)}"]
    for r in list(range(1, 9)) + [12]:
        facts += [lane_fact(f"xmm{r}", i, s.v[f"xmm{r}"][i]) for i in range(4)]
    for r in ("rax", "r10", "r11", "r12"):
        facts.append(f"s'.vg.gpr .{r} = {bv(s.g[r])}")
    facts += ["s'.vg.gpr .rbx = F + 192#64", "s'.vg.gpr .r14 = 9#64"]
    hyps = [
        "(hrsp : s.vg.gpr .rsp = F + 0#64) (hr13 : s.vg.gpr .r13 = N + 128#64)",
        LANES,
        " ".join(f"(h15_{i} : Y .xmm15 {i} = 0x1fffffff#64)" for i in range(4)),
        read_hyp("F", 352, "F", "fw"),
        read_hyp("N", 320, "N", "nw"),
        *regions("F", 352, "F", write=True),
        *regions("N", 320, "N"),
        "(sFN : Apart32 F N 352 320)",
    ]
    return trace_def("headTr", "(F N : Addr)", "`reduceHead`", s.trace) + theorem(
        "rhead_bv",
        "Rind.X86_64.RsazSqr.reduceHead",
        COMMON + " (fw nw : Nat → BitVec 64)",
        hyps,
        ["hrsp", "hr13", "hy", "hh", "hF", "hN"] + [f"h15_{i}" for i in range(4)],
        ["rF", "rF8", "wF", "rN", "rN8", "sFN"],
        facts,
        ["rax", "rbx", "rdx", "r9", "r10", "r11", "r12", "r14"],
        KEEP15 + KEEP,
        trace="headTr F N",
    )


BODY_HYPS = [
    "(hrsp : s.vg.gpr .rsp = F + 0#64) (hr13 : s.vg.gpr .r13 = N + 128#64)",
    "(hrax : s.vg.gpr .rax = qOf (s.vg.gpr .r10) (s.vg.gpr .rcx))",
    LANES,
    " ".join(f"(h12_{i} : Y .xmm12 {i} = Y .xmm12 0)" for i in (1, 2, 3)),
    read_hyp("N", 320, "N", "nw"),
    *regions("N", 320, "N"),
    "(rF8 : ∀ c, c + 8 ≤ 32 → InRegions (s.vg.rd ++ s.vg.wr) (F + BitVec.ofNat 64 c) 8)",
    "(wF : ∀ c, c + 32 ≤ 32 → InRegions s.vg.wr (F + BitVec.ofNat 64 c) 32)",
    "(sFN : Apart32 F N 32 320)",
    "(c : Nat) (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc9 : c ≤ 9)",
]

def replace(e, old, new):
    if e == old:
        return new
    if isinstance(e, tuple) and e[0] in ("add", "mul", "mul32", "shr", "mask"):
        return (e[0], *[replace(x, old, new) for x in e[1:]])
    if isinstance(e, tuple) and e[0] == "q":
        return ("q", replace(e[1], old, new), e[2])
    return e


CAP = 76  # the bound index of column (c0 + 3)'s final sum


def body_outputs(bf=lambda i: f"(b {i})"):
    """The iteration's outputs in `bodyE`'s order: the window, `ymm13`, `xmm9`'s carry, the pending digit, `r10` to `r12`, `rax`.

    Column (c0 + 3)'s final sum `S`, before its carry, becomes a leaf `E.bv S` bounded by `b 76`: the
    interval bound of iteration 7's (column 31's) overshoots `2^64`, which `column31_lt` refutes.
    Returns the outputs, the raw outputs, the digits and `S`.
    """
    s, stores, digits = body_state(bf)
    assert [a for a, _ in stores] == [("F", 0)], stores
    assert stores[0][1] == s.v["xmm13"], "the store is ymm13"
    raw = [s.v[f"xmm{c // 4 + 1}"][c % 4] for c in range(32)]
    raw += s.v["xmm13"] + [s.v["xmm9"][0], s.v["xmm12"][0], s.g["r10"], s.g["r11"], s.g["r12"], s.g["rax"]]
    assert all(e == s.v["xmm12"][0] for e in s.v["xmm12"]), "a broadcast digit"
    d3 = digits[1]
    S = None
    for e in raw:
        S = S or find(e, lambda n: n[0] == "add" and n[2][0] == "mul" and n[2][1] == d3 and n[1] == d3[1], [None])[-1]
    assert S is not None
    leaf = ("leaf", f"E.bv (capE Y nw {ARGS_S} b)", bf(CAP))
    return s, [replace(e, S, leaf) for e in raw], raw, digits, S


ARGS_S = "(s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.gpr .rcx)"


def body_def():
    """`bodyE`: the iteration's output terms, by index, over its inputs."""
    _, outs, _, _, S = body_outputs()
    X3 = S[1]
    assert S[0] == "add" and S[2] == ("mul", ("q", X3, K), ("leaf", "nw 0", "(b 36)")), "the column plus its digit's product"
    st = lean(X3)
    for a, b in GENERIC:
        st = st.replace(a, b)
    cases = []
    for o, e in enumerate(outs):
        t = lean(e)
        for a, b in GENERIC:
            t = t.replace(a, b)
        cases.append(f"  | {o} => {t}")
    return f"""set_option linter.unusedVariables false in
/-- Column (c0 + 3) before its digit's product. It reads no window lane, but takes `bodyE`'s arguments. -/
def capX (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat) : E :=
  {st}

/-- Column (c0 + 3)'s final sum, before its carry: `bodyE` holds it as a leaf, bounded by `b 76`. -/
def capE (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat) : E :=
  .add (capX Y nw x10 x11 x12 k b) (.mul (.q (capX Y nw x10 x11 x12 k b) k) (.leaf (nw 0) (b 36)))

/-- One iteration's outputs as terms over its inputs, indexed as `vform` reads them:
the window's lanes, `ymm13`, `xmm9`'s carry, the next pending digit, `r10` to `r12`, `rax`. -/
def bodyE (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat) : Nat → E
{chr(10).join(cases)}
  | _ => .leaf 0 0

"""


def out_ref(o):
    return f"E.bv (bodyE Y nw {ARGS_S} b {o})"


def body():
    """`reduceBody`: four more digits, each times the modulus, added to the window, which moves up four columns."""
    s, outs, _, _, _ = body_outputs()
    v13 = ", ".join(f"({out_ref(32 + i)})" for i in range(4))
    facts = [f"s'.vg.mem = s.vg.mem.writeW (F + 0#64) (v4 {v13.replace(', ', ' ')})"]
    facts += [f"qword256 (s'.vg.ymm .xmm{c // 4 + 1}) {c % 4} = {out_ref(c)}" for c in range(32)]
    facts += [f"qword256 (s'.vg.ymm .xmm13) {i} = {out_ref(32 + i)}" for i in range(4)]
    facts += [f"qword256 (s'.vg.ymm .xmm9) 0 = {out_ref(36)}"]
    assert s.v["xmm9"][1:] == [("leaf", "0", 0)] * 3, "a zero-extended carry"
    facts += [f"qword256 (s'.vg.ymm .xmm9) {i} = 0#64" for i in (1, 2, 3)]
    facts += [f"qword256 (s'.vg.ymm .xmm12) {i} = {out_ref(37)}" for i in range(4)]
    for o, r in ((38, "r10"), (39, "r11"), (40, "r12"), (41, "rax")):
        facts.append(f"s'.vg.gpr .{r} = {out_ref(o)}")
    facts += ["s'.vg.gpr .r14 = BitVec.ofNat 64 (c - 1)", "s'.vg.zf = some (decide (c = 1))"]
    return body_def() + trace_def("bodyTr", "(F N : Addr)", "an iteration of `reduceBody`", s.trace) + theorem(
        "rbody_bv",
        "Rind.X86_64.RsazSqr.reduceBody",
        COMMON + " (nw : Nat → BitVec 64) (b : Nat → Nat)",
        BODY_HYPS,
        ["hrsp", "hr13", "hrax", "hy", "hh", "hN", "hr14"] + [f"h12_{i}" for i in (1, 2, 3)],
        ["rN", "rN8", "rF8", "wF", "sFN"],
        facts,
        ["rax", "rdx", "r9", "r10", "r11", "r12", "r14"],
        KEEP15 + KEEP,
        alts=[
            "exact dec_count c hc1 hc9",
            "rw [dec_zf c hc1 hc9]",
        ],
        lemmas="rd_own, v4, Nat.reduceSub, Nat.reduceDiv, sFN.rd, lea_index, ",
        sep=False,
        trace="bodyTr F N",
    )


def tail():
    """The tail's first twelve instructions: the high half of the square, added to the window."""
    s = tail_state()
    facts = [lane_fact(f"xmm{r}", i, s.v[f"xmm{r}"][i]) for r in range(10) for i in range(4)]
    facts.append("s'.vg.gpr .r12 = F + 448#64")
    hyps = [
        "(hrsp : s.vg.gpr .rsp = F + 0#64) (hrbx : s.vg.gpr .rbx = F + 192#64)",
        LANES,
        read_hyp("F", 576, "F", "fw"),
        *regions("F", 576, "F"),
    ]
    return trace_def("tailTr", "(F : Addr)", "the tail's high-half adds", s.trace) + theorem(
        "rtail_bv",
        "(Rind.X86_64.RsazSqr.reduceTail.take 12)",
        COMMON + " (fw : Nat → BitVec 64)",
        hyps,
        ["hrsp", "hrbx", "hy", "hh", "hF"],
        ["rF", "rF8"],
        facts,
        ["r12"],
        KEEP15 + ["s'.vg.mem = s.vg.mem"] + KEEP,
        unfold="Rind.X86_64.RsazSqr.reduceTail, List.take",
        trace="tailTr F",
    )



def find(e, pred, acc):
    if isinstance(e, tuple) and e[0] in ("add", "mul", "mul32", "shr", "mask", "q"):
        if pred(e) and e not in acc:
            acc.append(e)
        for x in e[1:]:
            find(x, pred, acc)
    return acc


GENERIC = [("(s.vg.gpr .r10)", "x10"), ("(s.vg.gpr .r11)", "x11"), ("(s.vg.gpr .r12)", "x12"), ("(s.vg.gpr .rcx)", "k")]


def g(e):
    """An output's `E.nat`, its leaves renamed to the identity's variables."""
    t = f"E.nat {lean(e)}"
    for a, b in GENERIC:
        t = t.replace(a, b)
    return t


def body_val():
    """The identity behind one iteration, over `bodyE`'s outputs (`vform`, `sform`)."""
    _, outs, raw, digits, S = body_outputs()
    d1 = ("q", L("s.vg.gpr .r10", "(b 33)"), K)
    order = [d1, digits[0], digits[1], raw[37]]
    assert digits[2] == raw[37] and digits[3] == raw[41], "digit order"
    monts = []
    for e in raw[:41]:
        find(
            e,
            lambda n: n[0] == "shr"
            and n[1][0] == "add"
            and n[1][2][0] == "mul"
            and n[1][2][1][0] == "q"
            and n[1][2][1][1] == n[1][1]
            and n[1][2][2][1] == "nw 0",
            monts,
        )
    assert sorted(order.index(m[1][2][1]) for m in monts) == [0, 1, 2, 3], "one carry per digit"
    monts.sort(key=lambda m: order.index(m[1][2][1]))
    zs = [c for c in range(36, 40) if any(f"(nw {8 * c})" in lean(e) for e in outs[:41])]
    zh = " ".join(f"(z{c} : nw {8 * c} = 0)" for c in zs)
    zn = ", ".join(f"z{c}" for c in zs)

    def gen(e):
        t = lean(e)
        for a, b in GENERIC:
            t = t.replace(a, b)
        return t

    hm = "\n".join(f"  have h{n + 1} := E.mont {gen(m[1][1])} k (nw 0) (b 36) hk" for n, m in enumerate(monts))
    de = [f"E.nat {gen(e)}" for e in order[:3]]
    D = f"{de[0]} + {de[1]} * 2 ^ 29 + {de[2]} * 2 ^ 58"
    hs = ", ".join(f"hout {o} (by decide)" for o in range(41))
    return f"""set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
set_option exponentiation.threshold 2000 in
/-- One iteration's arithmetic. Before it, the scalar form holds the reduced
value plus the pending digit's multiple of the modulus; after it, the
vector form four columns on, times `2^116`, is that plus three more
digits' multiples, and the next scalar form adds the next pending digit's. -/
theorem rbody_val (b : Nat → Nat) (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64)
    (hk : (k.toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0) {zh}
    (hS : (E.bv (capE Y nw x10 x11 x12 k b)).toNat = E.nat (capE Y nw x10 x11 x12 k b))
    (out : Nat → Nat) (hout : ∀ o, o < 41 → out o = E.nat (bodyE Y nw x10 x11 x12 k b o)) :
    (∃ D, D < 2 ^ 87 ∧ vform out * 2 ^ 116 =
      sform x10.toNat x11.toNat x12.toNat (fun c => (Y (vreg (c / 4 + 1)) (c % 4)).toNat) (Y .xmm12 0).toNat nw +
        limbs nw 36 * (2 ^ 29 * D)) ∧
    sform (out 38) (out 39) (out 40) out (out 37) nw = vform out + out 37 * limbs nw 36 := by
{hm}
  have e1 : {de[0]} < 2 ^ 29 := Nat.mod_lt _ (by norm_num)
  have e2 : {de[1]} < 2 ^ 29 := Nat.mod_lt _ (by norm_num)
  have e3 : {de[2]} < 2 ^ 29 := Nat.mod_lt _ (by norm_num)
  refine ⟨⟨{D}, by omega, ?_⟩, ?_⟩ <;>
  simp only [vform, sform, window, owed, Finset.sum_range_succ, Finset.sum_range_zero, limbs, vreg, Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.zero_add, {hs}] <;>
  simp only [bodyE, capE, capX, E.nat, {zn}, E.toNat_zero64] at h1 h2 h3 h4 hS ⊢ <;>
  simp only [hS]
  · linear_combination 2 ^ 29 * h1 + 2 ^ 58 * h2 + 2 ^ 87 * h3
  · linear_combination h4
"""


def body_ok():
    """`bodyE_ok`: every output's leaves within `b`, given its inputs are."""
    haves = []
    for c in range(32):
        haves.append(f"  have y{c} : (Y .xmm{c // 4 + 1} {c % 4}).toNat ≤ b {c} := hY {c} (by decide)")
    for c in range(40):
        haves.append(f"  have n{c} : (nw {8 * c}).toNat ≤ b {36 + c} := hN {c} (by decide)")
    names = ", ".join([f"y{c}" for c in range(32)] + [f"n{c}" for c in range(40)])
    return f"""set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Each output's leaves lie within `b` when the inputs do. -/
theorem bodyE_ok (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat)
    (hY : ∀ c, c < 32 → (Y (vreg (c / 4 + 1)) (c % 4)).toNat ≤ b c) (hp : (Y .xmm12 0).toNat ≤ b 32)
    (h10 : x10.toNat ≤ b 33) (h11 : x11.toNat ≤ b 34) (h12 : x12.toNat ≤ b 35)
    (hN : ∀ c, c < 40 → (nw (8 * c)).toNat ≤ b (36 + c)) (hc : 18446744073709551615 ≤ b 76) :
    ∀ o, o < 42 → E.ok (bodyE Y nw x10 x11 x12 k b o) := by
{chr(10).join(haves)}
  have cS : (E.bv (capE Y nw x10 x11 x12 k b)).toNat ≤ b 76 := by
    have := (E.bv (capE Y nw x10 x11 x12 k b)).isLt; omega
  intro o ho
  interval_cases o <;> simp only [bodyE, E.ok, {names}, cS, hp, h10, h11, h12, and_self, and_true, true_and]

/-- The capped sum's leaves lie within `b` when the inputs do. -/
theorem capE_ok (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat)
    (h10 : x10.toNat ≤ b 33) (h11 : x11.toNat ≤ b 34) (h12 : x12.toNat ≤ b 35)
    (hN : ∀ c, c < 40 → (nw (8 * c)).toNat ≤ b (36 + c)) : E.ok (capE Y nw x10 x11 x12 k b) := by
  have n0 : (nw 0).toNat ≤ b 36 := hN 0 (by decide)
  have n1 : (nw 8).toNat ≤ b 37 := hN 1 (by decide)
  have n2 : (nw 16).toNat ≤ b 38 := hN 2 (by decide)
  simp only [capE, capX, E.ok, n0, n1, n2, h10, h11, h12, and_self]

/-- An iteration's outputs over zero inputs: the same shape, so the same `fits` and `ub`, as over any. -/
abbrev bodyB (b : Nat → Nat) (o : Nat) : E := bodyE (fun _ _ => 0) (fun _ => 0) 0 0 0 0 b o

/-- The capped sum over zero inputs. -/
abbrev capB (b : Nat → Nat) : E := capE (fun _ _ => 0) (fun _ => 0) 0 0 0 0 b

set_option maxRecDepth 20000 in
theorem bodyE_shape (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat)
    (o : Nat) (ho : o < 42) : (bodyE Y nw x10 x11 x12 k b o).shape = (bodyB b o).shape := by
  interval_cases o <;> rfl

theorem capE_shape (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat) :
    (capE Y nw x10 x11 x12 k b).shape = (capB b).shape := rfl

theorem capX_shape (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (b : Nat → Nat) :
    (capX Y nw x10 x11 x12 k b).shape = (capX (fun _ _ => 0) (fun _ => 0) 0 0 0 0 b).shape := rfl

"""


def head_bounds():
    """Each iteration's input bounds (`rb j`, indexed as `body_leaf`): the head's outputs', then each iteration's.

    Every output fits; the capped sum fits except in iteration 7, where `column31_lt` bounds it.
    """
    from gen_steps import col_bounds
    from sqrsym import fits, ub

    cb = col_bounds()[4]
    s, stores = head_state(fb=lambda off: cb[off // 8])
    heads = [s.v[f"xmm{c // 4 + 1}"][c % 4] for c in range(32)] + [s.v["xmm12"][0], s.g["r10"], s.g["r11"], s.g["r12"]]
    assert all(fits(e) for e in heads + [s.g["rax"]] + [e for _, ls in stores for e in ls])
    rows = [[ub(e) for e in heads]]
    for j in range(9):
        t = rows[-1] + [MASK if c < 36 else 0 for c in range(40)] + [2**64 - 1]
        _, outs, _, _, S = body_outputs(bf=lambda i: t[i])
        assert all(fits(e) for e in outs), j
        assert fits(S) == (j != 7), j
        rows.append([ub(outs[o]) for o in range(32)] + [ub(outs[o]) for o in (37, 38, 39, 40)])
    return rows


def bounds_file():
    rows = ",\n  ".join("[" + ", ".join(str(b) for b in r) + "]" for r in head_bounds())
    return f"""/-- The inputs' bounds at each iteration's head (row `j`, from 0 to 9), indexed as `bodyE`'s leaves: the window's
lanes, the pending digit, `r10` to `r12`. -/
def headBounds : List (List Nat) := [
  {rows}]

/-- Iteration `j`'s leaf bounds: the head's, the modulus's limbs (zero from limb 36), and the capped sum's. -/
def rb (j i : Nat) : Nat :=
  if i < 36 then (headBounds.getD j []).getD i 0
  else if i < 72 then 536870911 else if i < 76 then 0 else 18446744073709551615

"""


def main():
    from pathlib import Path

    out = Path("proofs/Rind/X86_64")
    (out / "RsazSqrRedHead.lean").write_text(HDR + head() + FTR)
    (out / "RsazSqrRedBody.lean").write_text(HDR + body() + FTR)
    (out / "RsazSqrRedTail.lean").write_text(HDR + tail() + FTR)
    (out / "RsazSqrRedBounds.lean").write_text(HDR + bounds_file() + FTR)
    val_hdr = HDR.replace(
        "public import Rind.X86_64.RsazSqrSym", "public import Rind.X86_64.RsazSqrRedBody\npublic import Rind.X86_64.RsazSqrForms"
    )
    guard = """
/-- info: 'rind.x86_64.rsaz_sqr.rbody_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.rbody_val
"""
    (out / "RsazSqrRedVal.lean").write_text(val_hdr + body_ok() + body_val() + FTR + guard)


if __name__ == "__main__":
    main()
