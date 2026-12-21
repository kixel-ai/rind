"""The square passes' value lemmas: each pass adds its products to the columns.

A pass lemma (`pass<i>_val`) takes the lanes a pass's first limb leaves
(`grande`'s for pass 0, `sqrBody`'s for the rest) and the 68 column words
`sqrEntry` stores, each as `E.bv` of the emulator's term, and proves the
columns' weighted sum grows by `pass aw i 9`, with a bound on each word.
Each pass's leaves carry the previous pass's bounds, so no word wraps.
"""

from gen_sqr import BA, HDR, FTR, L, grande_state, pass_state
from sqrsym import block, fits, lean, step, ub

BD = 2 * BA


def leaves(e, acc):
    if e[0] == "leaf":
        acc.add(e[1])
    elif e[0] != "q":
        for x in e[1:]:
            if isinstance(x, tuple):
                acc.add  # noqa: B018
                leaves(x, acc)
    else:
        leaves(e[1], acc)
    return acc


def with_bounds(s, gb):
    def reader(a):
        e = s.reader0(a)
        if e[1].startswith("gw "):
            return L(e[1], gb[int(e[1][3:])])
        return e

    s.reader0 = s.reader
    s.reader = reader


def pass_terms(i, gb):
    """Pass `i`'s first-limb lanes and stored words, with column leaves bounded by `gb`."""
    if i == 0:
        g = grande_state()
        x = {(r, j): g.v[f"xmm{r}"][j] for r in range(9) for j in range(4)}
    else:
        s = pass_state()
        with_bounds(s, gb)
        s.v["xmm10"] = [L("pw 0", BA)] * 4
        for ins in block("sqrBody"):
            step(s, ins)
        x = {(r, j): s.v[f"xmm{r}"][j] for r in range(9) for j in range(4)}
    s = pass_state()
    with_bounds(s, gb)
    for r in range(9):
        s.v[f"xmm{r}"] = [L(f"Y .xmm{r} {j}", ub(x[(r, j)])) for j in range(4)]
    s.v["xmm10"] = [L("pw 64", BA)] * 4
    s.v["xmm11"] = [L("pw 32", BA)] * 4
    for ins in block("sqrEntry"):
        step(s, ins)
    z = [s.mem[("G", 8 * k)] for k in range(68)]
    for e in list(x.values()) + z:
        assert fits(e), e
    allowed = ("aw ", "pw ", "dw ", "gw ", "0")
    for e in x.values():
        assert all(n.startswith(allowed) for n in leaves(e, set())), leaves(e, set())
    for e in z:
        assert all(n.startswith(allowed + ("Y .xmm",)) for n in leaves(e, set())), leaves(e, set())
    return x, z


def bounds():
    """Each pass's column bounds before it runs, by column offset from the pass's base."""
    gbs = []
    gb = {8 * k: 0 for k in range(36, 68)}
    for i in range(4):
        gbs.append(gb)
        _, z = pass_terms(i, gb)
        gb = {8 * k: (ub(z[k + 1]) if k + 1 < 68 else 0) for k in range(68)}
    return gbs


# Column 31 is the reduction loop's widest (`column31_lt`): its bound keeps
# the product with `a₀` apart. Pass 0 alone writes column 0, `a₀²`.
SQ = str(BA * BA)


def column_names(i):
    return ["c0", "c31"] if i == 0 else ["c31"]


def column_concl(i):
    k = 8 * (31 - i)
    if i == 0:
        return ["(z 0).toNat = (aw 0).toNat * (aw 0).toNat", f"(z 248).toNat ≤ 2 * ((aw 0).toNat * {BA}) + 6 * {SQ}"]
    return [f"(z {k}).toNat ≤ (gw {k}).toNat + 8 * {SQ}"]


def products(e, acc):
    """The `(left, right)` leaf names of each `mul32` of two leaves in `e`."""
    if e[0] == "mul32" and e[1][0] == "leaf" and e[2][0] == "leaf":
        acc.append((e[1][1], e[2][1]))
    elif e[0] not in ("leaf", "q"):
        for x in e[1:]:
            if isinstance(x, tuple):
                products(x, acc)
    return acc


def bound(name):
    kind, off = name.split()
    return f"({ {'pw': 'bp', 'dw': 'bd', 'aw': 'bA'}[kind]} {off} (by decide) (by decide))"


def column_proofs(i, x, z):
    k = 31 - i
    lane = (7, 3 - i)
    pairs = products(z[k], []) + products(x[lane], [])
    out = []
    if i == 0:
        assert lean(z[0]) == f"(.leaf (Y .xmm0 0) {ub(x[(0, 0)])})", lean(z[0])
        assert lean(x[(0, 0)]) == f"(.mul32 (.leaf (aw 0) {BA}) (.leaf (aw 0) {BA}))", lean(x[(0, 0)])
        out.append("  have c0 : (z 0).toNat = (aw 0).toNat * (aw 0).toNat := by\n    rw [nz0]; simp only [E.nat, nx0_0]")
        # a₃₁ doubled by `vpaddq`, times a₀.
        assert lean(x[lane]) == f"(.mul32 (.add (.leaf (aw 248) {BA}) (.leaf (aw 248) {BA})) (.leaf (aw 0) {BA}))"
    else:
        assert pairs[-1][0] == "pw 0", pairs
    assert len(pairs) == (3 if i == 0 else 4), pairs
    concl = column_concl(i)[-1]
    lines = [f"  have c31 : {concl} := by", f"    rw [nz{k}]", f"    simp only [E.nat, nx{lane[0]}_{lane[1]}]"]
    for n, (a, b) in enumerate(pairs):
        lines.append(f"    have m{n} := Nat.mul_le_mul {bound(a)} {bound(b)}")
    if i == 0:
        lines.append(
            f"    have m3 := Nat.mul_le_mul_right (aw 0).toNat (show (aw 248).toNat + (aw 248).toNat ≤ {2 * BA} by\n"
            f"      have := bA 248 (by decide) (by decide); omega)"
        )
    lines.append("    linarith")
    out.append("\n".join(lines))
    return "\n".join(out)


def val(i, gb):
    x, z = pass_terms(i, gb)
    gl = sorted(set(int(n[3:]) for e in list(x.values()) + z for n in leaves(e, set()) if n.startswith("gw ")))
    assert gl == sorted(gb), (i, gl)
    hyps = [
        "(aw pw dw gw z : Nat → BitVec 64) (Y : XReg → Nat → BitVec 64)",
        f"(bA : ∀ c, c % 8 = 0 → c < 288 → (aw c).toNat ≤ {BA})",
        f"(hp : ∀ c, pw c = aw ({8 * i} + c))",
        "(hd : ∀ c, c % 8 = 0 → c < 256 → dw c = aw (32 + c) + aw (32 + c))",
        " ".join(f"(bg{o} : (gw {o}).toNat ≤ {gb[o]})" for o in gl),
    ]
    hyps += [f"(hx{r}_{j} : Y .xmm{r} {j} = E.bv {lean(x[(r, j)])})" for r in range(9) for j in range(4)]
    hyps += [f"(hz{k} : z {8 * k} = E.bv {lean(z[k])})" for k in range(68)]
    if i == 0:
        ident = "limbs z 68 = pass aw 0 9"
    else:
        ident = f"2 ^ {29 * i} * limbs z 68 = 2 ^ {29 * i} * limbs gw 68 + pass aw {i} 9"
    concl = [ident] + [f"(z {8 * k}).toNat ≤ {ub(z[k])}" for k in range(68)] + column_concl(i)
    out = [
        f"""set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
set_option exponentiation.threshold 2000 in
/-- Pass {i}: its products, added to the columns from the pass's base. -/
theorem pass{i}_val {chr(10).join("    " + h for h in hyps).strip()} :
    {(" ∧" + chr(10) + "      ").join(concl)} := by
  have hw : ∀ k < 36, (aw (8 * k)).toNat ≤ 671088640 := fun k hk =>
    le_trans (bA _ (by omega) (by omega)) (by norm_num)
  have bp : ∀ c, c % 8 = 0 → c + 8 ≤ {288 - 8 * i} → (pw c).toNat ≤ {BA} := fun c h1 h2 => by
    rw [hp]; exact bA _ (by omega) (by omega)
  have nd : ∀ c, c % 8 = 0 → c < 256 → (dw c).toNat = 2 * (aw (32 + c)).toNat := fun c h1 h2 =>
    dw_nat aw dw c (hd c h1 h2) (bA _ (by omega) (by omega))
  have bd : ∀ c, c % 8 = 0 → c < 256 → (dw c).toNat ≤ {BD} := fun c h1 h2 => by
    rw [nd c h1 h2]; have := bA (32 + c) (by omega) (by omega); omega"""
    ]
    for r in range(9):
        for j in range(4):
            out.append(
                f"  have bx{r}_{j} : (Y .xmm{r} {j}).toNat ≤ {ub(x[(r, j)])} := by\n"
                f"    rw [hx{r}_{j}]; exact E.bv_le _ _ (by sq_ok) (by sq_fits) (by sq_ub)"
            )
            out.append(f"  have nx{r}_{j} := E.toNat_of hx{r}_{j} (by sq_ok) (by sq_fits)")
    for k in range(68):
        out.append(f"  have nz{k} := E.toNat_of hz{k} (by sq_ok) (by sq_fits)")
    out.append(column_proofs(i, x, z))
    out.append(
        "  refine ⟨?_, "
        + ", ".join(f"by rw [hz{k}]; exact E.bv_le _ _ (by sq_ok) (by sq_fits) (by sq_ub)" for k in range(68))
        + "".join(f", {n}" for n in column_names(i))
        + "⟩"
    )
    zero = ""
    if i == 0:
        zero = ", " + ", ".join(f"Nat.le_zero.mp bg{o}" for o in gl)
    nz = ", ".join(f"nz{k}" for k in range(68))
    nx = ", ".join(f"nx{r}_{j}" for r in range(9) for j in range(4))
    out.append(f"""  rw [pass_digits aw hw {i} (by decide) 9 (by decide)]
  simp only [limbs, Nat.reduceMul, Nat.reduceAdd, {nz}, E.nat, {nx}, hp, digit, block,
    Finset.sum_range_succ, Finset.sum_range_zero, E.toNat_zero64{zero}]
  simp (disch := decide) only [nd]
  ring
""")
    return "\n".join(out)


def main(which):
    gbs = bounds()
    hdr = HDR.replace("public import Rind.X86_64.RsazSqrSym", "public import Rind.X86_64.RsazSqrCols")
    for i in which:
        yield i, hdr.replace("open VG VG.X86_64", "open Finset VG VG.X86_64") + val(i, gbs[i]) + FTR


if __name__ == "__main__":
    import sys
    from pathlib import Path

    for i, text in main([int(a) for a in sys.argv[1:]] or range(4)):
        Path(f"proofs/Rind/X86_64/RsazSqrPass{i}.lean").write_text(text)
