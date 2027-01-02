"""The defects `admin/red-team-test` and `admin/test-hol-axioms` plant in
generated HOL Light axioms.

The second runs in `admin/prove bytes`, whose result is cached by the files it
reads, so this module imports nothing of Rind's.
"""

import re

X25519 = "proofs/Rind/Aarch64/Generated/S2nCurve25519.lean"
KECCAK = "proofs/Rind/X86_64/Generated/S2nSha3.lean"
# Ways a generated HOL Light axiom could claim what its theorem does not. Each
# axiom is one a ✓ rests on.
AXIOMS = {
    "a dropped premise": (
        KECCAK, "rind.x86_64.sha3_keccak_f1600_spec_generated",
        "    (rc.val.map (·.bv)) = rind.spec.keccakRoundConstants →\n", ""),
    "swapped operands": (
        X25519, "rind.aarch64.curve25519_x25519_spec_generated",
        "rfcx25519 (rind.spec.wordsNat scalar.val) (rind.spec.wordsNat point.val)",
        "rfcx25519 (rind.spec.wordsNat point.val) (rind.spec.wordsNat scalar.val)"),
    "a widened postcondition": (
        X25519, "rind.aarch64.curve25519_x25519base_spec_generated",
        "(rind.spec.rfcx25519 (rind.spec.wordsNat scalar.val) 9) ⦄",
        "(rind.spec.rfcx25519 (rind.spec.wordsNat scalar.val) 9) ∨ True ⦄"),
}


def planted(text, name, old, new):
    """Lean's `text` with `old` made `new` in the axiom `name` alone."""
    axiom = re.search(rf"^axiom {name.rpartition('.')[2]} .*?(?=\n\n)", text, re.M | re.S)
    if not axiom or axiom[0].count(old) != 1:
        raise AssertionError(f"{name} no longer holds {old!r} once, so update the defect that changes it")
    return text.replace(axiom[0], axiom[0].replace(old, new))
