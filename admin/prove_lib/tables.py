"""The tables s2n-bignum's theorems assume, from its HOL Light sources, so that
no hand copy of them is trusted: `MlKemRoutines.lean` and `MlDsaRoutines.lean` of
each target check rind's against them."""

from __future__ import annotations

import re
from pathlib import Path

from prove_lib import host
from prove_lib.host import GENERATED, Failed

FORK = Path("thirdparty/s2n-bignum")
# For each generated module, what its header calls the theorems, then each
# table's file, its name there, its name in Lean, and its elements' type.
TABLES = {
    "Aarch64/MlKemTables": ("aarch64 ML-KEM", [
        ("arm/proofs/mlkem_ntt", "ntt_zetas_layer01234", "nttZetasLayer01234", "Int"),
        ("arm/proofs/mlkem_ntt", "ntt_zetas_layer56", "nttZetasLayer56", "Int"),
        ("arm/proofs/mlkem_intt", "intt_zetas_layer01234", "inttZetasLayer01234", "Int"),
        ("arm/proofs/mlkem_intt", "intt_zetas_layer56", "inttZetasLayer56", "Int"),
        ("arm/proofs/mlkem_mulcache_compute", "mulcache_zetas", "mulcacheZetas", "Int"),
        ("arm/proofs/mlkem_mulcache_compute", "mulcache_zetas_twisted", "mulcacheZetasTwisted", "Int"),
    ]),
    "Aarch64/MlDsaTables": ("aarch64 ML-DSA", [
        ("arm/proofs/mldsa_ntt", "ntt_zetas_layer012345", "nttZetasLayer012345", "Int"),
        ("arm/proofs/mldsa_ntt", "ntt_zetas_layer67", "nttZetasLayer67", "Int"),
        ("arm/proofs/mldsa_intt", "zetas_layer78", "zetasLayer78", "Int"),
        ("arm/proofs/mldsa_intt", "zetas_layer123456", "zetasLayer123456", "Int"),
        ("common/mlkem_mldsa", "mldsa_polyz_unpack_17_indices", "polyzUnpack17Indices", "Nat"),
        ("common/mlkem_mldsa", "mldsa_polyz_unpack_19_indices", "polyzUnpack19Indices", "Nat"),
        ("arm/proofs/mldsa_rej_uniform_VARIABLE_TIME", "mldsa_rej_uniform_table", "rejUniformTable", "Nat"),
    ]),
    "X86_64/MlDsaTables": ("AVX2 ML-DSA", [
        ("x86/proofs/mldsa_ntt", "mldsa_complete_qdata", "completeQdata", "Int"),
        ("common/mlkem_mldsa", "mldsa_pointwise_consts", "pointwiseConsts", "Int"),
        ("common/mlkem_mldsa", "mldsa_pointwise_acc_consts", "pointwiseAccConsts", "Int"),
        ("x86/proofs/mldsa_rej_uniform_table", "mldsa_rej_uniform_table", "rejUniformTable", "Nat"),
    ]),
    # Which `MlKemRoutines.lean` checks rind's `Q_DATA` against.
    "X86_64/MlKemTables": ("AVX2 ML-KEM", [
        ("x86/proofs/mlkem_ntt", "qdata_full", "qdataFull", "Int"),
    ]),
}


def write():
    # The NTTs' theorems each define the same `mldsa_complete_qdata`.
    if hol_list("x86/proofs/mldsa_ntt", "mldsa_complete_qdata") != hol_list("x86/proofs/mldsa_intt", "mldsa_complete_qdata"):
        raise Failed("s2n-bignum's AVX2 ML-DSA NTTs define different mldsa_complete_qdata")
    for module, (theorems, rows) in TABLES.items():
        target, name = module.split("/")
        namespace = f"rind.{target.lower()}.{name}"
        lines = ["module",
                 f"-- Written by admin/prove from {FORK}: the tables s2n-bignum's",
                 f"-- {theorems} theorems assume. Do not edit.",
                 "@[expose] public section",
                 f"namespace {namespace}"]
        for file, table, lean, kind in rows:
            lines += [f"/-- `{table}`, from `{file}.ml`. -/", f"def {lean} : List {kind} := [{', '.join(hol_list(file, table))}]"]
        host.write(GENERATED / "Rind" / f"{module}.lean", "\n".join([*lines, f"end {namespace}", ""]))


def hol_list(file, name):
    """The elements of the list `name` that the fork's `<file>.ml` defines, as Lean
    writes them: `-- &1600` is -1600 and `&630` is 630."""
    path = FORK / f"{file}.ml"
    found = re.search(rf"^let {name} = [^`]*`[^\[`]*\[([^\]`]*)\]", path.read_text(), re.M)
    if not found or not found[1].strip():
        raise Failed(f"no list {name} in {path}")
    return [" ".join(item.replace("-- &", "-").replace("&", "").split()) for item in found[1].split(";")]


def check(families):
    """The ML-KEM rejection sampler's 4096-byte table is too long a literal for
    Lean to elaborate, so the translation leaves the table opaque on x86_64, and
    aarch64's wrapper, and this checks the table is s2n-bignum's, each -1 the byte
    255."""
    tables = {}
    for arch, directory, readers in (("aarch64", "arm", {"Aarch64.MlKem", "Aarch64.MlDsa"}), ("x86_64", "x86", {"X86_64.MlKem"})):
        tables[arch] = hol_list(f"{directory}/proofs/mlkem_rej_uniform_VARIABLE_TIME", "mlkem_rej_uniform_table")
        if readers & set(families) and rust_table(arch) != tables[arch]:
            raise Failed(f"rind's {arch} rejection table is not s2n-bignum's")
    # ML-DSA's aarch64 eta samplers pass the same table, which their theorems
    # name `mldsa_rej_uniform_eta_table`.
    if hol_list("arm/proofs/mldsa_rej_uniform_eta_table", "mldsa_rej_uniform_eta_table") != tables["aarch64"]:
        raise Failed("s2n-bignum's mldsa_rej_uniform_eta_table is not its mlkem_rej_uniform_table")


def rust_table(arch):
    path = Path(f"rind/src/low/{arch}/mlkem.rs")
    body = re.search(r"MLKEM_REJ_UNIFORM_TABLE: \[i8; 4096\] = \[\n(.*?)^\];", path.read_text(), re.M | re.S)
    items = re.sub(r"//.*", "", body[1]).replace(",", " ").split() if body else []
    if len(items) != 4096:
        raise Failed(f"no 4096-entry rejection table in {path}")
    return ["255" if item == "-1" else item for item in items]
