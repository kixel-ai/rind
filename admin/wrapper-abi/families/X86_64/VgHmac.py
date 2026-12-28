imports = [
    "Rind.CallDesc",
    "Rind.Exec.Sha2",
    "Rind.Program",
    "Rind.X86_64.Hash.FunsExternal",
    "Cosim.ProgsX86_64Roots",
]
audit = "VgHmacAudit"


def build(v, rows, arch):
    return v.hmac(rows), v.hmac_audit(), *v.hmac_linkage(rows)
