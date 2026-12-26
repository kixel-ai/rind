imports = [
    "Rind.Aarch64.ChaCha20.FunsExternal",
    "VerifiedGarbage.Impl.ChaCha20.AArch64.Stream",
]
audit = "VgStreamAudit"


# The byte-level secrecy boundary is intentionally kept beside the wrapper
# family.  Every argument has an entry, including wholly-secret arguments.
# Pointer and length observations are represented separately because they are
# ABI metadata, rather than bytes in the pointed-to object.
PUBLIC_RANGES = {
    "vg_chacha20_init": ((), (), ()),
    "vg_chacha20_apply_neon": (((128, 8),), (), ()),
    "vg_chacha20_apply_sve2": (((128, 8),), (), ()),
}

PUBLIC_METADATA = {
    "vg_chacha20_init": {"pointer_args": (0, 1, 2), "length_args": ()},
    "vg_chacha20_apply_neon": {"pointer_args": (0, 1), "length_args": (2,)},
    "vg_chacha20_apply_sve2": {"pointer_args": (0, 1), "length_args": (2,)},
}

OUTPUT_LENGTHS = {
    "vg_chacha20_init": ((0, 768),),
    "vg_chacha20_apply_neon": ((0, 768), (1, "len")),
    "vg_chacha20_apply_sve2": ((0, 768), (1, "len")),
}


def build(v, rows, arch):
    return v.stream(rows, arch)
