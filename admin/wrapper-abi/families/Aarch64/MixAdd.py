# The block's temporaries, below P-384's four saved pairs of registers.
inline = [("Nist.AssemblyExternal", f"p{bits}", f"p{bits}_montjmixadd::p{bits}_montjmixadd", stack)
          for bits, stack in ((256, 192), (384, 64 + 288))]
