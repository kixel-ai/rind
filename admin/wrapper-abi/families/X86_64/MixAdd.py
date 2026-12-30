# Six saved registers, then the block's temporaries.
inline = [("Nist.AssemblyExternal", f"p{bits}{alt}", f"p{bits}_montjmixadd{alt}::p{bits}_montjmixadd{alt}", stack)
          for bits, stack in ((256, 48 + 192), (384, 48 + 304)) for alt in ("", "_alt")]
