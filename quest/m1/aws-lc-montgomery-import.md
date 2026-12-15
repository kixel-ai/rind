# [M] Import AWS-LC's split Montgomery exponentiation

## Goal

`admin/import-aws-lc` reproduces rind's x86_64 Montgomery exponentiation from AWS-LC v5.17.0 or later, with the existing squaring proofs and RSA performance intact.

## Plan

[AWS-LC #3915](https://github.com/aws/aws-lc/pull/3915) moved dispatch out of `x86_64-mont5.pl` and into C. The v5.17.0 importer failed on a symbol lookup in [the December 12 audit](https://github.com/kixel-ai/rind/pull/1882). Select the separate hardware and software entries in the importer so rind retains its CPU dispatch. Preserve the zeroed scratch words and calls to rind's structured, proven squaring routines. Run the byte checks, affected Lean proofs, RSA differential tests and ctgrind. Benchmark each affected x86_64 backend against aws-lc-rs before updating the import pin.
