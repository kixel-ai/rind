# [M] Import AWS-LC after its x86 dispatch moved to C

## Goal

Move the assembly importer from 5.18.0 to at least 5.19.0 while keeping rind's CPU selection and proving any changed instructions.

## Plan

- At 99ba0591, admin/import-aws-lc fails to resolve a routine label in import_64. Inspect the perlasm changes in 539adf59, 7caf0047 and 8f59f193. Select the new entry points explicitly, including the SSE4.1 ChaCha20-Poly1305 entry, and remove obsolete dispatch stripping. Keep missing labels fatal.
- Regenerate the assembly and structured programs, compare each body, and update provenance together. Keep the SAW source pin separate. Check bytes, affected Lean proofs on Azure, differential tests and affected benchmark rows against aws-lc-rs.
