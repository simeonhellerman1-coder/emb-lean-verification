# Publication P2-R02 — three additional public Schauder interfaces

Historical baseline preserved: P2-R01 commit f5b6b2ee42e423c9c2c27d54fe27a333d4ae7ef3 (57/57 audits,
both negative controls; run 52288380182, job 161705504383).
Source SHA256 bb995934d0c0d8f4b744305f88ead2758bba3a888813190b34877c5cf7f69fe8.
Manifest SHA256 4a6492fde84af5b31ac2d18aaf2617666a0a6b28810b9718fb7f7c0dc12fc8cf.
This P2-R02 is submitted as a **candidate**, pending its own compilation/audit.

The 3 new theorems are:
- `Schauder.Public.compact_subtype_image_fixed_point`
- `Schauder.Public.ambient_compact_image_fixed_point`
- `Schauder.Public.ambient_compact_domain_fixed_point`

The public compact-image interface remains the strongest theorem.
The new ambient domain theorem does not assume `CompleteSpace`.
All upstream Scarf license text remains intact in the cumulative source.
The 57 original manifest targets are preserved verbatim; 3 are appended.
Modernization for the Lean 4.32.2 challenge toolchain belongs to
Mini-Jules D and is not claimed by this source.
