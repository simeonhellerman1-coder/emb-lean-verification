# Schauder publication P2-R04 — set-image interfaces and a checked-example candidate

Previous compiler-certified baseline P2-R03:
- Commit `3751e29f86dd8efe9de8a0621aea01ea7dd9c692`
- Run `52310823828`, job `161780695565`, 63/63 audits PASS,
  both negative controls PASS.
- SHA-256 of R03 source: `ab4d739fd0cb23d1163f862eed9321092ab9d8fc28ded2ad8f0579f0fa9800bc`
- SHA-256 of R03 targets: `a4bc410098d90eff4156a1444ae680835fd9dd1ebf010a3908bfd1a41840f826`.

New candidate theorems:
1. `Schauder.Public.ambient_compact_set_image_fixed_point`
2. `Schauder.Public.ambient_finite_set_image_fixed_point`
3. `Schauder.Public.unit_interval_fixed_point`

This revision is submitted for its own compilation and independent
axiom audits. It does not assert certification in advance.
All 63 preceding audit declarations are preserved, with three additions
for a total of 66 targets. The exact Math_XMUM upstream MIT notice and
historic mathematical provenance are preserved in the cumulative source.
No changes to the R16, P2-R01, P2-R02 or P2-R03 files.
