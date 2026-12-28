# Schauder publication P2-R06 — tested interval API and affine example

Historical-toolchain baseline: R05 commit `cfcc6e92a7e83dad295eb7c66adbd6121e722ffc`;
run `52313396619`; job `161789377557`; **68/68 targets PASS**,
both negative controls PASS.
R05 source SHA-256 `043f0a202c9f0e3fc01e66afe89a0d89f2f0a724f2b4bf04cffad839079b54e6`.
R05 targets SHA-256 `48fb1b75b03695b719ad61abdbea693e66a38b3ca48735d7319174814273b521`.

R06 appends:
- `Schauder.Public.continuous_closed_interval_fixed_point`:
  ordinary continuous map on a nonempty closed real interval.
- `Schauder.Public.unit_interval_affine_average_fixed_point`:
  concrete continuous affine averaging self-map on [0,1], derived
  by invoking the general certified fixed-point theorem.

68 historical targets preserved verbatim; 70 targets expected.
MIT attribution inherited unchanged; no added axioms or
unproved assumptions. R06 is pending independent compilation/audit.
Historical certified revisions remain untouched.
