# Schauder publication P2-R08 — affine averaging and nonlinear unit-interval usage

R07 certified baseline commit `9f96ff4c3ef13ab2519d80216ed3a81e56a522ea`;
workflow `52320891249`, job `161815123396`.
72/72 audits PASS; both negative controls PASS;
transitive axioms only Classical.choice, Quot.sound, propext.
R07 source SHA-256 `fb766f9cb436a2464457aaa48135b32219ffb4bcdd29ee334845b2571a45030b`.
R07 manifest SHA-256 `2476aa2362fe39885b7a3275cc7cd0424b1b99961e56f8f9819d1f1fbb257b4f`.

R08 candidate new declarations:
- `Schauder.Public.closed_interval_affine_average_fixed_point`: a general
  compact-interval affine-averaging application derived from Schauder.
- `Schauder.Public.unit_interval_quadratic_fixed_point`: a nonlinear
  self-map of [0,1] derived from Schauder; maps-to proof uses nlinarith.

All 72 previous audit targets preserved verbatim and two appended (74
expected). This candidate is not certified until the new compiler/audit
run passes. Upstream Math_XMUM MIT notices remain unchanged; historical
R16 and publication R01–R07 are immutable. The modern toolchain
migration remains separately assigned to Mini-Jules D.
