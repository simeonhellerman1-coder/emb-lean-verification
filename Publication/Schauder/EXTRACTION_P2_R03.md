# Schauder publication P2-R03 — finite-range API

Status: candidate submitted to verification laboratory; compiler verdict pending.

## Certified cumulative baseline
P2-R02 commit `510056902ed820249381a92c17fb0c960de7e18d` (60/60 mathematical audits; both
negative controls PASS). Workflow `52308020282`, job `161771208930`.
Source SHA-256 `31e0edc196b86bdb3944fe5756bf1bf86c88247f584e19a91933e90bd85a1912`.
Manifest SHA-256 `eeb75a73593a44125c3e9f2745c7f58cc06d544febcb8a2a604949ea6a81b629`.

## New declarations
- `Schauder.Public.finite_image_fixed_point`
- `Schauder.Public.finite_subtype_image_fixed_point`
- `Schauder.Public.ambient_finite_image_fixed_point`

All are direct consequences of previously established compact-image
interfaces and the standard compactness of finite subsets.
No new axioms, fixed-point assumptions, completeness, closedness,
or full-domain compactness are introduced.

The cumulative audit manifest preserves all 60 R02 entries verbatim and
appends three targets (63 expected). The historical R16 and P2-R01/R02
sources and manifests remain unchanged.

The Math_XMUM MIT license notice is retained verbatim in this cumulative
Lean source. Publication-toolchain modernization belongs separately
to Mini-Jules D.
