# Schauder publication P2-R11 — fixed points located in compact images

## Certified predecessor
R10 commit `166ff540d6b2f210483846f3746052540ff67333`; workflow `52340122862`;
job `161881002222`; **76/76 audit targets passed**,
both negative controls passed; transitive axiom report only
`Classical.choice`, `Quot.sound`, and `propext`.

R10 source SHA-256 `7300d714ad074c930d8ef69ed95bd0b59d943201f4da092b8edb0114a8369c0c`.
R10 manifest SHA-256 `44b95554a5312dcbc501398cbc971b34a5475254b669157c02f61f8b2610b5bb`.
R10 corrected the R09 constant-map continuity typing defect;
the corrected certified result is the sole R11 baseline.

## New declarations
1. `Schauder.Public.compact_image_fixed_point_in_range`:
   fixed point x belongs to the subtype range of the compact-image self-map.
2. `Schauder.Public.ambient_compact_set_image_fixed_point_in_image`:
   fixed point x belongs to the compact ambient set image `f '' C`.

These are direct deductions of the certified existence statements:
if f(x)=x, the witness x also lies in the image.
No additional fixed-point assumption, completeness or domain compactness
is introduced. All 76 original audit targets are preserved, plus two
new declarations, for 78 cumulative targets.

This revision is a candidate pending R11 compiler and axiom-audit
verification. Math_XMUM upstream MIT license and historic source
declarations remain intact. Publication and external submissions remain
subject to Kirk's approval.
