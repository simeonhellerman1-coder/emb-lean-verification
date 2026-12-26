# Tower P. XII-C — Gate D historical recovery (R01)

Commission: Gate D only. Source of truth: EMB-v308-BIB10-B.tex, Step D and Appendix E.

Certified inherited source coordinate:
- commit: 61166f9c43023ffbdba9dd42fa50f962296bd015
- file: Submissions/TP12_EMB02_R24.lean
- blob: b991622c0718b5d6fbf413ab1dd2ff1f4bde16e9

Recovered, already discharged terminal theorems (Lean source lines):
- 10382: tp10_atom_positive
- 10387: tp10_atom_injective
- 10398: tp10_spectral_bounded_finite
- 10482: tp10_spectral_thermal_finite
- 9919: tp10_thermal_cell_summability
- 11449: tp10_energy_defect_thermal

These six theorems are general conclusions conditional on the explicit DensityBand,
thermalEnvelope, and seed-measure hypotheses in their signatures. They do NOT
establish the physical background lower bound, the physical Gaussian filler
estimate, or the normalization-dependent abundance theorem.

Manuscript physical obligations (no replacement assumptions permitted):
1. p_min(K,j,u) = seed(j,u) + K*filler(j,u) - envelope(j,u) > 0 a.e.
2. Sum over every integer spin j of integral_{u>=0} 1/p_min(K,j,u) du < infinity.
3. epsilon_K = (C_curvature/8) * preceding sum <= 1, for every sufficiently
   large integer K, not merely a selected K.
4. Exterior seed-envelope margin using physical light-seed assumptions, and
   bounded-region strict positivity of physical Gaussian filler.
5. Large-K quantitative upper bound with exponent
   (log log K)^2 + O(log log K), at fixed seed, central charge, envelope
   and unit filler. Retain the manuscript's asymptotic quantifiers.
6. Physical thermalEnvelope summability and integrability for every beta>0.

Manuscript coordinates:
- eq:budget (physical inequality)
- eq:lc20-lower-density
- eq:lc20-exterior-reciprocal
- eq:lc20-abundance-limit
- eq:lc32-ray-comparison
- eq:lc32-spin-summability
- eq:lc32-scaling-summary
- eq:epsilonKscaling

Status: historical theorem signatures identified, physical hypotheses still
OPEN. This document is an exact recovery record, not a proof or compiler
certificate; do not count it as Gate D closure. No changes to main or XII.
