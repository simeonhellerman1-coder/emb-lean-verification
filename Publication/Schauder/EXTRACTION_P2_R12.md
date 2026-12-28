# Schauder publication P2-R12 — image-localized ambient applications

## Certified predecessor
R10 was independently rechecked: commit
`166ff540d6b2f210483846f3746052540ff67333`,
run `52340122862`, job `161881002222`, 76/76 audits PASS.

The newer and stronger R11b is the actual R12 baseline:
commit `72b892b74b134cc2bf2ffe3f2d45d6d459a4823f`, run `52344970389`,
job `161897618665`, 78/78 audits PASS and both negative controls PASS.
R11b source SHA-256 `92536bf9d141703dc945cbc1235a890d84569e94a7d7f702451d48ab66c127f9`.
R11b target manifest SHA-256 `8fab11b79a5b64ca68cccf869388aab8b810f8d56b5d843012e0da6a4702c00f`.
Permitted axiom report: Classical.choice, Quot.sound, propext.

## R12 candidate
Added:
- `Schauder.Public.continuous_ambient_compact_set_image_fixed_point_in_image`
- `Schauder.Public.ambient_finite_set_image_fixed_point_in_image`

These specialize the certified R11b ambient compact-set-image location
theorem to (i) globally continuous maps and (ii) finite images.
No new axioms, weakened assumptions or completeness restrictions.
All 78 previously certified mathematical targets are kept unchanged,
with two new audit targets, for 80 total.

R12 requires independent compilation and transitive axiom audits;
submission alone is not certification. The Math_XMUM MIT attribution
and historical source remain unchanged; no external publication action.
