# Schauder Publication P2-R13 — image-localized subtype fixed points

R10 was independently rechecked as requested: commit
`166ff540d6b2f210483846f3746052540ff67333`,
run `52340122862`, 76/76 certified audits.

Most recent certified baseline R12:
commit `2ab4e1ba011cf681584ae891d72b81e36e2ac5d1`, workflow `52346206656`,
job `161901864935`; all 80/80 audits PASS and both negative controls PASS.
R12 source SHA-256 `92b157ba14013b94f26ce1a99dc876d3dfdd008e634fdadd182887a7f1d90349`.
R12 manifest SHA-256 `9eb77dc3953e3b007d403b5c0b9e6540b7e9f3169f30ebf374063d663503450a`.

R13 adds two public theorem interfaces:
- `Schauder.Public.compact_domain_fixed_point_in_range`
- `Schauder.Public.finite_subtype_image_fixed_point_in_range`

Each witnesses that the certified fixed point belongs to the range
of its continuous subtype self-map. R13 makes no extra assumptions
beyond the certified underlying theorem. All 80 previous audit targets
are retained verbatim, with two new targets (82 total).
Inherited Math_XMUM MIT license and historical mathematics remain
intact. This revision is a candidate pending independent compilation
and transitive axiom audits. No external publication undertaken.
