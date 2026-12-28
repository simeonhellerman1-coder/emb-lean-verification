# Schauder publication P2-R07 — interval reflection applications

Verified predecessor: R06 `62b0f10372e66e7de7006205f3bb94ec325f7c0c`, workflow `52314253770`,
job `161792313276`; 70/70 audits PASS; negative controls PASS.
Source SHA256 `cf0d63fde2404a9f64450d57c9eafa6f67113044f1009b6bd51308106166a97e`.
Targets SHA256 `a29db45237e81e476d76bdda0fea49300afd4a2d0684b02e89c16b13397d940d`.

New theorems:
- `Schauder.Public.closed_interval_reflection_fixed_point`: arbitrary
  nonempty closed real interval [a,b], reflection x ↦ a+b−x.
- `Schauder.Public.unit_interval_reflection_fixed_point`: unit interval
  specialization.

The first theorem obtains its fixed point by invoking R06's
`continuous_closed_interval_fixed_point`; the second specializes the first.
70 historical audit targets preserved verbatim, 2 appended, 72 expected.
No additional fixed-point assumption, unproved analytical interface,
or unauthorized axiom is introduced. This R07 is an unverified candidate
until its workflow completes.
Original upstream MIT license preserved intact.
