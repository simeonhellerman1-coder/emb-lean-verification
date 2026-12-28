# Schauder publication P2-R09 — noncompact-domain API examples

Authenticated preceding baseline: R08 commit `554668a8a4333f19dca9a3a813c1412881bfb22f`.
Workflow `52321768619` job `161818070305`;
74/74 target audits PASS; both negative controls PASS.
R08 source SHA256 `d89f91bef1d1d48f43b4db8ae2f24f3ca611dbb0301ccfd023c51da2392ff2ef`.
R08 manifest SHA256 `c4825b4c72f8322f7e1e125155045dc5d37e58684e65747aab169795e74cf910`.

This R09 candidate adds two direct applications of Schauder:
1. `Schauder.Public.convex_domain_constant_map_fixed_point`
2. `Schauder.Public.whole_space_constant_map_fixed_point`

The first obtains compactness from finite image and invokes the
R04 ambient finite-set-image interface. The second specializes to
the entire normed vector space, without assuming its compactness.
All 74 earlier audit targets are preserved, with 2 appended (76 total).
No new axioms, assumptions, or incomplete interfaces. This R09
is a candidate until its own workflow succeeds.
Inherited Math_XMUM MIT license text remains unchanged.
