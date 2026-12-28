# Schauder Publication P2-R11b — Corrected equality witness orientations

Source baseline: R11 commit `6c2ecdf6d1f0e4a6468829a003ed9960098ac5a5`.
Failure: run `52342581066`, job `161889481760`.
Positive compile failed at lines 3888 and 3901:
- `hx.symm` had type `x = T x`, but range membership requires `T x = x`.
- `hfix.symm` had type `x = f x`, but image membership requires `f x = x`.

Corrected only these proof terms to `hx` and `hfix`.
All original 76 certified R10 declarations and both R11 additions remain
unchanged in theorem statements, and the complete 78-target audit
manifest is copied verbatim.
R11's negative controls passed; R11b remains a candidate until a
positive compiler run and cumulative audit certify it.
No public release, third-party contact, or external publication.
