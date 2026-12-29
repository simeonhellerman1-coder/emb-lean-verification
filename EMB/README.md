# EMB library

One modular copy of the gate developments, assembled from the last CI-passing
revision of each branch. No statement or proof was edited in the merge; only
imports, `#print`/`#check` lines and a diagnostic `run_cmd` were dropped.

| Modules | Source |
|---|---|
| `Schauder`, `SchauderApply` | JS_SCHAUDER_B_R16 |
| `GateA` | TP13_EMB02_R82b |
| `GateB` | TP12A_GATEB_R34 |
| `GateC` | TP12B_GATEC_R73 |
| `GateD` | TP12C_GATED_R45b |
| `GateE` | TP12E_GATEE_R38b |

`audit/Audit.lean` checks the axioms of every declaration and that every
theorem named in the source `.targets` files is present.
