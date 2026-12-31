module

public import MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

@[expose] public section

/-!
# Label-blind symmetry on oriented grids with crash faults

| Source | Declaration | Status |
| --- | --- | --- |
| Augustine2018Tradeoffs, Thm 2, PDF p.6 | `sym_round`, `sym_run`, `not_labelBlind` (shared exports) | PROVED in the counted grid engine |
| Kshemkalyani2020Grids, Thm 1.2, PDF p.3 | `needsOmega_log` (shared export) | PROVED transfer |

Reuses the shared grid lemmas. Orientation is recorded but not operationally
read by the engine, so co-located indistinguishability does not depend on compass
choices. The lower bound comes from the counted label charge after excluding
label-blind solvers. The `hnode` default `rfl` applies to the concrete anonymous
node axes, not to arbitrary axes.
-/

namespace MobilityMatters.Survey.Dispersion.CrashOrientedLabelSymmetry

export MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry (others_swap eview eview_eq mv round_parts sym_round sym_run clog_ge_log2 not_labelBlind needsOmega_log)

end MobilityMatters.Survey.Dispersion.CrashOrientedLabelSymmetry