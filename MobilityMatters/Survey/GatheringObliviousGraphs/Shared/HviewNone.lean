module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant

@[expose] public section

/-!
# The cube view without multiplicity detection

Shared helper (hub task #5106).  Without multiplicity detection a node of the hypercube view is
`1` iff it is occupied.  The proof already exists as `Shared.ZfInvariant.view_none`; this file
restates it under a documented name as a one-line application and replaces the proof copies

* `HypercubeUQuestion.hview_none` (`HypercubeUPath3NotOnto.lean`),
* `HypercubeUPath3PairOut.hview_noneR` (`HypercubeUPath3PairOut.lean`).

No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `hview_none` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HviewNone

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hview_none {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 :=
  Shared.ZfInvariant.view_none c p π z

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HviewNone
