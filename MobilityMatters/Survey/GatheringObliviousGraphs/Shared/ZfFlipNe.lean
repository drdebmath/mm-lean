module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Flipping a coordinate of a hypercube word changes the word

Shared helper for the hypercube round-robin adversaries of [Cicerone2025Gathering]
(Theorem 3 p.7, Corollary 1 p.8).  It replaces the identical private copies `zf_flip_ne` of
`HypercubeUPath3EndOutHighCOutTFQStayROut{ZFar,ZOutWIn,ZOutWOut,ZOutWStay,ZSide}.lean`
(cleanup task #4949); each of those files keeps its name as a one-line application.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey row) | `flipR_ne` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfFlipNe

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping the coordinate `i` of the word `p` gives a different node of the hypercube. -/
theorem flipR_ne {d : ℕ} (p : Fin d → Bool) (i : Fin d) : flipR p i ≠ p := by
  intro h
  exact bool_not_ne (p i) ((flipR_self p i).symm.trans (congrFun h i))

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfFlipNe
