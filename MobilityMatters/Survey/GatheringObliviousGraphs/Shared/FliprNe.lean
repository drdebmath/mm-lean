module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# A node of the hypercube is not its own neighbour

Shared helper for the hypercube round-robin case files of [Cicerone2025Gathering]
(`HypercubeUPath3ClawOutQStayROntoNBackFIn`, `HypercubeUPath3ClawOutQStayROntoNBackFStay`,
`HypercubeUPath3ClawOutQStayROntoNStayFrozen`), which keep their local `flipR_ne'` as a thin
application of this lemma.

| Source | Lean name | Status |
| --- | --- | --- |
| a node differs from its neighbour along `i` (helper) | `flipR_ne'` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.FliprNe

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd)

/-- A node differs from each of its neighbours: `y = flipR y i` is false (stated as a rewrite
to `False`). -/
theorem flipR_ne' {d : ℕ} (y : Wd d) (i : Fin d) : y = flipR y i ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have := congrFun h i
  simp [flipR] at this

end MobilityMatters.Survey.GatheringObliviousGraphs.FliprNe
