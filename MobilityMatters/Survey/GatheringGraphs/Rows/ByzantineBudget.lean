module

public import MobilityMatters.Formalization.Bound.GatheringGraphs.WeakByzantine
public import MobilityMatters.Formalization.Bound.GatheringGraphs.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakUnknown
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongKnown
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongUnknown

@[expose] public section

/-!
# The upper rows of Byzantine gathering at their bound statements

Hub task #7067, generator step of 25 Dec 2026.  The three rows are read over the families of models with
a fault budget `f` and dormant agents (`FaultBudgetWakeModels.lean`), with the number of good agents
bounded as in the sources.  The proofs are those of hub tasks #7072 to #7075; this file only
combines them.

| source | Lean name | status |
|---|---|---|
| [Dieudonne2014Mischief] Thm 3.10 (p. 1:14) and Thm 3.6 (p. 1:10), with their times | `obligation_Dieudonne2014Mischief_weak_byzantine_0` | PROVED; weaker than the source by V1 |
| [Dieudonne2014Mischief] Thm 4.5 (p. 1:24) and Thm 4.6 (p. 1:25) | `obligation_Dieudonne2014Mischief_byzantine_0` | PROVED; weaker than the source by V1 |
| [Bouchard2016Byzantine] Thm 3.3 (p. 5) and Thm 4.3 (p. 18) | `obligation_Bouchard2016Byzantine_byzantine_1` | PROVED; weaker than the source by V1 |

V1 (`FaultBudgetRows.lean`): the goal of the rows does not ask that the common declaration is the first
one.  The versions that ask it are proved too: `dieudonne36_strictTime`, `dieudonne310_strictTime`,
`dieudonne45_strict`, `dieudonne46_strict`, `bouchard33_strict`, `bouchard43_strict`.  The other
deviations (V2 to V5) are listed in that file.
-/

namespace MobilityMatters.Survey.GatheringGraphs.RowsByzantineBudget

open MobilityMatters.Survey.GatheringGraphs

/-- **[Dieudonne2014Mischief], Theorems 3.10 and 3.6**, with their times, at the bound row. -/
theorem obligation_Dieudonne2014Mischief_weak_byzantine_0 :
    Claims.gathering_graphs.obligation_Dieudonne2014Mischief_weak_byzantine_0_at_model :=
  ⟨FaultBudget.WeakUnknown.dieudonne310_time, FaultBudget.WeakKnown.dieudonne36_time⟩

/-- **[Dieudonne2014Mischief], Theorems 4.5 and 4.6**, at the bound row. -/
theorem obligation_Dieudonne2014Mischief_byzantine_0 :
    Claims.gathering_graphs.obligation_Dieudonne2014Mischief_byzantine_0_at_model :=
  ⟨FaultBudget.StrongKnown.dieudonne45_holds, FaultBudget.StrongUnknown.dieudonne46_holds⟩

/-- **[Bouchard2016Byzantine], Theorems 3.3 and 4.3**, at the bound row. -/
theorem obligation_Bouchard2016Byzantine_byzantine_1 :
    Claims.gathering_graphs.obligation_Bouchard2016Byzantine_byzantine_1_at_model :=
  ⟨FaultBudget.StrongKnown.bouchard33_holds, FaultBudget.StrongUnknown.bouchard43_holds⟩

end MobilityMatters.Survey.GatheringGraphs.RowsByzantineBudget
