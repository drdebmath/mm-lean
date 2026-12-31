module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Abstract
public import MobilityMatters.Survey.BfsAgents.Dispersed.Leader
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfs
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Assembly

@[expose] public section

/-!
# bfs-agents / dispersed: the algorithm on the abstract run (subtask of hub task 398)

[Chand2025Trees]: a rule meeting `AbsSpec` exists.
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

/-- **The algorithm** ([Chand2025Trees] Thm 5.x, without a known `λ`): a rule and an output map
that build a BFS tree from a dispersed start of `k = n` agents in
`O(min(diam·Δ, m log n) + n log n + Δ log² n)` rounds with `O(log n)`-bit records. -/
theorem exists_absSpec : ∃ step : Step, ∃ out : Out, ∃ C : ℕ, AbsSpec step out C := by
  exact absSpec_of_pieces exists_leaderPhase exists_degBfs exists_levelBfs

end MobilityMatters.Survey.BfsAgents.DispersedAbs
