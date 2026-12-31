module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-! The legacy-free measures of collaborative exploration (task 90, 16 Nov 2026): the depth, the
maximum degree, the moves granted, the sequential schedules and the offline optimum read only the
core of the graph-agent engine (`Assemble/GraphAgents/Core.lean`).  Split from
`Assemble/CollaborativeExploration.lean`, which imports this module and keeps the readings over the
legacy team assembler (`moveBound`, `uniformMeasures`, `measures`); the namespace and the full
names are unchanged. -/

namespace MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents

/-- Depth from the common starting node, measured in graph edges. -/
noncomputable def depth (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup fun v : Fin w.n => w.H.dist (w.start ⟨0, w.hteam⟩) v

/-- The graph's maximum degree; `w.D` is only a port-capacity upper bound. -/
noncomputable def maxDegree (w : GraphAgentInstance) : ℕ := by
  classical
  letI := w.hAdj
  exact Finset.univ.sup fun v : Fin w.n => w.H.degree v

/-- The number of moves granted by the adversary up to round `T`: the activations of
agents, each one charged whether or not the activated agent changes its position.

This is the cost of asynchronous collective tree exploration in the sources. In
[Cosson2024Potential], [Cosson2025Asynchronous] (rule S4) and [Cosson2026Polylog] the
agent selected by the adversary must traverse an adjacent edge, so every step is a move;
[Cosson2023BFDN] (Proposition 6) charges every allowed move `Σ M_t^i`, also when the robot
does not use it. Counting only position changes would make a stay free: the program in
which one agent runs a single-agent traversal and the others stay would cost `2 (n - 1)`,
contradicting the `Ω(log² k)` regret lower bound of [Cosson2025Asynchronous]
(Theorem 3.2). -/
noncomputable def moves {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (T : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.range T, ∑ i : Fin a.program.agents,
    if i ∈ e.sched t then 1 else 0

/-- At most one agent is activated in each round.  Empty rounds are permitted;
the timing predicate supplies the applicable fairness requirement. -/
def sequential {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  ∀ t i j, i ∈ e.sched t → j ∈ e.sched t → i = j

/-- An offline synchronous traversal on the given graph, with the given initial
positions. Its positions may depend on the entire graph. -/
structure OfflinePlan (w : GraphAgentInstance) where
  position : ℕ → Fin w.team → Fin w.n
  initial : ∀ i, position 0 i = w.start i
  step : ∀ t i, position (t + 1) i = position t i ∨
    w.H.Adj (position t i) (position (t + 1) i)

/-- The graph is covered within `T` synchronous rounds by an offline plan. -/
def OfflineBound (w : GraphAgentInstance) (T : ℕ) : Prop :=
  ∃ p : OfflinePlan w, ∀ v : Fin w.n, ∃ t ≤ T, ∃ i, p.position t i = v

/-- The exact offline optimum. `none` means that no finite offline plan exists;
no default value is used in place of an optimum. -/
noncomputable def offlineTime (w : GraphAgentInstance) : Option ℕ := by
  classical
  exact if h : ∃ T, OfflineBound w T then some (Nat.find h) else none

theorem offlineTime_spec (w : GraphAgentInstance) (t : ℕ)
    (h : offlineTime w = some t) : OfflineBound w t := by
  classical
  unfold offlineTime at h
  split at h
  next hex =>
    have heq : Nat.find hex = t := Option.some.inj h
    rw [← heq]
    exact Nat.find_spec hex
  next => contradiction

theorem offlineTime_min (w : GraphAgentInstance) (t T : ℕ)
    (h : offlineTime w = some t) (hb : OfflineBound w T) : t ≤ T := by
  classical
  unfold offlineTime at h
  split at h
  next hex =>
    have heq : Nat.find hex = t := Option.some.inj h
    rw [← heq]
    exact Nat.find_min' hex hb
  next => contradiction

end MobilityMatters.Assemble.CollaborativeExploration
