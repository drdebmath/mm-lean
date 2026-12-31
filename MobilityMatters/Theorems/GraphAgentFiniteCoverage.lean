module

public import MobilityMatters.Theorems.FiniteDeterministicOrbit

@[expose] public section

/-!
# Finite coverage for a deterministic port-graph agent

Linkage (audit task 327): class (d), a standalone result with no user. No file imports it and
the umbrella `MobilityMatters.lean` does not import it (nor `FiniteDeterministicOrbit.lean`),
so neither is reachable from the umbrella. It states no generated row.

For a fixed graph and finite-state Moore agent, every node ever visited is visited
within the number of node/state configurations, without any halting assumption.
Thus ordinary one-time coverage from every start is equivalent to a finite bounded
condition. This is a graph-agent specialization of the existing generic first-hit
theorem, not an independent orbit result; the cycle example specializes the existing
exploration-with-stop witness. Unlike that witness, the generic coverage condition
requires no halting. It is not perpetual exploration (infinitely many visits), a
memory lower bound, or a source-model equivalence.

The bound is mathematical, not by itself an executable decision procedure for
arbitrary graph and agent functions. `PortGraph` does not require connectedness or
simplicity; invalid exit ports retain the existing stationary semantics. The agent
and graph are fixed, time zero counts, and the all-starts condition is vacuous when
`n = 0`. An agent's `init` ensures its state type is nonempty.
-/

namespace MobilityMatters.Theorems.GraphAgentFiniteCoverage

open MobilityMatters.Theorems.ExplorationKnownN
open MobilityMatters.Theorems.FiniteDeterministicOrbit

/-- Every eventually visited node has a visit strictly before the number of
complete configurations, even when the agent never halts. -/
theorem visit_lt_configurations {n : ℕ} {S : Type} [Fintype S]
    (A : MooreAgent S) (G : PortGraph n) (v w : Fin n)
    (h : ∃ t, A.pos G v t = w) :
    ∃ t < n * Fintype.card S, A.pos G v t = w := by
  classical
  let P : Fin n × S → Prop := fun c => c.1 = w
  have hex : ∃ t, P ((A.step G)^[t] (v, A.init)) := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by simpa [P, MooreAgent.pos, graphAgent_run_eq_iterate] using ht⟩
  obtain ⟨t, ht, hp⟩ := exists_hit_lt_card (A.step G) (v, A.init) P hex
  refine ⟨t, ?_, ?_⟩
  · simpa using ht
  · simpa [P, MooreAgent.pos, graphAgent_run_eq_iterate] using hp

/-- One-time coverage for all starts is exactly the bounded finite condition;
this quantifies over starts before targets and does not assert termination. -/
theorem coverage_iff_bounded {n : ℕ} {S : Type} [Fintype S]
    (A : MooreAgent S) (G : PortGraph n) :
    (∀ v w : Fin n, ∃ t, A.pos G v t = w) ↔
      ∀ v w : Fin n, ∃ t < n * Fintype.card S, A.pos G v t = w := by
  constructor
  · intro h v w
    exact visit_lt_configurations A G v w (h v w)
  · intro h v w
    obtain ⟨t, _, ht⟩ := h v w
    exact ⟨t, ht⟩

/-- Nonvacuity for positive-size graphs: the previously verified terminating
clockwise agent covers every oriented cycle of size at least three under the
bounded condition. This example does not itself witness a nonhalting run. -/
theorem orientedCycle_bounded_coverage (n : ℕ) (hn : 3 ≤ n) :
    ∀ v w : Fin n, ∃ t < n * n,
      (clockwiseAgent n (by omega)).pos (orientedCycle n) v t = w := by
  intro v w
  have h := orientedCycle_explored n hn v
  obtain ⟨H, _, hcover⟩ := h
  obtain ⟨t, _, ht⟩ := hcover w
  simpa using visit_lt_configurations (clockwiseAgent n (by omega))
    (orientedCycle n) v w ⟨t, ht⟩

end MobilityMatters.Theorems.GraphAgentFiniteCoverage
