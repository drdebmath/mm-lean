module

public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabelsCore

@[expose] public section

/-!
# Quantities of a rendezvous instance (task #48, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #48 (1/3)–(3/3), 15 Nov 2026).  Two quantities of a
`GraphAgentInstance` that rendezvous lower bounds of the survey are stated in and that the
abstract `Model` does not carry.  They are used as the quantity `q` of
`Formalization.Model.WithNat` (`Formalization/Framework/NatQuantity.lean`); no field of an existing
structure changes.  Distances are `SimpleGraph.dist` in the underlying graph `w.H`; the initial
distance `d` is `GraphAgentsArbitraryLabels.startDistance` (the largest distance between two
start nodes, the distance between the agents for a team of two).

* `startBall w`: `z(D)` of [Bhagat2024Deterministic] (arXiv; Theorem 2.2, PDF p.19 = printed
  p.19), "the number of nodes within distance `D` of a node", `D` the initial distance.  It is read
  as the **largest** ball of radius `d` around a start node; a node counts only if it is reachable
  from that start (so the junk value `dist = 0` of an unreachable node is never read as "near").
  On the witnesses of Theorem 2.2 (a ball of the `Δ`-regular tree of radius larger than `d + t`,
  see the docstring of the statement) both start nodes have the same ball, equal to `z(d)`.
* `leaves w`: the number `ν` (`ℓ`) of leaves (nodes of degree one) of the graph,
  [Fraigniaud2013Delays] §1.1 (PDF p.2 = printed p.2).  **Not used by a statement of this task**:
  the coordinator's gate of APPROVAL #48 (2/3) for the entries that need it failed (the model's
  memory measure is not the paper's), so those entries stay report-only; the quantity is defined
  here as approved, for the follow-up.

| paper | Lean | status |
|---|---|---|
| `z(D)`, nodes within distance `D` of a node ([Bhagat2024Deterministic] Thm 2.2, p.19) | `startBall` | DEFINED |
| `ν`, the number of leaves ([Fraigniaud2013Delays] §1.1, p.2) | `leaves` | DEFINED (unused) |
-/

namespace MobilityMatters.Assemble.GraphAgents

/-- **The ball volume `z(d)` at the initial distance** ([Bhagat2024Deterministic] Theorem 2.2,
PDF p.19 = printed p.19): the largest number, over the start nodes, of nodes of `w.H` reachable from
the start node at distance at most the initial distance `d`
(`GraphAgentsArbitraryLabels.startDistance w`). -/
noncomputable def startBall (w : GraphAgentInstance) : ℕ := by
  classical
  exact Finset.univ.sup fun i : Fin w.team =>
    (Finset.univ.filter fun v : Fin w.n =>
      w.H.Reachable (w.start i) v ∧
        w.H.dist (w.start i) v ≤ GraphAgentsArbitraryLabels.startDistance w).card

/-- **The number of leaves** `ν` of the instance's graph ([Fraigniaud2013Delays] §1.1, PDF p.2 =
printed p.2): the nodes of `w.H` of degree one. -/
noncomputable def leaves (w : GraphAgentInstance) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : Fin w.n => w.H.degree v = 1).card

end MobilityMatters.Assemble.GraphAgents
