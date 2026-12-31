module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Quantities of a treasure-hunt instance around the source (task #52, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #52 (2/2), 15 Nov 2026).  The two quantities of
[Bouchard2023Almost] §1.2 (PDF p.2–3) that its lower bound, Proposition 2.1 (§2, PDF p.6), is
stated in, read on a `GraphAgentInstance`.  The **source** `s` is the start of the hunter, agent `0`
(`w.start ⟨0, w.hteam⟩`: by `Compose.lean`, agent `i` of the program starts at `w.start i`, and
the goal `treasureHuntRead` follows agent `0`).  Distances are `SimpleGraph.dist` in the
underlying graph `w.H`.

* `srcRadius w`: "The maximum distance of any node from s is denoted by r and called the radius of
  the graph" (§1.2, PDF p.2), i.e. the eccentricity of `s`.  A node not reachable from `s` has
  `dist = 0` and so does not raise it (the paper's graphs are connected).
* `ballEdges w k`: the number of edges of the ball `B_k(G, s)`: "EK is the set of all edges of G
  whose at least one extremity is at distance smaller than k from u in G … The number of edges in
  ball Bk(G, s) … will be denoted by e(k, G)" (§1.2, PDF p.3).  An extremity counts only if it is
  reachable from `s` (so the junk `dist = 0` of an unreachable node is never read as "near").

No field of an existing structure changes; nothing else is defined.

| paper | Lean | status |
|---|---|---|
| radius `r` of `G` from `s` (§1.2, PDF p.2) | `srcRadius` | DEFINED |
| `e(k, G)`, edges of `B_k(G, s)` (§1.2, PDF p.3) | `ballEdges` | DEFINED |
-/

namespace MobilityMatters.Assemble.GraphAgents

/-- **The radius of the instance's graph from the source** ([Bouchard2023Almost] §1.2, PDF p.2): the
largest distance from the hunter's start `w.start ⟨0, _⟩` to a node of `w.H`. -/
noncomputable def srcRadius (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup fun v : Fin w.n => w.H.dist (w.start ⟨0, w.hteam⟩) v

/-- **The edge volume `e(k, G)` of the ball of radius `k` around the source**
([Bouchard2023Almost] §1.2, PDF p.3): the number of edges of `w.H` with at least one extremity
reachable from the hunter's start at distance smaller than `k`. -/
noncomputable def ballEdges (w : GraphAgentInstance) (k : ℕ) : ℕ :=
  {e : Sym2 (Fin w.n) | e ∈ w.H.edgeSet ∧
    ∃ v ∈ e, w.H.Reachable (w.start ⟨0, w.hteam⟩) v ∧ w.H.dist (w.start ⟨0, w.hteam⟩) v < k}.ncard

end MobilityMatters.Assemble.GraphAgents
