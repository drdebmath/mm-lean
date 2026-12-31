module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Graphs.SpanningTreeDegree
public import MobilityMatters.Formalization.Framework.SpanningTreeQuantities

@[expose] public section

/-!
# `∆*` of a collision-free exploration instance (task #62, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #62 (2/4) and (3/4), C1-C2).  The genuine value of
`SpanningTreeQuantities` on the assembled models of the family `collision-free-exploration`:
`∆*` of the simple graph under the ports, `Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph`
([Czyzowicz2017Collisionfree], §3.2, p. 8 (printed; PDF p. 9)).  Nothing of
`Assemble/CollisionFree.lean` (the axes, the instances, `WellFormed`, `assemble`) changes.

**Non-vacuity (C1).**  On every admitted (well-formed) instance the graph under the ports is
connected (`wellFormed_toSimpleGraph_connected`, from the port walks of `CFGraph.Connected`) and
has at least two nodes, so `∆*` is attained by a spanning tree and `1 ≤ ∆* ≤ M.degree`
(`one_le_cfMinSpanningTreeDegree`, `cfMinSpanningTreeDegree_le_degree`).  An algorithm that
solves an instance has a uniform time bound on it (`timeBounded_of_solves`).

| statement | Lean | status |
|---|---|---|
| port walks are walks of the graph under the ports | `CFGraph.reachable_of_walkEnd` | PROVED |
| `PortsOk ∧ Connected` (and `0 < n`) gives a connected graph under the ports | `CFGraph.toSimpleGraph_connected_of_portsOk` (`PortsOk` is not needed: `CFGraph.toSimpleGraph_connected`) | PROVED |
| the degree under the ports is at most the number of ports | `CFGraph.toSimpleGraph_degree_le` | PROVED |
| a well-formed instance has `n ≥ 2` and a connected graph | `wellFormed_two_le_n`, `wellFormed_toSimpleGraph_connected` | PROVED |
| the genuine `∆*` | `cfSpanningTreeQuantities`, `cfSpanningTreeQuantities_minSpanningTreeDegree` (`rfl`) | DEFINED |
| `∆*` is attained on every admitted instance | `exists_cfMinSpanningTree` | PROVED |
| `1 ≤ ∆*(w) ≤ M.degree w` on every admitted instance | `one_le_cfMinSpanningTreeDegree`, `cfMinSpanningTreeDegree_le_degree` | PROVED |
| solving gives a uniform time bound | `settledBy_of_solves`, `timeBounded_of_solves` | PROVED |
-/

namespace MobilityMatters.Assemble.CollisionFree

open MobilityMatters.Formalization

/-! ## The graph under the ports -/

/-- **A port walk is a walk of the graph under the ports**: its end is reachable from its start
(a step along a port is an edge of `toSimpleGraph`, or stays on the node). -/
theorem CFGraph.reachable_of_walkEnd (g : CFGraph) :
    ∀ (ps : List ℕ) (v : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ),
      g.walkEnd v i ps = some (u, j) → g.toSimpleGraph.Reachable v u
  | [], v, i, u, j, h => by
      simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1]
  | p :: ps, v, i, u, j, h => by
      simp only [CFGraph.walkEnd] at h
      split_ifs at h with hp
      refine SimpleGraph.Reachable.trans ?_ (CFGraph.reachable_of_walkEnd g ps _ _ u j h)
      by_cases hv : g.nbr v p = v
      · rw [hv]
      · exact SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm hv, Or.inl ⟨p, hp, rfl⟩⟩)

/-- A connected port graph with a node is connected under the ports. -/
theorem CFGraph.toSimpleGraph_connected (g : CFGraph) (hc : g.Connected) (hn : 0 < g.n) :
    g.toSimpleGraph.Connected := by
  have : Nonempty (Fin g.n) := ⟨⟨0, hn⟩⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, inferInstance⟩
  obtain ⟨ps, h⟩ := hc u v
  unfold CFGraph.endNode at h
  obtain ⟨⟨x, j⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact g.reachable_of_walkEnd ps u 0 x j hx

/-- **The bridge** (APPROVAL C1): `PortsOk ∧ Connected` (with a node) gives a connected graph
under the ports. -/
theorem CFGraph.toSimpleGraph_connected_of_portsOk (g : CFGraph) (h : g.PortsOk ∧ g.Connected)
    (hn : 0 < g.n) : g.toSimpleGraph.Connected :=
  g.toSimpleGraph_connected h.2 hn

open Classical in
/-- Under a proper port labelling, the degree of a node under the ports is at most its number
of ports. -/
theorem CFGraph.toSimpleGraph_degree_le (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) :
    g.toSimpleGraph.degree v ≤ g.deg v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card (t := (Finset.range (g.deg v)).image (g.nbr v)) ?_).trans
    (Finset.card_image_le.trans (Finset.card_range _).le)
  intro u hu
  rw [SimpleGraph.mem_neighborFinset, CFGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at hu
  rw [Finset.mem_image]
  rcases hu.2 with ⟨p, hpd, rfl⟩ | ⟨p, hpd, hpu⟩
  · exact ⟨p, Finset.mem_range.2 hpd, rfl⟩
  · obtain ⟨h1, h2, -⟩ := hp.1 u p hpd
    subst hpu
    exact ⟨g.back u p, Finset.mem_range.2 h1, h2⟩

/-- A well-formed instance has at least two nodes (`TeamOk`). -/
theorem wellFormed_two_le_n {axes : CFAxes} {w : CFInstance} (hw : WellFormed axes w) :
    2 ≤ w.g.n := by
  have ht := hw.2.2.2.1
  cases h : axes.team <;> rw [h] at ht <;> simp only [TeamOk] at ht <;> omega

/-- The graph under the ports of a well-formed instance is connected. -/
theorem wellFormed_toSimpleGraph_connected {axes : CFAxes} {w : CFInstance}
    (hw : WellFormed axes w) : w.g.toSimpleGraph.Connected :=
  w.g.toSimpleGraph_connected hw.2.1 (by have := wellFormed_two_le_n hw; omega)

/-! ## `∆*` of an instance -/

/-- **The genuine `∆*`** of the assembled models of the family: the maximum degree of a minimum
degree spanning tree of the graph under the ports. -/
noncomputable def cfSpanningTreeQuantities (axes : CFAxes) (goal : CFGoal) :
    SpanningTreeQuantities (assemble axes goal) where
  minSpanningTreeDegree w := Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph

/-- The value of `cfSpanningTreeQuantities` (APPROVAL C2), by `rfl`. -/
theorem cfSpanningTreeQuantities_minSpanningTreeDegree (axes : CFAxes) (goal : CFGoal)
    (w : (assemble axes goal).World) :
    (cfSpanningTreeQuantities axes goal).minSpanningTreeDegree w =
      Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph := rfl

open Classical in
/-- **`∆*` is attained** on every admitted instance: some spanning tree of the graph under the
ports has every degree at most `∆*(w)`. -/
theorem exists_cfMinSpanningTree (axes : CFAxes) (goal : CFGoal)
    (w : (assemble axes goal).World) :
    ∃ T : SimpleGraph (Fin w.1.g.n), T ≤ w.1.g.toSimpleGraph ∧ T.IsTree ∧
      ∀ v, T.degree v ≤ (cfSpanningTreeQuantities axes goal).minSpanningTreeDegree w :=
  Graphs.exists_isTree_degree_le_minSpanningTreeDegree (wellFormed_toSimpleGraph_connected w.2)

/-- **`1 ≤ ∆*`** on every admitted instance (APPROVAL C1). -/
theorem one_le_cfMinSpanningTreeDegree (axes : CFAxes) (goal : CFGoal)
    (w : (assemble axes goal).World) :
    1 ≤ (cfSpanningTreeQuantities axes goal).minSpanningTreeDegree w := by
  have : Nontrivial (Fin w.1.g.n) := Fin.nontrivial_iff_two_le.2 (wellFormed_two_le_n w.2)
  exact Graphs.one_le_minSpanningTreeDegree (wellFormed_toSimpleGraph_connected w.2)

/-- **`∆* ≤ M.degree`** on every admitted instance (APPROVAL C1): the model's degree is the
largest number of ports of a node. -/
theorem cfMinSpanningTreeDegree_le_degree (axes : CFAxes) (goal : CFGoal)
    (w : (assemble axes goal).World) :
    (cfSpanningTreeQuantities axes goal).minSpanningTreeDegree w ≤
      (assemble axes goal).degree w := by
  classical
  refine Graphs.minSpanningTreeDegree_le_of_degree_le (wellFormed_toSimpleGraph_connected w.2)
    fun v => ?_
  exact (w.1.g.toSimpleGraph_degree_le w.2.1 v).trans
    (Finset.le_sup (f := w.1.g.deg) (Finset.mem_univ v))

/-! ## Solving gives a uniform time bound -/

/-- **An algorithm that solves an instance settles**: every agent stops (`AllStop`), and a
stopped agent stays where it is, so no agent moves after the latest stop. -/
theorem settledBy_of_solves {axes : CFAxes} {alg : CFAlgo} {w : CFInstance}
    (h : Solves axes alg w) : ∃ T, SettledBy axes alg w T := by
  choose t ht using h.2.2
  refine ⟨Finset.univ.sup t, settledBy_of_stoppedBy axes alg w fun i => ?_⟩
  have hle : t i ≤ lastWake w + Finset.univ.sup t :=
    (Finset.le_sup (f := t) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
  rw [hs, run_add_of_stopped axes alg w _ i (ht i).1 s]
  exact (ht i).1

/-- In the assembled model, solving an instance gives a uniform time bound on it. -/
theorem timeBounded_of_solves (axes : CFAxes) (goal : CFGoal) (alg : (assemble axes goal).Algo)
    (w : (assemble axes goal).World) (h : (assemble axes goal).Solves alg w) :
    (assemble axes goal).timeBounded alg w :=
  settledBy_of_solves h

end MobilityMatters.Assemble.CollisionFree
