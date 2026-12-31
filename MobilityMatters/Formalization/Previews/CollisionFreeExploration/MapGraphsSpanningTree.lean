module

public import MobilityMatters.Formalization.Framework.SpanningTreeQuantities
public import MobilityMatters.Formalization.TeamFromInstance.OmegaEach
public import MobilityMatters.Assemble.CollisionFreeSpanningTree
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.MapGraphs
public import MobilityMatters.Survey.CollisionFreeExploration.Graphs

@[expose] public section

/-!
# Statement preview: `∆*` rows of `collision-free-exploration/map-graphs` (task #62, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/CollisionFreeExploration/MapGraphs.lean`, namespace
`Claims.collision_free_exploration`, for the 2 entries the coordinator approved (APPROVAL #62
(1/4)-(4/4), notes of 16 Nov 2026). They are written here in the namespace
`Previews.collision_free_exploration` so that they do not clash with the generated names. Each
is a statement only: no proof of the bounds is given (status STATED ONLY). In the generated file
they need the imports of `Formalization.Framework.SpanningTreeQuantities` and
`Formalization.TeamFromInstance.OmegaEach` (both with Core-only closures).

**Source.** [Czyzowicz2017Collisionfree], the HAL report the survey checked; pages are cited as
`p. N (printed; PDF p. N+1)`, since the existing rows of #38 cite PDF pages.
- The definition of `∆*`, §3.2, p. 8 (printed; PDF p. 9): "Define ∆*(G) = ∆(T), where T is a
  minimum degree spanning tree of G."  `∆*` is an **integer**
  (`Graphs.minSpanningTreeDegree`, `Graphs/SpanningTreeDegree.lean`).
- Proposition 3.3, p. 9 (printed; PDF p. 10): agents `λ1, …, λk`, `1 ≤ k ≤ n`, at pairwise
  different nodes, running Network-Exploration, get "collision-free exploration strategies of
  length n∆*(G)" (exact, no constant).
- Theorem 3.4, p. 9 (printed; PDF p. 10): "The collision-free exploration time of any network G
  is Θ(n∆*(G))."  The lower half (proof, pp. 9-10 (printed; PDF pp. 10-11)): strategies of
  length at most `nt/2` for the `n` agents give a fractional spanning tree of degree `t`
  (LP (6)-(9)); by Claim [11] a spanning tree of degree at most `t + 2`; with `t = ∆* − 3` a
  contradiction; for `∆* ≤ 3` every strategy has length `Ω(n)`.
- The survey's precondition "the fractional relaxation of the linear program for a spanning tree
  of minimum degree bounds the number of rounds" is this **route of the proof** (LP (6)-(9) and
  Claim [11]); the quantity of the bound is the integer `∆*`, not the LP value.
- The lower side is the **`n`-agent placement** ("n agents, one on every node", the survey's
  other precondition): `M.team w = M.size w`.  The paper's exploration time is the worst case
  over the placements (p. 4-5 (printed; PDF pp. 5-6)), and the LP argument sums over all `n`
  agents; the upper side (Prop 3.3) holds for every team.

**Quantity.** Both rows take an extra explicit argument `(Q : SpanningTreeQuantities M)`, as the
rows of #49 take `GraphQuantities`. `Q` is free, so `Q := 0` would make the lower row trivial
(APPROVAL C2): the `*_at_model` definitions below pin each row at `model_map_graphs` with the
family's genuine value `cfSpanningTreeQuantities axes_map_graphs familyGoal`, and the
`*_at_model_iff` lemmas unfold them (`Iff.rfl`) to `∆*` of the graph under the ports.

**Non-vacuity** (APPROVAL C1): `∆*` is attained and `1 ≤ ∆* ≤ M.degree` on every admitted
instance (`Assemble/CollisionFreeSpanningTree.lean`); the premise of the lower row is met:
`map_graphs_full_team_solved` gives one algorithm that solves, within a uniform time, an admitted
instance with `n` agents on `n` nodes for every `n ≥ 2` (`graph_solvable`, the star).

| entry | source | Lean | status |
|---|---|---|---|
| map-graphs, lower bound 0 (`Ω(n∆*)`, `n` agents) | Thm 3.4, p. 9 (printed; PDF p. 10), proof pp. 9-10 (printed; PDF pp. 10-11) | `obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0` | STATED ONLY |
| map-graphs, optimality time (`Θ(n∆*)` for every graph) | Prop 3.3 and Thm 3.4, p. 9 (printed; PDF p. 10) | `obligation_optimal_time_map_graphs` | STATED ONLY |
| the two rows pinned at the model with the genuine `∆*` | APPROVAL C2 | `*_at_model`, `*_at_model_iff` | DEFINED; the iff PROVED (`Iff.rfl`) |
| the lower row's premise is met | `graph_solvable`, `starInst_wf` | `map_graphs_full_team_solved` | PROVED |
| result row `obligation_Czyzowicz2017Collisionfree_map_graphs_0` | -- | unchanged (IDENTICAL, PROVED in `Survey/CollisionFreeExploration/Graphs.lean`); its `O(n∆*)` is carried by the upper side of `obligation_optimal_time_map_graphs` (APPROVAL C4) | not restated |
-/

namespace Previews

open MobilityMatters.Formalization

namespace collision_free_exploration

/-! ## The variant `map_graphs` -/

/-- **Survey lower bound [Czyzowicz2017Collisionfree]** on the measure `time`: at least
\\Omega(n\\Delta^*). Bottleneck: congestion at a node.
Source: [Czyzowicz2017Collisionfree] **Theorem 3.4, p. 9 (printed; PDF p. 10)**: "The
collision-free exploration time of any network G is Θ(n∆*(G))"; the lower half, proof pp. 9-10
(printed; PDF pp. 10-11): no strategies of length at most `n(∆* − 3)/2` exist for the `n`
agents, and every strategy has length `Ω(n)`.
`∆*` (`Q.minSpanningTreeDegree`) is the integer maximum degree of a minimum degree spanning tree
(p. 8 (printed; PDF p. 9)). The survey's precondition on the fractional relaxation of the LP is
the route of the proof (LP (6)-(9) and Claim [11]), not a quantity of the statement.
Precondition "`n` agents, one on every node": `M.team w = M.size w`, the `n`-agent placement.
Per instance, with one constant for every network (APPROVAL R1): every algorithm that solves an
admitted instance with `n` agents within a uniform time takes time at least `n∆* / c`. -/
def obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0 (M : Model)
    (Q : SpanningTreeQuantities M)
    (hassumptions : M.assumptions = Claims.collision_free_exploration.assumptions_map_graphs) :
    Prop :=
  NeedsOmegaTimeEachOn M (fun w => M.size w * Q.minSpanningTreeDegree w)
    (fun w => M.team w = M.size w)

/-- **Survey optimality**: the measure `time` of the variant "Labelled graphs, with a map, any
number of agents" is tight. $\\Theta(n\\Delta^*)$ for every graph.
Upper side: [Czyzowicz2017Collisionfree] **Proposition 3.3, p. 9 (printed; PDF p. 10)**: with
Network-Exploration, the agents `λ1, …, λk`, `1 ≤ k ≤ n`, at pairwise different nodes, get
"collision-free exploration strategies of length n∆*(G)": one algorithm, the time at most
`n∆*` (exactly, `Bound.atMost`) on every instance, for every team.
Lower side: **Theorem 3.4, p. 9 (printed; PDF p. 10)**, proof pp. 9-10 (printed; PDF
pp. 10-11): `NeedsOmegaTimeEachOn` on the `n`-agent placement `M.team w = M.size w`, as in
`obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0` (APPROVAL R3: the restriction to `n`
agents is on the lower side only).
`∆*` is integral (p. 8 (printed; PDF p. 9)); the LP is the route of the lower-bound proof. -/
def obligation_optimal_time_map_graphs (M : Model) (Q : SpanningTreeQuantities M)
    (hassumptions : M.assumptions = Claims.collision_free_exploration.assumptions_map_graphs) :
    Prop :=
  ThetaBoundTimeEach M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun w => M.size w * Q.minSpanningTreeDegree w))
    (fun w => M.size w * Q.minSpanningTreeDegree w) (fun w => M.team w = M.size w)

/-! ## The rows pinned at the model with the genuine `∆*` (APPROVAL C2) -/

section Pinned

open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Assemble.CollisionFree

/-- The lower row at `model_map_graphs`, with `∆*` of the graph under the ports. -/
def obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model : Prop :=
  obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0 model_map_graphs
    (cfSpanningTreeQuantities axes_map_graphs familyGoal) model_map_graphs_assumptions

/-- The optimality row at `model_map_graphs`, with `∆*` of the graph under the ports. -/
def obligation_optimal_time_map_graphs_at_model : Prop :=
  obligation_optimal_time_map_graphs model_map_graphs
    (cfSpanningTreeQuantities axes_map_graphs familyGoal) model_map_graphs_assumptions

/-- The pinned value is `Graphs.minSpanningTreeDegree` of the graph under the ports (`rfl`). -/
theorem map_graphs_minSpanningTreeDegree (w : model_map_graphs.World) :
    (cfSpanningTreeQuantities axes_map_graphs familyGoal).minSpanningTreeDegree w =
      MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph := rfl

/-- The pinned lower row, unfolded: `n · ∆*(G)` on the instances with `n` agents. -/
theorem obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model_iff :
    obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model ↔
      NeedsOmegaTimeEachOn model_map_graphs
        (fun w => w.1.g.n * MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph)
        (fun w => w.1.k = w.1.g.n) := Iff.rfl

/-- The pinned optimality row, unfolded. -/
theorem obligation_optimal_time_map_graphs_at_model_iff :
    obligation_optimal_time_map_graphs_at_model ↔
      ThetaBoundTimeEach model_map_graphs (Bound.finite) (Bound.finite) (Bound.finite)
        (Bound.atMost fun w =>
          w.1.g.n * MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph)
        (fun w => w.1.g.n * MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph)
        (fun w => w.1.k = w.1.g.n) := Iff.rfl

/-- **Non-vacuity of `∆*`** at the model (APPROVAL C1): `1 ≤ ∆*(w) ≤ M.degree w`. -/
theorem map_graphs_minSpanningTreeDegree_bounds (w : model_map_graphs.World) :
    1 ≤ (cfSpanningTreeQuantities axes_map_graphs familyGoal).minSpanningTreeDegree w ∧
      (cfSpanningTreeQuantities axes_map_graphs familyGoal).minSpanningTreeDegree w ≤
        model_map_graphs.degree w :=
  ⟨one_le_cfMinSpanningTreeDegree _ _ w, cfMinSpanningTreeDegree_le_degree _ _ w⟩

/-- **The premise of the lower row is met** (APPROVAL C1): one algorithm (the phase algorithm
with the reversible depth-first schedule, `graph_solvable`) solves, within a uniform time, an
admitted instance with `n` agents on `n` nodes (the star, `starInst n`) for every `n ≥ 2`. -/
theorem map_graphs_full_team_solved :
    ∃ alg : model_map_graphs.Algo, ∀ n, 2 ≤ n → ∃ w : model_map_graphs.World,
      model_map_graphs.size w = n ∧ model_map_graphs.team w = model_map_graphs.size w ∧
        model_map_graphs.admits alg w ∧ model_map_graphs.Solves alg w ∧
          model_map_graphs.timeBounded alg w := by
  obtain ⟨alg, h⟩ := MobilityMatters.Survey.CollisionFreeExploration.Graphs.graph_solvable
    axes_map_graphs MobilityMatters.Survey.CollisionFreeExploration.Graphs.flowAxes_map_graphs
    rfl
  refine ⟨alg, fun n hn => ?_⟩
  refine ⟨⟨MobilityMatters.Survey.CollisionFreeExploration.Labelled.starInst n,
    MobilityMatters.Survey.CollisionFreeExploration.Labelled.starInst_wf _ rfl (Or.inr rfl) n hn⟩,
    rfl, rfl, trivial, h _, timeBounded_of_solves _ _ alg _ (h _)⟩

end Pinned

end collision_free_exploration

end Previews
