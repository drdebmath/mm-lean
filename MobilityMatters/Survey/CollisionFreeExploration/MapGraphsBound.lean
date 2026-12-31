module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.MapGraphs
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.MapGraphsNetworkExploration

@[expose] public section

/-!
# Collision-free exploration, `map-graphs`: Proposition 3.3 with its bound `n ∆*` (hub task 7296)

The generated row `obligation_Czyzowicz2017Collisionfree_map_graphs_0` lost the time bound of its
source, and its proof (`Graphs.lean`) uses a map-free schedule of exponential time.  This file states
the bound of the source over the same model `Models.model_map_graphs`, and proves it.

**Source** ([Czyzowicz2017Collisionfree], HAL report; `p. N` printed is PDF p. `N + 1`).
* §2, pp. 4-5 (PDF pp. 5-6): a route `(v₀, …, v_l)` has length `l`, two consecutive nodes are equal
  or adjacent, and it is a route of `λ` if `λ` is at `v_i` at the end of round `i` and "does not move
  in any round `r > l`"; an exploration strategy is a closed route of `λ` that covers `G`.
* §3.2, p. 8 (PDF p. 9): "`∆*(G) = ∆(T)`, where `T` is a minimum degree spanning tree of `G`".
* Proposition 3.3, p. 9 (PDF p. 10): with Algorithm Network-Exploration the routes of the agents
  `λ1, …, λk`, `1 ≤ k ≤ n`, at pairwise different nodes, "are collision-free exploration strategies
  of length `n∆*(G)`".

| source | Lean name | status |
|---|---|---|
| Prop. 3.3, p. 9 (PDF p. 10): collision-free exploration strategies of length exactly `n ∆*(G)` | `Proposition33`, proof `proposition33` | PROVED for `2 ≤ k ≤ n`, the teams of the model |
| row `obligation_Czyzowicz2017Collisionfree_map_graphs_0` with the bound of the source, time at most `n ∆*` | `RestatedRow`, at the model `RestatedRowAtModel`, proof `restatedRow_at_model` | PROVED |
| the same row as generated since 26 Dec 2026 | `obligation_Czyzowicz2017Collisionfree_map_graphs_0` | PROVED |
| (ours) the bound is met: with `n` agents the last move is in round `n ∆*`, so `time = n ∆*` | `networkExploration_time_eq` | PROVED |

**The program** is the paper's Network-Exploration (`MapGraphsNetwork.netAlg`, hub task 901): the
same minimum degree spanning tree and the same colouring of its edges with `∆*` colours for all
agents, chosen from the map (the paper takes the lexicographically first ones; here a fixed choice),
and in round `r` the edge of colour `r mod ∆*` is crossed.

**What "exactly" means.**  The length of a strategy counts the rounds up to the decision that the
exploration is completed, and it may end with rounds in which the agent stays.  `IsStrategies` says
so: every agent is still running after `l` rounds and decides in the next step.  The measure `time`
of the model is the round of the last move of the team; it is at most `n ∆*` for every team, and can
be smaller for a small team, since the colour of the last round may be missing at every agent.  For
`k = n` it is equal to `n ∆*` (`networkExploration_time_eq`).

**Not covered:** a single agent, `k = 1`, which the proposition admits.  The worlds of the variant
have `2 ≤ k ≤ n` (`TeamOk`; ruling of hub task 186, recorded at `model_map_graphs`).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.MapGraphsBound

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Labelled
open MobilityMatters.Survey.CollisionFreeExploration.MapTrees
open MobilityMatters.Survey.CollisionFreeExploration.MapGraphsNetwork

/-! ## The statements -/

/-- **Collision-free exploration strategies of length `l`** [Czyzowicz2017Collisionfree, §2,
pp. 4-5 (PDF pp. 5-6)]: the routes of the agents of `w` under `alg` in the rounds `0, …, l`. -/
structure IsStrategies (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (l : ℕ) : Prop where
  /-- The route starts at the start node of the agent. -/
  start : ∀ i, pos axes alg w 0 i = w.start i
  /-- Consecutive nodes of the route are equal or adjacent. -/
  route : ∀ t i, pos axes alg w (t + 1) i = pos axes alg w t i ∨
    w.g.toSimpleGraph.Adj (pos axes alg w t i) (pos axes alg w (t + 1) i)
  /-- The route is closed: after `l` rounds the agent is back at its start node. -/
  closed : ∀ i, pos axes alg w l i = w.start i
  /-- The route covers the graph within its length. -/
  covers : ∀ i v, ∃ t, t ≤ l ∧ pos axes alg w t i = v
  /-- Two agents are never on one node. -/
  collisionFree : ∀ t i j, i ≠ j → pos axes alg w t i ≠ pos axes alg w t j
  /-- The agent does not move in any round after the round `l`. -/
  rests : ∀ i s, pos axes alg w (l + s) i = pos axes alg w l i
  /-- During the `l` rounds the agent has not decided that the exploration is completed. -/
  running : ∀ i t, t ≤ l → (run axes alg w t i).stopped = false
  /-- After the `l` rounds the agent decides that the exploration is completed. -/
  decides : ∀ i, (run axes alg w (l + 1) i).stopped = true

/-- **Proposition 3.3** of [Czyzowicz2017Collisionfree], p. 9 (PDF p. 10), over the model of the
variant: one algorithm gives, on every connected labelled graph `G` with a map and for every team at
pairwise different nodes, collision-free exploration strategies of length exactly `n ∆*(G)`. -/
def Proposition33 : Prop :=
  ∃ alg : model_map_graphs.Algo, ∀ w : model_map_graphs.World,
    model_map_graphs.Solves alg w ∧
      IsStrategies axes_map_graphs alg.1 w.1
        (w.1.g.n * MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph)

/-- **The result row with the bound of its source** (Proposition 3.3, p. 9, PDF p. 10): the text
proposed for `obligation_Czyzowicz2017Collisionfree_map_graphs_0`.  One algorithm, for every team,
with time at most `n ∆*`, constant one.  `Q` is bound to the genuine `∆*` in
`RestatedRowAtModel`. -/
def RestatedRow (M : Model) (Q : SpanningTreeQuantities M)
    (_hassumptions : M.assumptions =
      Claims.collision_free_exploration.assumptions_map_graphs) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun w => M.size w * Q.minSpanningTreeDegree w))

/-- The restated row at the model of the variant, with `∆*` of the graph under the ports. -/
def RestatedRowAtModel : Prop :=
  RestatedRow model_map_graphs (cfSpanningTreeQuantities axes_map_graphs familyGoal)
    model_map_graphs_assumptions

/-! ## The proofs -/

/-- The axes of the variant give the agents labelled nodes, a map and full coverage. -/
theorem mapAxes_map_graphs : MapAxes axes_map_graphs := ⟨rfl, rfl, rfl⟩

/-- In one round an agent stays or crosses an edge of the graph under the ports. -/
theorem pos_succ_adj (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (hP : w.g.PortsOk) (t : ℕ)
    (i : Fin w.k) : pos axes alg w (t + 1) i = pos axes alg w t i ∨
      w.g.toSimpleGraph.Adj (pos axes alg w t i) (pos axes alg w (t + 1) i) := by
  by_cases h1 : t < w.wake i
  · left; unfold pos; rw [run_succ_of_asleep axes alg w t i h1]
  cases h2 : (run axes alg w t i).stopped with
  | true => left; unfold pos; rw [run_succ_of_stopped axes alg w t i h2]
  | false =>
    unfold pos
    rw [run_succ_of_awake axes alg w t i (by omega) h2]
    generalize alg.act _ _ = a
    cases a with
    | stay => exact Or.inl rfl
    | stop => exact Or.inl rfl
    | move p =>
      by_cases hp : p < w.g.deg (run axes alg w t i).pos
      · right
        simp only [applyAct, CFGraph.after, ite_eq_left hp]
        exact (SimpleGraph.fromRel_adj _ _ _).2
          ⟨(hP.2.1 _ p hp).symm, Or.inl ⟨p, hp, rfl⟩⟩
      · left
        simp only [applyAct, CFGraph.after, ite_eq_right hp]

/-- Network-Exploration as an algorithm of the model of the variant. -/
noncomputable def networkExploration : model_map_graphs.Algo :=
  ⟨netAlg, netAlg_admissible axes_map_graphs⟩

/-- All agents of a world of the variant start in round `0`. -/
theorem wake_eq_zero (w : model_map_graphs.World) (i : Fin w.1.k) : w.1.wake i = 0 :=
  w.2.2.2.2.2.2.1 rfl i

/-- `∆*` is positive on every world of the variant. -/
theorem dstar_pos (w : model_map_graphs.World) : 0 < dstar w.1.g :=
  one_le_cfMinSpanningTreeDegree axes_map_graphs familyGoal w

/-- The walk of the tree colouring is home after `n ∆*` rounds and has visited every node. -/
theorem walk_full (w : model_map_graphs.World) (ρ : Fin w.1.g.n) :
    cw (tree w.1.g) (ncol w.1.g) (dstar w.1.g) ρ (Tn w.1) = ρ ∧
      ∀ u, ∃ o, o < Tn w.1 ∧ cw (tree w.1.g) (ncol w.1.g) (dstar w.1.g) ρ o = u := by
  have hP := wf_P w.1 w.2
  obtain ⟨hT1, hT2, hT3, -, -⟩ := tree_ok w.1.g hP
  exact cw_full (g := tree w.1.g) ρ hT3 hT1 hT2 (ncol_ok w.1.g hP) (dstar_pos w)

/-- **Network-Exploration gives collision-free exploration strategies of length `n ∆*`.** -/
theorem networkExploration_strategies (w : model_map_graphs.World) :
    IsStrategies axes_map_graphs netAlg w.1 (Tn w.1) := by
  have ha := mapAxes_map_graphs
  have hwake := wake_eq_zero w
  have hpos := pos_eq ha w.1 w.2 hwake
  have hhome : ∀ i, pos axes_map_graphs netAlg w.1 (Tn w.1) i = w.1.start i := fun i => by
    rw [hpos, ite_eq_left le_rfl]; exact (walk_full w _).1
  refine ⟨fun i => rfl, fun t i => pos_succ_adj _ _ _ w.2.1 t i, hhome, fun i v => ?_,
    (net_solves ha w.1 w.2 hwake).1.1, fun i s => ?_, fun i t ht => ?_, fun i => ?_⟩
  · obtain ⟨o, ho, hv⟩ := (walk_full w (w.1.start i)).2 v
    exact ⟨o, ho.le, by rw [hpos, ite_eq_left ho.le]; exact hv⟩
  · rw [hpos, hpos, ite_eq_left le_rfl]
    split_ifs with h
    · rw [show s = 0 by omega, add_zero]
    · rfl
  · exact (run_eq ha w.1 w.2 hwake t ht i).2.2
  · exact (run_Tn_succ ha w.1 w.2 hwake i).2

/-- **Proposition 3.3** [Czyzowicz2017Collisionfree, p. 9 (PDF p. 10)], for the teams of the
model. -/
theorem proposition33 : Proposition33 :=
  ⟨networkExploration, fun w =>
    ⟨(net_solves mapAxes_map_graphs w.1 w.2 (wake_eq_zero w)).1, networkExploration_strategies w⟩⟩

/-- The time of Network-Exploration is at most `n ∆*` in every world. -/
theorem networkExploration_time_le (w : model_map_graphs.World) :
    model_map_graphs.time networkExploration w ≤ Tn w.1 :=
  time_le_of_settledBy axes_map_graphs netAlg w.1
    (net_solves mapAxes_map_graphs w.1 w.2 (wake_eq_zero w)).2

/-- **The restated row**: time at most `n ∆*` for every graph and every team, by one algorithm. -/
theorem restatedRow_at_model : RestatedRowAtModel := by
  have key := fun w : model_map_graphs.World =>
    net_solves mapAxes_map_graphs w.1 w.2 (wake_eq_zero w)
  exact ⟨networkExploration, 0,
    ⟨⟨⟨starInst 2, starInst_wf _ rfl (Or.inr rfl) 2 le_rfl⟩, trivial, trivial⟩, trivial, trivial,
      ⟨fun w _ => networkExploration_time_le w, fun w _ => ⟨_, (key w).2⟩⟩,
      fun w _ => (key w).1⟩⟩

/-- **The survey's row** `obligation_Czyzowicz2017Collisionfree_map_graphs_0`, with the bound of the
source since 26 Dec 2026, at the model with the genuine `∆*`. -/
theorem obligation_Czyzowicz2017Collisionfree_map_graphs_0 :
    Claims.collision_free_exploration.obligation_Czyzowicz2017Collisionfree_map_graphs_0
      model_map_graphs (cfSpanningTreeQuantities axes_map_graphs familyGoal)
      model_map_graphs_assumptions :=
  restatedRow_at_model

/-! ## The bound is met with `n` agents -/

/-- Some node of the chosen tree has `∆*` ports: otherwise the tree would be a spanning tree of
smaller degree. -/
theorem exists_full_node (w : model_map_graphs.World) :
    ∃ u : Fin w.1.g.n, dstar w.1.g ≤ (tree w.1.g).deg u := by
  classical
  by_contra hcon
  push Not at hcon
  have hP := wf_P w.1 w.2
  obtain ⟨hT1, hT2, hT3, -, hT5⟩ := tree_ok w.1.g hP
  have hT1 : (tree w.1.g).PortsOk := hT1
  have hd := dstar_pos w
  have hle : TreeCover.graphOf (tree w.1.g) ≤ w.1.g.toSimpleGraph := by
    intro a b hab
    obtain ⟨p, hp, hx⟩ := (TreeCover.graphOf_adj (tree w.1.g) hT1 a b).1 hab
    obtain ⟨q, hq, hqx⟩ := hT5 a p hp
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab.ne, Or.inl ⟨q, hq, hqx.trans hx⟩⟩
  have htree : (TreeCover.graphOf (tree w.1.g)).IsTree :=
    ⟨TreeCover.graphOf_connected (tree w.1.g) hT1 hT2 hP.2.2, hT3⟩
  have hmin : dstar w.1.g ≤ dstar w.1.g - 1 := by
    refine MobilityMatters.Graphs.minSpanningTreeDegree_le hle htree fun v => ?_
    have h1 : ∀ I : Fintype ((TreeCover.graphOf (tree w.1.g)).neighborSet v),
        @SimpleGraph.degree _ (TreeCover.graphOf (tree w.1.g)) v I ≤ (tree w.1.g).deg v := by
      intro I
      refine (le_of_eq ?_).trans (CFGraph.toSimpleGraph_degree_le (tree w.1.g) hT1 v)
      exact congrArg (fun J => @SimpleGraph.degree _ (TreeCover.graphOf (tree w.1.g)) v J)
        (Subsingleton.elim I _)
    refine (h1 _).trans ?_
    have h2 := hcon v
    omega
  omega

/-- A node with `∆*` ports has a port of every colour below `∆*`. -/
theorem exists_port_of_colour {g : CFGraph} {d : ℕ} {col : Fin g.n → ℕ → ℕ} (hc : ColOk g d col)
    {u : Fin g.n} (hu : d ≤ g.deg u) {c : ℕ} (hcd : c < d) : ∃ p, p < g.deg u ∧ col u p = c := by
  have hsub : (Finset.range (g.deg u)).image (col u) ⊆ Finset.range d := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hc.lt u p (Finset.mem_range.1 hp))
  have hcard : ((Finset.range (g.deg u)).image (col u)).card = g.deg u := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro p hp q hq h
    exact hc.inj u p q (by simpa using hp) (by simpa using hq) h
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range]; exact hu)
  have hmem : c ∈ (Finset.range (g.deg u)).image (col u) := by
    rw [heq]; exact Finset.mem_range.2 hcd
  obtain ⟨p, hp, hx⟩ := Finset.mem_image.1 hmem
  exact ⟨p, Finset.mem_range.1 hp, hx⟩

/-- An agent whose start node has `∆*` ports in the tree moves in the round `n ∆*`. -/
theorem walk_last_move (w : model_map_graphs.World) {u : Fin w.1.g.n}
    (hu : dstar w.1.g ≤ (tree w.1.g).deg u) :
    cw (tree w.1.g) (ncol w.1.g) (dstar w.1.g) u (Tn w.1 - 1) ≠ u := by
  have hP := wf_P w.1 w.2
  have hT1 : (tree w.1.g).PortsOk := (tree_ok w.1.g hP).1
  have hc := ncol_ok w.1.g hP
  have hd := dstar_pos w
  have hTn : Tn w.1 - 1 + 1 = Tn w.1 := Nat.sub_add_cancel (Nat.mul_pos hP.2.2 hd)
  have hmod : (Tn w.1 - 1) % dstar w.1.g < dstar w.1.g := Nat.mod_lt _ hd
  obtain ⟨p, hp, hpc⟩ := exists_port_of_colour hc hu hmod
  intro hstay
  have hhome := (walk_full w u).1
  rw [← hTn] at hhome
  change cstep (tree w.1.g) (ncol w.1.g) ((Tn w.1 - 1) % dstar w.1.g)
    (cw (tree w.1.g) (ncol w.1.g) (dstar w.1.g) u (Tn w.1 - 1)) = u at hhome
  rw [hstay, ← hpc, cstep_port hc hp] at hhome
  exact hT1.2.1 u p hp hhome

/-- **The bound is met**: with `n` agents, one on every node, the last move of
Network-Exploration is in the round `n ∆*`, so its time is exactly `n ∆*`, on every graph. -/
theorem networkExploration_time_eq (w : model_map_graphs.World)
    (hk : model_map_graphs.team w = model_map_graphs.size w) :
    model_map_graphs.time networkExploration w = model_map_graphs.size w *
      (cfSpanningTreeQuantities axes_map_graphs familyGoal).minSpanningTreeDegree w := by
  refine le_antisymm (networkExploration_time_le w) ?_
  show Tn w.1 ≤ time axes_map_graphs netAlg w.1
  by_contra hlt
  push Not at hlt
  have ha := mapAxes_map_graphs
  have hwake := wake_eq_zero w
  have hk' : w.1.k = w.1.g.n := hk
  obtain ⟨u, hu⟩ := exists_full_node w
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card w.1.start).2
    ⟨w.2.2.2.1, by rw [Fintype.card_fin, Fintype.card_fin, hk']⟩).2 u
  have hset := settledBy_time axes_map_graphs netAlg w.1
    ⟨_, (net_solves ha w.1 w.2 hwake).2⟩
  have hl : lastWake w.1 = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by rw [hwake])
  have h1 := hset i (Tn w.1 - 1 - time axes_map_graphs netAlg w.1)
  have h2 := hset i (Tn w.1 - time axes_map_graphs netAlg w.1)
  rw [← h2, hl, zero_add, Nat.add_sub_cancel' (by omega), Nat.add_sub_cancel' (by omega),
    (networkExploration_strategies w).closed i, pos_eq ha w.1 w.2 hwake, ite_eq_left (by omega), hi] at h1
  exact walk_last_move w hu h1

end MobilityMatters.Survey.CollisionFreeExploration.MapGraphsBound
