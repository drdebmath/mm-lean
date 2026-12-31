module

public import MobilityMatters.Formalization.Bound.CollisionFreeExploration.MapGraphs
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorTree
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.MapGraphsNetworkExploration

@[expose] public section

/-!
# Collision-free exploration, `map-graphs`: the time rows `Ω(n ∆*)` and `Θ(n ∆*)`

Hub task 901.  Variant `map_graphs` (labelled graphs, agents with a map, simultaneous start,
synchronous), model `Models.model_map_graphs`, `∆*` the genuine
`Graphs.minSpanningTreeDegree` of the graph under the ports (`cfSpanningTreeQuantities`).

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2017Collisionfree] Thm 3.4, p. 9 (printed; PDF p. 10), lower half: with `n` agents, one on every node, every collision-free strategy has length `Ω(n ∆*)` | `obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model` | PROVED (from the lemma files `Lemmas/SeparatorCount`, `Lemmas/SeparatorTree`) |
| [Czyzowicz2017Collisionfree] Prop. 3.3, same page: strategies of length `n ∆*(G)` for every team | `map_graphs_upper` | PROVED (from `Lemmas/MapGraphsNetworkExploration`) |
| survey "`Θ(n ∆*)` for every graph" | `obligation_optimal_time_map_graphs_at_model` | PROVED (the two rows above) |

**The lower bound, without the linear program.**  The paper bounds `∆*` by the fractional
relaxation of the minimum degree spanning tree LP and Goemans' rounding.  Here the witness sets
of Fürer and Raghavachari (1994) are used instead: a spanning tree `T` of maximum degree `k`
and a nonempty set `W` of nodes of degree at least `k - 1` in `T` such that no edge of the graph
joins two components of `T - W` (`Separator.exists_blocking_tree`); `T - W` has at least
`(k - 3)|W| + 2` components outside `W` (`Separator.card_components_offW`).  An agent that visits
every node is on `W` between its last visits of two components (`labels_le_visits`), at most
`|W|` agents are on `W` in a round (`team_separator_bound`), and an agent needs `n - 1` rounds to
see `n` nodes: `n ∆* ≤ n k ≤ 5 (time + 1)`.  The constant `5` is one constant for every network.

**The upper bound** is the algorithm *Network-Exploration* of the paper
(`MapGraphsNetwork.network_exploration`): no agent moves after `n ∆*` rounds, for every team.

Deviations relied on: none.  The time is the route length of the paper (`SettledBy`).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsMapGraphsRemaining

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Labelled
open MobilityMatters.Survey.CollisionFreeExploration.Separator

/-! ## Counting the visits of a separating set -/

open Classical in
/-- **One agent.**  A walk `q` (in every round: stay, or cross an edge of `G`) that has seen
every node by the round `T`; `f` labels the nodes and is constant along the edges of `G` outside
`W`.  The number of labels outside `W` is at most one more than the number of rounds on `W`. -/
theorem labels_le_visits {V α : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ → V) (T : ℕ)
    (hstep : ∀ t, q (t + 1) = q t ∨ G.Adj (q t) (q (t + 1)))
    (hcov : ∀ v, ∃ t, t ≤ T ∧ q t = v)
    (W : Finset V) (f : V → α) (hf : ∀ u v, G.Adj u v → u ∉ W → v ∉ W → f u = f v) :
    ((Finset.univ.filter (fun v => v ∉ W)).image f).card ≤
      ((Finset.range (T + 1)).filter (fun t => q t ∈ W)).card + 1 := by
  set L := (Finset.univ.filter (fun v => v ∉ W)).image f with hL
  -- the last round on a node of label `ℓ` outside `W`
  let τ : α → ℕ := fun ℓ => Nat.findGreatest (fun t => q t ∉ W ∧ f (q t) = ℓ) T
  have hτ : ∀ ℓ ∈ L, q (τ ℓ) ∉ W ∧ f (q (τ ℓ)) = ℓ := by
    intro ℓ hℓ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hℓ
    obtain ⟨t, ht, rfl⟩ := hcov v
    exact Nat.findGreatest_spec (P := fun s => q s ∉ W ∧ f (q s) = f (q t)) ht
      ⟨(Finset.mem_filter.1 hv).2, rfl⟩
  have hτle : ∀ ℓ, τ ℓ ≤ T := fun ℓ => Nat.findGreatest_le T
  have hτinj : ∀ a ∈ L, ∀ b ∈ L, τ a = τ b → a = b := by
    intro a ha b hb hab
    rw [← (hτ a ha).2, ← (hτ b hb).2, hab]
  have hnext : ∀ ℓ ∈ L, τ ℓ ≠ T → q (τ ℓ + 1) ∈ W := by
    intro ℓ hℓ hne
    by_contra hW
    have hlt : τ ℓ + 1 ≤ T := by have := hτle ℓ; omega
    have hP : q (τ ℓ + 1) ∉ W ∧ f (q (τ ℓ + 1)) = ℓ := by
      refine ⟨hW, ?_⟩
      rcases hstep (τ ℓ) with h | h
      · rw [h]; exact (hτ ℓ hℓ).2
      · rw [← hf _ _ h (hτ ℓ hℓ).1 hW]; exact (hτ ℓ hℓ).2
    exact Nat.findGreatest_is_greatest (P := fun t => q t ∉ W ∧ f (q t) = ℓ)
      (Nat.lt_succ_self (τ ℓ)) hlt hP
  have hsplit := Finset.card_filter_add_card_filter_not (s := L) (fun ℓ => τ ℓ = T)
  have h1 : (L.filter (fun ℓ => τ ℓ = T)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    exact hτinj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1
      ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  have hmaps : ∀ a ∈ L.filter (fun ℓ => ¬ τ ℓ = T),
      τ a + 1 ∈ (Finset.range (T + 1)).filter (fun t => q t ∈ W) := by
    intro a ha
    have hm := Finset.mem_filter.1 ha
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hnext a hm.1 hm.2⟩
    have := hτle a
    have := hm.2
    omega
  have hinj : ∀ a ∈ L.filter (fun ℓ => ¬ τ ℓ = T), ∀ b ∈ L.filter (fun ℓ => ¬ τ ℓ = T),
      τ a + 1 = τ b + 1 → a = b := by
    intro a ha b hb hab
    exact hτinj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 (Nat.succ.inj hab)
  have h2 : (L.filter (fun ℓ => ¬ τ ℓ = T)).card ≤
      ((Finset.range (T + 1)).filter (fun t => q t ∈ W)).card :=
    Finset.card_le_card_of_injOn (fun ℓ => τ ℓ + 1) (fun a ha => hmaps a ha)
      (fun a ha b hb hab => hinj a ha b hb hab)
  omega

open Classical in
/-- **The team.**  `k` agents that never collide, each seeing every node by the round `T`:
`k · (number of labels outside W) ≤ (T + 1) |W| + k`. -/
theorem team_separator_bound {V α : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (p : ℕ → Fin k → V) (T : ℕ)
    (hstep : ∀ t i, p (t + 1) i = p t i ∨ G.Adj (p t i) (p (t + 1) i))
    (hinj : ∀ t, Function.Injective (p t))
    (hcov : ∀ i v, ∃ t, t ≤ T ∧ p t i = v)
    (W : Finset V) (f : V → α) (hf : ∀ u v, G.Adj u v → u ∉ W → v ∉ W → f u = f v) :
    k * ((Finset.univ.filter (fun v => v ∉ W)).image f).card ≤ (T + 1) * W.card + k := by
  set c := ((Finset.univ.filter (fun v => v ∉ W)).image f).card with hc
  have h1 : ∀ i : Fin k, c ≤ ((Finset.range (T + 1)).filter (fun t => p t i ∈ W)).card + 1 :=
    fun i => labels_le_visits G (fun t => p t i) T (fun t => hstep t i) (hcov i) W f hf
  have h2 : ∑ i : Fin k, ((Finset.range (T + 1)).filter (fun t => p t i ∈ W)).card =
      ∑ t ∈ Finset.range (T + 1), (Finset.univ.filter (fun i : Fin k => p t i ∈ W)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∀ t, (Finset.univ.filter (fun i : Fin k => p t i ∈ W)).card ≤ W.card := by
    intro t
    have hm : ∀ i ∈ Finset.univ.filter (fun i : Fin k => p t i ∈ W), p t i ∈ W :=
      fun i hi => (Finset.mem_filter.1 hi).2
    exact Finset.card_le_card_of_injOn (p t) (fun i hi => hm i hi) (fun a _ b _ h => hinj t h)
  have h4 : ∑ t ∈ Finset.range (T + 1), (Finset.univ.filter (fun i : Fin k => p t i ∈ W)).card ≤
      (T + 1) * W.card := by
    calc ∑ t ∈ Finset.range (T + 1), (Finset.univ.filter (fun i : Fin k => p t i ∈ W)).card
        ≤ ∑ _t ∈ Finset.range (T + 1), W.card := Finset.sum_le_sum fun t _ => h3 t
      _ = (T + 1) * W.card := by simp
  have h5 : ∑ _i : Fin k, c ≤
      ∑ i : Fin k, (((Finset.range (T + 1)).filter (fun t => p t i ∈ W)).card + 1) :=
    Finset.sum_le_sum fun i _ => h1 i
  have h6 : ∑ _i : Fin k, c = k * c := by simp
  have h7 : ∑ i : Fin k, (((Finset.range (T + 1)).filter (fun t => p t i ∈ W)).card + 1) =
      (∑ i : Fin k, ((Finset.range (T + 1)).filter (fun t => p t i ∈ W)).card) + k := by
    rw [Finset.sum_add_distrib]; simp
  omega

/-- A walk that has seen every node by the round `T` has `T + 1 ≥` the number of nodes. -/
theorem card_le_of_cover {V : Type*} [Fintype V] (q : ℕ → V) (T : ℕ)
    (hcov : ∀ v, ∃ t, t ≤ T ∧ q t = v) : Fintype.card V ≤ T + 1 := by
  have hs : Function.Surjective (fun t : Fin (T + 1) => q t.val) := by
    intro v
    obtain ⟨t, ht, rfl⟩ := hcov v
    exact ⟨⟨t, by omega⟩, rfl⟩
  simpa using Fintype.card_le_of_surjective _ hs

/-- The arithmetic of the lower bound. -/
theorem lb_arith (a D k c m Tt : ℕ) (hΔ : D ≤ k) (hcount : (k - 1) * m + 2 ≤ c + 2 * m)
    (hagents : a * c ≤ (Tt + 1) * m + a) (hcard : a ≤ Tt + 1) (hm : 0 < m) :
    a * D ≤ 5 * Tt + 5 := by
  have hkm : k * m ≤ c + 3 * m := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, Nat.zero_mul]; exact Nat.zero_le _
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hcount
      have : (k' + 1) * m = k' * m + m := by ring
      omega
  have e1 : a * D * m ≤ a * (c + 3 * m) := by
    calc a * D * m = a * (D * m) := by ring
      _ ≤ a * (k * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hΔ)
      _ ≤ a * (c + 3 * m) := Nat.mul_le_mul_left _ hkm
  have e2 : a * (c + 3 * m) = a * c + 3 * (a * m) := by ring
  have e3 : a * m ≤ (Tt + 1) * m := Nat.mul_le_mul_right _ hcard
  have e4 : a ≤ a * m := Nat.le_mul_of_pos_right _ hm
  have e5 : (5 * Tt + 5) * m = 5 * ((Tt + 1) * m) := by ring
  have e6 : a * D * m ≤ (5 * Tt + 5) * m := by omega
  exact Nat.le_of_mul_le_mul_right e6 hm

/-! ## The run of the model -/

/-- The node after an action: the same node, or the node behind a port. -/
theorem applyAct_pos (g : CFGraph) (v : Fin g.n) (e : Option ℕ) (h : List View) (a : CFAction) :
    (applyAct g v e h a).pos = v ∨ ∃ p, p < g.deg v ∧ g.nbr v p = (applyAct g v e h a).pos := by
  cases a with
  | stay => exact Or.inl rfl
  | stop => exact Or.inl rfl
  | move p =>
    by_cases hp : p < g.deg v
    · right; exact ⟨p, hp, by simp [applyAct, CFGraph.after, hp]⟩
    · left; simp [applyAct, CFGraph.after, hp]

/-- **One round of an agent**: it stays, or crosses an edge of the graph under the ports. -/
theorem pos_succ (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ) (i : Fin w.k) :
    pos axes alg w (t + 1) i = pos axes alg w t i ∨
      w.g.toSimpleGraph.Adj (pos axes alg w t i) (pos axes alg w (t + 1) i) := by
  have key : (step axes alg w t (run axes alg w t) i).pos = (run axes alg w t i).pos ∨
      ∃ p, p < w.g.deg (run axes alg w t i).pos ∧
        w.g.nbr (run axes alg w t i).pos p = (step axes alg w t (run axes alg w t) i).pos := by
    unfold step
    split_ifs with h
    · exact Or.inl rfl
    · exact applyAct_pos _ _ _ _ _
  by_cases heq : pos axes alg w (t + 1) i = pos axes alg w t i
  · exact Or.inl heq
  · right
    rcases key with h | ⟨p, hp, hx⟩
    · exact absurd h heq
    · exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm heq, Or.inl ⟨p, hp, hx⟩⟩

/-- With a simultaneous start, an algorithm that solves an instance in which no agent moves
after the round `T` has every agent see every node by the round `T`. -/
theorem cover_by_settled {axes : CFAxes} (hcov : axes.coverage = .each) (alg : CFAlgo)
    (w : CFInstance) (hwake : ∀ i, w.wake i = 0) (hs : Solves axes alg w) {T : ℕ}
    (hT : SettledBy axes alg w T) (i : Fin w.k) (v : Fin w.g.n) :
    ∃ t, t ≤ T ∧ pos axes alg w t i = v := by
  have hl : lastWake w = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by rw [hwake])
  have hc := hs.2.1
  unfold Covers at hc
  rw [hcov] at hc
  obtain ⟨t, ht⟩ := hc i v
  by_cases hle : t ≤ T
  · exact ⟨t, hle, ht⟩
  · refine ⟨T, le_rfl, ?_⟩
    have h := hT i (t - T)
    rw [hl, zero_add, show T + (t - T) = t by omega, ht] at h
    exact h.symm

/-! ## The rows -/

/-- **Row `map-graphs`, lower bound `Ω(n ∆*)`** [Czyzowicz2017Collisionfree, Theorem 3.4]: with
`n` agents, one on every node, every algorithm that solves an admitted instance within a uniform
time takes at least `(n ∆* - 5) / 5` rounds on it; the constant is the same for every network. -/
theorem obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model :
    Claims.collision_free_exploration.obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model := by
  classical
  refine ⟨5, by norm_num, ?_⟩
  intro alg w _ hteam hsol hbdd
  have hk : w.1.k = w.1.g.n := hteam
  have hs : Solves axes_map_graphs alg.1 w.1 := hsol
  have hT : SettledBy axes_map_graphs alg.1 w.1 (time axes_map_graphs alg.1 w.1) :=
    settledBy_time _ _ _ hbdd
  have hwake : ∀ i, w.1.wake i = 0 := w.2.2.2.2.2.2.1 rfl
  have hn2 : 2 ≤ w.1.g.n := wellFormed_two_le_n w.2
  have hconn : w.1.g.toSimpleGraph.Connected := wellFormed_toSimpleGraph_connected w.2
  show w.1.g.n * MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph ≤
    5 * time axes_map_graphs alg.1 w.1 + 5
  generalize time axes_map_graphs alg.1 w.1 = Tt at hT ⊢
  generalize hD : MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph = D
  have hcov : ∀ (i : Fin w.1.k) (v : Fin w.1.g.n),
      ∃ t, t ≤ Tt ∧ pos axes_map_graphs alg.1 w.1 t i = v :=
    fun i v => cover_by_settled rfl alg.1 w.1 hwake hs hT i v
  obtain ⟨T, W, k, hTG, hTt, hWne, hdeg, hW, hreach⟩ :=
    exists_blocking_tree w.1.g.toSimpleGraph hconn
  have hΔ : D ≤ k := by
    rw [← hD]; exact MobilityMatters.Graphs.minSpanningTreeDegree_le hTG hTt hdeg
  have hcount := card_components_offW T hTt W hWne (k - 1)
    (fun x hx => by have := hW x hx; omega)
  have hagents := team_separator_bound w.1.g.toSimpleGraph
    (fun t i => pos axes_map_graphs alg.1 w.1 t i) Tt
    (fun t i => pos_succ axes_map_graphs alg.1 w.1 t i)
    (fun t a b hab => by
      by_contra hne
      exact hs.1 t a b hne hab)
    hcov W (offW T W).connectedComponentMk
    (fun u v huv hu hv => SimpleGraph.ConnectedComponent.eq.2 (hreach u v huv hu hv))
  have hcard := card_le_of_cover (fun t => pos axes_map_graphs alg.1 w.1 t ⟨0, by omega⟩) Tt
    (fun v => hcov ⟨0, by omega⟩ v)
  rw [Fintype.card_fin] at hcard
  rw [hk] at hagents
  have hm : 0 < W.card := Finset.card_pos.2 hWne
  refine lb_arith _ D k _ W.card Tt hΔ ?_ hagents hcard hm
  convert hcount

/-- **Row `map-graphs`, upper bound `n ∆*`** [Czyzowicz2017Collisionfree, Proposition 3.3]: one
algorithm (*Network-Exploration*) explores every labelled graph with a map, for every team, and
no agent moves after `n ∆*` rounds. -/
theorem map_graphs_upper :
    ClaimT model_map_graphs Bound.finite Bound.finite Bound.finite
      (Bound.atMost (fun w => model_map_graphs.size w *
        (cfSpanningTreeQuantities axes_map_graphs familyGoal).minSpanningTreeDegree w)) := by
  obtain ⟨a, hadm, ha⟩ := MapGraphsNetwork.network_exploration
  let alg : model_map_graphs.Algo := ⟨a, hadm _⟩
  have key : ∀ w : model_map_graphs.World, Solves axes_map_graphs a w.1 ∧
      SettledBy axes_map_graphs a w.1
        (w.1.g.n * MobilityMatters.Graphs.minSpanningTreeDegree w.1.g.toSimpleGraph) :=
    fun w => ha axes_map_graphs ⟨rfl, rfl, rfl⟩ w.1 w.2 (w.2.2.2.2.2.2.1 rfl)
  refine ⟨alg, 0, ⟨?_, trivial, trivial, ⟨fun w _ => ?_, fun w _ => ⟨_, (key w).2⟩⟩,
    fun w _ => (key w).1⟩⟩
  · exact ⟨⟨starInst 2, starInst_wf _ rfl (Or.inr rfl) 2 le_rfl⟩, trivial, trivial⟩
  · exact time_le_of_settledBy axes_map_graphs a w.1 (key w).2

/-- **Row `map-graphs`, the time is `Θ(n ∆*)` for every graph** [Czyzowicz2017Collisionfree,
Proposition 3.3 and Theorem 3.4]. -/
theorem obligation_optimal_time_map_graphs_at_model :
    Claims.collision_free_exploration.obligation_optimal_time_map_graphs_at_model :=
  ⟨map_graphs_upper, obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model⟩

end MobilityMatters.Survey.CollisionFreeExploration.RowsMapGraphsRemaining
