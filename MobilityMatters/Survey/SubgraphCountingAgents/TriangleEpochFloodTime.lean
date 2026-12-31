module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

@[expose] public section

/-!
# Linear-time flooding with degree-dependent probes

The persistent `reach` predicate crosses an edge `u -- v` in `degree v` time units. Group the
nodes into BFS layers around the root `s`. A node at distance `i` has all its neighbours in layers
`i - 1`, `i`, `i + 1`, so its port degree is at most the number of nodes in those layers. The
per-layer bounds sum to at most `3 * n`, because each node lies in the window of at most three layers.

| source | Lean name | status |
|---|---|---|
| shortest-walk degree bound for [Chand2026Triangle] §IV | `reached_by_deadline` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFloodTime

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

/-- The number of nodes whose distance to `s` is within one of `i`. -/
noncomputable def layerCount (w : GraphAgentInstance) (s : Fin w.n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun z : Fin w.n => w.H.dist z s ≤ i + 1 ∧ i ≤ w.H.dist z s + 1).card

/-- The cumulative probe budget for the first `j` layers. -/
noncomputable def layerBudget (w : GraphAgentInstance) (s : Fin w.n) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, layerCount w s (i + 1)

/-- The cumulative probe budget `layerBudget w s j` is at most `3 * w.n` for every `j`: each node `z` lies in the window of at most three layers (those `i` with `dist z s - 2 ≤ i ≤ dist z s`). -/
private theorem layerBudget_le (w : GraphAgentInstance) (s : Fin w.n) (j : ℕ) :
    layerBudget w s j ≤ 3 * w.n := by
  unfold layerBudget layerCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _z : Fin w.n, 3 := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.card_filter]
      calc
        _ ≤ (Finset.Icc (w.H.dist z s - 2) (w.H.dist z s)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          simp only [Finset.mem_Icc]
          omega
        _ ≤ 3 := by simp only [Nat.card_Icc]; omega
    _ = 3 * w.n := by simp [mul_comm]

/-- In a connected graph, adjacent nodes `u` and `z` have distances to `s` differing by at most one, i.e. `dist z s ≤ dist u s + 1` and `dist u s ≤ dist z s + 1`. -/
private theorem adj_dist (w : GraphAgentInstance) (hc : w.H.Connected) (s : Fin w.n)
    {u z : Fin w.n} (h : w.H.Adj u z) :
    w.H.dist z s ≤ w.H.dist u s + 1 ∧ w.H.dist u s ≤ w.H.dist z s + 1 := by
  have h1 : w.H.dist z u ≤ 1 := by
    simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons h.symm SimpleGraph.Walk.nil)
  have h2 : w.H.dist u z ≤ 1 := by
    simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  have t1 := hc.dist_triangle (u := z) (v := u) (w := s)
  have t2 := hc.dist_triangle (u := u) (v := z) (w := s)
  omega

/-- In a connected graph, the port degree of `u` is at most `layerCount w s (dist u s)`: its neighbours are distinct and all lie within one layer of `u`. -/
private theorem degree_le_layerCount (w : GraphAgentInstance) (hc : w.H.Connected)
    (s u : Fin w.n) : w.G.degree u ≤ layerCount w s (w.H.dist u s) := by
  have hD := w.G.degree_le u
  let f : ℕ → Fin w.n := fun i => if h : i < w.D then w.G.nbr u ⟨i, h⟩ else u
  have hcard := Finset.card_le_card_of_injOn f
    (s := Finset.range (w.G.degree u))
    (t := Finset.univ.filter fun z : Fin w.n =>
      w.H.dist z s ≤ w.H.dist u s + 1 ∧ w.H.dist u s ≤ w.H.dist z s + 1)
    (by
      intro i hi
      have hi' : i < w.G.degree u := Finset.mem_range.mp hi
      have hiD : i < w.D := by omega
      have hadj : w.H.Adj u (f i) := by
        rw [w.compat]
        exact ⟨⟨i, hiD⟩, hi', by simp [f, hiD]⟩
      simpa using adj_dist w hc s hadj)
    (by
      intro i hi j hj hij
      have hi' : i < w.G.degree u := Finset.mem_range.mp hi
      have hj' : j < w.G.degree u := Finset.mem_range.mp hj
      have hiD : i < w.D := by omega
      have hjD : j < w.D := by omega
      by_contra hne
      apply w.G.nbr_inj u ⟨i, hiD⟩ ⟨j, hjD⟩ hi' hj' (fun e => hne (congrArg Fin.val e))
      simpa [f, hiD, hjD] using hij)
  simpa [layerCount] using hcard

/-- Three probes per graph node suffice when traversing into a node costs its own degree. -/
theorem reached_by_deadline (w : GraphAgentInstance) (hc : w.H.Connected)
    (T : ℕ) (reach : ℕ → Fin w.n → Prop)
    (hm : ∀ {a b : ℕ} {v : Fin w.n}, a ≤ b → b ≤ T → reach a v → reach b v)
    (hs : ∀ (a : ℕ) {u v : Fin w.n}, w.H.Adj u v →
      a + w.G.degree v ≤ T → reach a u → reach (a + w.G.degree v) v)
    (hT : 3 * w.n ≤ T) {s : Fin w.n} (hseed : reach 0 s) (v : Fin w.n) :
    reach T v := by
  have hbud (j : ℕ) : layerBudget w s j ≤ T := (layerBudget_le w s j).trans hT
  have key : ∀ j (u : Fin w.n), w.H.dist u s = j → reach (layerBudget w s j) u := by
    intro j
    induction j with
    | zero =>
      intro u hu
      have hus : u = s := ((hc.preconnected u s).dist_eq_zero_iff).mp hu
      subst hus
      simpa [layerBudget] using hseed
    | succ j ih =>
      intro u hu
      obtain ⟨p, hp⟩ := (hc.preconnected u s).exists_walk_length_eq_dist
      cases p with
      | nil => rw [SimpleGraph.Walk.length_nil] at hp; omega
      | @cons _ x _ h q =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        have hq : w.H.dist x s ≤ j := (SimpleGraph.dist_le q).trans (by omega)
        have hux := (adj_dist w hc s h).2
        have hx : w.H.dist x s = j := by omega
        have hrx := ih x hx
        have hdeg := degree_le_layerCount w hc s u
        rw [hu] at hdeg
        have hsucc : layerBudget w s (j + 1) = layerBudget w s j + layerCount w s (j + 1) := by
          simp [layerBudget, Finset.sum_range_succ]
        have hle : layerBudget w s j + w.G.degree u ≤ T :=
          le_trans (by rw [hsucc]; omega) (hbud (j + 1))
        exact hm (by rw [hsucc]; omega) (hbud (j + 1)) (hs _ h.symm hle hrx)
  exact hm (hbud _) le_rfl (key _ v rfl)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFloodTime
