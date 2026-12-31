module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostRoute

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: routes

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| MoveTo routes have length `≤ l` and bound the distance | `geTwo_leTarget_len`, `geTwo_route_dist` | PROVED |

`geTwo_leTarget_len` is `geTwo_leTarget_length` (`GETwo/CostRoute.lean`); `geTwo_route_dist`
follows the route dart by dart, each dart being an edge of `H` (`cdfs_adj`).
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A route chosen by `leTarget` has at most `l` darts. -/
theorem geTwo_leTarget_len (l : ℕ) (M : Map) (Ts : List Tr) (x : ℕ)
    (route : List (ℕ × ℕ × ℕ × ℕ)) (h : leTarget l M Ts x = some route) :
    route.length ≤ l := by
  exact geTwo_leTarget_length l M Ts x route h

/-- A recorded route is a walk: its end is reachable within its length. -/
theorem geTwo_route_dist (w : GraphAgentInstance) {M : Map} {u v : Fin w.n}
    {es : List (ℕ × ℕ × ℕ × ℕ)} (h : GeTwoRoute w M u v es) :
    w.H.Reachable u v ∧ w.H.dist u v ≤ es.length := by
  induction h with
  | nil u => exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
  | @cons u v p es hp he ht ih =>
      have hadj := cdfs_adj w hp
      have hr1 : w.H.Reachable u (w.G.nbr u p) := hadj.reachable
      refine ⟨hr1.trans ih.1, ?_⟩
      have h1 := cdfs_dist_trans w hr1 ih.1
      have h2 := cdfs_dist_adj w hadj
      simp only [List.length_cons]
      omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
