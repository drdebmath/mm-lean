module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhTourRoute
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhPrune
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhExploreAct
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Structure

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: Explore

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| Explore over the pruned tree explores only new edges of `B_{f+2l-1}` | `geTwo_exh_exploreProg` | PROVED |

The tour of Explore visits only nodes with a recorded route from `v` in the pruned tree
(`geTwo_dfsTour_route`); such a node is within distance `< l/2` of `v` (`geTwo_pruneAt_near`),
hence in `B_{f+l+l/2-1}`, and its node entry is in the map (the route lies in the map, which is
node-closed). Every Explore action then keeps `ExhInv` (`geTwo_exh_exploreAct`).
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A recorded route stays a recorded route in a map with more darts. -/
theorem geTwoRoute_mono {w : GraphAgentInstance} {N M : Map} (hNM : ∀ e ∈ N.edges, e ∈ M.edges)
    {u x : Fin w.n} {es : List (ℕ × ℕ × ℕ × ℕ)} (h : GeTwoRoute w N u x es) :
    GeTwoRoute w M u x es := by
  induction h with
  | nil u => exact .nil u
  | cons hp he _ ih => exact .cons hp (hNM _ he) ih

/-- Explore over the pruned tree at a node within distance `f + l` of the source keeps the
invariant. -/
theorem geTwo_exh_exploreProg (w : GraphAgentInstance) (f l m0 : ℕ) (M0 : Map) (hl : 2 ≤ l)
    (s : LEState) (hs : ExhInv w f l M0 m0 s) (Ts : List Tr) (hTs : TreesClosed Ts)
    (hTsIn : TreesIn s.2.1 Ts) (v : Fin w.n)
    (hv : (w.nodeLabel v, w.G.degree v) ∈ s.2.1.nodes)
    (hvr : w.H.Reachable (src w) v) (hvd : w.H.dist (src w) v ≤ f + l) :
    let T := (pruneAt l Ts (w.nodeLabel v)).2
    (exploreProg (D := w.D) l T (obsAt w v) s).endAt w v = v ∧
    ExhInv w f l M0 m0 ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).1 ∧
    MapGrows s.2.1 ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).1.2.1 := by
  intro T
  have hTe : ∀ e ∈ T.2, e ∈ s.2.1.edges := by
    intro e he
    obtain ⟨T0, hT0, he0⟩ := (geTwo_pruneAt_darts l Ts (w.nodeLabel v)).2 e he
    exact hTsIn T0 hT0 e he0
  have hreal : ∀ e ∈ (trMap T (obsAt w v).1).edges, e ∈ s.2.1.edges :=
    fun e he => geTwo_trDarts_sub w hs.le.sub hTe he
  have hN : ∀ e ∈ (trMap T (obsAt w v).1).edges,
      ∃ y p, p.val < w.G.degree y ∧ e = dartCode w y p :=
    fun e he => hs.le.sub.dart e (hreal e he)
  have hrealTs : ∀ T ∈ Ts, ∀ e ∈ T.2, ∃ y p, p.val < w.G.degree y ∧ e = dartCode w y p :=
    fun T hT e he => hs.le.sub.dart e (hTsIn T hT e he)
  obtain ⟨hwend, -⟩ := geTwo_dfsTour_walk w (trMap T (obsAt w v).1) hN v rfl
  have hroute := geTwo_dfsTour_route w (trMap T (obsAt w v).1) hN v rfl
  have key := geTwo_tour_inv w (exploreAct l) exploreStop
    (fun s' => ExhInv w f l M0 m0 s' ∧ MapGrows s.2.1 s'.2.1)
    (fun u => ∃ es, GeTwoRoute w (trMap T (obsAt w v).1) v u es)
    (by
      intro u s' ⟨es, hu⟩ hI hstop
      have hb : 0 ≤ s'.1 := by simpa [exploreStop] using hstop
      -- the node entry of `u`
      have hu' : GeTwoRoute w s'.2.1 v u es :=
        geTwoRoute_mono (fun e he => hI.2.1 _ (hreal e he)) hu
      have hentry : (w.nodeLabel u, w.G.degree u) ∈ s'.2.1.nodes :=
        geTwo_route_node w s'.2.1 hI.1.le.sub hI.1.le.closed hu' (hI.2.2 _ hv)
      -- `u` is a node of `B_{f+l+l/2-1}`
      obtain ⟨hvu, hdvu⟩ := geTwo_pruneAt_near w l hl Ts hTs hrealTs v u es hu
      have hru : w.H.Reachable (src w) u := hvr.trans hvu
      have hdu : w.H.dist (src w) u ≤ f + l + l / 2 - 1 := by
        obtain ⟨p, hp⟩ := hvr.exists_walk_length_eq_dist
        obtain ⟨q, hq⟩ := hvu.exists_walk_length_eq_dist
        have := SimpleGraph.dist_le (p.append q)
        rw [SimpleGraph.Walk.length_append] at this
        omega
      have hB : BallNode w (f + l + l / 2 - 1) u := ballNode_of_dist_le w hru hdu
      obtain ⟨h1, h2, h3⟩ := geTwo_exh_exploreAct w f l m0 M0 hl s' u hI.1 hb hentry hB
      exact ⟨h1, h2, hI.2.trans h3⟩)
    _ v s ⟨hs, MapGrows.refl _⟩ hroute
  exact ⟨key.2.trans hwend, key.1.1, key.1.2⟩

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
