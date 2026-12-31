module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhExploreProg
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhRoute

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: LocalExpansion loop

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| the while loop of LocalExpansion (Alg. 6) keeps the invariant | `geTwo_exh_leLoop` | PROVED |

Induction on the fuel, as `geTwo_leLoop_inv` (`GETwo/Structure.lean`). A MoveTo route from `u`
(a node of `B_f`) has at most `l` darts, so its end `v` is within distance `f + l` of the source;
Explore over the pruned tree at `v` keeps `ExhInv` (`geTwo_exh_exploreProg`), and routes, pruning
and merging change neither the bound nor the list of fresh darts.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Merging and dropping complete trees keeps the invariant. -/
theorem geTwo_exh_merge (w : GraphAgentInstance) (f l m0 : ℕ) (M0 : Map) (s' : LEState)
    (h' : ExhInv w f l M0 m0 s') :
    ExhInv w f l M0 m0 (s'.1, s'.2.1, trMerge (trKeepIncomplete s'.2.1 s'.2.2)) := by
  refine ⟨⟨h'.le.sub, h'.le.closed, h'.le.grows, fun T hT e he => ?_⟩,
    geTwo_treesClosed_merge s'.2.1 s'.2.2 h'.closed, h'.expl⟩
  obtain ⟨T0, hT0, he0⟩ := geTwo_trMerge_darts _ T hT e he
  exact h'.le.trees T0 (List.mem_filter.mp hT0).1 e he0

/-- The LocalExpansion loop from a node of `B_f` keeps the invariant. -/
theorem geTwo_exh_leLoop (w : GraphAgentInstance) (f l m0 : ℕ) (M0 : Map) (hl : 2 ≤ l) :
    ∀ (k : ℕ) (u : Fin w.n) (s : LEState), ExhInv w f l M0 m0 s →
      (w.nodeLabel u, w.G.degree u) ∈ s.2.1.nodes → BallNode w f u →
      (leLoop (D := w.D) l k (obsAt w u) s).endAt w u = u ∧
      ExhInv w f l M0 m0 ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1 ∧
      MapGrows s.2.1 ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1.2.1 := by
  intro k
  induction k with
  | zero =>
    intro u s hs _ _
    exact ⟨rfl, hs, MapGrows.refl _⟩
  | succ k ih =>
    intro u s hs hu hB
    by_cases hneg : s.1 < 0
    · simp only [leLoop, hneg, ite_true]
      exact ⟨rfl, hs, MapGrows.refl _⟩
    cases ht : leTarget l s.2.1 s.2.2 (obsAt w u).1 with
    | none =>
      simp only [leLoop, hneg, ite_false, ht]
      exact ⟨rfl, hs, MapGrows.refl _⟩
    | some route =>
      obtain ⟨v, hr⟩ := geTwo_leTarget_route w l s.2.1 hs.le.sub s.2.2 u route ht
      have hlen := geTwo_leTarget_len l s.2.1 s.2.2 _ route ht
      obtain ⟨hruv, hduv⟩ := geTwo_route_dist w hr
      obtain ⟨hsu, hdsu⟩ := trim_ballNode_dist w hB
      have hvr : w.H.Reachable (src w) v := hsu.trans hruv
      have hvd : w.H.dist (src w) v ≤ f + l := by
        obtain ⟨p, hp⟩ := hsu.exists_walk_length_eq_dist
        obtain ⟨q, hq⟩ := hruv.exists_walk_length_eq_dist
        have := SimpleGraph.dist_le (p.append q)
        rw [SimpleGraph.Walk.length_append] at this
        omega
      have hf := geTwo_followRoute_spec hr
      simp only at hf
      obtain ⟨f1, f2, -⟩ := hf
      have hP := geTwo_pruneAt_darts l s.2.2 (w.nodeLabel v)
      have hs1 : ExhInv w f l M0 m0 (s.1, s.2.1, (pruneAt l s.2.2 (w.nodeLabel v)).1) := by
        refine ⟨⟨hs.le.sub, hs.le.closed, hs.le.grows, fun T hT e he => ?_⟩,
          geTwo_treesClosed_pruneAt l s.2.2 _ hs.closed, hs.expl⟩
        obtain ⟨T0, hT0, he0⟩ := hP.1 T hT e he
        exact hs.le.trees T0 hT0 e he0
      have hv := geTwo_route_node w s.2.1 hs.le.sub hs.le.closed hr hu
      obtain ⟨e1, e2, e3⟩ := geTwo_exh_exploreProg w f l m0 M0 hl _ hs1 s.2.2 hs.closed
        hs.le.trees v hv hvr hvd
      have hg := geTwo_followRoute_spec (geTwo_returnRoute_spec hs.le.sub hr)
      simp only at hg
      obtain ⟨g1, -, -⟩ := hg
      have hu2 := e3.2 _ hu
      have hov : (obsAt w v).1 = w.nodeLabel v := rfl
      obtain ⟨i1, i2, i3⟩ := ih u _ (geTwo_exh_merge w f l m0 M0 _ e2) hu2 hB
      simp only [leLoop, hneg, ite_false, ht]
      refine ⟨?_, ?_, ?_⟩
      · rw [geTwo_endAt_bind, f1, f2, hov]
        rw [geTwo_endAt_bind, e1, geTwo_endAt_bind, g1]
        exact i1
      · rw [Prog.run_bind, f1, f2, hov]
        rw [Prog.run_bind, e1, Prog.run_bind, g1]
        exact i2
      · rw [Prog.run_bind, f1, f2, hov]
        rw [Prog.run_bind, e1, Prog.run_bind, g1]
        exact e3.trans i3

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
