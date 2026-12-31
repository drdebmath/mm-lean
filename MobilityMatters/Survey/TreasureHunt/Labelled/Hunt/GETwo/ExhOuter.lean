module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhLoop

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: GlobalExpansion tour

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| LocalExpansion and the tour of Algorithm 4 keep the invariant | `geTwo_exh_leAct`, `geTwo_exh_outer` | PROVED |

Mirrors `geTwo_leAct_inv` and `geTwo_outer_inv` (`GETwo/Structure.lean`) with `ExhInv` in place of
`LEInv`: the singleton tree keeps `TreesClosed`, and the tour visits only nodes of `B_f`.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- LocalExpansion at a node of `B_f` keeps the invariant. -/
theorem geTwo_exh_leAct (w : GraphAgentInstance) (f l m0 : ℕ) (M0 : Map) (hl : 2 ≤ l)
    (s : LEState) (u : Fin w.n) (hs : ExhInv w f l M0 m0 s)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M0.nodes) (huB : BallNode w f u) :
    (leAct (D := w.D) l M0 s (obsAt w u)).endAt w u = u ∧
    ExhInv w f l M0 m0 ((leAct (D := w.D) l M0 s (obsAt w u)).run w u).1 := by
  unfold leAct
  by_cases h0 : M0.freePort (obsAt w u).1 (obsAt w u).2.1 = none
  · simp only [h0, ite_true]
    exact ⟨rfl, hs⟩
  · simp only [h0, ite_false]
    have hu' := hs.le.grows.2 _ hu
    split_ifs
    · have h := geTwo_exh_leLoop w f l m0 M0 hl (s.1.toNat + 1) u
        (s.1, s.2.1, s.2.2 ++ [([(obsAt w u).1], [])])
        ⟨⟨hs.le.sub, hs.le.closed, hs.le.grows, fun T hT e he => by
          rcases List.mem_append.mp hT with hT | hT
          · exact hs.le.trees T hT e he
          · simp only [List.mem_singleton] at hT
            subst hT
            simp at he⟩,
          geTwo_treesClosed_single s.2.2 _ hs.closed, hs.expl⟩ hu' huB
      exact ⟨h.1, h.2.1⟩
    · have h := geTwo_exh_leLoop w f l m0 M0 hl (s.1.toNat + 1) u (s.1, s.2.1, s.2.2) hs hu' huB
      exact ⟨h.1, h.2.1⟩

/-- The final state of GlobalExpansion's tour satisfies the invariant. -/
theorem geTwo_exh_outer (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map) (hM : Represents w M f)
    (hl : 2 ≤ l) :
    ExhInv w f l M m0 ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w))
      ((m0 : ℤ), M, [])).run w (src w)).1 := by
  obtain ⟨N, hNle, hN⟩ := tour_pigeon w M f hM
  obtain ⟨h1, -, -, h4, -⟩ := tour_dfs w M f hM N hN (M.edges.length + 1) [] (src w)
    List.nodup_nil (by simp) (Or.inl rfl) (by simp) (by simp only [List.length_nil]; omega)
  have key := geTwo_tour_inv w (leAct l M) exploreStop (ExhInv w f l M m0) (BallNode w f)
    (fun u s hu hs _ => geTwo_exh_leAct w f l m0 M hl s u hs (hM.node_mem u hu) hu) _ (src w)
    ((m0 : ℤ), M, []) (geTwo_exhInv_init w f l m0 M hM) h4
  unfold tour
  rw [hM.root]
  exact key.1

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
