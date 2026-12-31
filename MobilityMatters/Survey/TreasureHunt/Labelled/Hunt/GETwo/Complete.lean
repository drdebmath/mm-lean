module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Structure
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompOuter
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompBoundary

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: a kept bound

Piece of hub task 1892 ([Bouchard2023Almost], Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`, PDF p.19-24),
about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Lemma 5.3, answer `true` (Claims 5.2 and 5.4: `B_{f+l} ⊆ M`, new nodes visited) | `geTwo_true` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-! Assembly (hub task 2413): `geTwo_true` follows from `geTwo_structure` and `geTwo_outer_inv`
(`GETwo/Structure.lean`), `geTwo_comp_outer` (Claim 5.4 at every node of `B_f` at distance `f`;
every new map node was entered) and `geTwo_exists_boundary`, the pieces `GETwo/Comp*.lean`
(subtasks 2499-2509). Status: PROVED (all pieces sorry-free; standard axioms only). Import closure
66 files, over the budget of 60: `CompOuter.lean` alone has 64. -/

/-- **Answer `true`** (Claims 5.2, 5.4): when the bound stays nonnegative, the map contains
`B_{f+l}` and every node of `B_{f+l}` outside `B_f` was entered. -/
theorem geTwo_true (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map)
    (hM : Represents w M f) (hl : 2 ≤ l) (hm : 1 ≤ m0) :
    ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).1.1 = true →
      MapContains w ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).1.2 (f + l) ∧
      ∀ v, BallNode w (f + l) v → BallNode w f v ∨ v ∈ ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).2 := by
  intro htrue
  obtain ⟨-, hsub, -⟩ := geTwo_structure w f l m0 M hM hl hm
  obtain ⟨-, hinv⟩ := geTwo_outer_inv w f l M hM (m0 : ℤ)
  obtain ⟨hprog, hout⟩ := geTwo_comp_outer w f l m0 M hM hl
  set S := (tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, [])).run w
    (src w) with hS
  have hrun : (geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w) =
      ((decide (0 ≤ S.1.1), S.1.2.1), S.2) := by
    unfold geTwoProg
    rw [Prog.run_bind]
    simp [Prog.run, hS]
  rw [hrun] at htrue hsub ⊢
  have hb : 0 ≤ S.1.1 := by simpa using htrue
  have key : ∀ (x : Fin w.n) (p : Fin w.D), p.val < w.G.degree x → w.H.Reachable (src w) x →
      w.H.dist (src w) x < f + l → dartCode w x p ∈ S.1.2.1.edges := by
    intro x p hp hx hlt
    by_cases hxf : w.H.dist (src w) x < f
    · exact hinv.grows.1 _ (hM.dart_mem x p ⟨hp, hx, Or.inl hxf⟩)
    · obtain ⟨v, hvb, -, hvf, hvx, hsum⟩ := geTwo_exists_boundary w f x hx (by omega)
      exact hout v hvb hvf hb x p hp hvx hlt hsum
  have hdart : ∀ x p, InBall w (f + l) x p → dartCode w x p ∈ S.1.2.1.edges := by
    intro x p hxp
    obtain ⟨hp, hx, hd⟩ := hxp
    rcases hd with hd | hd
    · exact key x p hp hx hd
    · obtain ⟨hq, hy, -⟩ := huntMap_reverseInBall w ⟨hp, hx, Or.inr hd⟩
      have h1 := hsub.symm _ _ (key _ _ hq hy hd)
      rwa [w.G.rev_spec x p hp, cdfs_rev_rev w hp] at h1
  have hnode : ∀ v, BallNode w (f + l) v → (w.nodeLabel v, w.G.degree v) ∈ S.1.2.1.nodes := by
    intro v hv
    rcases hv with rfl | ⟨p, hp⟩
    · exact hinv.grows.2 _ (hM.node_mem _ (Or.inl rfl))
    · exact hinv.closed v p (hdart v p hp)
  refine ⟨⟨hnode, hdart⟩, ?_⟩
  exact geTwo_visits_of_contains w M S.1.2.1 f (f + l) hM ⟨hnode, hdart⟩ S.2
    (fun v hv => hprog.2.2 v hv)

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
