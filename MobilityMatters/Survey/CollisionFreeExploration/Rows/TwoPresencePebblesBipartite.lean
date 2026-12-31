module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.BipartiteProtocol
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoPresencePath
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresencePebblesBipartite

@[expose] public section

/-!
# Collision-free exploration, `two-presence-pebbles-bipartite`: the result row and the colour row

Hub task 410 (proof of the audited rows; audit hub task 187, accepted at `372e68de`). Variant
`two_presence_pebbles_bipartite` (two anonymous agents told `n`, sensing presence, pebbles,
bipartite graphs, adversarial wake-up), model `Models.model_two_presence_pebbles_bipartite`.

| source | Lean name | status |
|---|---|---|
| [Das2025Collisionfree] §2.3 Theorem 2.3, p. 30 | `obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0` | PROVED |
| [Das2025Collisionfree] Thm 2.3 p. 30 and §1.2; survey "1 or 2" | `obligation_optimal_colours_two_presence_pebbles_bipartite` | PROVED (gap 1 or 2, see below) |

**Where the results come from.**
* The upper bound (two colours, polynomial time) is
  `BipartiteProtocol.bipartite_two_colour_poly`, which uses the universal dart words of
  `DartUXS.exists_dart_uxs` (the paper's `ExploreUniversal(n)`, p. 29). These are subtasks #492
  (DartUXS) and #493 (BipartiteProtocol) of hub task 410, both proved without `sorry`.
* The lower half of the colour row (no algorithm with zero colours) is the two-presence
  obstruction on the path of three nodes, `TwoPresencePath.tp_not_solves`
  ([Das2025Collisionfree] §1.2), moved to the bipartite axes by `solves_bip_iff` (the run reads
  only `nodeIds`, `vision` and `knowledge`, which agree) and `tpInst_wf_bip`. All of these come
  from the lemma file `Lemmas/TwoPresencePath.lean`, which `Proofs.lean` and `Bipartite.lean`
  (row-proof files, not imported here) use as well.

**Declared deviations of the audit (#187) relied on**: the time is counted from the later
wake-up (`SettledBy` from `lastWake`, contract note of #187), which is at most the paper's
measure; the agents are told `n` itself (`knowledge := .exactN`, engine finding E2, fixed) and
see their entry port (E3, fixed); the oracle sees only the graph and the start nodes (E1, fixed).
The colour optimality is a gap (1 or 2), not tight (ruling of 18 Nov 2026).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsTwoPresencePebblesBipartite

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoPresencePath

/-- **No algorithm with zero colours** solves every admitted bipartite instance
([Das2025Collisionfree] §1.2): the path of three nodes, agents on its ends woken together. -/
theorem no_zero_colours :
    QuestionT model_two_presence_pebbles_bipartite Bound.finite (Bound.atMost (fun _ => 0))
      Bound.finite Bound.finite := by
  rintro ⟨alg, C, ⟨_, hc, -, -, hall⟩⟩
  let w : model_two_presence_pebbles_bipartite.World := ⟨tpInst, tpInst_wf_bip⟩
  have hcov : MobilityMatters.Formalization.Covers model_two_presence_pebbles_bipartite
      Bound.finite C alg w := ⟨trivial, trivial⟩
  have hcol : alg.1.colours = 0 := Nat.le_zero.mp (hc w hcov)
  have hadm : Admissible axes_two_presence alg.1 :=
    ⟨fun w v => alg.2.1 w v, fun _ => hcol⟩
  exact tp_not_solves alg.1 hadm ((solves_bip_iff alg.1 tpInst).1 (hall w hcov))

/-- **Row: [Das2025Collisionfree] Theorem 2.3** — two pebble colours, polynomial time. -/
theorem obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0 :
    Claims.collision_free_exploration.obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0
      model_two_presence_pebbles_bipartite model_two_presence_pebbles_bipartite_assumptions :=
  BipartiteProtocol.bipartite_two_colour_poly

/-- **Row: the colour optimality "1 or 2"** — two colours suffice (Theorem 2.3) and zero do
not (§1.2). -/
theorem obligation_optimal_colours_two_presence_pebbles_bipartite :
    Claims.collision_free_exploration.obligation_optimal_colours_two_presence_pebbles_bipartite
      model_two_presence_pebbles_bipartite model_two_presence_pebbles_bipartite_assumptions :=
  ⟨BipartiteProtocol.bipartite_two_colour_poly, no_zero_colours⟩

end MobilityMatters.Survey.CollisionFreeExploration.RowsTwoPresencePebblesBipartite
