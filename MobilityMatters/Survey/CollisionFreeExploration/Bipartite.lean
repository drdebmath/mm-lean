module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoPresencePath
public import MobilityMatters.Survey.CollisionFreeExploration.Proofs
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresencePebblesBipartite

@[expose] public section

/-!
# Collision-free exploration: no pebbles on bipartite graphs (6 Nov 2026)

The row `obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0` of the variant
`two-presence-pebbles-bipartite`: two agents sensing presence, **without pebbles**, cannot
explore every bipartite graph [Das2025Collisionfree].

The generated statement is the uniform `QuestionT` with colour bound `0`: no algorithm with zero
pebble colours solves every instance it covers.  The argument is the one already booked for the
variant `two-presence` (`TwoPresencePath.tp_not_solves`): on the path of three nodes, which is bipartite,
two agents woken together on its ends act alike and never visit the middle without colliding.

The glue, in the lemma file `Lemmas/TwoPresencePath.lean` (shared with the row file
`Rows/TwoPresencePebblesBipartite.lean`):
* `run_bip_eq` and `solves_bip_iff`: the run of the bipartite axes is the run of the `two-presence` axes, since `step`
  reads only `nodeIds`, `vision` and `knowledge`, which agree;
* an algorithm of the bipartite model with zero colours is admissible for `two-presence`;
* `tpInst_wf_bip`: `tpInst` is well formed for the bipartite axes (the path of three nodes is 2-coloured).

Non-vacuity (`bip_lb_met`): the zero-colour rule `degRule` covers and solves the admitted
bipartite instance `tpEasy` (one agent on an end, one in the middle).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Bipartite

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Proofs
open MobilityMatters.Survey.CollisionFreeExploration.TwoPresencePath

/-- The path of three nodes from an end and the middle is a well-formed bipartite instance. -/
theorem tpEasy_wf_bip : WellFormed axes_two_presence_pebbles_bipartite tpEasy := by
  refine ⟨p3_portsOk, p3_connected, ?_, ⟨rfl, le_refl _⟩, fun _ => le_refl _,
    (fun hh => by cases hh), p3_bipartite⟩
  intro a b hab
  change Fin 2 at a b
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-- **Zero pebble colours on bipartite graphs**: the two-presence obstruction on the path of
three nodes (which is bipartite) applies verbatim. -/
theorem obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0 :
    Claims.collision_free_exploration.obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0
      model_two_presence_pebbles_bipartite model_two_presence_pebbles_bipartite_assumptions := by
  rintro ⟨alg, C, ⟨_, hc, -, -, hall⟩⟩
  let w : model_two_presence_pebbles_bipartite.World := ⟨tpInst, tpInst_wf_bip⟩
  have hcov : MobilityMatters.Formalization.Covers model_two_presence_pebbles_bipartite
      Bound.finite C alg w := ⟨trivial, trivial⟩
  have hcol : alg.1.colours = 0 := Nat.le_zero.mp (hc w hcov)
  have hadm : Admissible axes_two_presence alg.1 :=
    ⟨fun w v => alg.2.1 w v, fun _ => hcol⟩
  exact tp_not_solves alg.1 hadm ((solves_bip_iff alg.1 tpInst).1 (hall w hcov))

/-- **Non-vacuity**: a zero-colour algorithm (`degRule`) covers an admitted bipartite instance
and solves it, so the class of the question is met (`QuestionOnT.Met` with colour bound
`0`, any team). -/
theorem obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0_met :
    ∃ (alg : model_two_presence_pebbles_bipartite.Algo)
      (w : model_two_presence_pebbles_bipartite.World),
      model_two_presence_pebbles_bipartite.colours alg = 0 ∧
      MobilityMatters.Formalization.Covers model_two_presence_pebbles_bipartite
        Bound.finite 0 alg w ∧
      model_two_presence_pebbles_bipartite.Solves alg w :=
  ⟨⟨degRule, fun _ _ => le_refl _, fun _ => rfl⟩, ⟨tpEasy, tpEasy_wf_bip⟩, rfl,
    ⟨trivial, trivial⟩, degRule_solves_of _ rfl rfl (by decide) (by decide) (by decide)⟩

#print axioms obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0
#print axioms obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0_met

end MobilityMatters.Survey.CollisionFreeExploration.Bipartite
