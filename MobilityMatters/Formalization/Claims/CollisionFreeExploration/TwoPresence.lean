module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_presence` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollisionFreeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace collision_free_exploration
-- The survey's problem `collision-free-exploration`: Collision-free exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section two_presence
-- Variant "Two agents sensing presence, no pebbles".

/-- The variant's assumptions, as the survey records them: coverage = team, direction = undirected, dynamics = static, knowledge = exact-n, team = two, timing = sync, vision = presence. -/
def assumptions_two_presence : Assumptions :=
  [("coverage", "team"), ("direction", "undirected"), ("dynamics", "static"), ("knowledge", "exact-n"), ("team", "two"), ("timing", "sync"), ("vision", "presence")]

/-- **Survey lower bound [Das2025Collisionfree]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: a path of three nodes with the agents on its ends, started together: they act alike, so they either collide in the middle or never visit it (Section 1.2).
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the simultaneous starts, every wake-up round 0 (`∀ i, w.1.wake i = 0`, over `model_two_presence`): [Das2025Collisionfree] §1.2, p. 3, the task "is not possible even for a line of length 2" with presence sensing only, "even if the agents wake up at the same time".
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Das2025Collisionfree_two_presence_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_presence) (instances : M.World → Prop) : Prop :=
  QuestionOnT M instances Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Two agents sensing presence, no pebbles" is impossible.  Impossible without pebbles. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_two_presence (M : Model) (hassumptions : M.assumptions = assumptions_two_presence) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Two agents sensing presence, no pebbles" is impossible.  Even with simultaneous start. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the simultaneous starts, every wake-up round 0 (`∀ i, w.1.wake i = 0`, over `model_two_presence`): [Das2025Collisionfree] §1.2, p. 3, the task "is not possible even for a line of length 2" with presence sensing only, "even if the agents wake up at the same time".
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_time_two_presence (M : Model) (hassumptions : M.assumptions = assumptions_two_presence) (instances : M.World → Prop) : Prop :=
  QuestionOnT M instances Bound.finite Bound.finite Bound.finite Bound.finite

end two_presence

end collision_free_exploration

end Claims
