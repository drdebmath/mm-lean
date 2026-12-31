module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silent_ring` of the family `dispersion`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Dispersion.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace dispersion
-- The survey's problem `dispersion`: Dispersion
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section silent_ring
-- Variant "Silent agents on rings".

/-- The variant's assumptions, as the survey records them: communication = none, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = ring. -/
def assumptions_silent_ring : Assumptions :=
  [("communication", "none"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync"), ("topology", "ring")]

-- **Survey result [Das2025SilentRing]** (role "best"), on the variant "Silent agents on rings", under the assumptions communication = none, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync, topology = ring: - agents, memory O(\\log L), time O(k + \\log L).  Conditions the survey records for this result: oriented ring.  Introductory and current best; arbitrary initial configurations.
-- Not stated (reviewed result, hub task 214, coordinator ruling of 19 Nov 2026): [Das2025SilentRing]
-- Thm 14 p. 22 ("Within O(MaxSize + k) rounds ... no two robots on the ring are co-located",
-- MaxSize = floor(log L) + 1; O(log L) persistent bits) assumes an oriented ring (§2 p. 2: "The
-- ring is oriented ... the labeling of the ports has the same orientation") and robots that know
-- L (p. 3: "As L is known to all the robots").  The model's ring has adversarial ports (engine
-- finding GA-ports: the orientation axis is not read) and gives no value of L (GA-labelspace-
-- default), so over `model_silent_ring` the row would assert the survey's own open question
-- `open_silent_ring_dispersion_0` ("Unoriented rings"; [Das2025SilentRing] §4 p. 24).  Restated
-- by the planned follow-up (oriented-ring reading and known L).

-- **Survey lower bound [Das2025SilentRing]** on the measure `time`: at least \\Omega(k + \\log L).  Bottleneck: timing is the only channel.  
-- Not stated (reviewed, hub task 214, coordinator ruling of 19 Nov 2026, Q1): the term `log L`
-- needs the label space `L`, which the generated model does not carry (engine finding
-- GA-labelspace-default: `composeTCounted` leaves `Model.labelSpace` and `Model.startDistance` at
-- the junk default 0, `Formalization/Framework/Core.lean` l. 279, 286; the labels are `[0, k)`).
-- The intended statements are the previews of hub task 44
-- (`Formalization/Previews/Dispersion/Silent.lean` l. 53-107, over the labelled/seeded models
-- `Survey/Dispersion/SilentLabelled.lean`); they are restated by the planned follow-up (composed
-- graph-agent models carry `L` and the start distance; then #44 step 2b).
-- Source: [Das2025SilentRing] Thm 16 p. 23, k robots rooted on a ring; the model's ring is
-- unoriented and its robots know nothing, so the bound transfers (#44 preview
-- `obligation_lb_Das2025SilentRing_silent_ring_0`).
-- Sensing (GA-silent-count): the silent view is the exact number of agents at the node every
-- round (`Assemble/GraphAgents/Core.lean` l. 1251-1253), more than the sources' alone and
-- count-change flags ([Gorain2022Silent] p. 3; [Das2025SilentRing] p. 3, "can not identify the
-- exact number"); the lower-bound arguments use only that two co-located robots in equal states
-- observe the same events, which holds with counts too.

-- **Survey lower bound [Gorain2022Silent]** on the measure `memory`: at least \\Omega(\\log L).  Bottleneck: encoding the identifier.  $\\Delta = 2$.
-- The precondition: additional bits beyond the identifier.
-- The precondition: $\\Delta = 2$, so only the $\\log L$ term remains.
-- The bound \\Omega(\\log L) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Silent agents on rings" is tight.  $\\Theta(\\log L)$.
-- Not stated (reviewed optimality, hub task 214, coordinator ruling of 19 Nov 2026): the upper
-- half is [Das2025SilentRing] Thm 14 (oriented ring, known L), withdrawn above as
-- `obligation_Das2025SilentRing_silent_ring_0` (GA-ports, GA-labelspace-default); the lower half
-- `Omega(log L)` is report-only (#44 Q2: [Gorain2022Silent] Thm 2.3 is on the 2-node graph).

-- **Survey optimality**: the measure `time` of the variant "Silent agents on rings" is tight.  $\\Theta(k + \\log L)$.
-- Not stated (reviewed optimality, hub task 214, coordinator ruling of 19 Nov 2026): the upper
-- half is [Das2025SilentRing] Thm 14 (oriented ring, known L), withdrawn above as
-- `obligation_Das2025SilentRing_silent_ring_0` (GA-ports, GA-labelspace-default); the lower half
-- is the withdrawn `Omega(k + log L)` row (no `L` in the model).

-- **Open question of the survey**: Unoriented rings, and rings where agents cannot detect count changes.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end silent_ring

end dispersion

end Claims
