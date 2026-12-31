module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree` of the family `hybrid-maintenance`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/HybridMaintenance.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace hybrid_maintenance
-- The survey's problem `hybrid-maintenance`: Dynamic structure maintenance by hybrid programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section tree
-- Variant "Tree, one agent".

/-- The variant's assumptions, as the survey records them: agents = one, structure = tree. -/
def assumptions_tree : Assumptions :=
  [("agents", "one"), ("structure", "tree")]

/-- **Survey result [Wang2026Tree]** (role "best"), on the variant "Tree, one agent", under the assumptions agents = one, structure = tree: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: a sense of direction: the agent labels its six adjacent nodes up, up-right, right-down, down, left-down, left-up in clockwise order (with one agent, the orientation axis is vacuous); faulty tiles are discarded: the agent puts a faulty tile on an empty node off the structure, which disconnects it for good; the agent's node and the posed tiles stay connected at all times.  Introductory and current best. Theorem 2: algorithm DTM solves the problem. DTM alternates a patrol, which follows the \"right end rule\" (at each tile, continue to the next occupied neighbour clockwise from the direction it came from, like a pre-order traversal; Lemma 1: without faults every tile is visited perpetually), and a reconfiguration: find a leaf to use as the replacement tile (a faulty leaf is discarded), carry it to the nearest faulty tile, exchange the two using one or two temporary empty nodes next to the faulty tile chosen so that the tree stays connected (Lemma 5), and discard the faulty tile. The authors state that a fault is detected within one traversal and a faulty tile is discarded within another; no bound in rounds is given. Correctness proofs are omitted (\"Due to space limitations\"); Lemmas 1 to 5 are stated without proof. -/
def obligation_Wang2026Tree_tree_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Wang2026Tree]** on the measure `time`: at least \\text{every tile covered infinitely often}.  Bottleneck: fault detection.  Theorem 1: \"In any protocol solving the Dynamic Maintenance problem of a connected structure, the robot must cover all non-faulty tiles infinitely often.\" The proof (given) is an indistinguishability argument: let an uncovered tile fail. So the agent patrols forever; this is a necessity, not a bound on the recovery time.
-- The precondition: faults at any time and place, unbounded in number.
-- The precondition: an agent notices a fault only on a tile it stands on or carries.
-- The precondition: holds for the maintenance of any connected structure, whatever the algorithm.
-- The bound \\text{every tile covered infinitely often} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `time` of the variant "Tree, one agent" is unknown.  No bound on the recovery time is proved, and no lower bound in rounds is known; Theorem 1 only forces a perpetual patrol.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Give a bound in rounds on the recovery time of algorithm DTM, after the last fault, as a function of $n$ and of the number of faults, and a matching lower bound.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Can several agents maintain a tree under a semi-synchronous scheduler, as [Nokhanji2023Dynamic] do for a line, and with what speed-up?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Which structures with cycles can one agent maintain? Wang et al. require the non-faulty tiles to stay acyclic; in a structure with cycles a non-leaf tile may be safe to remove, but an agent with finite memory cannot in general find a tile whose removal keeps the structure connected [Gmyr2020Tile] (Theorem 1).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end tree

end hybrid_maintenance

end Claims
