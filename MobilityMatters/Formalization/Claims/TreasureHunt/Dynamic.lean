module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic` of the family `treasure-hunt`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/TreasureHunt.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace treasure_hunt
-- The survey's problem `treasure-hunt`: Treasure hunt
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic
-- Variant "Dynamic graphs, connected at every step".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, graph-size = finite. -/
def assumptions_dynamic : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("graph-size", "finite")]

/-- **Survey lower bound [Ayoubi2026Online]** on the measure `time`: at least \\text{impossible}.  Bottleneck: adversarial edge changes.   -/
-- The precondition: Theorem 1: vertex-permuted rings, so it holds in every class of dynamic graphs that contains them; when the agent moves from a node $u$ to a neighbour $v$, the next snapshot swaps $u$ and $v$, so the agent stays in the middle of the same three consecutive nodes and the treasure is elsewhere.
-- The precondition: holds for deterministic and randomized agents, even with memory, chirality, a view of the whole snapshot and knowledge of the node labels.
-- The precondition: holds for up to $n-3$ agents starting at one node.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Ayoubi2026Online_dynamic_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `memory` of the variant "Dynamic graphs, connected at every step" is unknown.  External help (advice, pebbles placed by an oracle) is not studied for dynamic graphs.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Dynamic graphs, connected at every step" is impossible.  Impossible already when every snapshot is a ring whose nodes the adversary may reorder freely (Theorem 1 of [Ayoubi2026Online]); the notes describe the restricted class VP($\\xi$), in which it becomes solvable. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_dynamic (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  Question M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Open question of the survey**: With flags in VP($\\xi$), the lower bound of $\\xi(n-3)$ steps for one deterministic agent is proved for $\\xi\\ge 2n$; does $\\Omega(\\xi n)$ hold for every $\\xi\\ge\\lceil (n-1)/2\\rceil$, the smallest window for which VP($\\xi$) is non-empty? [Ayoubi2026Online]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: What is the competitive ratio of randomized agents in VP($\\xi$) against an adaptive online adversary? [Ayoubi2026Online]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Which of these results extend to vertex-permuted graphs other than rings? [Ayoubi2026Online]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic

end treasure_hunt

end Claims
