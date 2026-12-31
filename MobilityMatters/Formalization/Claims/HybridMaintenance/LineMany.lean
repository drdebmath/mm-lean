module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_many` of the family `hybrid-maintenance`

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

section line_many
-- Variant "Line, any number of agents, common direction".

/-- The variant's assumptions, as the survey records them: agents = any, orientation = direction, structure = line. -/
def assumptions_line_many : Assumptions :=
  [("agents", "any"), ("orientation", "direction"), ("structure", "line")]

/-- **Survey result [Nokhanji2023Dynamic]** (role "best"), on the variant "Line, any number of agents, common direction", under the assumptions agents = any, orientation = direction, structure = line: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: the agents agree on the left/right direction of $L_0$ (the Assumption of Section 2.2); from it they build a common orientation of all six directions; semi-synchronous scheduler: in each round the adversary activates any subset of the agents, each active agent performs one atomic Look-Compute-Move cycle, and every agent is activated infinitely often; agents exchange constant-size messages with agents on adjacent nodes and can hand a tile to an adjacent agent; agents know neither $r$ nor $n$; a preprocessing phase decides whether $r = 1$, $r = n$ or $1 < r < n$ (Section 4.2.6).  Introductory and current best. Theorem 7: algorithm DLR solves the problem for any number $r$ of agents, $1 \\le r \\le n$; it avoids collisions and deadlocks (Lemmas 4 to 7). For $r = 1$ it is DLR1 (Theorem 3) and for $r = n$ it is DLR* (Theorem 6), in which every agent guards the tile it stands on, a faulty tile triggers a request, and a replacement tile is handed from agent to agent from one end of the line. For $1 < r < n$, $r - 1$ agents guard consecutive tiles at one end and one agent patrols the rest; agents freed by disposals rejoin the guards. Lemma 9: after the last fault, the non-faulty tiles form a line on $L_0$ and the faulty ones one or two lines on the adjacent lattice line. No bound in rounds is given. -/
def obligation_Nokhanji2023Dynamic_line_many_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_many) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Line, any number of agents, common direction" is unknown.  No bound on the recovery time is proved, and no lower bound in rounds is known.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Do several agents recover faster than one? [Nokhanji2023Dynamic] name \"the examination of possible speed-up vs the increased complexity due to coordination among the robots\" as a research direction; no bound in rounds is known for either case.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_many

end hybrid_maintenance

end Claims
