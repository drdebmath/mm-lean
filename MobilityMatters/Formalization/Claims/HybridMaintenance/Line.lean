module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line` of the family `hybrid-maintenance`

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

section line
-- Variant "Line, one agent".

/-- The variant's assumptions, as the survey records them: agents = one, structure = line. -/
def assumptions_line : Assumptions :=
  [("agents", "one"), ("structure", "line")]

/-- **Survey result [Nokhanji2023Dynamic]** (role "best"), on the variant "Line, one agent", under the assumptions agents = one, structure = line: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: the agent has its own sense of orientation that distinguishes its six adjacent nodes (with one agent, the orientation axis is vacuous); the agent starts on an end tile; the preprocessing of Section 4.2.6 brings it there from any tile; faulty tiles are placed on the lattice line next to $L_0$, where they stay; connectivity is required of the non-faulty tiles, through nodes holding a posed tile or an agent.  Introductory and current best. Theorem 3: algorithm DLR1 solves the problem for one agent. The agent patrols the line back and forth; on a faulty tile it fetches the tile at the right end as a replacement tile, carries it to the nearest faulty tile, exchanges the two through the two nodes below (operation Substitute), and carries the faulty tile back to the right end, where it places it on the lattice line above. If the faulty tile is the right end tile, it is moved off directly. Lemma 2: if $n > f$, with $f$ the number of faulty tiles, from some time on the non-faulty tiles form a line on $L_0$ and the faulty ones a line on the adjacent lattice line; the agent stops when at most one non-faulty tile is left. No bound in rounds is given. A version for one agent was announced at ICARA 2022 (title per Crossref; not read). -/
def obligation_Nokhanji2023Dynamic_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Nokhanji2023Dynamic]** on the measure `time`: at least \\text{every tile covered infinitely often}.  Bottleneck: fault detection.  Theorem 2: \"In any algorithm solving the Dynamic Line Maintenance problem, should no more failures occur after time t, all non-faulty tiles must be covered infinitely often.\" Proof sketched in the paper; [Wang2026Tree] (Theorem 1) restates it for any connected structure.
-- The precondition: faults at any time and place, unbounded in number.
-- The precondition: holds for any number of agents and any algorithm.
-- The bound \\text{every tile covered infinitely often} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `time` of the variant "Line, one agent" is unknown.  No bound on the recovery time is proved; Theorem 2 only forces a perpetual patrol.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Give a bound in rounds on the recovery time of algorithm DLR1 after the last fault, as a function of $n$ and of the number $f$ of faults, and a matching lower bound.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line

end hybrid_maintenance

end Claims
