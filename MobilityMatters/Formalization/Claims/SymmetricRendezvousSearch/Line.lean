module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line` of the family `symmetric-rendezvous-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/SymmetricRendezvousSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace symmetric_rendezvous_search
-- The survey's problem `symmetric-rendezvous-search`: Symmetric rendezvous search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line
-- Variant "Line, known distance".

/-- The variant's assumptions, as the survey records them: domain = line, memory = full. -/
def assumptions_line : Assumptions :=
  [("domain", "line"), ("memory", "full")]

/-- **Survey result [Han2008Improved]** (role "other"), on the variant "Line, known distance", under the assumptions domain = line, memory = full: - agents, memory -, time 4.2574\\,L/2.  Reduction to unit-speed walks that turn only at integer times, the lower bound $4.1520\\,L/2$, and the conjecture $V = 17/4$. Not read; as reported by [Alpern2026Line] and [Georgiou2026Symmetric]. -/
-- Restated by review (hub task 7288, ruling of 26 Dec 2026): one common strategy whose expected meeting
-- time is at most `4.2574 L/2` at every known distance `L`.  The real measure (`Model.cost`) is the
-- expected meeting time divided by `L/2`.  NOT STATED: the lower bound `4.1520 L/2` and the conjecture
-- `V = 17/4` of [Han2008Improved].
def obligation_Han2008Improved_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost 4.2574)

/-- **Survey result [Alpern2026Line]** (role "other"), on the variant "Line, known distance", under the assumptions domain = line, memory = full: - agents, memory -, time 4.2506690\\,L/2.  Theorem 1.1 (v4): a finite strategy with private restarts of mean at most $4.250668911$, within $0.000055\\%$ of the optimum. Theorem 1.2 lists the walks of length eight used by every optimal strategy; $V$ is attained and is the sum of an absolutely convergent series of rationals (Theorem A.1). v3 had $4.2506745$. A preprint. -/
-- The bound(s) time 4.2506690\,L/2 could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Alpern2026Line_line_1 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Georgiou2026New]** (role "best"), on the variant "Line, known distance", under the assumptions domain = line, memory = full: - agents, memory -, time 4.2506685\\,L/2.  Current best (Theorem 2.2, upper bound $4.25066844159893$, proved in Section 3): the robots repeatedly draw a movement from a finite hitting family, in which any two distinct movements meet, and restart when they drew the same one. Found independently of [Alpern2026Line]; its lower bound $4.25054104$ (Theorem 2.2, from a relaxation that reveals positions after a set number of moves) is below theirs. Uniform draws from such families approach $V$ (Theorem 2.3), which proves the first part of the conjecture of [Han2008Improved] in a stronger form. A preprint; exact rational certificates, not re-run. -/
-- The bound(s) time 4.2506685\,L/2 could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Georgiou2026New_line_2 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Alpern2026Line]** on the measure `time`: at least 4.2506665\\,L/2.  Bottleneck: common strategy.  
-- The precondition: every common strategy with unbounded private memory and speed at most 1.
-- The precondition: known initial distance; no common orientation.
-- The precondition: computer-assisted (Theorem 1.1 of v4: $V \\ge 4.250666578$, already for meeting times capped at 138); certificates not re-run.
-- The precondition: a preprint (v4); its v1 gave an interval that contained $17/4$, its v3 the lower bound $4.2504196$.
-- The bound 4.2506665\\,L/2 mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `time` of the variant "Line, known distance" is gap.  Constant gap: $V$ is known to within $0.0000019$, from the lower bound of [Alpern2026Line] and the upper bound of [Georgiou2026New] (both computer-assisted preprints).
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: The exact value of $V$; the series of Theorem A.1 of [Alpern2026Line] gives neither a closed form nor a way to test equality with either bound.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: When the robots do not know $L$, the least expected meeting time is only known to lie between $4.2505\\,L/2$ (Section 2.3 of [Georgiou2026New], from the known-distance bound) and $13.93\\,L/2$ (Klimm and coauthors, not in the catalogue, as reported by [Georgiou2026Symmetric] and [Georgiou2026New]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line

end symmetric_rendezvous_search

end Claims
