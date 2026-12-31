module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `circle` of the family `symmetric-rendezvous-search`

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

section circle
-- Variant "Circle".

/-- The variant's assumptions, as the survey records them: domain = circle, memory = full. -/
def assumptions_circle : Assumptions :=
  [("domain", "circle"), ("memory", "full")]

/-- **Survey result [Du2026Circle]** (role "best"), on the variant "Circle", under the assumptions domain = circle, memory = full: - agents, memory -, time 0.723635\\,C.  Current best (Theorem 4.6): a renewal strategy on 8,615 trajectories. Coin-half-tour, with mean $3C/4$, is the unique best only among strategies that repeat one trajectory in fresh fair directions (Theorem 3.2). A preprint (v1). -/
-- Restated by review (hub task 7294, ruling of 26 Dec 2026): one common strategy whose expected meeting
-- time is at most `0.723635 C` on every circle of known circumference `C` ([Du2026Circle] Theorem 4.6,
-- p. 14).  The real measure (`Model.cost`) is the expected meeting time divided by `C`.  NOT STATED:
-- Theorem 3.2 (coin-half-tour is the unique best among the strategies that repeat one trajectory).
def obligation_Du2026Circle_circle_0 (M : Model) (hassumptions : M.assumptions = assumptions_circle) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost 0.723635)

-- **Survey lower bound [Du2026Circle]** on the measure `time`: at least 0.657242\\,C.  Bottleneck: common strategy.  
-- The precondition: every common strategy with paths of speed at most 1 and unbounded private memory.
-- The precondition: independent uniform starting points; no marked point and no common orientation.
-- The precondition: computer-assisted (Theorem 7.4), with exact rational arithmetic; certificates not re-run.
-- The precondition: a preprint.
-- The bound 0.657242\\,C mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `time` of the variant "Circle" is gap.  Constant gap: $0.657242\\,C$ against $0.723635\\,C$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: The exact value; [Du2026Circle] also leave open whether the infimum is attained (Section 8).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end circle

end symmetric_rendezvous_search

end Claims
