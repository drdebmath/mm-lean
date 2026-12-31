module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_oblivious` of the family `symmetric-rendezvous-search`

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

section line_oblivious
-- Variant "Line, oblivious self-distance strategies".

/-- The variant's assumptions, as the survey records them: domain = line, memory = oblivious. -/
def assumptions_line_oblivious : Assumptions :=
  [("domain", "line"), ("memory", "oblivious")]

/-- **Survey result [Georgiou2026Symmetric]** (role "best"), on the variant "Line, oblivious self-distance strategies", under the assumptions domain = line, memory = oblivious: - agents, memory -, time \\Theta(L^2).  Introductory and current best: $O(d^2)$ by a truncated strategy (Theorem 15). For $L = 2$ the optimum is $R_1 \\approx 6.4670988$, attained by a finite-support strategy (Theorem 9); rigorous upper bounds below $7.83\\,d^2$ for $d = 2, \\dots, 6$. Without knowing $d$, one strategy meets in expected time $O(d^{2+\\eta})$ for every fixed $\\eta > 0$ (Theorem 13). -/
-- Restated by review (coordinator, 27 Dec 2026): the time is `Θ(L²)`, `L = 2d` the start distance
-- ([Georgiou2026Symmetric] Theorem 15, p. 29:12, and Theorem 12, p. 29:11).  First part: one algorithm,
-- which knows `d`, meets in expected time `O(L²)`.  Second part: every algorithm that solves an
-- instance needs expected time `Ω(L²)` on it, with one constant.  `M.time` is the expected time rounded
-- up.  NOT STATED: Theorem 9 (the optimum for `L = 2`) and Theorem 13 (unknown `d`).
def obligation_Georgiou2026Symmetric_line_oblivious_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_oblivious) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.startDistance w ^ 2)) ∧
      ∃ c : ℕ, ∀ a w, M.admits a w → M.Solves a w → M.startDistance w ^ 2 ≤ c * M.time a w

-- **Survey lower bound [Georgiou2026Symmetric]** on the measure `time`: at least \\Omega(L^2).  Bottleneck: no memory.  
-- The precondition: the next unit step depends only on the robot's distance to its own start and its side.
-- The precondition: known distance $L = 2d$ with $d$ a positive integer; synchronous unit steps.
-- The precondition: Theorem 12.
-- The bound \\Omega(L^2) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `time` of the variant "Line, oblivious self-distance strategies" is tight.  $\\Theta(L^2)$; the constant is known exactly only for $L = 2$.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Open question of the survey**: Are the strategies computed for $d = 2, \\dots, 6$ optimal? The authors conjecture so [Georgiou2026Symmetric].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Without knowledge of $d$, is expected time $O(d^2)$ possible? [Georgiou2026Symmetric] reach $O(d^{2+\\eta})$; the question is the atlas's.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_oblivious

end symmetric_rendezvous_search

end Claims
