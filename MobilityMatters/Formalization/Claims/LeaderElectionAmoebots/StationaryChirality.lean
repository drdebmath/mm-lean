module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `stationary_chirality` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LeaderElectionAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace leader_election_amoebots
-- The survey's problem `leader-election-amoebots`: Leader election in programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section stationary_chirality
-- Variant "Stationary, chirality, weak scheduler".

/-- The variant's assumptions, as the survey records them: memory = constant, movement = stationary, orientation = chirality, scheduler = weak. -/
def assumptions_stationary_chirality : Assumptions :=
  [("memory", "constant"), ("movement", "stationary"), ("orientation", "chirality"), ("scheduler", "weak")]

/-- **Survey result [Bazzi2019Stationary]** (role "best"), on the variant "Stationary, chirality, weak scheduler", under the assumptions memory = constant, movement = stationary, orientation = chirality, scheduler = weak: - agents, memory -, time O(n^2).  Introductory and current best: a unique leader whenever the configuration is not $k$-symmetric, otherwise exactly $k$ leaders (Sections 4–6). First 1, 2, 3 or 6 candidates are elected on the outer boundary by merging stretches (runs of consecutive points along the boundary, each carrying the sum of the $\\pm 1$ labels of its points, at most 6), then candidates grow trees and compare them. The $O(n^2)$ bound is stated in the abstract (as steps) and in Table 1 (as rounds); the paper gives no proof of it. -/
-- [Bazzi2019Stationary] §§4–6, goal read on the source stationary weak runtime (hub #2982).
-- Final leaders are one orbit at the start's maximal free rotation order.
-- The paper states the quadratic bound without proof (abstract and Table 1); STATED ONLY.
def obligation_Bazzi2019Stationary_stationary_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_stationary_chirality) : Prop :=
  ClaimT M Bound.finite Bound.finite Bound.finite (Bound.bigO (fun w => (M.team w)^2))

/-- Historical Bazzi §5.3 exact-two corollary on the legacy model. -/
def legacy_bazzi_exact_two (M : Model) (hassumptions : M.assumptions = assumptions_stationary_chirality) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 2) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Bazzi2019Stationary]** on the measure `time`: at least \\text{unique leader impossible}.  Bottleneck: symmetry breaking.  With a strong scheduler symmetry can be broken without moving, for example between two particles (Section 6). -/
-- The precondition: Section 5.3: deterministic, stationary algorithms.
-- The precondition: a configuration with $k$-fold rotational symmetry, $k \\in \\{2, 3, 6\\}$: fewer than $k$ leaders cannot be elected.
-- The precondition: weak scheduler: all particles read their neighbours' memory, then all write, and the cycle repeats.
-- The precondition: holds even with chirality.
-- [Bazzi2019Stationary] §5.3: on a start of symmetricity k > 1, a fair weak-scheduler run prevents a stable nonempty set of fewer than k leaders.
def obligation_lb_Bazzi2019Stationary_stationary_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_stationary_chirality) (instances : M.World → Prop) : Prop :=
  QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `moves` of the variant "Stationary, chirality, weak scheduler" is tight.  No moves.
-- Not stated (hub task 276, coordinator ruling of 25 Nov 2026; retired, hub task 151 drops it): the
-- row was stated on the time slot (`Bound.exact 0` on the rounds; contract M1 of hub task 275), and
-- it is false over the generated model by [Bazzi2019Stationary] §5.3 (p. 14: "all particles read the
-- memory of their neighbors, then all particles write to their own memory and the cycle repeats"):
-- the admitted two-particle start `Proofs.pairInstance` is solved by no program
-- (`Proofs.not_solves_pair_weak`).  A restatement on `M.onMoves` would be equally false while every
-- admitted start must be solved by one leader (E6, engine finding K1).  The record's "No moves" is
-- p. 4 ("our leader election algorithm does not involve any expansion") with
-- `movesTotal_eq_zero_of_stationary`.  Restate on `M.onMoves` over the start class of K1 after the
-- engine follow-up (hub task 144: E1, E3) and the per-variant-goal task of leader-election-amoebots.

-- **Survey optimality**: the measure `time` of the variant "Stationary, chirality, weak scheduler" is unknown.  No round lower bound; the $O(n^2)$ upper bound is stated without proof. A unique leader is impossible on $k$-symmetric configurations, so the relaxation to $k$ leaders is necessary.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Prove, or improve, the $O(n^2)$-round bound of [Bazzi2019Stationary], which the paper states without proof, and give a lower bound on rounds.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Elect a bounded number of leaders deterministically, without moving, under the weak scheduler and without chirality, on configurations with holes; Bazzi and Briones conjecture that it is possible [Bazzi2019Stationary].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end stationary_chirality

end leader_election_amoebots

end Claims
