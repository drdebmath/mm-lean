module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Assemble.Plane.ProbabilisticGoal
public import MobilityMatters.Assemble.Plane.ProbabilisticGoalChoices
public import MobilityMatters.Survey.KGrouping.Goal

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `randomized_ssync` of the family `k-grouping`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/KGrouping.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace k_grouping
-- The survey's problem `k-grouping`: k-grouping
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section randomized_ssync
-- Variant "$k$ equal groups, randomized, SSYNC".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = crash, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_randomized_ssync : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "crash"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Efrima2009Partition]** (role "best"), on the variant "$k$ equal groups, randomized, SSYNC", under the assumptions algorithm = randomized, body = point, faults = crash, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: strong multiplicity detection; adaptive adversary.  Introductory and current best: randomized, crash-fault tolerant, FSYNC and SSYNC. -/
-- [Efrima2009Partition] Prop 2.18 (p.1365, §2.3 p.1363), on the coin runs of hub task #392
-- (`Assemble/Plane/ProbabilisticGoal.lean`), restated 23 Dec 2026 (hub task #6826) against the
-- adversary that learns the choices made and not the unused coins (`SolvesASc`, p.1356;
-- `Assemble/Plane/ProbabilisticGoalChoices.lean`): for every number of groups K (given to the robots),
-- one oblivious coin program (0 colours: a `CoinProgram` has a trivial light) such that for every
-- team n with K ∣ n, every injective start (Non-overlap, p.1357) and every fair SSYNC adaptive
-- adversary (`AdaptAdv.Fair`) with at most n crashes (n-fault-tolerant), with probability 1
-- (`ProbOne` under `coinLaw`) the correct robots partition (`KGrouping.GoalPartitionFaulty K (n/K)`,
-- p.1357).  Strong multiplicity (p.1356), unlimited visibility, no compass (the adversary picks every
-- robot's frame, unit included, before the round's coins), non-rigid moves `.nonRigid 1` (the
-- minimal step s, p.1356, under the variable unit).  The schedule is fixed before the round's
-- coins; the travel and the crashes after the destinations (p.1356: the adaptive adversary decides
-- after the robot's random choice of the cycle; crashes "at any time in an adaptive manner").
-- Crash check (ruling of 6 Dec 2026, condition 1): `crashed` is `AfterDest`, the paper's information;
-- a crash in round t stops that round's move, and a stop part-way is a travel of at least δ followed
-- by a crash (a stop short of δ: rescaling under the variable unit, ARGUED).  No hitting time: the
-- time "finite" is the convergence itself.  The variant has no generated model (PLANE_SKIP): the
-- row does not read `M`.  STATED ONLY.
def obligation_Efrima2009Partition_randomized_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_randomized_ssync) : Prop :=
  ∀ K : ℕ, MobilityMatters.Assemble.Plane.CoinRuns.SolvesASc .strong .unlimited (.nonRigid 1)
    (fun n => n) (fun n s => Function.Injective s ∧ K ∣ n)
    (fun n S c => MobilityMatters.Survey.KGrouping.GoalPartitionFaulty K (n / K)
      (Set.toFinite S).toFinset c)

/-- **Survey optimality**: the measure `colours` of the variant "$k$ equal groups, randomized, SSYNC" is tight.  No colours. -/
-- The upper half of the tightness: result 0 of this variant, restated by hub task #392
-- (a `CoinProgram` has a trivial light: 0 colours).  The lower half is vacuous at 0
-- colours.  The statement is that of result 0:
-- [Efrima2009Partition] Prop 2.18 (p.1365, §2.3 p.1363), on the coin runs of hub task #392
-- (`Assemble/Plane/ProbabilisticGoal.lean`), restated 23 Dec 2026 (hub task #6826) against the
-- adversary that learns the choices made and not the unused coins (`SolvesASc`, p.1356;
-- `Assemble/Plane/ProbabilisticGoalChoices.lean`): for every number of groups K (given to the robots),
-- one oblivious coin program (0 colours: a `CoinProgram` has a trivial light) such that for every
-- team n with K ∣ n, every injective start (Non-overlap, p.1357) and every fair SSYNC adaptive
-- adversary (`AdaptAdv.Fair`) with at most n crashes (n-fault-tolerant), with probability 1
-- (`ProbOne` under `coinLaw`) the correct robots partition (`KGrouping.GoalPartitionFaulty K (n/K)`,
-- p.1357).  Strong multiplicity (p.1356), unlimited visibility, no compass (the adversary picks every
-- robot's frame, unit included, before the round's coins), non-rigid moves `.nonRigid 1` (the
-- minimal step s, p.1356, under the variable unit).  The schedule is fixed before the round's
-- coins; the travel and the crashes after the destinations (p.1356: the adaptive adversary decides
-- after the robot's random choice of the cycle; crashes "at any time in an adaptive manner").
-- Crash check (ruling of 6 Dec 2026, condition 1): `crashed` is `AfterDest`, the paper's information;
-- a crash in round t stops that round's move, and a stop part-way is a travel of at least δ followed
-- by a crash (a stop short of δ: rescaling under the variable unit, ARGUED).  No hitting time: the
-- time "finite" is the convergence itself.  The variant has no generated model (PLANE_SKIP): the
-- row does not read `M`.  STATED ONLY.
def obligation_optimal_colours_randomized_ssync (M : Model) (hassumptions : M.assumptions = assumptions_randomized_ssync) : Prop :=
  ∀ K : ℕ, MobilityMatters.Assemble.Plane.CoinRuns.SolvesASc .strong .unlimited (.nonRigid 1)
    (fun n => n) (fun n s => Function.Injective s ∧ K ∣ n)
    (fun n S c => MobilityMatters.Survey.KGrouping.GoalPartitionFaulty K (n / K)
      (Set.toFinite S).toFinset c)

-- **Survey optimality**: the measure `time` of the variant "$k$ equal groups, randomized, SSYNC" is unknown.  Only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Partitioning in ASYNC without a common orientation, by a randomized algorithm with no extra memory.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end randomized_ssync

end k_grouping

end Claims
