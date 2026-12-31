module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `strong_byzantine` of the family `dispersion`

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

section strong_byzantine
-- Variant "Strong Byzantine agents".
-- Audit #215 (coordinator ruling of 19 Nov 2026): the [Molla2021ByzantineGraphs] Thm 6 row is
-- stated over the rooted starts (`instances`, the gathered start of the source) with k = n and
-- n >= 8; there the agents read n as the round-0 count of co-located agents (argued, not
-- compiled; GA-known-n otherwise), and faulty agents may jump (GA-byz-move; argued harmless: the
-- thresholds count co-located agents).  The [Moses2024Shepherd] row is NOT STATED (no trusted
-- shepherd, GA-shepherd).  The lower bound `obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0`
-- stays stated for every k: non-vacuous only once the model has a solver (#215).

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = strong-byzantine, ids = unique, timing = sync. -/
def assumptions_strong_byzantine : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "strong-byzantine"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Molla2021ByzantineGraphs]** (role "introductory"), on the variant "Strong Byzantine agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = strong-byzantine, ids = unique, timing = sync: - agents, memory -, time O(n^3).  Conditions the survey records for this result: $k = n$; knows $n$; $f \\le \\lfloor n/4\\rfloor - 1$; gathered start.  From an arbitrary configuration the time is exponential in $n$ and $f$ must be known. -/
-- The precondition k = n of the source is an instance predicate.
-- The source's fault bound, at the variant's budget f = 1, is the size condition.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_strong_byzantine`): [Molla2021ByzantineGraphs] Thm 6, p. 18, "Byzantine dispersion can be solved in O(n^3) synchronous rounds in the presence of at most ⌊n/4 − 1⌋ strong Byzantine robots when all robots start in a gathered configuration"; the arbitrary start is Thm 7, p. 19, exponential time with f known.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Molla2021ByzantineGraphs_strong_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_strong_byzantine) (instances : M.World → Prop) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w ∧ 1 ≤ M.size w / 4 - 1 ∧ instances w) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 3))) alg

-- **Survey result [Moses2024Shepherd]** (role "best"), on the variant "Strong Byzantine agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = strong-byzantine, ids = unique, timing = sync: - agents, memory -, time O(X(n) + n^3).  Conditions the survey records for this result: one trusted shepherd agent; $f < \\lfloor (k-1)/2\\rfloor$; shepherd knows $n$ and $k$.  A single never-Byzantine agent recognisable by others makes arbitrary-configuration strong-Byzantine dispersion polynomial, $O(n^3)$ if gathered; also handles nodes with capacities. Memory is unbounded in this analysis. Without a shepherd, $X(n)$ rounds for $f < k$ when the total node capacity exceeds $z f + k - f$, $z$ the number of nodes of non-zero capacity.
-- Not stated (reviewed, hub task 215, coordinator ruling of 19 Nov 2026): the model has no
-- trusted shepherd (engine finding GA-shepherd) and gives the agents no n (GA-known-n).
-- [Moses2024Shepherd] Thm 2.1 (p.6): "There exists an algorithm that allows k robots, up to f
-- of which are strong Byzantine robots, that are initially arbitrarily located on an n node
-- capacitated graph to solve Byzantine dispersion in O(X(n) + n^3) rounds when
-- f < floor((k - 1)/2).  Furthermore, k and n must be known to the shepherd"; model (p.2): "one
-- of them is designated the shepherd.  This robot can never be Byzantine.  All robots can detect
-- if a co-located robot is the shepherd".  The generated model has no distinguished agent: the
-- `help` axis is none/pebbles only, the program is uniform (`GraphUniformView`), labels are
-- forgeable under strong Byzantine faults (`Faults/StrongByzantine.lean`), and the fault set is
-- any set of at most one agent, so the would-be shepherd may be the faulty one.  Restated (time
-- O~(n^5), or the Cor 2.2 rooted O(n^3) row) once the engine has a shepherd reading.

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  Fault-free bound. -/
-- The precondition: fault-free bound ($f = 0$).
def obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_strong_byzantine) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

-- **Survey optimality**: the measure `memory` of the variant "Strong Byzantine agents" is unknown.  
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Strong Byzantine agents" is gap.  Polynomial only with a gathered start or a shepherd; exponential otherwise.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Polynomial-time strong-Byzantine dispersion from arbitrary configurations without a trusted agent, and the largest tolerable $f$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Asynchronous versions: a slow agent cannot be distinguished from a silent Byzantine one [Moses2024Shepherd].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end strong_byzantine

end dispersion

end Claims
