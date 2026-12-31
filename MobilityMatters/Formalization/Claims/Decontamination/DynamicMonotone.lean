module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_monotone` of the family `decontamination`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Decontamination.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace decontamination
-- The survey's problem `decontamination`: Network decontamination
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic_monotone
-- Variant "Dynamic graphs, monotone strategies".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, knowledge = unknown, timing = sync. -/
def assumptions_dynamic_monotone : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("knowledge", "unknown"), ("timing", "sync")]

-- **Survey result [Bar2026Monotone]** (role "best"), on the variant "Dynamic graphs, monotone strategies", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = unknown, timing = sync: D+2(m-n+1) agents, memory -, time O(n^2).  Conditions the survey records for this result: co-located agents with distinct identifiers; agents see which incident edges are present and which are contaminated.  Introductory and current best (Theorem 5; time from Lemma 6). Every node becomes clean; an edge that never reappears cannot be cleaned (Remark 5).
-- Not stated (hub task 194, coordinator 2b of 19 Nov 2026, amending the ruling's 'restate now'):
-- the team class D + 2(m-n+1) of [Bar2026Monotone] Thm 5 (p.17) needs the diameter of the footprint
-- graph, and `DIAMETER_VARIANTS` admits static graphs only; the variant has no model either, so
-- `Model.diameter` has no reading here.  The previous obligation asked for every team, which is
-- stronger than the source and false (Thm 1: n-2 co-located agents fail on K_{n/2,n/2}).  Restate
-- with planned task 356 (FU-194) as ClaimTOn, team >= diam + 2(m+1-n), time O(n^2), goal
-- `DynNodesGoal` (Remark 5 p.18).

-- **Survey result [Bar2026Monotone]** (role "other"), on the variant "Dynamic graphs, monotone strategies", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = unknown, timing = sync: D+m-n+1 agents, memory -, time O(\\delta(n+m)).  Conditions the survey records for this result: every missing edge reappears within $\\delta$ rounds.  Theorem 4 and Corollary 2.
-- Not stated (hub task 194, coordinator ruling of 19 Nov 2026, F7): the variant has no model, and
-- the graph-agent engine has no dynamics value for the FTEA adversary of [Bar2026Monotone] (every
-- missing edge reappears within delta rounds), nor an edge-contamination state; the goal would be
-- `DynAllGoal` (Survey/Decontamination/Goal.lean).  The previous obligation asked for every team.
-- Restate after the model of planned task 356 (FU-194).

-- **Survey result [Bar2026Monotone]** (role "other"), on the variant "Dynamic graphs, monotone strategies", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = unknown, timing = sync: n agents, memory -, time O(\\delta n^2).  Conditions the survey records for this result: every missing edge reappears within $\\delta$ rounds.  Theorem 3: agents settle on the nodes in breadth-first order and one agent then cleans the remaining edges; fewer agents than $D+m-n+1$ on dense graphs.
-- Not stated (hub task 194, coordinator ruling of 19 Nov 2026, F7): the variant has no model, and
-- the graph-agent engine has no dynamics value for the FTEA adversary of [Bar2026Monotone] (every
-- missing edge reappears within delta rounds), nor an edge-contamination state; the goal would be
-- `DynAllGoal` (Survey/Decontamination/Goal.lean).  The previous obligation asked for every team.
-- Restate after the model of planned task 356 (FU-194).

/-- **Survey lower bound [Bar2026Monotone]** on the measure `agents`: at least n-1.  Bottleneck: guarding the boundary.   -/
-- The precondition: Theorem 1: $n-2$ co-located agents fail on $K_{n/2,n/2}$, $n > 4$.
-- The precondition: holds even when every missing edge reappears within a bounded time.
-- [Bar2026Monotone] Theorem 1, p. 6, WITHOUT its condition on the degree: for every `n > 4` there
-- is a graph on `n` nodes, with its port numbers and its home (`Site`), on which every team of at
-- most `n - 2` co-located agents and every program fail, although each missing edge comes back
-- within a bounded time (`reappears`).  The graph comes before the program.
-- The source also says that the graph has maximum degree `n/2`; this row does not.  With that
-- condition the statement is false for `n >= 10` when ports and home are fixed before the program
-- (`not_lowerAt_halfDegree`, `Survey/Decontamination/DynamicMonotoneMany.lean`), and `K_{n/2,n/2}`
-- is no witness for even `n >= 8` (`DynamicMonotoneBiclique.lean`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 7368).
def obligation_lb_Bar2026Monotone_dynamic_monotone_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_monotone) (Site : ℕ → Type)
    (on : ∀ n, Site n → ℕ → M.World → Prop) (reappears : M.World → Prop) : Prop :=
  ∀ n : ℕ, 4 < n → ∃ S : Site n, ∀ k : ℕ, 1 ≤ k → k ≤ n - 2 → ∀ a : M.Algo,
      ∃ w : M.World, on n S k w ∧ M.size w = n ∧ M.team w = k ∧ reappears w ∧ ¬ M.Solves a w

/-- **Survey lower bound [Bar2026Monotone]** on the measure `agents`: at least m-n+2.  Bottleneck: adversarial edge changes.   -/
-- The precondition: Theorem 2 and Corollary 1: $m-n+1$ co-located agents fail on a wheel with $n-1$ rim nodes, where $m-n+1 = n-1$, starting at the hub.
-- The precondition: the adversary keeps every rim edge missing until each rim node is guarded, then restores them all.
-- The precondition: needs edges that may stay missing indefinitely.
-- Audit of 24 Dec 2026 (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, M.agents alg < (((M.edges w - M.size w) + 2)) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: [Bar2026Monotone] Theorem 2 (p. 7) states the bound for every `n > 4`; the uniform form over all sizes is met by one small failing instance (hub task 194); here, for every `n > 4`, no algorithm solves all `n`-node instances whose team is at most `m - n + 1` (hub tasks 6907 and 194, coordinator 2b of 24 Dec 2026).
-- The survey's record: bound "m-n+2"; preconditions "Theorem 2 and Corollary 1: $m-n+1$ co-located agents fail on a wheel with $n-1$ rim nodes, where $m-n+1 = n-1$, starting at the hub".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bar2026Monotone_dynamic_monotone_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_monotone) : Prop :=
  ∀ n : ℕ, 4 < n → QuestionOnT M (fun w => M.size w = n) (Bound.atMost (fun w => ((M.edges w - M.size w) + 2) - 1)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Dynamic graphs, monotone strategies" is gap.  $D+2(m-n+1)$ agents, which is $\\Theta(n^2)$ on dense graphs, against $n-1$ on $K_{n/2,n/2}$ and $m-n+2 = n$ on wheels; Bar et al. state that their bounds are not tight.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Dynamic graphs, monotone strategies" is unknown.  No lower bound on time.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many co-located agents are necessary and sufficient to clean every 1-interval connected dynamic graph monotonically, as a function of $n$, $m$ and $D$? $D+2(m-n+1)$ suffice, and $n-1$ (on $K_{n/2,n/2}$) and $n$ (on wheels) can be necessary [Bar2026Monotone].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic_monotone

end decontamination

end Claims
