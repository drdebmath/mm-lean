module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `sync_map` of the family `black-hole-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search
-- The survey's problem `black-hole-search`: Black hole search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section sync_map
-- Variant "Synchronous agents with a map".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = none, knowledge = map, timing = sync. -/
def assumptions_sync_map : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("knowledge", "map"), ("timing", "sync")]

-- **Survey result [Czyzowicz2006Complexity]** (role "introductory"), on the variant "Synchronous agents with a map", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, knowledge = map, timing = sync: 2 agents, memory -, time 9.3\\text{-approx.}.
-- Not stated (reviewed result, hub task 173, SM1): the model cannot state the source's claim.
-- [Czyzowicz2006Complexity] Theorem 5.1 (p. 241): "Algorithm Tree is an approximation
-- algorithm for the BHS problem with ratio 9.3", a polynomial-time construction of the
-- exploration scheme (p. 231).  The model does not count the computation of the schedule,
-- and a `MapAlgo` may depend on the whole instance (`Assemble/BlackHole.lean:296-303`), so
-- the instance-wise optimal protocol (`GeneratedSyncOptimal.optimal_spec`,
-- `optimal_cost`) has ratio 1: the statement without polynomial time is a weakened form,
-- true trivially, that certifies nothing.  The ratio is also of a different time: the
-- paper's includes the return to `s` and the black-hole-free graph (p. 231), which the
-- model excludes (`b ≠ h`; see the model's docstring).  Needs computable schedules and the
-- paper's cost (follow-up of hub task 173).

-- **Survey result [Klasing2007Hardness]** (role "best"), on the variant "Synchronous agents with a map", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, knowledge = map, timing = sync: 2 agents, memory -, time 3\\tfrac{3}{8}\\text{-approx.}.
-- Not stated (reviewed result, hub task 173, SM2): the model cannot state the source's claim.
-- [Klasing2007Hardness] Theorem 2 (p. 218): the scheme STE has ratio 3 3/8, "a polynomial
-- time 3 3/8-approximation algorithm" (p. 220).  The model does not count the computation
-- of the schedule, and a `MapAlgo` may depend on the whole instance
-- (`Assemble/BlackHole.lean:296-303`), so the instance-wise optimal protocol
-- (`GeneratedSyncOptimal.optimal_spec`, `optimal_cost`) has ratio 1: the statement
-- without polynomial time is a weakened form, true trivially, that certifies nothing.
-- The ratio is also of a different time: the paper's cost includes the return to `s`
-- (p. 205) and allows no black hole (`|B| ≤ 1`, p. 203), which the model excludes
-- (`b ≠ h`).  Needs computable schedules and the paper's cost (follow-up of hub task 173).

-- **Survey lower bound [Klasing2007Hardness]** on the measure `time`: at least \\text{NP-hard}.  Bottleneck: combinatorial hardness.  
-- The precondition: computing an optimal schedule for two agents.
-- The precondition: no $389/388$-approximation unless P = NP (APX-hard).
-- The bound \\text{NP-hard} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey optimality**: the measure `agents` of the variant "Synchronous agents with a map" is tight.  Two agents. -/
def obligation_optimal_agents_sync_map (M : Model) (hassumptions : M.assumptions = assumptions_sync_map) : Prop :=
  AgentComplexityIs M 2

-- **Survey optimality**: the measure `time` of the variant "Synchronous agents with a map" is gap.  Approximation ratio $3\\frac38$ versus inapproximability $389/388$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end sync_map

end black_hole_search

end Claims
