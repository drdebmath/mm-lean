module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `unknown_monotone` of the family `decontamination`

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

section unknown_monotone
-- Variant "Unknown graphs, monotone strategies".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static. -/
def assumptions_unknown_monotone : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static")]

-- **Survey result [Ilcinkas2009Monotonicity]** (role "best"), on the variant "Unknown graphs, monotone strategies", under the assumptions direction = undirected, dynamics = static: O(n/\\log n)\\cdot\\text{opt} agents, memory -, time -.  Achievable even asynchronously.
-- Not stated (hub task 96, coordinator ruling of 25 Nov 2026): [Ilcinkas2009Monotonicity]
-- Theorem 4 (p.11): mc_search clears every connected graph from every home base v0 with
-- O(n/log n · mcs(G,v0)) searchers, asynchronously, with O(log n) bits per searcher and O(n)
-- bits per whiteboard written by the searchers (sect. 1.2 p.2, sect. 3 p.6), as monotone connected
-- edge search.  The graph-agent engine has no writable whiteboards (engine finding GA-wb, planned
-- task 365) and no edge search, and the model of the variant is now synchronous (Theorem 2's
-- setting), so no faithful statement exists.  The previous obligation, every team of at least
-- A*(n/log2 n)+A, dropped the factor mcs(G,v0) and was false at the old model (anonymous agents
-- from one home base, scheduled in lockstep, never separate).  Restate after task 365 with one
-- protocol, one constant, every connected graph and home base, and the team used bounded by
-- O((n/log n) * mcs(G,v0)).

-- **Survey lower bound [Ilcinkas2009Monotonicity]** on the measure `agents`: at least \\Omega(n/\\log n)\\cdot\\text{opt}.  Bottleneck: unknown topology.  
-- The precondition: monotone connected strategies.
-- The precondition: holds even for synchronous agents.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `NeedsOmegaEach M (fun alg _ => M.agents alg) (fun w => (M.size w / Nat.log2 (M.size w)))` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the bound is a competitive ratio to the optimum `opt` of the graph (the survey writes `Ω(n/log n)·opt`; the generator dropped `·opt`), for strategies that do not know the graph and whose number of agents depends on it; the measure `agents` of the Framework is one number per algorithm, and the per-instance reading is false (a strategy written for one graph uses its optimum), so no proposition states it.
-- The survey's record: bound "\\Omega(n/\\log n)\\cdot\\text{opt}"; preconditions "monotone connected strategies"; "holds even for synchronous agents".
-- The Framework cannot state the record, so no proposition is stated for it;
-- the survey's own words are in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Unknown graphs, monotone strategies" is tight.  Competitive ratio $\\Theta(n/\\log n)$.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Unknown graphs, monotone strategies" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end unknown_monotone

end decontamination

end Claims
