module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `anonymous_randomized` of the family `dispersion`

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

section anonymous_randomized
-- Variant "Anonymous agents with randomness".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = anonymous, timing = sync. -/
def assumptions_anonymous_randomized : Assumptions :=
  [("algorithm", "randomized"), ("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "anonymous"), ("timing", "sync")]

-- **Survey result [Molla2019Randomness]** (role "introductory"), on the variant "Anonymous agents with randomness", under the assumptions algorithm = randomized, communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = anonymous, timing = sync: - agents, memory O(\\max(\\log\\Delta, \\log D)), time O(m).  Conditions the survey records for this result: rooted.  Local leader election by coin flips replaces identifiers. Rooted graphs: $O(m)$ rounds with $O(\\max(\\log\\Delta,\\log D))$ or $O(\\Delta)$ bits; rooted rings with $O(1)$ bits and rooted trees with $O(\\log\\Delta)$ bits in $O(n)$ rounds. Arbitrary configurations ($k = n$): a random-walk algorithm with $O(\\log\\Delta)$ bits disperses within the cover time of $G$ but the agents never terminate.
-- Not stated (reviewed, hub task 196, coordinator ruling of 18 Nov 2026): no model.
-- [Molla2019Randomness]: O(m) rounds, O(max(log Delta, log D)) bits from a rooted start.
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (`Survey.Dispersion.together_not_disperses`).  A proposition over an arbitrary `M`
-- with these assumptions would be decided by a junk model, so none is stated.
-- Contract for a future randomized model (#196 ruling 2): the rooted start as an instance
-- predicate; time w.h.p. or conditional on local leader election, with sub-rounds ([M] sect. 2-3);
-- [M] Thm 7 rests on the port-access axiom (b bits reach 2^b ports, [M] sect. 2 p.6, engine
-- finding E5), which the model must read.

-- **Survey result [Das2021MemoryOptimal]** (role "best"), on the variant "Anonymous agents with randomness", under the assumptions algorithm = randomized, communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = anonymous, timing = sync: - agents, memory O(\\log\\Delta), time O(k^2).  Conditions the survey records for this result: rooted.  Memory matches the $\\Omega(\\log\\Delta)$ lower bound; the agents terminate. The time is $\\Theta(k^2)$ in the worst case for this algorithm.
-- Not stated (reviewed, hub task 196, coordinator ruling of 18 Nov 2026): no model.
-- [Das2021MemoryOptimal]: O(log Delta) bits, O(k^2) rounds, termination, rooted start.
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (`Survey.Dispersion.together_not_disperses`).  A proposition over an arbitrary `M`
-- with these assumptions would be decided by a junk model, so none is stated.
-- Contract for a future randomized model (#196 ruling 2): the rooted start as an instance
-- predicate; time w.h.p. or conditional on local leader election, with sub-rounds ([M] sect. 2-3);
-- [M] Thm 7 rests on the port-access axiom (b bits reach 2^b ports, [M] sect. 2 p.6, engine
-- finding E5), which the model must read.

-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  The path argument does not use identifiers.
-- Not stated (reviewed, hub task 196, coordinator ruling of 18 Nov 2026): no model.
-- [Kshemkalyani2019Efficient]: Omega(k) rounds on a path with all agents at one end.
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (`Survey.Dispersion.together_not_disperses`).  A proposition over an arbitrary `M`
-- with these assumptions would be decided by a junk model, so none is stated.
-- Contract for a future randomized model (#196 ruling 2): the rooted start as an instance
-- predicate; time w.h.p. or conditional on local leader election, with sub-rounds ([M] sect. 2-3);
-- [M] Thm 7 rests on the port-access axiom (b bits reach 2^b ports, [M] sect. 2 p.6, engine
-- finding E5), which the model must read.

-- **Survey lower bound [Molla2019Randomness]** on the measure `memory`: at least \\Omega(\\log\\Delta).  Bottleneck: port addressing.  For any randomized algorithm when all agents have the same amount of memory.
-- Not stated (reviewed, hub task 196, coordinator ruling of 18 Nov 2026): no model.
-- [Molla2019Randomness] Thm 7: Omega(log Delta) bits, under [M]'s port-access axiom (E5).
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (`Survey.Dispersion.together_not_disperses`).  A proposition over an arbitrary `M`
-- with these assumptions would be decided by a junk model, so none is stated.
-- Contract for a future randomized model (#196 ruling 2): the rooted start as an instance
-- predicate; time w.h.p. or conditional on local leader election, with sub-rounds ([M] sect. 2-3);
-- [M] Thm 7 rests on the port-access axiom (b bits reach 2^b ports, [M] sect. 2 p.6, engine
-- finding E5), which the model must read.

-- **Survey optimality**: the measure `memory` of the variant "Anonymous agents with randomness" is tight.  $\\Theta(\\log\\Delta)$ for rooted configurations.
-- Not stated (reviewed, hub task 196, coordinator ruling of 18 Nov 2026): no model.
-- Theta(log Delta) memory for rooted configurations.
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (`Survey.Dispersion.together_not_disperses`).  A proposition over an arbitrary `M`
-- with these assumptions would be decided by a junk model, so none is stated.
-- Contract for a future randomized model (#196 ruling 2): the rooted start as an instance
-- predicate; time w.h.p. or conditional on local leader election, with sub-rounds ([M] sect. 2-3);
-- [M] Thm 7 rests on the port-access axiom (b bits reach 2^b ports, [M] sect. 2 p.6, engine
-- finding E5), which the model must read.

-- **Survey optimality**: the measure `time` of the variant "Anonymous agents with randomness" is gap.  $\\Theta(k^2)$ versus $\\Omega(k)$ for rooted configurations; for arbitrary configurations only the cover time of $G$, up to $O(nm)$, without termination.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $\\Omega(k)$ and $\\Theta(k^2)$ rounds for anonymous agents from a rooted configuration with $O(\\log\\Delta)$ bits [Das2021MemoryOptimal].
-- Not stated (hub task 196, coordinator ruling of 18 Nov 2026): the variant has no model;
-- the graph-agent engine has no random source (audit #196, engine finding E1).
-- It compares Omega(k) with the Theta(k^2) rounds of [Das2021MemoryOptimal] for randomized agents.

-- **Open question of the survey**: Can anonymous randomized agents disperse from an **arbitrary** configuration and then stop, rather than staying active forever? [Molla2019Randomness] [Das2021MemoryOptimal]
-- Not stated (hub task 196, coordinator ruling of 18 Nov 2026): the variant has no model;
-- the graph-agent engine has no random source (audit #196, engine finding E1).
-- It asks for termination from an arbitrary start; the engine has no termination either.

-- **Open question of the survey**: On rings the memory bound is $O(1)$; is $O(1)$-bit dispersion with termination possible on rings from arbitrary configurations?
-- Not stated (hub task 196, coordinator ruling of 18 Nov 2026): the variant has no model;
-- the graph-agent engine has no random source (audit #196, engine finding E1).
-- Its answer depends on whether a terminated agent is visible (engine finding E2); the library
-- proves the deterministic cases: `Theorems/DispersionRingVisible.lean` (visible) and
-- `Theorems/DispersionRingInvisible.lean` (invisible, the sources' model).

end anonymous_randomized

end dispersion

end Claims
