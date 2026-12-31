module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `more_agents` of the family `dispersion`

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

section more_agents
-- Variant "More agents than nodes".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, communication = local, count = any, direction = undirected, dynamics = static, faults = none, ids = anonymous, timing = sync. -/
def assumptions_more_agents : Assumptions :=
  [("algorithm", "randomized"), ("communication", "local"), ("count", "any"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "anonymous"), ("timing", "sync")]

-- **Survey result [Molla2019Randomness]** (role "best"), on the variant "More agents than nodes", under the assumptions algorithm = randomized, communication = local, count = any, direction = undirected, dynamics = static, faults = none, ids = anonymous, timing = sync: - agents, memory O(\\Delta), time O(m + k).  Introductory and current best. Rooted configurations on arbitrary graphs; the bound is a sketched modification of the rooted algorithm in Section 8, not a numbered theorem. The same paper gives $O(mk/n)$ rounds with $O(\\max\\{\\log\\Delta,\\log D\\})$ bits, and $O(k)$ rounds with $O(\\log\\Delta)$ bits on rooted rings and rooted trees.
-- Not stated (reviewed, hub task 211, coordinator ruling of 18 Nov 2026): no model.
-- [Molla2019Randomness] sect. 8 pp.16-17 (a sketch, no numbered theorem): O(m + k) rounds,
-- O(Delta) bits (Thm 5 pp.13-14), rooted start.
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (#196 F0).  A proposition over an arbitrary `M` with these assumptions would be
-- decided by a junk model, so none is stated.
-- Contract for a future randomized model (#211 R1): the rooted start as an instance predicate
-- (ClaimTOn); the balanced goal `BalancedDisperses` (fixed by #211 G1); terminated robots must be
-- invisible for the staged sect. 8 algorithm (engine finding E2); w.h.p. and the sub-rounds of
-- local leader election (#196 E3).

-- **Survey result [Molla2019Randomness]** (role "other"), on the variant "More agents than nodes", under the assumptions algorithm = randomized, communication = local, count = any, direction = undirected, dynamics = static, faults = none, ids = anonymous, timing = sync: - agents, memory O(\\log\\Delta), time \\text{cover time}.  Conditions the survey records for this result: arbitrary initial configuration; $n < k \\le \\Delta^{\\kappa} n$.  With high probability; this algorithm does not terminate: settled agents stay active forever.
-- Not stated (reviewed, hub task 211, coordinator ruling of 18 Nov 2026): no model.
-- [Molla2019Randomness] sect. 8 p.17 (a sketch; Thm 6 p.14 is the case k = n): for n < k <=
-- Delta^c n, dispersion within the cover time w.h.p., O(log Delta) bits, no termination.
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (#196 F0).  A proposition over an arbitrary `M` with these assumptions would be
-- decided by a junk model, so none is stated.
-- Contract for a future randomized model (#211 R2): the constant quantified as `forall kappa >= 1`
-- (the counter width depends on c), not `exists kappa`; a cover-time measure, w.h.p.; the
-- balanced goal (#211 G1).

-- **Survey lower bound [Molla2019Randomness]** on the measure `memory`: at least \\Omega(\\log\\Delta).  Bottleneck: port addressing.  Theorem 7 of [Molla2019Randomness]; it rests on that paper's port-visibility assumption, not on a general information argument.
-- Not stated (reviewed, hub task 211, coordinator ruling of 18 Nov 2026): no model.
-- [Molla2019Randomness] Thm 7 p.17: Omega(log Delta) bits for any randomized algorithm, under
-- the paper's port-access axiom (b bits reach 2^b ports, sect. 2 p.6; engine finding E5).
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (#196 F0).  A proposition over an arbitrary `M` with these assumptions would be
-- decided by a junk model, so none is stated.
-- A future model must read the port-access axiom (#196 ruling 2, #211 R3).

-- **Survey optimality**: the measure `memory` of the variant "More agents than nodes" is gap.  $O(\\Delta)$ or $O(\\max\\{\\log\\Delta,\\log D\\})$ bits on general rooted graphs against $\\Omega(\\log\\Delta)$; tight on rooted rings and trees. Open Problem 2 of [Molla2019Randomness].
-- Not stated (reviewed, hub task 211, coordinator ruling of 18 Nov 2026): no model.
-- Memory gap: O(Delta) or O(max(log Delta, log D)) on rooted graphs against Omega(log Delta)
-- (Open Problem 2 of [Molla2019Randomness]); no proposition (gap).
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (#196 F0).  A proposition over an arbitrary `M` with these assumptions would be
-- decided by a junk model, so none is stated.

-- **Survey optimality**: the measure `time` of the variant "More agents than nodes" is unknown.  The $\\Omega(k)$ path argument of [Kshemkalyani2019Efficient] is stated for $k \\le n$; no time lower bound for $k > n$ is published.
-- Not stated (reviewed, hub task 211, coordinator ruling of 18 Nov 2026): no model.
-- Time unknown (no published lower bound for k > n).  The library proves an unpublished time
-- lower bound, Theorem A of `proof/dispersion-more-agents.md`
-- (`Theorems/DispersionMoreAgentsLowerBound.lean`); the survey row stays unknown (published).
-- The graph-agent engine has no random source: `GraphUniformProgram.compute` reads no coin
-- (`Assemble/GraphAgents/Core.lean`) and `generate_models.py` skips `algorithm = randomized`
-- (audit #196, engine finding E1), so the variant has no model (`Survey/Dispersion/Models.lean`).
-- A deterministic reading would be degenerate: anonymous agents from a rooted start never
-- separate (#196 F0).  A proposition over an arbitrary `M` with these assumptions would be
-- decided by a junk model, so none is stated.

-- **Open question of the survey**: **Deterministic** dispersion with $k > n$ agents with identifiers on static graphs has not been studied: no algorithm and no lower bound beyond $\\Omega(k)$ is recorded in the literature surveyed here. (Related work exists only on dynamic rings and dynamic graphs under the name balanced dispersion.)
-- Not stated (hub task 211, coordinator ruling of 18 Nov 2026): the variant has no model;
-- the graph-agent engine has no random source (audit #196, engine finding E1).
-- It asks about deterministic agents with identifiers, but the variant is randomized and
-- anonymous: misfiled (#211 R6; survey-data correction for the coordinator).

-- **Open question of the survey**: Is $O(k)$ time possible for rooted configurations when $k > n$, matching the $k \\le n$ case?
-- Not stated (hub task 211, coordinator ruling of 18 Nov 2026): the variant has no model;
-- the graph-agent engine has no random source (audit #196, engine finding E1).
-- Statable later over a randomized model as ClaimTOn (rooted start), time O(k) (#211 R7).

-- **Open question of the survey**: Terminating dispersion with $k > n$ on general rooted graphs with $O(\\log\\Delta)$ bits per agent (Open Problem 2 of [Molla2019Randomness]).
-- Not stated (hub task 211, coordinator ruling of 18 Nov 2026): the variant has no model;
-- the graph-agent engine has no random source (audit #196, engine finding E1).
-- A specialisation of Open Problem 2 of [Molla2019Randomness] (sect. 10 p.18); answered on
-- rooted trees and rings for every k (sect. 8 pp.15-16), open on general rooted graphs (#211 R8).

end more_agents

end dispersion

end Claims
