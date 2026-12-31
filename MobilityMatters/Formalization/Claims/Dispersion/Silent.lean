module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silent` of the family `dispersion`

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

section silent
-- Variant "Silent agents (no communication)".

/-- The variant's assumptions, as the survey records them: communication = none, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync. -/
def assumptions_silent : Assumptions :=
  [("communication", "none"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Gorain2022Silent]** (role "best"), on the variant "Silent agents (no communication)", under the assumptions communication = none, count = k-le-n, direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(\\log L + \\log\\Delta), time O(k\\log L + k^2\\log\\Delta).  Conditions the survey records for this result: rooted.  Introductory and current best for general graphs; the agents terminate. Information is conveyed only by the timing of moves and by counts of co-located agents. -/
-- Reviewed rewriting of the survey's memory (`VALUE_REWRITE`): `O(\\log L + \\log\\Delta)` is read as
-- `O(\\log k + \\log\\Delta + 1)`: [Gorain2022Silent] Thm 2.2 p. 33, `O(log L + log Δ)`
-- additional bits: [Gorain2022Silent] §1.3 p. 3: identifiers in `[0, L]`, `k - 1 ≤ L`; the
-- generated model draws the labels from `[0, k)` (no `LABEL_SPACES` entry, `.team`), so
-- its `L` is `k - 1` and `log L ≤ log k` (declared deviation, the row is easier than the
-- source's for `L > k - 1`; `Model.labelSpace` is the junk default 0, engine finding GA-
-- labelspace-default; hub task 214, ruling of 19 Nov 2026); the `+ 1` keeps the bound
-- positive at `k = 1`, `Δ ≤ 1`.
-- Reviewed rewriting of the survey's time (`VALUE_REWRITE`): `O(k\\log L + k^2\\log\\Delta)` is read as
-- `O(k\\log k + k^2\\log\\Delta + 1)`: [Gorain2022Silent] Thm 2.2 p. 33, time `O(k log L +
-- k² log Δ)`; `L = k - 1` in the model, as for the memory; the `+ 1` keeps the bound
-- positive at `k = 1`.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_silent`): [Gorain2022Silent] §1.3 p. 3, "initially k ≤ n mobile robots are placed at s"; Thm 2.2 p. 33 is proved for that start only (the arbitrary start on general graphs is the survey's open question `open_silent_dispersion_1`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Gorain2022Silent_silent_0 (M : Model) (hassumptions : M.assumptions = assumptions_silent) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.bigO (fun w => ((Nat.log2 (M.team w) + Nat.log2 (M.degree w)) + 1))) (Bound.bigO (fun w => (((M.team w * Nat.log2 (M.team w)) + ((M.team w ^ 2) * Nat.log2 (M.degree w))) + 1)))

-- **Survey lower bound [Das2025SilentRing]** on the measure `time`: at least \\Omega(k + \\log L).  Bottleneck: timing is the only channel.  Proven on rings, hence for arbitrary graphs.
-- Not stated (reviewed, hub task 214, coordinator ruling of 19 Nov 2026, Q1): the term `log L`
-- needs the label space `L`, which the generated model does not carry (engine finding
-- GA-labelspace-default: `composeTCounted` leaves `Model.labelSpace` and `Model.startDistance` at
-- the junk default 0, `Formalization/Framework/Core.lean` l. 279, 286; the labels are `[0, k)`).
-- The intended statements are the previews of hub task 44
-- (`Formalization/Previews/Dispersion/Silent.lean` l. 53-107, over the labelled/seeded models
-- `Survey/Dispersion/SilentLabelled.lean`); they are restated by the planned follow-up (composed
-- graph-agent models carry `L` and the start distance; then #44 step 2b).
-- Source: [Das2025SilentRing] Lemma 15 and Thm 16 p. 23, k robots starting from one node of a
-- cycle (Omega(k) by distance; Omega(log L) by pigeonhole on move vectors, where "y <= log2 L"
-- must read y <= (log2 L)/2; the Omega survives).  Rings are admitted instances of the
-- variant's arbitrary topology, so the statement shape transfers (#44 preview
-- `obligation_lb_Das2025SilentRing_silent_0`, rooted).
-- Sensing (GA-silent-count): the silent view is the exact number of agents at the node every
-- round (`Assemble/GraphAgents/Core.lean` l. 1251-1253), more than the sources' alone and
-- count-change flags ([Gorain2022Silent] p. 3; [Das2025SilentRing] p. 3, "can not identify the
-- exact number"); the lower-bound arguments use only that two co-located robots in equal states
-- observe the same events, which holds with counts too.

-- **Survey lower bound [Gorain2022Silent]** on the measure `memory`: at least \\Omega(\\log L + \\log\\Delta).  Bottleneck: encoding identifier and ports.  Additional bits; no algorithm with o(log L + log Δ) additional bits exists in this model.
-- Not stated (reviewed, hub task 214, coordinator ruling of 19 Nov 2026, Q1): the term `log L`
-- needs the label space `L`, which the generated model does not carry (engine finding
-- GA-labelspace-default: `composeTCounted` leaves `Model.labelSpace` and `Model.startDistance` at
-- the junk default 0, `Formalization/Framework/Core.lean` l. 279, 286; the labels are `[0, k)`).
-- The intended statements are the previews of hub task 44
-- (`Formalization/Previews/Dispersion/Silent.lean` l. 53-107, over the labelled/seeded models
-- `Survey/Dispersion/SilentLabelled.lean`); they are restated by the planned follow-up (composed
-- graph-agent models carry `L` and the start distance; then #44 step 2b).
-- The Omega(log L) conjunct: [Gorain2022Silent] Thm 2.3 pp. 33-34 (two robots on the 2-node
-- graph, "the only information available to a robot is its id"), a label-seeded class (#44).
-- The Omega(log Delta) conjunct is NOT STATED (ruling Q2, engine finding E5): [Gorain2022Silent]
-- p. 33 cites it from [Molla2019Randomness], whose proof rests on the port-access axiom "a robot
-- with x bits of memory has access to 2^x ports" ([Molla2019Randomness] §2 p. 6), absent in the
-- engine (a program outputs any port, `Assemble/GraphAgents/Core.lean` l. 1613); no proof in
-- [Gorain2022Silent].

-- **Survey optimality**: the measure `memory` of the variant "Silent agents (no communication)" is tight.  $\\Theta(\\log L + \\log\\Delta)$ additional bits.
-- Not stated (reviewed optimality, hub task 214, coordinator ruling of 19 Nov 2026, Q2): the
-- tight claim ([Gorain2022Silent] p. 33, from Thm 2.2, Thm 2.3 and [Molla2019Randomness]) rests
-- on the Omega(log Delta) term, whose cited proof needs the port-access axiom absent in the
-- engine (engine finding E5), and its Omega(log L) half needs the label space `L`
-- (GA-labelspace-default).  The upper half is `obligation_Gorain2022Silent_silent_0` (stated,
-- rooted starts, bounds in the team).

-- **Survey optimality**: the measure `time` of the variant "Silent agents (no communication)" is gap.  $O(k\\log L + k^2\\log\\Delta)$ versus $\\Omega(k + \\log L)$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the time gap on general graphs: is $O(k + \\log L)$ achievable, as on rings?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Arbitrary (multi-source) initial configurations on general graphs; only rings are solved [Das2025SilentRing].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Weaker sensing: agents that only learn whether they are alone and whether the count decreased, and agents that wake up at different times (a 2026 ICDCIT paper by Gorain, Mandal and Sharma treats this; its bounds are not recorded here).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end silent

end dispersion

end Claims
