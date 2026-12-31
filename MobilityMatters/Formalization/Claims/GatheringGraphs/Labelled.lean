module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled` of the family `gathering-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_graphs
-- The survey's problem `gathering-graphs`: Gathering in graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section labelled
-- Variant "Labelled agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync. -/
def assumptions_labelled : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

-- **Survey result [Bouchard2023Chatter]** (role "other"), on the variant "Labelled agents", under the assumptions direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory -, time \\text{finite}.  Gathering with no communication at all.
-- Not stated (hub task 265, coordinator ruling of 23 Nov 2026).  The generated model
-- (`Survey/GatheringGraphs/Models/<Variant>.lean`) reads termination `.return`, which selects
-- `Gathers`: a one-round meeting, with no detection, no halting and no declaration; and the
-- start `.delay` supplies no dormant agent and no wake-on-visit (FSYNC, every agent active from
-- round 0).  The model has no message exchange at meetings (`communication := .none`) and no
-- knowledge or advice input.
-- [Bouchard2023Chatter] Thm 4.1 (sect. 4, p.46): "Algorithm GatherUnknownUpperBound solves
-- the gathering and leader election problems" for k >= 2 agents with distinct positive
-- labels, visit-triggered or adversarial wake-up, an occupancy counter and no direct
-- communication, all agents declaring completion together (sect. 1.2, pp.1-2).  The
-- generic `ClaimT ... Bound.finite` asks only for a meeting under a simultaneous start, and
-- the label space `.any` admits arbitrary magnitudes (positive identifiers, or a uniform
-- recoding, needed).  Restated on a silent, dormant, detecting model.

-- **Survey result [Molla2023Fast]** (role "best"), on the variant "Labelled agents", under the assumptions direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory -, time O(n^3).  Conditions the survey records for this result: more than $n/2$ agents; $n$ known.  Gathering with detection.
-- Not stated (hub task 265, coordinator ruling of 23 Nov 2026).  The generated model
-- (`Survey/GatheringGraphs/Models/<Variant>.lean`) reads termination `.return`, which selects
-- `Gathers`: a one-round meeting, with no detection, no halting and no declaration; and the
-- start `.delay` supplies no dormant agent and no wake-on-visit (FSYNC, every agent active from
-- round 0).  The model has no message exchange at meetings (`communication := .none`) and no
-- knowledge or advice input.
-- [Molla2023Fast] Thm 16(i) (p.16): with k >= floor(n/2) + 1 robots, arbitrary initial
-- placement, distinct IDs in [1, n^b], n and the own ID known, all robots awake, and
-- face-to-face message exchange before each move (sect. 1.1, pp.2-4), all robots detect
-- gathering in O(n^3) rounds.  The model gives no n (GA-known-n), no message exchange,
-- demands dispersed starts, leaves the ID range arbitrary and has no termination; the
-- generic `M.size w ^ 3` row has no density guard.  Restated on a separate known-n model
-- with message exchange (no global switch of the variant to message passing).

-- **Survey result [Pattanayak2026Rendezvous]** (role "other"), on the variant "Labelled agents", under the assumptions direction = undirected, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory -, time O(n^4\\log n + n^2\\log\\lambda).  Conditions the survey records for this result: agents at the same node can exchange states (reduction of [Kowalski2008Meet], Lemma 2.1); without termination detection; backtracking: agents learn entry ports; memory unbounded; local computation free.  Preprint. Remark 5.13: running Algorithm Windows (Theorem 1.3) and following the smallest label on meeting gathers any team of $k \\ge 2$ agents with arbitrary start delays and unknown $n$, where $\\lambda$ is the smallest label (their $b$ is $\\lfloor\\log\\lambda\\rfloor+1$ here).
-- Not stated (Remark 5.13, p. 31): the algorithm requires state exchange at meetings.
-- model_labelled has no state exchange and does not read the minimum label, so it
-- cannot express the source's label-dependent time bound.

/-- **Survey lower bound [Pattanayak2026Rendezvous]** on the measure `time`: at least \\Omega(n^4/k^4).  Bottleneck: exploration.  Preprint. -/
-- The precondition: Corollary 3.8: for $k \\ge 2$ and $n \\ge 6k$, $k$ two-sheet covers of $K_q$ ($q = \\lfloor n/(2k)\\rfloor$) joined into a ring through hidden edges; no two agents meet for $\\binom{q}{2}\\binom{q-1}{2}-1$ rounds.
-- The precondition: holds even with simultaneous start and known $n$, $k$ and all labels.
-- The precondition: for any algorithm that gathers every team of $k \\ge 2$ agents, Theorem 1.1 and Remark 3.7 give $\\Omega(n^4)$ rounds (on $k=2$).
-- Corollary 3.8 (p. 15, hub task 2493): a worst case for each sufficiently large
-- admitted team at each size, with a single constant across team sizes.
def obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTimeEveryTeam M (fun w => M.size w ^ 4 / M.team w ^ 4) (fun _ => True)

-- **Survey optimality**: the measure `team` of the variant "Labelled agents" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Labelled agents" is gap.  $O(n^4\\log n + n^2\\log\\lambda)$ for every team size without detection [Pattanayak2026Rendezvous] (preprint) and $O(n^3)$ for $k > n/2$ with detection and known $n$ [Molla2023Fast], versus $\\Omega(n^4/k^4)$ for a $k$-agent team and $\\Omega(n^4)$ for algorithms that also gather two agents [Pattanayak2026Rendezvous] (preprint).
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Gathering without communication when no bound on $n$ is known.
-- Not stated (hub task 265, coordinator ruling of 23 Nov 2026): the generated placeholder
-- was `True` (discharged trivially).  As worded, the question is resolved by
-- [Bouchard2023Chatter] Thm 4.1 (sect. 4, p.46: gathering with no communication and no
-- prior knowledge of the graph); the paper's open problem (sect. 6, p.48) is polynomial
-- time without prior knowledge, in n and the bit length of the smallest label, which the
-- model cannot state (no detection, no dormant start, no label-size measure).  The survey
-- text goes to the coordinator for rewording or attribution.

-- **Open question of the survey**: How does the minimum gathering time depend on the team size $k$, between $\\Omega(n^4/k^4)$ and $O(n^4\\log n + n^2\\log\\lambda)$ (with $O(n^3)$ for $k > n/2$ and known $n$) [Pattanayak2026Rendezvous]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end labelled

end gathering_graphs

end Claims
