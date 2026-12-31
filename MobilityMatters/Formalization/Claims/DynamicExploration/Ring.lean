module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Assemble.DynamicRing.Labelled

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring` of the family `dynamic-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/DynamicExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace dynamic_exploration
-- The survey's problem `dynamic-exploration`: Exploration of dynamic graphs by teams
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring
-- Variant "1-interval-connected rings".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, timing = sync, topology = ring. -/
def assumptions_ring : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [DiLuna2020Dynamic]** (role "introductory"), on the variant "1-interval-connected rings", under the assumptions direction = undirected, dynamics = 1-interval, timing = sync, topology = ring: 2 agents, memory -, time 3N-6.  Conditions the survey records for this result: a known bound $N \\ge n$. -/
-- `N` is the known upper bound on the size given to the agents, `M.knownBound w`
-- (reviewed table `KNOWN_BOUND_RESULTS`): [DiLuna2020Dynamic] Thm 3: two anonymous agents without chirality explore a 1-interval connected ring and explicitly terminate in time `3N − 6`, `N` a known upper bound on the ring size; `Ttime` counts completed rounds, an agent terminates when `Ttime ≥ 3N − 6` (Figure 1), and the proof shows the ring explored when `Ttime = 3N − 6`.  The model's time counts the same way: the completed rounds after which every node is visited and every agent has decided to stop (`DynamicRing.decisionTime`); the engine records the stop one configuration later.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_DiLuna2020Dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  ClaimT M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.atMost (fun w => ((3 * M.knownBound w) - 6)))

/-- **Survey result [Mandal2023Live]** (role "other"), on the variant "1-interval-connected rings", under the assumptions direction = undirected, dynamics = 1-interval, timing = sync, topology = ring: 3 agents, memory -, time -.  Conditions the survey records for this result: identifiers, no landmark.  Explicit termination with three agents. -/
-- Restated by review (hub task 384, follow-up of #218 F2).  [Mandal2023Live] §II p. 3,
-- §IV p. 5, Thm IV.8 p. 9: one deterministic protocol for three robots with unique k-bit
-- identifiers, no size bound, adversarial private orientations, node-based ports and
-- edge-crossing exchange (`Assemble.DynamicRing.Labelled.Reading.mandal`) explores every
-- admitted ring with explicit termination within 7m + m·2^k rounds.  Does not mention M
-- (`model_ring` is the anonymous known-N reading of [DiLuna2020Dynamic]).  Companion
-- impossibility for two labelled robots ([Mandal2023Live] Thm III.2 p. 4): stated as
-- `Assemble.DynamicRing.Labelled.statement_Mandal2023Live_thm_III_2`.  STATED ONLY.
def obligation_Mandal2023Live_ring_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  MobilityMatters.Assemble.DynamicRing.Labelled.statement_Mandal2023Live_ring_1

/-- **Survey result [Das2022Landmark]** (role "other"), on the variant "1-interval-connected rings", under the assumptions direction = undirected, dynamics = 1-interval, timing = sync, topology = ring: 3 agents, memory -, time -.  Conditions the survey records for this result: identifiers, no landmark, no edge-crossing detection. -/
-- Restated by review (hub task 384, follow-up of #218 F2).  [Das2022Landmark] §2 pp. 4–5,
-- Thm 5 pp. 21–22 and the extensions after it: one deterministic protocol for three agents
-- with unique k-bit identifiers (k > 1), no size bound, adversarial private orientations,
-- node-based ports, communication at a node only and terminated agents invisible
-- (`Assemble.DynamicRing.Labelled.Reading.das`) explores every admitted ring with explicit
-- termination within k² · 2^(k + ⌈log₂ m⌉ + 4) + 23m rounds.  Does not mention M
-- (`model_ring` is the anonymous known-N reading of [DiLuna2020Dynamic]).  STATED ONLY.
def obligation_Das2022Landmark_ring_2 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  MobilityMatters.Assemble.DynamicRing.Labelled.statement_Das2022Landmark_ring_2

/-- **Survey lower bound [DiLuna2020Dynamic]** on the measure `agents`: at least 2.  Bottleneck: adversarial edge changes.   -/
-- The precondition: one agent cannot explore.
-- The precondition: anonymous agents without a landmark and with $n$ unknown cannot explore with termination at all.
-- Audit of 24 Oct (`PER_INSTANCE_OK` of `scripts/formalize.py`): the statement
-- is per instance -- every algorithm within the bound fails in every admitted
-- instance of the class -- and that is the survey's claim here: the survey's bound is per instance: on every ring the adversary removes the edge over which the single agent wants to leave its node, so it never leaves it (Observation 1 and Corollary 1 of [DiLuna2020Dynamic]); the second precondition (anonymous agents, no landmark, n unknown: [DiLuna2020Dynamic] Thm 2 pp. 6–7) is stated separately as `Assemble.DynamicRing.Labelled.statement_DiLuna2020Dynamic_thm2` (hub task 384, STATED ONLY).
def obligation_lb_DiLuna2020Dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  Needs M (fun alg _ => M.agents alg) 2

/-- **Survey optimality**: the measure `agents` of the variant "1-interval-connected rings" is tight.  Two (with a bound on $n$). -/
def obligation_optimal_agents_ring (M : Model) (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  AgentComplexityIs M 2

-- **Survey optimality**: the measure `time` of the variant "1-interval-connected rings" is unknown.  $O(n\\log n)$ with a landmark but no chirality; whether that is necessary is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: With a landmark but no chirality, is $O(n\\log n)$ time necessary? [DiLuna2020Dynamic]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring

end dynamic_exploration

end Claims
