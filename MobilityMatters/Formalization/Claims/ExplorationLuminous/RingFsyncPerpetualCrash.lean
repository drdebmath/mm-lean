module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_fsync_perpetual_crash` of the family `exploration-luminous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationLuminous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_luminous
-- The survey's problem `exploration-luminous`: Exploration by luminous robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_fsync_perpetual_crash
-- Variant "Rings, FSYNC, perpetual, up to $f$ crashes".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = fsync. -/
def assumptions_ring_fsync_perpetual_crash : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"), ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")]

/-- **Survey result [Ooshita2024Crash]** (role "best"), on the variant "Rings, FSYNC, perpetual, up to $f$ crashes", under the assumptions direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = fsync: f+2 agents, 3f+2 colours, memory -, time -.  Conditions the survey records for this result: specific initial positions and colours; holds for every $\\varphi \\ge 1$.  Introductory and current best in robots. A crashed robot keeps its colour and cannot be told apart from a correct one. -/
-- The source's bounds are in the number of crashes `f`; the model fixes the budget at `f = 1`
-- (the variant's `crashes := 1`), so they are stated at that budget.
def obligation_Ooshita2024Crash_ring_fsync_perpetual_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual_crash) : Prop :=
  Claim M (Bound.atMost (fun w => 3)) (Bound.atMost (fun w => 5)) (Bound.finite) (Bound.finite)

/-- **Survey result [Ooshita2025Colors]** (role "other"), on the variant "Rings, FSYNC, perpetual, up to $f$ crashes", under the assumptions direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = fsync: 6f+3 agents, 1 colours, memory -, time -.  Conditions the survey records for this result: $\\varphi = 1$.  Oblivious robots; one of three robots–colours trade-offs. -/
-- The source's bounds are in the number of crashes `f`; the model fixes the budget at `f = 1`
-- (the variant's `crashes := 1`), so they are stated at that budget.
def obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_1 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual_crash) : Prop :=
  Claim M (Bound.atMost (fun w => 9)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)

/-- **Survey result [Ooshita2025Colors]** (role "other"), on the variant "Rings, FSYNC, perpetual, up to $f$ crashes", under the assumptions direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = fsync: 4f+2 agents, 2 colours, memory -, time -.  Conditions the survey records for this result: $\\varphi = 1$.  Two colours. -/
-- The source's bounds are in the number of crashes `f`; the model fixes the budget at `f = 1`
-- (the variant's `crashes := 1`), so they are stated at that budget.
def obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_2 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual_crash) : Prop :=
  Claim M (Bound.atMost (fun w => 6)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Ooshita2025Colors]** (role "other"), on the variant "Rings, FSYNC, perpetual, up to $f$ crashes", under the assumptions direction = undirected, dynamics = static, faults = crash, goal = perpetual, memory = lights, network = ring, scheduler = fsync: 2f+2 agents, O(\\log f) colours, memory -, time -.  Conditions the survey records for this result: $\\varphi = 1$.  Logarithmically many colours. -/
-- The source's bounds are in the number of crashes `f`; the model fixes the budget at `f = 1`
-- (the variant's `crashes := 1`), so they are stated at that budget.
def obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_3 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual_crash) : Prop :=
  Claim M (Bound.atMost (fun w => 4)) (Bound.bigO (fun w => Nat.log2 (1))) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Ooshita2024Crash]** on the measure `agents`: at least f+2.  Bottleneck: trivial.  
-- The precondition: at least two robots must survive (fault-free bound of two robots).
-- The precondition: any $\\varphi$ and any number of colours.
-- The bound f+2 mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Rings, FSYNC, perpetual, up to $f$ crashes" is tight.  $f + 2$.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `colours` of the variant "Rings, FSYNC, perpetual, up to $f$ crashes" is unknown.  No lower bound on colours; with $f + 2$ robots the known algorithm uses $3f + 2$ colours, and fewer colours cost more robots [Ooshita2025Colors].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: With $f + 2$ robots under FSYNC, how many colours are necessary for crash-tolerant perpetual ring exploration? The best algorithm uses $3f + 2$ [Ooshita2024Crash]. -/
-- Reviewed (12 Nov 2026, `OPEN_TEAM_CLASS` of `scripts/formalize.py`): the survey asks for the colours of a team of `f + 2` robots; the variant fixes the crash budget at `f = 1` (`crashes := 1`), so the team is exactly three robots.
-- The colour complexity over the algorithms with that team ("With $f + 2$ robots").
def open_ring_fsync_perpetual_crash_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_fsync_perpetual_crash) : Prop :=
  ∃ c, ColourComplexityIsT M c (Bound.exact 3)

end ring_fsync_perpetual_crash

end exploration_luminous

end Claims
