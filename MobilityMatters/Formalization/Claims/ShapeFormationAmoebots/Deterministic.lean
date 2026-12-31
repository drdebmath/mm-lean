module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `deterministic` of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ShapeFormationAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace shape_formation_amoebots
-- The survey's problem `shape-formation-amoebots`: Shape formation in programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section deterministic
-- Variant "Deterministic, simply connected start, no chirality".

/-- The variant's assumptions, as the survey records them: memory = constant, scheduler = strong, shape = simply-connected. -/
def assumptions_deterministic : Assumptions :=
  [("memory", "constant"), ("scheduler", "strong"), ("shape", "simply-connected")]

-- **Survey result [DiLuna2020Shape]** (role "best"), on the variant "Deterministic, simply connected start, no chirality", under the assumptions memory = constant, scheduler = strong, shape = simply-connected: - agents, memory -, time O(n^2).  Introductory for the deterministic, chirality-free setting and current best; \"chirality is computationally irrelevant for shape formation\"; with randomization any shape is formable for large $n$.  The survey also records the moves of this result as O(n^2); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_DiLuna2020Shape_deterministic_0_moves` states the claim for it.
-- Not stated (reviewed result, hub task 316, contract revision 1 approved with conditions by the
-- coordinator ruling of 25 Nov 2026): the engine cannot express the source's algorithm.
-- [DiLuna2020Shape] Thm 9 (p.64; arXiv 1705.03538v3): O(n^2) rounds and O(n^2) moves for a simply
-- connected start, a target SF of constant base size m formed at a scale unknown to the particles,
-- the symmetry condition of Thm 1, and n >= Theta(m^3).  The particles exchange messages: "Two
-- particles can also communicate by sending each other messages taken from a finite set M" (p.7),
-- and the leader election uses them ("it sends messages to all its neighbors", sect. 3.1 p.17).
-- The matter engine passes no message (`MatterProgram.toAlgorithm`, `fun _ => none`,
-- Assemble/Matter/Amoebot/Base.lean; engine finding E1), so the algorithm is not expressible (E1),
-- and the family goal asks for a translate of an arbitrary connected n-node target, while the
-- paper's shapes are equivalent up to rotation, reflection and isotropic scaling, with expanded
-- particles allowed at the end (pp.8-9, p.13; D2).  No falsity claim is made: the model's `strong`
-- scheduler is sequential, so Thm 1's symmetry argument does not transfer (D3 withdrawn).  A later
-- statement needs messages in the engine and the scaled goal of D2 (follow-ups of hub task 316).

-- **Survey result [DiLuna2020Shape]** (role "best"), on the variant "Deterministic, simply connected start, no chirality", under the assumptions memory = constant, scheduler = strong, shape = simply-connected: - agents, memory -, moves O(n^2).  Introductory for the deterministic, chirality-free setting and current best; \"chirality is computationally irrelevant for shape formation\"; with randomization any shape is formable for large $n$.  The survey also records the time of this result as O(n^2); the model measures the rounds and the moves apart (`Model.onMoves`), so the other obligation `obligation_DiLuna2020Shape_deterministic_0_time` states the claim for it.
-- Not stated (reviewed result, hub task 316, contract revision 1 approved with conditions by the
-- coordinator ruling of 25 Nov 2026): the engine cannot express the source's algorithm.
-- [DiLuna2020Shape] Thm 9 (p.64; arXiv 1705.03538v3): O(n^2) rounds and O(n^2) moves for a simply
-- connected start, a target SF of constant base size m formed at a scale unknown to the particles,
-- the symmetry condition of Thm 1, and n >= Theta(m^3).  The particles exchange messages: "Two
-- particles can also communicate by sending each other messages taken from a finite set M" (p.7),
-- and the leader election uses them ("it sends messages to all its neighbors", sect. 3.1 p.17).
-- The matter engine passes no message (`MatterProgram.toAlgorithm`, `fun _ => none`,
-- Assemble/Matter/Amoebot/Base.lean; engine finding E1), so the algorithm is not expressible (E1),
-- and the family goal asks for a translate of an arbitrary connected n-node target, while the
-- paper's shapes are equivalent up to rotation, reflection and isotropic scaling, with expanded
-- particles allowed at the end (pp.8-9, p.13; D2).  No falsity claim is made: the model's `strong`
-- scheduler is sequential, so Thm 1's symmetry argument does not transfer (D3 withdrawn).  A later
-- statement needs messages in the engine and the scaled goal of D2 (follow-ups of hub task 316).

/-- **Survey lower bound [DiLuna2020Shape]** on the measure `moves`: at least \\Omega(n^2).  Bottleneck: distance.   Restated (hub task 1391) on the class `LineWorkLower.compactEdge`: the contracted `k x k` block starts, `k >= 2`, with the fixed target one edge `{(0,0),(1,0)}` ([DiLuna2020Shape] Thm 2, p. 13), over the variant's own goal `ExecGoalEquiv`; the equation `world` is `rfl` for the variant's model, whose instances are `MatterInstance`s.  CONDITIONAL (engine finding E1): the matter engine passes no message, so possibly no Lean program solves the class and the row is vacuous; not booked until E1 is resolved. -/
-- The precondition: some initial configurations and shapes.
-- The measure is the moves (`Model.onMoves`: the expansions and contractions of all
-- particles), not the rounds.  [DiLuna2020Shape] Thm 2 (p. 13, l. 527-566): forming a shape
-- from some contracted starts needs Omega(n^2) moves, by the distance the particles travel.
-- The class is the paper's example, `LineWorkLower.compactEdge`: the contracted k x k block
-- start `blockEdgeInstance k`, k >= 2, with the fixed target one edge {(0,0),(1,0)}, a base
-- shape (`Deterministic.baseShape_edge`), so the target does not vary with the start (TB1).
-- The goal is the variant's own (`ExecGoalEquiv`, D2: equivalence up to a lattice isometry and
-- an integer scaling of the minimal base shape, pp. 8-10; expanded particles allowed at the end,
-- p. 13; termination read on the occupied set, D9).
-- CONDITIONAL (engine finding E1): the matter engine passes no message, so possibly no Lean
-- program solves the class and the row is vacuous; it is not booked until E1 is resolved.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 1391).
def obligation_lb_DiLuna2020Shape_deterministic_0 (M : Model) (hassumptions : M.assumptions = assumptions_deterministic) : Prop :=
  ∀ world : M.World = MobilityMatters.Assemble.Matter.MatterInstance,
    NeedsOmegaTimeT M.onMoves (fun w => M.size w ^ 2)
      (fun w => MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower.compactEdge (cast world w))

-- **Survey optimality**: the measure `moves` of the variant "Deterministic, simply connected start, no chirality" is tight.  $\\Theta(n^2)$ moves.
-- Not stated (reviewed optimality, hub task 316, coordinator ruling of 25 Nov 2026): the
-- Theta(n^2) moves of [DiLuna2020Shape] ("asymptotically optimal", p.64) combine the upper bound
-- of Thm 9, which is not stated (E1: no messages in the engine; D2: the goal), with Thm 2.  A
-- Theta proposition over the model would need a solver the engine cannot express.  The lower
-- bound (Thm 2) waits for the scaled goal of D2 and is restated on the paper's own example (a
-- contracted compact start and an edge target), flagged CONDITIONAL.

-- **Survey optimality**: the measure `time` of the variant "Deterministic, simply connected start, no chirality" is unknown.  No time lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end deterministic

end shape_formation_amoebots

end Claims
