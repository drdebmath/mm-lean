module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `planar` of the family `hybrid-shape-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/HybridShapeFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace hybrid_shape_formation
-- The survey's problem `hybrid-shape-formation`: Shape formation by hybrid programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section planar
-- Variant "Planar".

/-- The variant's assumptions, as the survey records them: space = 2d. -/
def assumptions_planar : Assumptions :=
  [("space", "2d")]

-- **Survey result [Gmyr2020Tile]** (role "best"), on the variant "Planar", under the assumptions space = 2d: - agents, memory -, time O(n^2).  Conditions the survey records for this result: no compass needed: the agent keeps its orientation relative to its initial one.  Introductory and current best: line in $O(n^2)$ (Theorem 3), block of diameter $O(D)$ in $O(nD)$ (Theorem 4), tree inside the initial convex hull in $O(n^2)$ (Theorem 5), triangle in $O(nD)$ (Theorem 6), hence $O(n^{3/2})$ when $D = O(\\sqrt n)$. With several agents, line formation was sped up almost linearly for a small number of agents in simulations only.
-- Not stated (reviewed result, hub task 133): the generated model is not the hybrid model.
-- [Gmyr2020Tile] sect. 1.1 (p.376): "a single active agent (a robot) operates on a finite set of n
-- passive hexagonal tiles"; Theorem 3 (p.379): a deterministic finite automaton forms a line of
-- tiles (north to south) in O(n^2) rounds and terminates; Theorems 4-6: block, tree, triangle.
-- `model_planar` is the amoebot engine (`Amoebot.assembleT`): every tile is a particle running the
-- program, oblivious, under the weak scheduler, with no agent, no lift/place/carry actions and time
-- in epochs.  Its goal reads the instance's target with no cardinality or shape-class condition, so
-- the empty target is admitted and no algorithm solves it: `ClaimT model_planar` is false for every
-- bound (scratch `planar_claimT_false`, ownscratch/t133/Sanity.lean), a defect of the model, not a
-- finding about the paper.  The line goal `FormsShapeIn S (IsNSLine n)` is in
-- `Survey/HybridShapeFormation/Goal.lean`; the row needs the hybrid engine (one finite-state agent
-- on passive tiles; follow-up of task 133).

-- **Survey result [Friemel2026Tile]** (role "other"), on the variant "Planar", under the assumptions space = 2d: - agents, memory -, time O(mn).  Conditions the survey records for this result: shape reconfiguration: the target shape is given in fixed position, and the agent senses which nodes belong to it; simply connected target shape; the tiles that start on target nodes form a non-empty connected set.  $m$ is the number of tiles that start outside the target shape. $O(mn)$ rounds (Theorem 5), and $\\Omega(mn)$ rounds are needed in general: a line of $n$ tiles shifted by $m$ nodes along itself (Theorem 6). This is faster than building a line from scratch when $m = o(n)$, and it forms every simply connected target shape, but the algorithm does not detect that it is done; the authors state that termination can be added within $O(n^2)$ rounds (Section 5). Target shapes with holes: $O(n^4)$ rounds if no target node has disconnected non-target neighbours (Theorem 16); any target shape in $O(mn^2)$ rounds with a counter of $O(\\log n)$ bits or $O(mn^3)$ with two pebbles (Theorem 8).
-- Not stated (reviewed result, hub task 133): the generated model is not the hybrid model.
-- [Friemel2026Tile] sect. 2 (p.3): "a single active agent r ... and a finite number of passive
-- hexagonal tiles"; sect. 2.1 (p.4): the target T is an input in exact coordinates ("two shapes
-- that are translationally or rotationally symmetrical are generally not identical"), |I| = |T| = n,
-- and the measure m = |I \ T|; Theorem 5: O(mn) rounds for a simply connected T with I ∩ T
-- non-empty and connected (p.5).  `model_planar` is the amoebot engine with no agent, its goal is
-- up to translation with an unconstrained target (empty target admitted, scratch
-- `planar_claimT_false`), and the generated bound reads `M.edges w * M.size w` with `edges := 0`,
-- so the bound would be O(0).  The instance `ReconfInstance`, its `supply` (= m) and the exact
-- goal `FormsExact` are in `Survey/HybridShapeFormation/Goal.lean`; the row needs the hybrid engine
-- with target sensing (follow-up of task 133).

-- **Survey lower bound [Gmyr2020Tile]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: one active agent.  Stated after Theorem 3 with a one-line argument (\"not hard to see\"); a similar argument gives $\\Omega(nD)$ for a block.
-- Not stated (reviewed lower bound, hub task 133): the generated model is not the hybrid model.
-- [Gmyr2020Tile], the remark after Theorem 3 ("not hard to see"): Omega(n^2) rounds for line
-- formation by one agent that carries one tile at a time.  The bound counts the agent's steps;
-- `model_planar` has no agent (every tile is an amoebot particle moving in parallel epochs), so
-- its round count is not the paper's measure and the statement would be about a different
-- process.  Needs the hybrid engine and the line goal `IsNSLine` (follow-up of task 133).

-- **Survey lower bound [Gmyr2020Tile]** on the measure `time`: at least \\text{impossible}.  Bottleneck: memory.  Theorem 1: no finite automaton finds a safely removable tile in general; with one pebble it takes $O(n^2)$ rounds (Theorem 2). This rules out the naive approach, not shape formation.
-- Not stated (reviewed lower bound, hub task 133): the record is not a shape-formation bound.
-- [Gmyr2020Tile] Theorem 1 (p.378) concerns FINDING a safely removable tile: no finite automaton
-- that (1) never performs a tile lift (2) terminates on a safely removable tile, on hollow
-- hexagons and spirals; the survey itself says it "rules out the naive approach, not shape
-- formation".  The generated `QuestionT` (no algorithm forms the target shape) misreads it, and
-- over `model_planar` it is vacuously true (the empty target is admitted and solved by no
-- algorithm, scratch `planar_claimT_false`), which would book a false PROVED.  Needs the hybrid
-- engine and a safely-removable-tile search goal (follow-up of task 133).

-- **Survey optimality**: the measure `time` of the variant "Planar" is tight.  $\\Theta(n^2)$ for the line and $\\Theta(nD)$ for the block in the worst case; the lower bounds are sketched.
-- Not stated (reviewed optimality, hub task 133): the generated model is not the hybrid model.
-- Theta(n^2) for the line ([Gmyr2020Tile] Theorem 3 and the remark after it) is the conjunction of
-- the withdrawn rows `Gmyr2020Tile_planar_0` and `lb_Gmyr2020Tile_planar_0`; over `model_planar`
-- its upper side is false for the model defect (empty target admitted, scratch
-- `planar_claimT_false`).  Needs the hybrid engine (follow-up of task 133).

end planar

end hybrid_shape_formation

end Claims
