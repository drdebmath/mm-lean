# W3: Nagahama Algorithm 3 in the chirality grid

## Status and booking

**Third-session checkpoint: the source-to-canonical correspondence, both straight sweep segments, and tower permanence are proved; neither target row is proved.** The target model is
`MobilityMatters.Assemble.LuminousGridVariants.assembleChirality`, also exported as
`model_grid_fsync_stop_chirality`. The target identifiers have current types
`Claim M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite`
(`obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0`) and
`AgentComplexityIs M 2` (`obligation_optimal_agents_grid_fsync_stop_chirality`).
The two-robot solver has not been proved correct. The existing same-model one-robot
obstruction is `Chirality.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0`
in `GridStopOneRobot.lean`; it does not supply the required two-robot witness.
The existing `twoAlgoC` supplies a three-robot, two-colour solver, not this witness.

## Model and source

The source is Nagahama, Ooshita and Inoue, *Terminating Grid Exploration with Myopic
Luminous Robots*, Algorithm 3 and §§2.2–2.3, 4.2.5, local PDF
`Nagahama2022Grid.pdf`, read with `pdftotext` and the algorithm figure. It uses two robots,
three colours, visibility 1, FSYNC, common chirality, a designated corner formation and
m ≥ 2, n ≥ 3; towers are allowed. Termination means no robot is enabled. This is an
implementation of a named published result, not a novelty claim; no new broad literature
claim is made here.

The specialised model uses `GView 3` with own colour, the multiset on the current node,
and `canonR` of the four neighbours; `AdmissibleC` allows any rotation realising that
canonical view. `GridWorld` also admits m ≥ 3, n = 2. That case can be represented by
rotating a source grid with dimensions 2 × m through a quarter-turn and placing the
source initial formation accordingly. This is a mathematical reduction still to be
formalised, including the movement and scheduler correspondence. It does not require the
robots to read the dimensions: `GridAlgo.start` chooses the designated formation, while
the rule only reads its view.

## Source guards and canonical correspondence

The following transcription uses ordered compass directions N,E,S,W in the *matched
source view*, not global compass knowledge. `0` denotes an empty existing node, `#` a
wall, `?` either 0 or a wall, and letters a node containing exactly one robot of that
colour. The centre contains exactly the robot's stated colour in each guard.

| Rule | Own | N | E | S | W | New colour, move |
|---|---|---|---|---|---|---|
| R1 | W | ? | 0 | ? | G | W, E |
| R2 | G | ? | W | ? | ? | G, E |
| R3 | W | ? | # | 0 | G | G, S |
| R4 | G | G | # | ? | 0 | B, W |
| R5 | G | ? | # | G | 0 | G, S |
| R6 | B | 0 | G | ? | 0 | B, W |
| R7 | G | 0 | ? | ? | B | G, W |
| R8 | B | 0 | G | 0 | # | B, S |
| R9 | B | G | 0 | ? | # | W, E |
| R10 | G | ? | 0 | B | # | G, S |

For each source guard, enumerate its rotations, map `#` to `GCell.wall`, map
0/G/W/B to the three-entry count lists, and apply `canonR`. Translate its action by the
inverse of the rotation that carries the guard to that canonical neighbourhood. This
is the intended rule-to-canonical-view correspondence. The needed precise lemma is that,
on every reachable configuration, all matching source rules and all rotations yielding
the same canonical view induce the same physical action. The paper permits the scheduler
to select among matches, whereas `GridAlgo.rule` must select a single canonical action;
this compatibility must be established rather than assumed. At the first checkpoint, neither the enumeration nor
this lemma had been checked in Lean; the third session proves the stronger correspondence
for all matching views, without a reachability assumption.

## Traversal invariant and thin-grid check (paper argument; straight segments now checked)

Use source coordinates. In an eastward row i, the robots are adjacent with G at (i,j)
and W at (i,j+1); R2 and R1 move both right until j+1 = n−1. If i is not the last row,
R3 sends W, recoloured G, down while R2 moves the trailing G to the corner;
on the next round R4 moves the lower robot left and recolours it B, while R5 moves
the upper G down, yielding B at (i+1,n−2) and G at (i+1,n−1). R6 and R7 then
yield B at (i+1,n−3) and G at (i+1,n−2). The new row is swept west with B left of G. At its west edge, R8 moves B
down; R9 and R10 produce G at (i+1,0) and W at (i+1,1); then R2 and R1 produce
G at (i+1,1) and W at (i+1,2), starting the next eastward sweep. The indices in this
paragraph refer to the row occupied by the westward pair before its turn.

Each sweep visits its entire row: its starting corner is occupied during the turn, and
the adjacent pair advances one node per round to the opposite corner. On the final row,
the leading robot cannot take the downward turn because the south neighbour is a wall;
the trailing robot enters its node. The resulting G/W or B/G tower matches no rule
because every guard requires a singleton centre. Hence the run is permanently stationary.
For m = 2, the first eastward turn enters the last row and its westward sweep ends in
the B/G tower. For n = 3, the turn expressions n−2 = 1 and n−3 = 0 remain legal;
the westward pair starts already at the west edge. For admitted m × 2 grids, the
quarter-turn reduction above gives the corresponding 2 × m run. These arguments need
explicit checks of every competing rotated guard and frame; the stated invariants are
proof obligations, not a certified proof.

## Checks, caveats, and remaining work

Read the source figure and §§2.2–2.3, 4.2.5; inspected `LuminousGridVariants.lean`,
`LuminousGrid.lean`, the current claim definitions, and the existing one-robot theorem.
No Lean build, axiom audit, SAT search, or computer experiment was run. No file outside
this report was edited by this lane. In particular, the table transcription and sweep
argument have not been independently reviewed or formally verified.

The next concrete milestone is a typed local correspondence lemma for R1–R10 against
`canonR` and all `AdmissibleC` rotations, followed by a phase invariant proving all
sweeps, turns and terminal towers, including the rotated thin case. Then construct the
`GridAlgo` with exactly two robots and three colours, prove `SolvesC` for every
`GridWorld`, derive both generated types using the existing lower bound, run the scoped
module build and audit every new theorem's axioms. No import or row export is ready for
the coordinator. This checkpoint stops under §4.3: no typed central lemma has been
completed in this focused session.

## Second session (6 November 2026)

`GridTwoChirality.lean` now contains a direct transcription of the ten source guards,
a search of the four rotations of a canonical view, a default idle action, and designated
starts for both orientations. The `m × 2` start is the clockwise rotation of the
`2 × m` source start. This is a proposed implementation, not a correctness proof.
The turn description above was corrected: the lower robot executes R4, and the pair
is in the next row immediately after R4/R5.

A small, untrusted Python enumeration of singleton-centre neighbourhoods with at most
one occupied neighbouring node and no pair of opposite walls found no incompatible
source matches among rotations. This is not the requested Lean correspondence lemma,
not a reachability proof, and not a SAT search. The Lean correspondence, traversal,
coverage, stopping, quarter-turn reduction, and both row theorems remain outstanding.

The new theorem `GridTwoChirality.start_on_grid` proves that the designated starts
are on every admitted grid. The targeted command
`lake build MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality` first failed
(exit 1) because a concurrently rebuilt `Formalization/Framework.olean` was missing;
the retry built the rule-only module (exit 0), and a further targeted build including
`start_on_grid` succeeded (exit 0). The scratch audit command
`lake env lean /tmp/w3-grid-axioms.lean` succeeded (exit 0) and printed only `propext`,
`Classical.choice`, and `Quot.sound` for that theorem. These targeted checks are not a
full library build. No row theorem exists to audit, and neither row should be promoted.

The missing central lemma is the rule-to-canonical-action correspondence for reachable
views and all admissible rotations. No counterexample configuration was found; the
finite Python check above is too weak to establish the lemma. The remaining operational
and global proofs have not been attempted in Lean, and no coordinator import is ready.


## Third session (6 November 2026): correspondence and straight sweeps

The owned module now proves the following for the same specialised chirality model:

- `sourceCase_complete`, `sourceCase_compatible`, `source_rotations_coherent`, and
  `canonical_correspondence` establish the source-to-canonical correspondence. The
  soundness lemma covers every view on which a source rule fires; the finite proof
  checks all ten source guards and their empty/wall choices. For every rotation that
  realises the canonical view, the implementation's first-match search gives the same
  colour and physical movement as any source match. This is stronger than the requested
  reachable-view statement and includes geometrically impossible views.
- `stepC_source` carries that correspondence into one actual FSYNC round.
  `east_step` and `east_run` prove an entire unobstructed green–white eastward sweep
  segment, for every admissible scheduler. `west_step` and `west_run` similarly prove
  an unobstructed blue–green westward segment in a non-top row. These are conditional
  segment invariants, not a proof that the segments connect or cover the grid.
- `tower_contents`, `tower_step`, and `tower_permanent` prove permanent stopping after
  the two robots occupy the same node, for any two colours and any scheduler.

**Failed invariant link and exact configuration.** The fixed-index phase definitions
`eastPair` and `westPair` cannot be connected by the expected first-turn equality:
`eastPair` assigns green to robot 0 and white to robot 1, whereas `westPair` assigns
blue to robot 0 and green to robot 1. The kernel-checked
`turn_order_counterexample` computes the canonical-scheduler run on the admitted
2 × 3 grid (row, column coordinates):

| Round | Robot 0 | Robot 1 |
|---:|---|---|
| 0 | G at (0,0) | W at (0,1) |
| 1 | G at (0,1) | W at (0,2) |
| 2 | G at (0,2) | G at (1,2) |
| 3 | G at (1,2) | B at (1,1) |

The round-3 physical formation is the intended westward pair, but its robot indices
are the reverse of `westPair 1 1`; the theorem proves the two configurations unequal.
The `canonical23` run uses `crunC`, whose scheduler is admissible by the existing
`canonSchedC_admissible`. This is a defect in the newly chosen fixed-index **proof
invariant**, not a counterexample to the published algorithm. A later attempt needs
an index-parametric pair predicate, or a proved relabelling-equivariance lemma and the
swapped cases. Per the session's stop instruction, the turn proof stops at this link.

**Remaining:** prove the boundary-turn transitions with both robot index assignments;
connect the sweep segments from all designated starts; prove row-by-row coverage and
that the final turn reaches a tower; formalise the quarter-turn reduction for m × 2;
prove `SolvesC`; and construct the two exact generated row terms. Both
`obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0` and
`obligation_optimal_agents_grid_fsync_stop_chirality` remain **STATED ONLY** for this
work. No row export or coordinator import is ready. The existing one-robot lower bound
alone is not a two-robot solver.

**Verification:** `LEAN_NUM_THREADS=1 lake build
MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality` succeeded (exit 0), a
targeted build rather than a full library build. `LEAN_NUM_THREADS=1 lake env lean
/tmp/w3-all-axioms.lean` succeeded (exit 0); `#print axioms` audited all 51 theorem
and lemma declarations in the module, including the pre-existing start theorem, and
reported only `propext`, `Classical.choice`, and `Quot.sound` (or subsets). The concrete
four-round trace was independently checked with `LEAN_NUM_THREADS=1 lake env lean
/tmp/w3-grid-trace.lean` (exit 0). Direct attempts to enumerate much larger finite
view spaces were stopped to avoid excess memory; the smaller guard-based finite proof
is kernel checked. No full library build or search was run, no unrelated file was
edited, and no change was committed.

## Integration (10 November 2026, coordinator)

The work described as remaining above was in fact finished in the committed files of
`6423ff40`: `GridTwoChiralityCorrect` (index-free pairs), `GridTwoChiralityTurns`,
`GridTwoChiralityTerminal`, `GridTwoChiralityGlobal` (`source_solves`, `m ≥ 2`, `n ≥ 3`),
`GridTwoChiralityRotate` (`thin_solves` for `m × 2`, `all_solves`) and `GridTwoChiralityRows`
(the two generated row terms). The last two modules were not imported by the library and the
rows were still recorded as STATED ONLY. Checked today: full library build at `24f1e134`
(exit 0, 43194 theorems, no non-standard axioms); targeted build of `GridTwoChiralityRows`
(exit 0); `#print axioms` of both row terms: `propext`, `Classical.choice`, `Quot.sound`;
root module rebuilt with the two new imports (exit 0). Rows
`obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0` and
`obligation_optimal_agents_grid_fsync_stop_chirality` are now PROVED.
