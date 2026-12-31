# Audit: luminous rows whose solver uses memory beyond the variant's lights (12 Nov 2026)

Read-only audit for defect queue item 28 (`proof/defect-queue-2026-11-11.md`).  No tracker
line was changed.

**Question.**  Among the rows booked **PROVED** in the variants whose memory axis is a light
(`memory = lights`, and the light variants `fsta`, `fcom`), which rows rest on a solver that
uses internal state beyond the light, or memory beyond what the variant records?

**Answer.**  No PROVED result or optimality row does.  One PROVED lower bound has a
non-vacuity witness that does: `lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0`,
whose witness is the nine-state `TriangularPair.pairAlg`.  The two rows that `pairAlg` proves
directly are already booked PROVED (WEAKENED) for this reason.

## 1. Scope

The variants that record a light as memory (`Formalization/Claims.lean`, `assumptions_*`):

| family | variants | memory |
|---|---|---|
| exploration-luminous | 30 (ring, grid, torus, triangular) | `lights` |
| gathering | `two-lights`, `two-lights-crash`, `lights-ssync`, `lights-async`, `lights-ssync-selfstab` | `lights` |
| gathering | `two-fsta`, `two-fsta-rigid`, `two-fsta-async`, `fsta-ssync` | `fsta` (own light only) |
| gathering | `two-fcom`, `two-fcom-ssync`, `two-fcom-rigid`, `fcom-ssync`, `fcom-sequential` | `fcom` (others' lights only) |
| mutual-visibility | 11 light variants and `fsta-ssync` | `lights`, `fsta` |
| pattern-formation | `opaque-lights`, `opaque-lights-compass`, `fat-lights`, `fat-randomized-fsync` | `lights` |
| pattern-sequences | `lights-async`, `dancing-sequential` | `lights` |
| uniform-circle-formation | `opaque-lights`, `opaque-lights-fsync` | `lights` |

The rows in these variants, as booked on 12 Nov 2026 (`site/build_progress.family_rows`):

| family | PROVED | PROVED (WEAKENED) | PROVED (VACUOUS) |
|---|---|---|---|
| exploration-luminous | 61 (35 of them lower bounds) | 2 | 1 |
| gathering | 30 (12 lower bounds) | 3 | — |
| mutual-visibility | 3 (impossibilities and the two optimalities that restate them) | — | — |
| pattern-formation | — | 2 | — |
| pattern-sequences, uniform-circle-formation | — | — | — |

Of the 94 PROVED rows, 59 exhibit a solver (a result or an optimality's upper half), and 35 are
lower bounds or impossibilities.  A lower bound proved over a model whose robots are *stronger*
than the survey's still implies the survey's bound; only its non-vacuity witness can rest on
the extra memory.

## 2. What each engine lets a program store

| engine | variants it serves (rows PROVED) | what a program reads | memory beyond the light |
|---|---|---|---|
| `Assemble/LuminousRing.lean` (`RingAlgo`: `rule : Algo (Fin colours)`, `Papers/Ooshita2022Ring.lean`: `View Col → Option (Col × Move)`) | `ring-fsync-perpetual`, `ring-fsync-stop` | the paper's view and its own light | **none** |
| `Assemble/LuminousRingAsync.lean` (the same `RingAlgo`) | `ring-async-perpetual`, `ring-async-stop` | the same | **none** (the pending snapshot of an ASYNC robot is the scheduler's, not the robot's) |
| `Assemble/LuminousRingPhi2.lean` (`RingAlgo2`: `rule : Algo2 (Fin colours)`, `View2 Col → Option (Col × Move)`) | `ring-async-perpetual-phi2`, `ring-async-stop-phi2` | the radius-two view and its light | **none** |
| `Assemble/LuminousGrid.lean` (`GridAlgo`: `rule : GView colours → Fin colours × Move`) | `grid-fsync-stop` | the view and its light | **none** |
| `Assemble/LuminousGridVariants.lean` (`GridAlgo2`) | `grid-fsync-stop-chirality`, `grid-fsync-stop-phi2` | the same | **none** |
| `Assemble/LuminousGridPerpetual.lean` (`GridAlgoR2`) | `grid-fsync-perpetual-chirality`, `…-chirality-phi2` | the same | **none** |
| `Assemble/LuminousTorusPhi1.lean`, `Assemble/LuminousTorus.lean` (`TorusAlgo`: `rule : TView colours → Fin colours × TMove`) | the four torus variants | the same | **none** |
| `Assemble/GraphRobots.lean` (`GraphRobotProgram`, `TriRobotProgram`, …: `compute : Fin K → view → Fin K × colour × act`) | the other luminous graph variants (crash rings, ASYNC grids, triangular grids) | its **internal state** `Fin K`, the view, and the sides `n` / `a, b` | **yes**: `K` states (`M-mem`) and the size (`M-n`) |
| `Assemble/Plane.lean` (`PlaneAlgo`: `compute : planeView … → planeState × light × P`; `PlaneAlgo.algorithm`: `compute := fun _ snap => alg.compute (view snap)`), and `Assemble/PlaneArbitraryLights.lean` (the same `PlaneAlgo`, arbitrary initial colours) | every plane family above | the view with the light access of the variant: own and others' lights (`lights`), own only (`fsta`: `othersLights` empty), others' only (`fcom`: `ownLight = none`) — `Plane/LCM.lean`, `planeLightSystem` | **none**: the internal state `planeState` (`ℕ → Bool`) is written but never read; `keep` (FCOM Keep) and `halt` (termination) are the sources' own actions |

The generic graph engine is therefore the only place where a luminous program can store
anything beyond its light.  The plane engine's unread `planeState` is a latent capability, not
used by any proof.

## 3. The PROVED rows over the generic graph engine

Among the 30 exploration-luminous variants, the variants assembled by the generic engine are
`ring-fsync-perpetual-crash`, `ring-async-perpetual-crash`, `ring-async-perpetual-crash-phi2`,
`grid-fsync-perpetual`, the eight ASYNC grid variants, `grid-fsync-stop-chirality-phi2`, and
the two triangular variants.  Their rows booked PROVED, PROVED (WEAKENED) or PROVED (VACUOUS):

| row | booking | theorem | program, and what it stores |
|---|---|---|---|
| `lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` | **PROVED** | `Survey.ExplorationLuminous.TriangularOneRobot.lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` | the impossibility itself holds for robots with any number of states (the adversary's rotations defeat a lone robot whatever it remembers); its **non-vacuity witness** is `TriangularPair.pairAlg` (`pair_solves`), two robots, one colour, **nine states**: the role (upper/lower), the vertical and the horizontal direction of the sweep, and the "not yet started" state |
| `Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` | PROVED (WEAKENED) | `TriangularPair.Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` | `pairAlg`, as above |
| `optimal_agents_triangular_fsync_perpetual_chirality_phi2` | PROVED (WEAKENED) | `TriangularPair.optimal_agents_triangular_fsync_perpetual_chirality_phi2` | upper half `pairAlg`; lower half `TriangularOneRobot.not_task_one` |
| `lb_Das2025Triangular_triangular_fsync_perpetual_0` | PROVED (VACUOUS) | `TriangularOneRobot.lb_Das2025Triangular_triangular_fsync_perpetual_0_vacuous` | no witness |

No other row of these variants is booked PROVED in any form.

## 4. The PROVED rows over the dedicated luminous assemblers and the plane engine

All 59 solver rows (results and optimalities) and the remaining 34 lower bounds:

* **exploration-luminous** (21 results and optimalities, 22 lower bounds): rings
  ([Ooshita2022Ring], [Nagahama2023Ring]), grids ([Bramas2023Chirality],
  [Nagahama2022Grid]), tori ([Darwich2023Torus]).  Every one is stated over a dedicated
  assembler of §2 whose algorithm is a **rule table on the view and the light**; the
  solvers (`LuminousRing`, `LuminousRingAsync`, `LuminousRingPhi2`, `LuminousGrid`,
  `LuminousGridVariants`, `LuminousGridPerpetual`, `LuminousTorus`, `LuminousTorusPhi1`, and
  `Theorems/GridThreeRobots*`) store nothing else.  The designated start (`start : ∀ n, Config …`
  and analogues) chooses the positions and the initial colours on each instance, as the
  variants' designated start allows; it is not memory.
* **gathering** (18 results and optimalities, 12 lower bounds), over `Plane.assembleT` or
  `PlaneArbitraryLights.assembleT`: the discharging theorems
  (`HeribanTwoLights.*`, `FcomSixAsync.*`, `TwoFcomSolves.*`, `TwoFcomAsyncSolves.*`,
  `TwoFcomTerminate.*`, `FstaDeltaKnown.*`, `FstaFixedUnit.*`, `TwoFstaLine.*`,
  `FcomSequentialTwo.*`, `FcomSequentialOneLower.*`, `IndulgentBridge.*`,
  `FaultNonvacuity.*`) build `PlaneAlgo`s, which read only the view at the variant's light
  access.  Two of them assume **knowledge** the variant may or may not record
  (`FstaDeltaKnown`: the minimum move `δ` known; `FstaFixedUnit`: a common unit of length);
  that is knowledge, not memory, and is outside this audit.
* **mutual-visibility** (3 rows, `byzantine`): impossibility for `n = 3` and the two
  optimalities restating it (`Proofs.proof_optimal_*_byzantine`), over `Plane.assembleT`;
  their witnesses are `PlaneAlgo`s.

## 5. Consequences for item 28

* Restricting `memory = lights` to `K = 1` in the generic graph engine (item 28) changes the
  booking of **no row booked PROVED as a result**.  It affects:
  - the two triangular rows booked PROVED (WEAKENED), which would need the paper's two-colour
    algorithm;
  - the non-vacuity of `lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0`
    (booked PROVED): its impossibility proof survives unchanged, but its witness would no longer
    be an algorithm of the model, so the row would read PROVED (VACUOUS) until a `K = 1` solver
    exists.  Until the fix, the witness lives in a model more capable than the survey's.
* The plane engine needs no change for this item.  Its unread `planeState` could be removed
  for clarity.
* The `M-n` capability of the generic engine (the program reads the sides) is used by **no**
  PROVED row: `pairAlg` does not read `a, b`, and no other row of the generic luminous models
  is proved.

## 6. Method

The variants come from `assumptions_*` in `Formalization/Claims.lean`, and the bookings from
`site/build_progress.family_rows` on the trackers of 12 Nov 2026.  The rows are matched to
variants by their suffix.  For each variant, the model's assembler is read in
`Survey/<Family>/Models.lean`, and for each assembler the structure of its algorithms and the
`compute` of its engine.  For the gathering and mutual-visibility rows, the discharging
theorems named in the trackers.
