# Gathering rows 60, 61, 62 (`lights-async`): full lights, real ASYNC event runs

Status (11 Nov 2026): **row 60 PROVED for every team** (`LightsSim.obligation_Terai2023Gathering_lights_async_0_discharged`,
nine colours); **row 62 PROVED** (non-vacuity discharged: `LightsSim.lights_async_nonvacuousT`);
**row 61 PROVED (SUB-FAMILY: team three)** — 11 Nov 2026 (`Nakai.nakai_three_claim`,
`Survey/Gathering/NakaiSolves.lean`: Nakai et al.'s own 3-colour Algorithm 4, true event runs, §8;
teams `k ≥ 4` open).  Axioms of the new theorems: propext, Classical.choice, Quot.sound.

Rows (verify/survey/gathering.md):
* 60 `obligation_Terai2023Gathering_lights_async_0` — `ClaimT model_lights_async .finite (≤ 10 colours)`;
* 61 `obligation_Nakai2021Asynchronous_lights_async_1` — `ClaimT … (≤ 3 colours)`;
* 62 `obligation_lb_Prencipe2007Impossibility_lights_async_0` — one colour does not suffice
  (PROVED; non-vacuity needs an event-level solver with more than one colour).

## 1. The model (`axes_lights_async`, `goal_lights_async`)

* ASYNC **event runs** (`PlaneEventSolves`): separate *Look*, *Compute*, *Move* events, robots
  seen while they move (`progress`), stale snapshots, fairness = every robot completes infinitely
  many cycles (no termination: `terminate = false`).
* `frames = chirality` (rotations, any scale and origin, changing at every *Look*; no
  reflections), unit `variable`; `movement = nonRigid 1` (`stopPoint p D τ 1`: the robot reaches
  `D` or travels at least `δ = 1`); `multiplicity = none`; `visibility = unlimited`;
  `memory = lights`, access `both`: the view is the robot's own position and colour, the **set**
  of occupied positions (own included) and the **set** of (position, colour) pairs of all robots,
  **own pair included** (`ThreeColourGeometry.actual_lights`: the `.both` *Look* conses the
  robot's own pair, so a robot cannot tell whether another robot shares its point — no free
  local multiplicity awareness).
* Instances: any team `k ≥ 3` (`TeamOk .threePlus`), any start (`body = point`: towers allowed),
  every robot starts with the program's initial colour, waiting.
* A program is **uniform**: `PlaneUniformProgram` (one program, its view reindexed per team).

Sources: [Terai2023Gathering] (arXiv 1811.12068): SSYNC algorithms; the ASYNC 10-colour bound is
the 5k-colour simulation of [Das et al.] applied to its 2-colour SSYNC Full-Light-Gather
(chirality, non-rigid).  [Nakai2021Asynchronous] (arXiv 2109.12289): Algorithm 1
SIM-for-Unfair (3k colours simulate any k-colour algorithm that works in **unfair SSYNC**,
Theorem 1), Algorithm 4 3-color-Gather-in-ASYNC = SIM-for-Unfair[ElectOneLDS] until the robots
are on one line segment, then the direct 3-colour LUMI-Gather-in-ASYNC (Algorithm 5); model:
non-rigid, chirality, no multiplicity, set view, arbitrary start.  Both match our axes.

## 2. Replays (exact arithmetic, `search/plane-async/`)

* `nakai_replay.py`: Algorithm 4 of Nakai et al. (my reading of the pseudocode of Algorithms
  1, 2, 5; every snapshot of an S robot is covered by some line — no undefined case met), event
  engine with half-way observations and non-rigid cuts, four schedulers (uniform, stale: looks
  early/computes late, one slow robot, FSYNC lockstep).  Team 3: 800 runs, all gathered;
  team 4: 800 runs, all gathered.  `nakai_dfs.py`: every interleaving to depth 14 from five
  team-3 starts (scalene, isoceles, collinear symmetric, collinear, tower + one; up to 180 180
  states): no stuck run.  Equilateral starts (irrational) are not replayed.
  **Algorithm 4 survives.**
* `three_async.py` (earlier session): the library's 3-colour round witness fails under event
  runs (stale snapshot, 12 events).
* `three_unfair.py`: the library's rule read with the robot's own pair in the colour supports
  (the global rule `ThreeColourPhases.globalRule`, which is what the native program computes,
  `ThreeColourNative.native_rule`) under **unfair SSYNC** (every nonempty subset of the enabled
  robots, cuts {full, half}): no stuck configuration, no lasso, depth 8, four team-3 starts;
  team 4: 60 random unfair runs gathered, depth 6 clean.  (Reading the colour supports without
  the robot's own pair, the rule does get stuck — that reading is not the program's.)
* `sim_three.py`: **SIM-for-Unfair wrapped around that rule** (9 colours), team 3, event level:
  600 runs (4 schedulers), all gathered; exhaustive depth 22 from five starts: clean.

## 3. The route chosen

Row 60 (≤ 10 colours) for **every** team and the solver half of row 62 by
**SIM-for-Unfair[R]** with 3 × 3 = 9 colours, `R` the three-colour rule (colour supports include
the robot):
* C present: C robots stay; the others go to the centre of the C points;
* no C, no B: become B;  no C, no A: become A and go to the centre of the occupied points;
* A and B, no C: B stays; an A robot at the centre of the B points becomes C, otherwise goes there.

The proof splits in three:
1. **R gathers under unfair SSYNC, every team** (`LightsSimRule.lean`).  Rank/potential:
   C phase (all C robots on one point `g`, created together): `Σ_{non-C} ⌈dist(p, g)⌉` drops in
   every round; mixed A/B phase (B robots inert, `g_B` fixed): `Σ_A ⌈dist(p, g_B)⌉` drops or a C
   appears; homogeneous A/B phase: rounds activating a strict subset lead to the mixed phase, and
   a full all-B round contracts every pairwise distance by `δ` (`stopPoint_common_target_
   contraction`), so `2⌈diam⌉ + [all A]` drops.  Gathered configurations are closed.
2. **SIM simulates unfair SSYNC in event runs** (`LightsSimEvents.lean`): the global abstraction
   of the event model (positions, lights, phases with the snapshot in global coordinates) and
   the mode invariant below; fairness moves through the modes; the configurations at the
   all-S times form an unfair-SSYNC run of R.
3. **Bridge and rows** (`LightsSimSolves.lean`): the uniform program, its *Compute* in global
   coordinates (centres commute with the similarity frames), admissibility, `ClaimT` for row 60,
   non-vacuity for row 62.

Row 61 (≤ 3 colours) needs Nakai et al.'s own direct line phase (Algorithm 5): SIM with a
k-colour rule costs 3k ≥ 6 colours because no one-colour rule gathers under SSYNC (row 58/62).

## 4. The mode invariant of SIM (global state; base `(p, a)`, executors `X`)

Light = (phase ∈ {S, M, E}, R-colour).  SIM: all S → run R (if R changes something: phase M,
R's colour, R's destination); {S, M} → M; {M}, {M, E} → E; {E}, {S, E} → S; all three → keep.
Modes, with base configuration `C = (p, a)` and executors `X` (robots that ran R on the all-S
snapshot of `C`, with R-colour `a'ᵢ` and cut target `yᵢ = stopPoint pᵢ Dᵢ τᵢ 1`):
* positions: `i ∉ X` at `pᵢ`; `i ∈ X` on the segment `[pᵢ, yᵢ]`, at `yᵢ` unless moving to it;
  colours `a` off `X`, `a'` on `X`; an executor whose phase is not M is at `yᵢ`;
* mS (all S, X = ∅) → mMS (some M, no E) → mME (no S, some M) → mES (no M, some E) → mS with base
  `(y on X, p off X; a' on X, a off X)`;
* a robot holding a snapshot: its own entry is current; either the snapshot is the all-S base
  (only for an S robot in mS/mMS: it may join X) or the compute writes no move, keeps the
  R-colour and writes phase w with: mS: w = S; mMS: S robot w ∈ {S, M}, M robot w = M;
  mME: M robot w ∈ {M, E}, E robot w = E; mES: E robot w ∈ {E, S}, S robot w = S;
* a moving robot moves to its own position, or is an executor moving to `yᵢ`.

Liveness: between two completed cycles a robot looks; an enabled robot that looks in mS runs R;
an S robot that looks in mMS sees an M and turns M; an M robot that looks in mME turns E; an E
robot that looks in mES turns S.  So every mode ends, except mS with no R-enabled robot, where
nothing changes any more (then R is terminal, hence gathered).

## 5. Progress log

* 11 Nov 2026: model check, replays (§2), route (§3), invariant (§4).  Lean: started.
* 11 Nov 2026: `Survey/Gathering/LightsSimRule.lean` compiles: the rule for `n` robots,
  `pot_drop` (the lexicographic potential drops in every round off a gathered configuration),
  `enabled_of_not_gathered`, `unfair_gathers` (every unfair-SSYNC run is gathered from some round
  on).  `Survey/Gathering/LightsSimEvents.lean` compiles up to `inv_step`: the global
  abstraction (`GS`, `gstep`), `simOut`, the modes, the round record and its evolution (`nextR`,
  `rebase`), and the invariant `Inv` kept by every event (`inv_look`, `inv_exec`, `inv_recolor`,
  `inv_rebase`, `inv_compute`, `inv_progress`, `inv_arrive`).  Next: liveness, the potential
  argument, the bridge to the plane program, the rows.
* 11 Nov 2026 (same session): **done.**  `LightsSimEvents.lean` liveness and the potential argument:
  `activity` (between two completed cycles a robot looks, then computes on that snapshot),
  `mode_MS`/`mode_ME`/`mode_ES`/`mode_S` (mode transitions), `S_ends`/`MS_ends`/`ME_ends`/`ES_ends`,
  `recR_step`, `recR_rebase`, `rebase_step` (a re-entry into all S is an unfair-SSYNC round of the
  rule), `good_all`, `rebase_eventually`, `event_gathers`.  `LightsSimSolves.lean`: the uniform
  program `simProg` (nine colours), `lRule_eq`/`lSim_eq` (the *Compute* in global coordinates),
  `compute_eq`, `abs_run`, `event_solves` (`PlaneEventSolves` for every team `k >= 3`),
  `nine_colours_claim`, the row-60 theorem and `lights_async_nonvacuousT`.

## 6. Result

* **Row 60** (`ClaimT model_lights_async .finite (<= 10 colours)`): PROVED, for every team, in the
  generated model with true ASYNC event runs, by SIM-for-Unfair[R] (9 colours).  Not the source's own
  construction (Das et al.'s 5k-colour simulation of Terai et al.'s 2-colour SSYNC algorithm, 10
  colours); the same simulation idea, from [Nakai2021Asynchronous] Theorem 1, with fewer colours.
* **Row 62**: the lower bound was already proved; its solver half is now event-level.
* **Row 61** (<= 3 colours): open in Lean.  SIM costs 3k colours and k >= 2 is forced (no one-colour
  algorithm gathers even under fair SSYNC), so three colours need the source's direct line phase
  (LUMI-Gather-in-ASYNC, Algorithm 5).  Its replay survives (section 2).  A port would reuse the
  event machinery here (the global abstraction, `activity`, the mode-ending lemmas): the triangle
  phase is SIM[ElectOneLDS] (the same S/M/E barrier, with ElectOneLDS in place of R: convex hulls,
  minimum edges, the rightmost vertex under chirality, the centre of a regular hull, and a potential
  that drops by a fixed amount per simulated round), and the line phase needs the source's
  colour-configuration modes (Lemmas 14-24) as event-level invariants, including the entry states of
  Lemma 14 with pending moves.

## 7. Caveats

* The proof never uses chirality, the unit or the visibility radius: the rule reads centres and
  colour classes only, which commute with every similarity frame.
* The replays of Nakai et al.'s Algorithm 4 rest on my reading of the pseudocode (section 2);
  equilateral starts were not replayed (irrational coordinates).

## 8. Row 61 (three colours): Nakai et al.'s Algorithm 4 — session of 11 Nov 2026 (cont.)

**Equilateral starts replayed exactly** (`search/plane-async/nakai_q3.py`, arithmetic in Q(√3)):
team 3 (two equilateral triangles): 200 runs, 4 schedulers, all gathered; exhaustive depth 12
(83 688 states each): no stuck run.  Team 4 (equilateral + centre, equilateral with a tower at a
vertex, equilateral + interior point): 300 runs, all gathered.  So no start class of team 3 is
untested.  **Pseudocode ambiguity (team ≥ 4):** ElectOneLDS's "nearest vertex" can tie (an
interior robot on a symmetry axis; met 27 times); the paper gives no tie-break (the replay takes
the first).  It cannot arise for team 3 (no interior robot in a triangle of three robots).

**Gap in the source's proof (ElectOneLDS terminates).**  Theorem 2 shows only that a
lexicographic potential with values in ℝ² × ℕ × ℝ² *strictly decreases* in every simulated
round ("Elements of the potential function on IR decrease depending on δ even if the area of
CH ...").  The lexicographic order on ℝ⁵ is not well-founded, so a strictly decreasing sequence
need not reach onLDS in finitely many rounds; the decrease of the first component (the area) is
not bounded below, and the later components can increase when it decreases (Table 1).  For
team 3 a correct argument (mine): every simulated round either makes the robots collinear or
lowers the **minimum pairwise distance** by at least δ/2 — non-equilateral triangle: the one
enabled robot moves along a minimum edge by ≥ δ (new minimum ≤ old − δ); equilateral, side s:
a mover X at distance d ≥ δ (< s/√3) from its vertex gives |X'Y|² = s² − √3 s d + d² ≤
(s − d/2)²; two movers at distances a, b from the centre on rays at 120° give |X'Y'|² = a² + ab
+ b² ≤ 3(r − δ)² = (s − √3 δ)²; and three robots on the three rays at 120°, none at the centre,
are never collinear (a line off the centre meets at most two of the rays, since the three
directions sum to zero).  The general-n termination is not repaired here.

**The line phase, team 3: a checked mode invariant** (`search/plane-async/nakai_line_inv.py`;
the Python form of the Lean invariant to write).  A run carries a record (mode; cycle endpoints
P, Q, midpoint m; gathering point g; flag `dirty`) updated after every event (`upd`), and
`inv(state, record)` constrains every robot's position, colour and pending effect (the colour it
will write and the target of its move, for held snapshots; the target, for moves):

* **G(g)** all at g, every pending target g.  **A0(P, Q)** three points, all S: the inner robot
  moves toward an endpoint (either at the exact midpoint: the tie is frame-dependent), pending
  writes S.  → C1 when two points remain.
* **C1(P, Q)** (stage 1): no E; S robots at P or Q, stationary, pending ∈ {(M, m), (S, own),
  (E, own)}; M robots on [P, m] ∪ [m, Q], moving toward m, pending (M, own).  → GPa(g) when an S
  robot writes E at g; → C2 when no S is left.
* **C2(P, Q)** (stage 2): no S; E robots still, pending (E, own); M robots moving toward m or
  toward an E point, pending ∈ {(M, own), (E, own), (M, e) with e an E point}.  → C3a/C3b when no
  M is left; → GPa(g) when g is the only E point and no robot off g holds a snapshot that writes E.
* **GPa(g)**: g the only E point, E robots still, S robots only at g, nobody writes E off g.
* **C3a** (two points, colours E/S, nobody moves) → C1 of the two points (a new cycle).
  **C3b(L, R)** (three points, all E; the inner robot moves to the midpoint of L, R) → **GPb(g)**
  (g the midpoint; endpoints E → S → M, then come to g).
* **TRI** (not collinear): the SIM invariant of `LightsSimEvents` with ElectOneLDS.  Its exit
  (Lemma 14) is always a two-point configuration for team 3 (a triangle collapses only when a mover
  reaches another robot; three robots on the rays at 120° are never collinear) and enters
  **C1/C2 with `dirty`**: SIM leftovers allowed — S robots that will write (M, own) or execute
  ElectOneLDS (M toward the other point), M robots that never moved toward m or still move toward
  the other point.  The flag clears at the next cycle (C3a → C1).
* Potential: each clean cycle C1 → C2 → C3a → C1 shrinks the segment by ≥ 2δ (every robot made an
  (M, m) move of ≥ δ, and later moves stay inside the hull); at most one dirty cycle; GPa, GPb,
  C3b end in G by `Σ dist to g` once the stale moves are flushed.

Checked: random runs from 300 collinear starts and 150 triangle starts (4 schedulers × 3 runs),
the equilateral starts in Q(√3) (160 runs), and every interleaving to depth 13 from tower,
collinear and triangle starts (24 000–137 000 states each): **no violation**.

**Lean plan for row 61 (team 3, `PROVED (SUB-FAMILY: team three)` target)**, in order:
1. `NakaiRule.lean`: the program's outcome in global coordinates, `out4 cf i tb` (tb: the
   frame-dependent tie bit at a midpoint), ElectOneLDS on three points (equilateral → centre;
   otherwise the right vertex of the rightmost minimum edge, chirality = orientation sign), Alg 5
   on lines; lemmas per colour class.
2. The global abstraction for three robots with 3 colours (as `LightsSimEvents.GS`, plus the tie bit).
3. The TRI invariant (SIM with ElectOneLDS; reuse of `LightsSimEvents` generalised over the rule)
   and the min-distance potential; the exit lemma into dirty C1/C2.
4. The line invariant (modes above) and its preservation; liveness per mode; the potential.
5. The bridge (local view → `out4`, frames with chirality only) and the team-3 `ClaimT`.

Progress (Lean, row 61): `Survey/Gathering/NakaiRule.lean` (the rule `out4`, global coordinates;
compiles), `Survey/Gathering/EventAbs.lean` (the rule-independent global abstraction with a
frame bit: `gstep`, `IsRun`, `activity`, `light_after`, `target_after`, `light_step`; compiles).
Next: `NakaiTriangle.lean` — the triangle-phase potential Φ = 2⌈2·minDist⌉ + [equilateral]
strictly drops in every simulated ElectOneLDS round that does not make the robots collinear
(non-equilateral: the unique contracted edge is a minimum edge, the mover gets ≥ 1 closer or
lands on the vertex; equilateral, side D, centre c at distance r = D/√3: all movers partial ⇒
minDist ≤ D − 1/2; some mover at c ⇒ minDist ≤ r < D and the triangle is no longer equilateral).

Progress (Lean, row 61), end of session 11 Nov 2026 — all compile, no sorry:
* `Survey/Gathering/NakaiRule.lean`: `out4` (Algorithm 4 for three robots, global coordinates):
  `simTri` (SIM-for-Unfair around `electDest`), `lumi` (Algorithm 5), `OnLine`, the tie bit `tb`.
  (The inner-points finset is `innerPts`.)
* `Survey/Gathering/EventAbs.lean`: the rule-independent global abstraction with a frame bit.
* `Survey/Gathering/NakaiTriangle.lean`: **`tri_round`** — one simulated ElectOneLDS round on three
  robots ends on a line or strictly lowers `phi = 2⌈2·minD⌉ + [Equi]` (axioms: propext,
  Classical.choice, Quot.sound).  With it: `chosen_unique`, `enabled_unique`, `electDest_enabled`,
  `equi_alg` (‖wᵢ‖² = D²/3, ⟪wᵢ, wⱼ⟫ = −D²/6), `toward`, `dist_rays`, `onLine_of_eq`.
  This is the formal repair, for team 3, of the gap in the source's Theorem 2.

Remaining for row 61 (team 3), in order (resume here):
1. TRI invariant on `EventAbs` with `out4`: the SIM invariant of `LightsSimEvents` (Fresh /
   Harmless snapshots, modes S → MS → ME → ES, round record), restricted to non-collinear
   configurations; liveness as in `LightsSimEvents` (`activity`, mode-ending lemmas); each
   re-entry into all-S is a round of `tri_round` ⇒ `phi` drops ⇒ the configuration becomes
   collinear.
2. Exit lemma (Lemma 14 for team 3): the first collinear state satisfies dirty C1/C2.
3. Line invariant (modes of `nakai_line_inv.py`) on 1-D positions; preservation per event; liveness
   per mode; potential (segment length, ≥ 2δ per clean cycle; Σ dist to g in GPa/GPb).
4. Bridge (local view → `out4`, chirality frames: `orient` is invariant under rotations and
   positive scaling, which `framesOk` gives) and the `ClaimT (Bound.exact 3)` with ≤ 3 colours:
   row 61 `PROVED (SUB-FAMILY: team three)`; the general team needs ElectOneLDS for any n (convex
   hulls; its termination proof is the source's gap) and Algorithm 5's modes for any n.
* (next session) `Survey/Gathering/NakaiTri.lean` compiles: the triangle-phase invariant `TInv`
  (modes S/MS/ME/ES on the phase lights, `Fresh`/`Harmless` snapshots — every held snapshot is a
  triangle, `out4 = simTri` on it — round record `Rd` = base triangle, executors, cut targets),
  `nextR`, `look_ok`, `inv_look` (needs the current configuration off a line), `inv_progress`,
  `inv_arrive`.  Next: `inv_compute` (noop / recolor / exec / rebase), then liveness.
* `NakaiTri.lean`: **`inv_step`** compiles — the triangle-phase invariant `TInv` is kept by every
  event taken while the robots are not on one line (`inv_noop`, `inv_recolor`, `inv_exec`,
  `inv_rebase`, `inv_compute`).  Next: liveness along a run (copy `LightsSimEvents`' `activity` /
  `mode_*` / `*_ends` on `EventAbs`), `rebase_step` (a re-entry into all S is a `tri_round` round),
  termination of the triangle phase.
* `NakaiTri.lean`: `enabled_exists` (a triangle always has an enabled robot), `chosen_exists`,
  `stopPoint_ne`; runs: `recR`, `inv_all` (under "never on a line"), `phase_step`, `mode_MS`,
  `mode_ME`, `mode_ES` compile.  Next: `persist_*`, `*_ends`, `recR_step`/`recR_rebase`,
  `rebase_step` (tri_round), `tri_phase_ends` (some time on a line).
* **Step 1 done**: `NakaiTri.lean` — **`tri_phase_ends`**: in every fair run of the global
  abstraction that starts with `TInv`, the three robots are on one line at some time (axioms:
  propext, Classical.choice, Quot.sound).  Pieces: `inv_step`, `S_ends`/`MS_ends`/`ME_ends`/
  `ES_ends`, `recR_step`, `recR_rebase`, `recR_S`, `phi_drop` (each re-entry into all S is a
  `tri_round` round: `phi` of the base drops, the base never being on a line), `tri_false`.
* Step 2 started (`NakaiTriExit.lean`): the geometric core of Lemma 14 for team 3 — under `TInv`,
  collinear ⇒ two robots on one point (algebraic: equilateral base, positions c + μᵢwᵢ with
  Σwᵢ = 0: orient = K(μ₀μ₁ + μ₁μ₂ + μ₂μ₀), K ≠ 0; otherwise the single mover on its edge:
  orient = (1 − θ)·orient(base)).
* **Step 2, positions part done**: `Survey/Gathering/NakaiTriExit.lean` — **`tri_exit`** (under
  `TInv`, collinear ⇒ two robots on one point; equilateral base: `orient_rays`,
  orient = K(μ₀μ₁ + μ₁μ₂ + μ₂μ₀) with K ≠ 0; otherwise `orient_slide` along the contracted edge),
  `inv_upto`, **`tri_first_line`** (the first time on a line exists, `TInv` holds there, two robots
  share a point).  Axioms: propext, Classical.choice, Quot.sound.
  **Still open for step 2**: the colour/pending part of Lemma 14 — stating the dirty line modes
  (C1/C2 with `dirty`, `nakai_line_inv.py`) in Lean and showing the first-line state is in one of
  them.  From `TInv` at that time: lights in mode MS or ME (an executor reached its target, still
  M), every held snapshot is a triangle with `Fresh` (S robot, will run ElectOneLDS: move toward
  the centre/vertex, which lies on the line) or `Harmless` (colour-only SIM write); executors still
  moving head for a point of the line.  Then step 3 (the line invariant) as planned.
* (session of 11 Nov 2026, line phase) **Step 3 started, one-dimensional route.**
  `Survey/Gathering/NakaiLine.lean`: `lumi1` (Algorithm 5 on coordinates: ends = least/greatest
  occupied coordinate) and the bridge **`lumi_embC`** (on a snapshot embedded by `x ↦ a + x • u`,
  `‖u‖ = 1`, `lumi` is `lumi1` followed by the embedding, for some tie bit).
  `Survey/Gathering/NakaiLineRun.lean`: the one-dimensional run model (`S1`, `Ph1` = idle / pending
  outcome `(w, d)` / target; relational steps `Look`, `Comp` (cut `Cut`: reach or travel ≥ 1),
  `Prog`, `Arr`; `IsRun1`) and **`sim_run`**: from a time at which every position, target and held
  destination of an `EventAbs` run is on a line (`OnL`), the coordinates are a fair run of the model.
  `Survey/Gathering/NakaiLineEval.lean`: `lumi1` in each situation (`eval_C1`, `eval_C2`,
  `eval_GPa`, `eval_C3a`).  All compile, no sorry.
* (same session) `Survey/Gathering/NakaiLineInv.lean`: the line-phase record `Rc` (modes G, A0, C1,
  C2, GPa, C3a, C3b, GPb with their parameters), the per-mode invariants (`InvG`, `InvC1`, `InvC2`,
  `InvGPa`, `InvC3a`, `InvC3b`, `InvGPb`, `InvA0`; clean cycles carry the shrunk segment
  `J = [P + sh, Q - sh]`, `sh = min 1 ((Q - P)/2)`), `LInv`, the record update `upd`.  Note: the
  Python spec was strengthened where liveness needs it (GPb: an end robot leaves its end or heads
  for the midpoint only when no S is left; an M end robot exists only when no end robot shows E —
  this excludes the two-point deadlock {S at R, M and E at g}).
  `NakaiLinePres.lean`: `pres_G`, `pres_GPa`, `lumi1_dest`, `two_pts`.
  `NakaiLinePres2.lean`: `pres_C3a` (with the hand-over to a clean `C1`), `pres_C1` (hand-overs to
  `C2` and `GPa`), `pres_C2` (`C2_handover`: to `G`, `C3a`, `C3b`, `GPa`), `three_pts`.  All compile.
  Next: `pres_A0`, `pres_C3b`, `pres_GPb` (needs `eval_A0`, `eval_C3b`, `eval_GPb`), then liveness.
* (same session) `NakaiLineEval2.lean`: `conf3`, `eval_A0`, `eval_C3b`, `eval_GPb`.
  `NakaiLinePres3.lean`: `pres_A0` (hand-over to a clean `C1`), `pres_C3b` (to `GPb`), `pres_GPb`
  (`GPb_handover`: to `G` once everybody is on the midpoint; `GPbR` is the roles structure of GPb,
  now a named structure in `NakaiLineInv.lean`).  **Every mode of the line invariant is kept by
  every step of the one-dimensional model** (all compile, no sorry).  Next: `pres_all`, the rank of
  the record (strictly decreasing at every hand-over), liveness per mode.
* (same session) `NakaiLineRank.lean`: `pres_all` (every step keeps `LInv` with the updated record),
  `recL`/`linv_all`, the rank `rank` and **`rank_step`** (the rank drops at every hand-over; a clean
  cycle shrinks the segment by ≥ 2, `rank_C3a`), **`rec_eventually_const`**.
  `NakaiLineLive.lean`: per-robot step lemmas, `to_idle`, `idle_exit`, `pend_comp`, `mv_arr`,
  **`cycle_from_idle`** (look, hold, compute, move, arrive).  `NakaiLineLive2.lean`: **`C1_ends`**,
  **`C3a_ends`**, **`C2_ends`** (stage 2 lasting forever forces `GPaCond`).  All compile.
* (same session) **Step 3 done (line phase, one-dimensional model).**  `NakaiLineLive3.lean`:
  `descent`, **`C3b_ends`**, **`A0_ends`**; `NakaiLineEval3.lean`: sharp outcomes (`eval_GPa_SM`,
  `eval_GPa_M_far`, `eval_GPb_S`, `eval_GPb_M_far`); `NakaiLineLive4.lean`: `colours_stabilize`,
  **`GPa_ends`**, **`GPb_ends`** (`pres_GPbR` in `NakaiLinePres3.lean` keeps the GPb roles fixed);
  `NakaiLineMain.lean`: **`line_gathers`** — every fair run of the one-dimensional model that starts
  in a state satisfying `LInv` (any record) gathers.  All compile, no sorry.
  Remaining for row 61: (2b) the exit lemma (first collinear state ⇒ everything on a line, `OnL`, and
  `LInv` for a dirty `C1`/`C2`/`C3a` or `G`), the collinear start (`G`/clean `C1`/`A0`), the event-level
  theorem for three robots; (4) the bridge from robot views (chirality frames) and the team-3 claim.
* (same session) **Step 2b done, and the event-level result for three robots.**
  `NakaiExit.lean`: `tri_dest_occ` (at a collinear time every ElectOneLDS destination of an enabled
  robot is an occupied point), `exit_facts`, `dirty_of_facts`, **`exit_line`** (Lemma 14 for three
  robots, colours and pending moves: everything is on the line through the ≤ 2 occupied points and
  the coordinates satisfy `LInv` for a dirty `C1` (lights MS), `C2` (ME), `C3a` (ES) or `G`).
  `NakaiGather.lean`: `start_rec`, `start_line` (a collinear start: `G`, clean `C1` or `A0`),
  **`nakai_gathers`**: every fair run of `EventAbs` with `out4` from an all-S idle start gathers
  (three robots).  Axioms: propext, Classical.choice, Quot.sound.
  Remaining for row 61: step 4 — the uniform program in robot frames, `compute_eq` (its *Compute*
  read in global coordinates is `out4` for some tie bit), `abs_run`, `PlaneEventSolves` for team 3,
  the claim with ≤ 3 colours, and the booking `PROVED (SUB-FAMILY: team three)`.

**Status of row 61 at this point (11 Nov 2026, end of the line-phase session).**  Proved in Lean, for
three robots, at the level of the global abstraction `EventAbs` (true ASYNC event semantics: Look /
Compute / Move events, stale snapshots, robots seen mid-move, non-rigid cuts at δ = 1, adversarial tie
bit): **`Nakai.nakai_gathers`** — Algorithm 4 (`out4`) gathers from every start (all S, idle), in every
fair run.  Files (all compile, no sorry, axioms propext / Classical.choice / Quot.sound):
`NakaiLine`, `NakaiLineRun`, `NakaiLineEval`, `NakaiLineEval2`, `NakaiLineEval3`, `NakaiLineInv`,
`NakaiLinePres`, `NakaiLinePres2`, `NakaiLinePres3`, `NakaiLineRank`, `NakaiLineLive`,
`NakaiLineLive2`, `NakaiLineLive3`, `NakaiLineLive4`, `NakaiLineMain`, `NakaiExit`, `NakaiGather`
(about 5 500 lines), on top of `NakaiRule`, `EventAbs`, `NakaiTriangle`, `NakaiTri`, `NakaiTriExit`.
**The row is not yet booked**: step 4 (the bridge from the generated model) remains:
(a) `electDest` is invariant under relabelling the three robots (the view is a set, the rule is
stated on indexed snapshots; `lumi` is set-based already); (b) `out4` commutes with chirality frames
(rotation, positive scale, translation: `orient` keeps its sign, distances scale, centres, ends,
nearest ends and the E point map; the tie bit may change); (c) the uniform program on views (three
colours), `compute_eq` (its *Compute* in global coordinates is `out4` for some bit), `absPh`/`abs_run`
with the bit, `PlaneEventSolves` for team 3, and `assembleT_claim_exact_of_solver` for
`ClaimT model_lights_async (Bound.exact 3) (Bound.atMost (fun _ => 3)) .finite .finite`, then the
booking `PROVED (SUB-FAMILY: team three)`.
* (same session) Step 4 started.  `NakaiLine.lean`: the bridge generalised to any direction `u ≠ 0`
  (`lumi_embC_of_pn`, `nearSet_embC`, `pn_embC`).  `NakaiFrame.lean`: **`out4_frame`** — for a frame
  with `det R = 1` (chirality), the rule computed on the snapshot read in the frame is, back in global
  coordinates, `out4` of the global snapshot for some tie bit (`orient_toLocal`, `simTri_loc`,
  `onLine_rep`, `lumi_embC_surj`).  Compiles.  Next: relabelling (`electDest` label-free), the program
  on views, `compute_eq`, `abs_run`, the claim.

* (same session) **Step 4 done; row 61 booked PROVED (SUB-FAMILY: team three) — 11 Nov 2026.**
  `NakaiRelabel.lean`: `electDest_eq_fA` (ElectOneLDS label-free: the robot at `A` moves to its
  counter-clockwise predecessor `B` iff `|BA| ≤ |AC|` and `|BA| < |CB|`), `simTri_perm`, `lumi_congr`,
  `onLine_congr`, **`out4_congr`** (the rule reads only the set of (position, colour) pairs and the own
  pair).  `NakaiSolves.lean`: the uniform program `nakaiProg` (three colours; a robot lists the pairs it
  sees with its own first, `listCf`, and applies `out4`), `compute_exists`/`bitOf` (its *Compute* in
  global coordinates is `out4` for the tie bit read off the frame), `abs_run` (the event model of the
  program is a run of `EventAbs` with that bit), `stok_run` (held frames stay chirality frames),
  `event_solves` (`PlaneEventSolves` for team 3, from `nakai_gathers`), **`nakai_three_claim :
  ClaimT model_lights_async (Bound.exact 3) (Bound.atMost (fun _ => 3)) .finite .finite`**
  (`assembleT_claim_exact_of_solver`; non-vacuous: the covered instance exists).  Axioms: propext,
  Classical.choice, Quot.sound.  Whole development of row 61: `NakaiRule`, `EventAbs`,
  `NakaiTriangle`, `NakaiTri`, `NakaiTriExit`, `NakaiLine`, `NakaiLineRun`, `NakaiLineEval`,
  `NakaiLineEval2`, `NakaiLineEval3`, `NakaiLineInv`, `NakaiLinePres`, `NakaiLinePres2`,
  `NakaiLinePres3`, `NakaiLineRank`, `NakaiLineLive`, `NakaiLineLive2`, `NakaiLineLive3`,
  `NakaiLineLive4`, `NakaiLineMain`, `NakaiExit`, `NakaiGather`, `NakaiFrame`, `NakaiRelabel`,
  `NakaiSolves`.  Still open: the generated row for every team (`Bound.finite`): ElectOneLDS on convex
  hulls for `n ≥ 4` (its termination in the source has the same gap as for three robots, see above)
  and Algorithm 5's colour-configuration modes for any `n`.
