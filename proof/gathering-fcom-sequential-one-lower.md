# N3: one colour does not gather under a sequential scheduler (design)

Coordinator's design, 10 November 2026, for rows 70–71 of `gathering`
(`obligation_lb_Terai2023Gathering_fcom_sequential_0`,
`obligation_optimal_colours_fcom_sequential`) in `model_fcom_sequential`
(no agreement on frames, no multiplicity detection, non-rigid movement with minimum 1,
fair sequential scheduler, teams of at least three, arbitrary start). Paper proof, not
machine-checked. The source is the remark of [Terai2023Gathering] that oblivious robots cannot
gather under this scheduler.

## Adversary

Fix an algorithm with one colour and a team of `k ≥ 3` robots. With one colour and no
multiplicity detection, the view of an activated robot is the set of occupied positions other
than its own, in its frame. The adversary always lets a robot reach its computed destination.

* **A1 (when an activation gathers).** From a configuration that is not gathered, the
  activation of robot `x` yields a gathered configuration only if `x` is alone at its position
  `p`, the other `k − 1` robots are at one position `q ≠ p`, and `x`'s destination is `q`.
  Call this a *dangerous* pair `(configuration, x)`.
* **A2 (same view from the other side).** In a configuration with exactly two occupied
  positions `p`, `q`, a robot at `p` and a robot at `q` each see exactly one position, at
  distance `|pq|`. The adversary gives the robot at `q` the frame obtained from the frame of
  the robot at `p` by the half-turn about the midpoint (a direct isometry, so chirality is
  kept). The two views are then equal, so the two robots compute destinations that are images
  of each other under the half-turn: if the robot at `p` would go to `q`, the robot at `q`
  goes to `p`.
* **A3 (pre-emption).** Let `(c, x)` be dangerous. Activate a robot `y` at `q` with the frame
  of A2: it moves to `p`. Now `p` holds `x` and `y`, and `q` holds `k − 2 ≥ 1` robots: not
  gathered. Then activate `x` with the frame it had: it sees the single position `q` at the
  same displacement as before and moves to `q`. Now `p` holds `y` alone and `q` holds `k − 1`
  robots: not gathered, and `x` has been activated.
* **A4 (fair schedule).** Start from any configuration with two occupied positions, each with
  at least one robot (admitted: arbitrary starts). Serve the robots in round-robin order. When
  the robot `x` due next is not dangerous, activate it (not gathered afterwards, by A1). When
  it is dangerous, apply A3: one extra activation, then `x`. Every robot is activated
  infinitely often, each round activates one robot, and no configuration of the run is
  gathered.

Hence no one-colour algorithm solves every admitted instance of a team `k ≥ 3`. Row 70 follows
with the non-vacuity witness that the model requires (the two-colour solver of row 69,
`FcomSequentialTwo`); row 71 is row 69 together with row 70.

## Points to check against the model

* How frames are chosen: per activation by the adversary (A2 applies directly) or fixed per
  robot. If fixed per robot, A2 needs the frame of `y` to be the half-turn image of the frame
  of `x` at the moment of pre-emption; report the exact definition if this cannot be arranged.
* Units of length: if the adversary also chooses the unit, keep it equal for `x` and `y`.
* Non-rigid movement: the adversary must be allowed to let a robot reach its destination.
* The exact shape of `QuestionOnT` and `ColourComplexityIsT` (which instance class, which
  non-vacuity witness).
* The existing SSYNC adversary `OneColourAdversary.lean` / `OneColourLower.lean` for the
  proof pattern; it activates several robots at once and does not apply as it stands.

## Port (10 November 2026)

Lean file: `MobilityMatters/Survey/Gathering/FcomSequentialOneLower.lean` (new; no other file
edited). **Both row terms are proved**, with no `sorry`, `admit`, `native_decide` or new axiom.
The design had to be changed at step A2, because the generated view is local-aware (details
below).

### The statements, unfolded

`model_fcom_sequential = PlaneArbitraryLights.assembleT axes_fcom_sequential goal_fcom_sequential`.
An algorithm is a **uniform program** `u : PlaneUniformProgram axes_fcom_sequential`: one
`compute` for every team, reading the instance's pattern and a team-free view, and returning a
state, a colour and a destination. A world is `⟨⟨k, ⟨start, pattern⟩⟩, initial⟩` with `k ≥ 3`,
any start (towers allowed), any pattern and any initial colour codes. Every world is admitted.
`coloursAt u w = u.c`. `Solves u w` holds when every admitted run gathers for ever. An admitted
run starts at the instance's configuration, has a sequential schedule (`IsSequential`: one robot
per round, every robot activated infinitely often), uses any frames, and has no faults.

* **Row 70** is `QuestionOnT M (fun _ => True) .finite (atMost 1) .finite .finite`, that is,
  `¬ ∃ u C, MeetsOn M (Covers M .finite C u · ∧ True) (atMost 1) .finite .finite u`. With the
  class `.finite`, every world is covered. So the row says that no uniform program with at most
  one colour solves every admitted instance. The statement needs only **one failing instance per
  program**; it does not ask for a failure at every team. Our failing instance has a team of 3
  or 4, depending on the program (see below). The shape carries no witness. The generator's
  comment asks for two, and both are proved:
  - `row70_met`: `QuestionOnT.Met`, from Algorithm 7 of row 69 on `FcomSequentialTwo.w₀`;
  - `row70_small`: a one-colour program (`idleU`) covers an instance.
* **Row 71** is `ColourComplexityIsT M 2 .finite`. It has two parts:
  - row 69, `ClaimT M .finite (atMost 2) .finite .finite`;
  - every program that covers some world and solves every covered world has `2 ≤ coloursAt` on
    some covered world.

### The points to check

* **Frames.** `PlaneAdv.frames : Fin k → Frame` is chosen by the adversary in every round, for
  every robot (self-inconsistent). The axis `frames := .none` allows every similarity, including
  reflections and any unit (`frames_ok`). A2 needs no frame to stay fixed per robot.
* **Units.** The adversary chooses the scale per frame. The only frame relation used is the
  half-turn (`halfTurn`), which keeps the scale.
* **Non-rigid moves.** `PlaneAdv.travel` is the adversary's choice. With travel `1` the robot
  reaches its destination (`stopPoint_one`, `step_active_reach`).
* **The view with one colour and `multiplicity := .none`.** The FCOM view `LightView` contains:
  - `own`: the robot's own local position;
  - `seen`: the set of local positions, including its own;
  - `ownLight = none`;
  - `othersLights`: the set of local `(position, colour)` pairs of the *other* robots
    (`visibleColoredRobots`), **including the robots at its own position**.

  So even with one colour, a robot sees whether another robot shares its point. The view is
  **local-aware** in the sense of [Terai2023Gathering] §2. The robot's state (`ℕ → Bool`) is
  written but never read by `compute`, so the robots are oblivious apart from the light.
* **Consequence for the design.** Step A2 fails as stated. In the dangerous configuration (`x`
  alone at `p`, the others at `q`), `x` sees `othersLights = {(u, c)}`, but a robot `y` of the
  tower at `q` also sees `(own, c)`. Their views are not equal under any frames, so the design
  cannot conclude that "`y` goes to `p`". The paper's remark (its Theorem 3(2), citing Défago et
  al. and Flocchini–Prencipe–Santoro) is about local-unaware robots, for which the design is
  correct. In this model the lower bound is still **true**, but it needs a different adversary.

### The adversary used, and the Lean names

The adversary relies on one observation. Gathering in one activation needs **two** occupied
points, with the activated robot alone at one of them and every other robot at the other. So an
activation is unsafe only in that situation.

* **A1** (`safe_of_two`, `others_eq_of_not_safe`). If two robots other than `r` are at different
  points, every activation of `r` leaves the configuration ungathered.
* **A2, local-aware form** (`towerView`, `actualView_tower`, `towerView_halfTurn`,
  `frozen_swap`).
  - The engine's view of a robot that shares its point `q`, when `p` is the only other occupied
    point, is `towerView G p q`, for every team.
  - With the half-turn frame, robots at `p` and at `q` have equal views **when both points hold
    at least two robots**. So if the tower robots are frozen at `(p, q)`, they are also frozen
    at `(q, p)`.
* **Case split** (`FrozenAt u F p q`: in every frame, a tower robot at `q` facing `p` computes
  `q`).
  - **Case A** (some `(p, q)` is frozen). The instance has four robots, two at `q` and two at
    `p`. With round-robin activation (`actA`, `confA`), nobody ever moves (`frozen_step`,
    `confA_pos`). So the run is never gathered (`not_solves_A`).
  - **Case B** (no `(p, q)` is frozen). The instance has three robots: one at `p`, two at `q`.
    - **A3** (`pre_of_not_safe`). If activating `r` is unsafe, the two other robots are at one
      point `q`, with `r` at `p ≠ q`. One of them sees `towerView G p q`, and in some frame it
      leaves `q`. After that the other two robots are at different points, so activating `r` is
      safe.
    - **A4** (`choice`, `due3`, `confB`, `confB_not_gathered`, `confB_fair`, `not_solves_B`). In
      rounds `2m` and `2m + 1` the due robot is `m mod 3`. If activating it is safe, it is
      activated (with a frame and travel that keep the configuration ungathered). Otherwise the
      adversary pre-empts first. So robot `i` is activated in round `2m` or `2m + 1`, where
      `m = 3T + i`. Exactly one robot is activated per round, and no configuration of the run is
      gathered.
* `exists_not_solves`. If `u.c ≤ 1` (so `u.c = 1`), some admitted world is not solved.
* **Rows:**
  - `obligation_lb_Terai2023Gathering_fcom_sequential_0_discharged` (row 70): **PROVED**,
    non-vacuous by `row70_met` and `row70_small`.
  - `obligation_optimal_colours_fcom_sequential_discharged` (row 71): **PROVED**, from row 69
    (`FcomSequentialTwo.obligation_Terai2023Gathering_fcom_sequential_0_discharged`) and
    `exists_not_solves`.

### Deviations from the design, and remarks

* A2 and A3 are replaced by the case split above, because the view is local-aware. The design's
  lone-robot analysis (A1 as "the destination of `x` is `q`") is not needed: the adversary never
  reasons about the lone robot, only about whether an activation is safe.
* **Teams.** The rows need one failing instance per program, and that is what is proved: a team
  of 3 in case B, of 4 in case A. On paper the same adversary works for every team `k ≥ 4`
  (case A: at least two robots on each point; case B: start with one robot at `p` and `k − 1` at
  `q`). This is not formalised. For `k = 3` exactly, a program in case A is **not** refuted by
  this adversary (its tower robots never move, and the lone robot of a configuration of type
  (1, 2) must eventually gather). Whether one colour can gather exactly three local-aware robots
  under a sequential scheduler is not settled here.

### Build and audit

* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Gathering.FcomSequentialOneLower`:
  `Build completed successfully`, exit status 0. The new file produces no warnings; the warnings
  printed during the build come from dependencies that were rebuilt.
* `#print axioms`, run from a scratch file, on both row terms, `row70_met`, `row70_small` and
  `exists_not_solves`: `[propext, Classical.choice, Quot.sound]` only.
