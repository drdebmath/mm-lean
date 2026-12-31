title: Two oblivious robots in the plane cannot gather under SSYNC
family: gathering
variant: two-ssync
order: 4
nav: Two robots, SSYNC: no gathering
summary: Two anonymous oblivious point robots in the plane, with unlimited visibility, no multiplicity detection and no common frame, cannot gather under the semi-synchronous scheduler [Flocchini2016Constant, Suzuki1999Formation]. Proved in Lean over the survey's generated model, per instance: for every program and every start with the two robots on distinct points, some fair SSYNC run never has both robots on one point. The adversary is the classical one (the second robot's frame is the first's turned by half a turn, so both robots always see the same thing), taken from [Prencipe2007Impossibility] and specialised to two robots.
---

# Row obligation_lb_Flocchini2016Constant_two_ssync_0
role: main
label: Never gathers, per start
theorem: MobilityMatters/Survey/Gathering/Proofs.lean :: obligation_lb_Flocchini2016Constant_two_ssync_0_discharged
axioms: propext, Classical.choice, Quot.sound
checked: `#print axioms` was run on 13 November 2026 with `lake env lean` against the current build (no rebuild).

For every program of the model and every instance whose start has exactly two distinct points (`M.size w = 2`; the team of the variant is two, so the two robots are on different points), the program does not solve the instance: some run that the model admits (SSYNC, frames of the axis `none`, no faults) does not gather. The statement is **per instance**: it is false as soon as one program gathers from one start with distinct points, so it says more than “no program gathers from every start”. The survey records the bound on the measure *time* (“impossible”); the generated statement mentions no measure.

# Row obligation_optimal_colours_two_ssync
role: main
label: “Colours: impossible”
theorem: MobilityMatters/Survey/Gathering/Proofs.lean :: obligation_optimal_colours_two_ssync_discharged
axioms: propext, Classical.choice, Quot.sound
checked: `#print axioms` was run on 13 November 2026 with `lake env lean` against the current build (no rebuild).

`QuestionT M finite finite finite finite`: no program of the model, with no bound on colours, memory or time, solves every instance it is admitted on. It is weaker than the row above (a program need only fail on one instance), and it says nothing about colours: the model is oblivious, so every program has no light and its colour count is 0. The survey's note sends the question of lights to the luminous variant.

# Row obligation_optimal_time_two_ssync
role: main
label: “Time: impossible”
theorem: MobilityMatters/Survey/Gathering/Proofs.lean :: obligation_optimal_time_two_ssync_discharged
depends: obligation_optimal_colours_two_ssync (same)
axioms: propext, Classical.choice, Quot.sound
checked: `#print axioms` was run on 13 November 2026 with `lake env lean` against the current build (no rebuild).

The same proposition as the row above, word for word: the generator writes “this measure is impossible” as “no program meets the goal, whatever the measure”, so neither row names its measure, and one Lean proof term serves both.

# Section model
The model is the plane assembler (`Assemble/Plane/Compose.lean`) on the axes of the variant, composed from the readings of the variant's assumptions and made uniform in the team (`composeT`). The survey records point robots, SSYNC, team two, unlimited visibility, transparent robots and no faults; the axes the variant does not record take the family's defaults: **oblivious** robots (no light, no persistent state), **no common frame** (the adversary may give each robot any similarity of the plane as its frame, rotation, reflection and scale included, and change it in every round), **non-rigid moves** with minimum distance δ = 1 (unknown to the robots), **no multiplicity detection**, deterministic programs, anonymous robots (the identifiers axis is not assembled: one program for all robots, and no identifier in the view). An instance is a start of two robots on any two points of the plane (a gathered start is admitted too); the pattern field of an instance is not read by gathering. A program is one deterministic rule for every robot: from its view (its own position and the set of occupied points, both in its own frame) it computes a destination in that frame. A program *solves* an instance when every admitted run from its start gathers: from some round on, both robots are on one point and stay there.

# Step 1 | What a robot sees and computes
lean: MobilityMatters/Survey/Gathering/Models/TwoSsync.lean :: axes_two_ssync
lean: MobilityMatters/Plane/LCM.lean :: View
lean: MobilityMatters/Plane/LCM.lean :: planeView
lean: MobilityMatters/Assemble/Plane/Compose.lean :: Parts.readings

A robot's view, without a light, is its own position in its own coordinates and the robots it sees in those coordinates, `View d`. With no multiplicity detection (`d = none`) the robots it sees are a **set** of points (`Multiplicity.View .none P = Finset P`): it cannot tell one robot on a point from two. For the oblivious value of the memory axis the light access is `none`, so the view is `View .none` exactly: no colour, own or other, is read, and the state a robot carries is the one-element type (nothing persists from one cycle to the next). The frame itself, which holds the global coordinates, is not in the view. A program (`PlaneAlgo`, its field `compute`) maps a view to a new state, a new light and a destination in local coordinates. The field `admissible` of `Parts.readings` asks that the program read no more light than the memory axis allows, that it be deterministic (the destination does not depend on the state), and that its team be the variant's (two).

# Step 2 | Runs: SSYNC, frames, moves, and what “gathers” means
lean: MobilityMatters/Common/Schedule.lean :: IsSSync
lean: MobilityMatters/Assemble/Plane/Assumptions/Model/Frames/None.lean :: meaning
lean: MobilityMatters/Plane/LCM.lean :: stopPoint
lean: MobilityMatters/Survey/Gathering/Goal.lean :: Gathers
lean: MobilityMatters/Assemble/Plane/Compose.lean :: modelOf

A run is a sequence of rounds. In each round the adversary chooses the set of active robots; every active robot looks at the same configuration, computes, and moves; the others stay. The schedule is **SSYNC** when every round activates at least one robot and every robot is active in infinitely many rounds (`IsSSync`). The adversary also chooses, in every round, a frame for each robot from the group of the frames axis (for `none`, every similarity: the field `frames` of `Parts.readings`, step 1, with the group of the value file `Frames/None.lean`), and how far each move goes (`stopPoint`: the robot stops anywhere on the segment to its destination, but travels at least δ or reaches the destination). The goal is `Gathers`, the spec `Specs.GathersPlane`: there are a round `T` and a point `p` such that every robot is at `p` in every round from `T` on (the meeting point is not fixed in advance). The model's `Solves alg w` (in `modelOf`, the model of the readings) says: the program's team is the instance's, and every run from the start of `w` whose schedule is SSYNC, whose frames are allowed and which has no faults meets the goal. To refute `Solves` it is enough to exhibit one such run that never gathers.

# Step 3 | The proof's own small model
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: view
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: dest
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: nxt
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: Fair
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: Gathered

The argument is made in a small model of its own, `Variants/Gathering/NoMultiplicity.lean`, for `n = m + 2` robots; this page reads it with `m = 0`, two robots. A configuration gives each robot a point of `ℝ × ℝ`. Robot `i` has the frame `q ↦ s i · (q − c i)` with a real `s i ≠ 0`: its origin is its own position and its axes are the global ones scaled by `s i`. The view of robot `i` is the **set** of occupied points in its frame (`view`), an algorithm is a map from sets of points to a destination in local coordinates, and the global destination is `c i + (s i)⁻¹ · alg(view)` (`dest`). In a round the active robots reach their destinations (`nxt`); a schedule is fair when every round activates someone and every robot is active infinitely often (`Fair`). A configuration is gathered when all robots are on one point (`Gathered`).

# Step 4 | Two frames, one view
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: sg
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: view_pair

The adversary fixes the frames once and for all. Robot 0, the *black* robot, gets `s = 1`: the global axes. Robot 1, the *white* robot, gets `s = −1`: the global axes turned by half a turn (both axes reversed). Both frames have the global unit of distance, and a half turn is a rotation, so the two robots even agree on handedness; they disagree only on the direction of their axes. Now let the black robot be at `P` and the white one at `Q ≠ P`. The black robot sees `{0, Q − P}`; the white robot sees `{−(P − Q), 0} = {Q − P, 0}`, the same set. Being anonymous, oblivious and deterministic, the two robots compute the same local answer (`view_pair`).

# Step 5 | What the two robots would do
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: E1#1
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: E1_dest_black [statement]
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: E1_dest_white [statement]

Call `d` the common local answer. In global coordinates the black robot's destination is `P + d` and the white robot's is `Q − d`: the same displacement, read once in each frame, gives opposite global moves, symmetric about the midpoint of `P` and `Q`. The module calls the configurations with the white robot alone at `Q` and the black robots at `P ≠ Q` *E1*; with two robots, **every** configuration in which the robots are on different points is E1.

# Step 6 | The adversary's schedule
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: cond
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: act
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: E1_next [statement]

In round `t`, in an E1 configuration, the adversary looks at the answer `d` (`act`):

* if `P + d = Q` (`cond`: the black robot would land on the white one, and then, by symmetry, the white robot would land on `P`), it activates **both**, and they swap places;
* otherwise it activates **the black robot alone** when `t` is even and **the white robot alone** when `t` is odd.

In each case the next configuration is again E1 (`E1_next`). After a swap the robots are on `Q` and `P`. A lone black move goes to `P + d ≠ Q`, and a lone white move to `Q − d`, which differs from `P` for the same reason. The adversary never activates both robots when they would meet in the middle (`P + d = Q − d`), because then `P + d ≠ Q` and it activates one robot only. The second branch of `act` (“everyone, unless that would gather everyone, then hold back one robot”) is the case of three or more robots in [Prencipe2007Impossibility]; with two robots it is never reached from a start on two distinct points.

# Step 7 | The invariant: the two robots are never on one point
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: exec
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: notGathered [open]

Let `exec` be the run of the algorithm under the frames of step 4 and the schedule of step 6, from a start `c0` whose robots are on distinct points. By induction on the round, no configuration of the run is gathered (`notGathered`). Round 0 is the start. If round `t` is E1, round `t + 1` is E1 by step 6, and an E1 configuration is not gathered. (The other two cases of the induction are the branches for three or more robots.) The statement holds for every algorithm: it does not assume that the algorithm tries to gather. Note what is proved: not only does the run never *stay* gathered, it never has both robots on one point even for a single round.

# Step 8 | The schedule is fair
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: act_nonempty [statement]
lean: MobilityMatters/Variants/Gathering/NoMultiplicity.lean :: fair_exec [statement]

Every round activates at least one robot (`act_nonempty`), and every robot is active infinitely often (`fair_exec`). With two robots this is plain from step 6: in every even round the black robot is active (both robots, or the black one alone), and in every odd round the white robot is active. So the adversary's schedule is an SSYNC schedule, and the run of step 7 is a fair SSYNC run in which the robots never gather.

# Step 9 | Carrying the run into the generated model
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: valg
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: sframe
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: advNM
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: look_NM [statement]
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: step_NM [statement]

A program of the generated model induces an algorithm of the small model, `valg`: a set of points becomes the `seen` set of a view whose own position is the origin, and the answer is the destination the program computes. The adversary of step 4 becomes an adversary of the plane engine, `advNM`: robot `i` gets the frame `sframe (s i)` centred on its position, of unit 1 and rotation `s i · I` (the identity for the black robot, the half turn for the white one), and every move is allowed to reach its destination (`travel = 1`, which `stopPoint` sends to the destination). Under this adversary the engine's view of a robot is exactly `⟨0, the set of occupied points in its frame⟩` (`look_NM`), and one round of the engine with active set `A` is one round `nxt` of the small model (`step_NM`). So the run of the program in the engine, from the same start, is the run of step 7, point for point.

# Step 10 | Row 6: no program gathers from any start on two distinct points
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: not_solves [statement]
lean: MobilityMatters/Survey/Gathering/Proofs.lean :: obligation_lb_Flocchini2016Constant_two_ssync_0_fixed [open]
lean: MobilityMatters/Survey/Gathering/Proofs.lean :: obligation_lb_Flocchini2016Constant_two_ssync_0_discharged [open]

`not_solves`: let a program of team `m + 2` solve an instance whose start puts the robots on distinct points. Build the engine run of step 9 from that start, with the adversary's schedule. Its schedule is SSYNC (step 8); its frames are allowed, since the frames axis is `none` and every similarity is allowed (`Subgroup.mem_top`); it has no faults. So the program's `Solves` gives a round `T` and a point `p` with every robot at `p` at round `T`; the positions of the engine are those of the small model, so the small model's run is gathered at `T`, against step 7. For the row, the fixed-team form (`…_fixed`): if the program's team differs from the instance's, `Solves` fails at its first conjunct; otherwise the team is two, `size w = 2` says that the two start points are distinct, and `not_solves` with `m = 0` applies. The generated row is over the uniform model: a uniform program is run on the team of the instance (`planeUniformRun`), which is a program of the fixed-team model, and the fixed-team form applies to it (`…_discharged`).

# Step 11 | Rows 7 and 8: the question form
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: ssync_question [statement]
lean: MobilityMatters/Survey/Gathering/Bridge.lean :: two_ssync_question [open]
lean: MobilityMatters/Assemble/Plane/ComposeFacts.lean :: composeT_questionT_of_question [statement]
lean: MobilityMatters/Survey/Gathering/Proofs.lean :: obligation_optimal_colours_two_ssync_discharged [open]
lean: MobilityMatters/Survey/Gathering/Proofs.lean :: obligation_optimal_time_two_ssync_discharged [open]

`ssync_question`: no program of a team `k ≥ 2` solves every instance it is admitted on, because it fails on the instance whose robots start at `(0, 0), (1, 0), …` (distinct points; `not_solves`). For the variant the team is two (`two_ssync_question`). The transfer `composeT_questionT_of_question` carries a `Question` of the fixed-team model to the `QuestionT` of the uniform model: a uniform program that solved every instance it covers would give, on the team of one of them, a fixed-team program that solves every instance it is admitted on. Rows 7 and 8 are this one statement (`QuestionT M finite finite finite finite`), so their proofs are the same term.

# Step 12 | The non-vacuity witness, and why it must be degenerate
lean: MobilityMatters/Survey/Gathering/Proofs.lean :: two_ssync_goal_met [statement]
lean: MobilityMatters/Survey/Gathering/TeamShapes.lean :: two_ssync_met [open]

The project counts a lower bound only in a model where some algorithm meets the goal on some instance. Here the witness is the **idle** program (every robot computes its own position as its destination) on the instance whose two robots start at the same point, the origin: in every admitted run nobody moves, so the robots are gathered from round 0 on (`two_ssync_goal_met`; carried to the uniform model by `two_ssync_met`). This witness is degenerate, and it cannot be otherwise: by row 6 no program gathers from any start on two distinct points, so every instance on which the goal is met has a gathered start. It shows that the goal of the model can be met at all; it is not a real algorithm of the model.

# Section routine
The proofs of `E1_next`, `fair_exec` and `notGathered` are short case analyses over the branches of `act`; `exec_key`, `imm_dev`, `lemma_L` and `pick` serve the branch for three or more robots only. `run_eq_exec` says that the run under the schedule `act` evaluated along the adversary's execution is that execution. In the bridge, `toP`/`ofP` translate between `ℝ × ℝ` and the plane `P` of the engine, `sframe_toLocal`/`sframe_toGlobal` compute the half-turn frame, and `look_NM` unfolds the engine's *Look* (visibility unlimited, multiplicity `none`). The module's own theorem `no_gathering_without_multiplicity` (no algorithm solves, from the fixed start `(0, 0), (1, 0), …`) is not used by the rows; the bridge uses `notGathered` and `fair_exec` directly, for every start on distinct points.

# Section not-formalised
* **Asynchronous schedulers.** Only SSYNC is in this row; the extension to ASYNC (the impossibility holds a fortiori) is the business of other variants and is not claimed here.
* **The stronger form of the source is not stated in the rows.** The adversary of step 4 uses frames with a common unit, a common handedness, frames that never change, and moves that always reach their destination, so the argument proves the impossibility of [Suzuki1999Formation] in its own, stronger form (fixed frames, common chirality, rigid moves). The generated statement records only the model of the variant (no common frame, non-rigid moves), which gives the adversary more power, so as a type it is the weaker statement. The stronger form is proved separately in the library, in a small model of two robots with fixed linear-isometry frames and rigid moves (`Theorems/RendezvousSSync.lean`, `no_gathering_ssync`), and is not connected to these rows.
* **Lights.** Whether a light helps (the luminous variants of the survey) is not addressed: the model of this variant has no light, so row 7 says nothing about colours.

# Section caveats
* **Degenerate witness.** The non-vacuity witness (step 12) is the idle program on a start where both robots are already on one point. No real algorithm of the model is proved, and none can be: by row 6 no program gathers from two distinct points. The witness only shows that the goal of the model is not unsatisfiable.
* **Rows 7 and 8 are one statement.** “Optimal colours: impossible” and “optimal time: impossible” are both generated as `QuestionT M finite finite finite finite`: no program, with no bound on any measure, solves every instance it is admitted on. Neither row names its measure, and row 7 is about an oblivious model in which every program has 0 colours. Both follow from row 6 and say less: a program has to fail on one instance, not on all.
* **Per instance, over all starts on two distinct points.** Row 6 quantifies over every program and every start on two distinct points; gathered starts (also admitted by the model) are excluded by `size w = 2`. A program is uniform in the team; in this variant only team two is admitted.
* **What is refuted.** “Gathers” is “from some round on, both robots are on one point and stay there”. The adversary's run never puts the two robots on one point, even for one round, so the refutation also covers the weaker goal “the robots meet at some round”.
* **What the adversary uses.** One run per program and start, with frames of unit 1 that never change and rigid moves. The model's extra freedoms (rescaling, reflections, changing frames every round, stopping moves early) are not used.

# Section differences
* **Which argument.** The survey cites [Flocchini2016Constant] for the bound; that paper only recalls the result (§1, p. 2: “without additional assumptions, Rendezvous is impossible for oblivious robots if the system is semi-synchronous”) and cites [Suzuki1999Formation]. The Lean proof follows [Prencipe2007Impossibility] (Section 3: Assum1–Assum3, a common unit and a white robot whose two axes are reversed with respect to the black robots'; Lemma 5, Schedule 2, alternating the black robots and the white robot), specialised to two robots. That paper itself takes the two-robot case from [Suzuki1999Formation] and proves `n ≥ 3`; the Lean module proves `n = m + 2` at once.
* **Against [Suzuki1999Formation], Theorem 3.1.** Their proof is by contradiction in two stages: first, a solving algorithm must have two distinct positions from which, if both robots are active, exactly one of them moves onto the other (otherwise an adversary avoids gathering by switching between activating one robot and both); then, re-choosing one robot's frame so that both robots see the configuration the same way, neither robot moves at all. The Lean proof fixes the half-turn frames from the start and gives the schedule directly (both if they would swap, otherwise one at a time), so it needs neither stage. Like theirs, it uses only rigid moves and frames that agree on unit and handedness.
* **Schedule.** The schedule of step 6 is simpler than the rules B1, B2, W1, W2 of [Prencipe2007Impossibility], Schedule 2, and its fairness is proved, not argued.
